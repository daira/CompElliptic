/-
Copyright (c) 2026 CompElliptic Contributors.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
Authors: Daira-Emma Hopwood
-/
module

public import CompElliptic.Curves.IsoPasta
public import CompElliptic.Isogenies.Homomorphism
public import CompElliptic.Curves.PastaOrder
public import CompElliptic.Hashing.SimplifiedSWU
public import CompElliptic.Hashing.SignedLift
public import CompElliptic.Hashing.FibreBound
public import CompElliptic.Hashing.WeilInstance
import Mathlib.Tactic.ReduceModChar
public meta import CompElliptic.Hashing.SimplifiedSWU

/-!
# The deployed simplified-SWU parameters for the Pasta curves

The concrete `SSWUParams` instances for hashing to Pallas and Vesta, as deployed
(`hashtocurve.sage`, `pasta_curves`). Simplified SWU runs on the iso-curves
(which have `A ≠ 0`), with `Z = -13` for both curves, the parity sign function
`sgn0`, the square-root split over the nonsquare `lam := rootOfUnity`, and
`θ = √(Z/lam)` precomputed. `lam` is the primitive `2^{32}`-nd root of unity
`5ᵀ` that drives Tonelli–Shanks, which `pasta_curves` reuses as `ROOT_OF_UNITY`.
`lam` needs no per-field non-residue check: a full-order root of unity is a
nonsquare (`TonelliShanks.rootOfUnity_not_isSquare`).

The `θ` values are the `THETA` constants of `pasta_curves`
(<https://github.com/zcash/pasta_curves/blob/24c71faa6f19a54ec79f0828d50277c532b88e34/src/curves.rs#L1099>
for Pallas, `…#L1199` for Vesta); the `example`s below tie the hex literals to
the reference's `from_raw` limbs. Either square root of `Z/lam` would work: `θ`
enters only the nonsquare branch's candidate ordinate, whose sign the final
parity-matching step overrides. We use the same root as `pasta_curves` and
`zcash-test-vectors` so that intermediate values can be compared directly.
`hashtocurve.sage`
(<https://github.com/zcash/pasta/blob/f0f7068552a3565786cb338448cb58bc36a8314a/hashtocurve.sage>)
computes the same parameters at lines 211–217 (`h = F.g` is `5ᵀ`, from
`SqrtField`'s `g = Mod(z, p)^m` with `z = 5`).

The criterion-4 witnesses were computed with

```
F = GF(p)                                    # resp. GF(q)
x = F(B) / (F(-13) * F(A))
w = sqrt(x^3 + F(A)*x + F(B))
```

for the iso-curve coefficients `A`, `B`.

## Checking against references

The fixtures below pin `mapXY` against `hashtocurve.sage`'s vectors, and
`mapHashOutputsToCurve` —the deployed construction after `hash_to_field`— against
the `zcash-test-vectors` group-hash vector for Pallas and the Halo 2
fixed-generator derivation for Vesta. The missing Vesta vectors in
`zcash-test-vectors` are tracked by
<https://github.com/zcash/zcash-test-vectors/issues/132>, and direct
comparison against the `pasta_curves` Rust implementation by
<https://github.com/daira/CompElliptic/issues/24>.
-/

@[expose] public section

open CompElliptic.CurveForms.ShortWeierstrass CompElliptic.Fields.Pasta
open CompElliptic.Hashing

namespace CompElliptic.Curves.Pasta

namespace Pallas

/-- `-13` is a quadratic non-residue in the Pallas base field, by Euler's
criterion with the power evaluated by fast modular exponentiation. -/
theorem neg_thirteen_not_isSquare : ¬ IsSquare (-13 : PallasBaseField) := by
  rw [ZMod.euler_criterion PALLAS_BASE_CARD (by decide : (-13 : PallasBaseField) ≠ 0)]
  reduce_mod_char
  decide

/-- `-1` is a square in the Pallas base field (`q ≡ 1 (mod 4)`), by Euler's
criterion with the power evaluated by fast modular exponentiation. -/
theorem isSquare_neg_one : IsSquare (-1 : PallasBaseField) := by
  rw [ZMod.euler_criterion PALLAS_BASE_CARD (by decide : (-1 : PallasBaseField) ≠ 0)]
  reduce_mod_char

/-- The precomputed resolvent root for RFC 9380's criterion 3 on iso-Pallas is not
a cube, by `not_exists_pow_eq_of_pow_ne_one` with the power evaluated by fast
modular exponentiation, as for `neg_five_not_isCube`. -/
theorem crit3_w_not_isCube : ¬ ∃ u : PallasBaseField,
    u^3 = (0x27234601c28978a85e0960ed291d6536dbecfb7c12f0173667d69bce9a3d69bc
      : PallasBaseField) := by
  have hcard : Fintype.card PallasBaseField = PALLAS_BASE_CARD := ZMod.card _
  refine Fields.not_exists_pow_eq_of_pow_ne_one (n := 3) (by rw [hcard]; decide)
    (by decide) ?_
  rw [hcard]
  show (0x27234601c28978a85e0960ed291d6536dbecfb7c12f0173667d69bce9a3d69bc
    : ZMod PALLAS_BASE_CARD) ^ ((PALLAS_BASE_CARD - 1) / 3) ≠ 1
  reduce_mod_char
  decide

/-- The deployed simplified-SWU parameters targeting iso-Pallas. -/
def sswu : SSWUParams PallasBaseField where
  E := isoCurve
  A_nonzero := by decide
  Z := -13
  Z_nonsquare := neg_thirteen_not_isSquare
  d := pallasBase
  lam := pallasBase.rootOfUnity
  lam_nonsquare := pallasBase.rootOfUnity_not_isSquare
  θ := 0x0f7bdb65814179b44647aef782d5cdc851f64fc4dc888857ca330bcc09ac318e
  θ_spec := by decide
  sgn := sgn0
  crit2 := by decide
  crit3 := by
    -- `s` is a square root of the resolvent discriminant and `w` the resolvent
    -- root, precomputed in Sagemath for `q := B - Z`; `decide` checks both.
    have h := Fields.cubic_no_root_of_resolvent_noncube
      (h2 := (by decide : (2 : PallasBaseField) ≠ 0))
      (h3 := (by decide : (3 : PallasBaseField) ≠ 0))
      (A := isoCurve.A) (q := isoCurve.B + 13)
      (s := 0x0e468c038512f150bc12c1da523aca6d95935dfc1c933551368006b0347ad875)
      (w := 0x27234601c28978a85e0960ed291d6536dbecfb7c12f0173667d69bce9a3d69bc)
      (hs := by decide) (hw := by decide) (hnc := crit3_w_not_isCube)
    intro x hx
    exact h x (by linear_combination hx)
  crit4 := ⟨0x0333fa3f8cb3bbd6e18f2fba2717db760fa5b179f0e2993f73395bb94a9eabe4, by
    -- Clear the divisions first: modular inversion under `decide`'s kernel
    -- evaluation is infeasible, while the division-free identity is fast.
    -- `field_simp` needs the *atomic* nonzero facts — it rewrites the
    -- denominator to `13^3 * A^3`, which a combined `-13 * A ≠ 0` fails to
    -- discharge, leaving a division behind.
    have h13 : (13 : PallasBaseField) ≠ 0 := by decide
    have hA : isoCurve.A ≠ 0 := by decide
    field_simp [h13, hA]
    decide⟩

/-- `θ` is byte-for-byte `pasta_curves`' `THETA` for `Fp` (`from_raw`
little-endian `u64` limbs, least significant first). -/
example : sswu.θ = 0xca330bcc09ac318e
    + 0x51f64fc4dc888857 * 2^64
    + 0x4647aef782d5cdc8 * 2^128
    + 0x0f7bdb65814179b4 * 2^192 := by decide

/-- `sgn0` is a sign function on the Pallas base field: the modulus is odd. -/
theorem isSignFunction_sgn0 : IsSignFunction (sgn0 (p := PALLAS_BASE_CARD)) :=
  haveI : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  CompElliptic.Hashing.isSignFunction_sgn0 (Nat.odd_iff.mpr (by decide))

/-- The deployed `map_to_curve` for Pallas: simplified SWU onto iso-Pallas,
then the 3-isogeny across to Pallas. -/
def mapToCurve (u : PallasBaseField) : SWPoint curve :=
  iso.map (sswu.map u)

/-- The deployed mapping is odd away from `0`: simplified SWU is
(`SSWUParams.map_neg`), and the isogeny commutes with negation
(`ThreeIsogeny.map_neg`). -/
theorem mapToCurve_neg {u : PallasBaseField} (hu : u ≠ 0) :
    mapToCurve (-u) = -(mapToCurve u) := by
  simp only [mapToCurve]
  rw [sswu.map_neg isSignFunction_sgn0 hu]
  exact iso.map_neg (sswu.map u)

/-- The zero-repaired deployed mapping is literally odd — the form the
character-sum analysis consumes. -/
theorem isOdd_zeroRepaired_mapToCurve : IsOdd (zeroRepaired mapToCurve) :=
  isOdd_zeroRepaired fun _ hu => mapToCurve_neg hu

/-- **At most 10 nonzero preimages per point** under the deployed
`mapToCurve`. The isogeny is injective on rational points, so the SSWU fibre
bound carries over. This is the counting interface for the
indifferentiability sampler (zcash/ironwood#198). -/
theorem card_mapToCurve_fibre_le (P : SWPoint curve) :
    (Finset.univ.filter fun u => u ≠ 0 ∧ mapToCurve u = P).card ≤ 10 :=
  card_fibre_comp_le iso_map_bijective.injective
    (fun Q => sswu.card_map_fibre_le isSquare_neg_one Q) P

/-- The zero-repair transport, composed at the deployed mapping: for every
character, the deployed and repaired character sums differ by exactly
`ψ (mapToCurve 0) - 1`. Conclusions about the literally-odd
`zeroRepaired mapToCurve` carry back to the deployed mapping at this `O(1)`
cost. -/
theorem charSum_mapToCurve_sub_zeroRepaired (ψ : AddChar (SWPoint curve) ℂ) :
    ∑ u, ψ (mapToCurve u) - ∑ u, ψ (zeroRepaired mapToCurve u)
      = ψ (mapToCurve 0) - 1 :=
  charSum_sub_zeroRepaired mapToCurve ψ

/-- In norm, the deployed-to-repaired character-sum shift is at most `2`. -/
theorem norm_charSum_mapToCurve_sub_zeroRepaired (ψ : AddChar (SWPoint curve) ℂ) :
    ‖∑ u, ψ (mapToCurve u) - ∑ u, ψ (zeroRepaired mapToCurve u)‖ ≤ 2 :=
  norm_charSum_sub_zeroRepaired mapToCurve ψ

/-- `-A·B` for iso-Pallas is a quadratic non-residue, by Euler's criterion
with the power evaluated by fast modular exponentiation. This puts the
deployed instantiation in the branch of the boundary bookkeeping where all
four extra cover points map to `𝒪`; it is the same fact as the emptiness of
the `w = 0` fibre that `weilbound.sage` checks. -/
theorem neg_AB_not_isSquare :
    ¬ IsSquare (-(isoCurve.A * isoCurve.B) : PallasBaseField) := by
  have h : (-(isoCurve.A * isoCurve.B) : PallasBaseField)
      = 0x20ac6f47c8ff2fb79b416dfa18151f9498e4983c291cb11f8c10b822901f9e44 := by
    decide
  rw [h, ZMod.euler_criterion PALLAS_BASE_CARD (by decide :
    (0x20ac6f47c8ff2fb79b416dfa18151f9498e4983c291cb11f8c10b822901f9e44
      : PallasBaseField) ≠ 0)]
  reduce_mod_char
  decide

/-- **The deployed Weil bound for the Pallas mapping.** Weil's theorem at
the two branch covers of iso-Pallas —the `CharSumBounded` inputs at
`100·#F`; see `Hashing/WeilInstance.lean`— gives
`WeilBounded (zeroRepaired mapToCurve)` at the recorded constant `21/2`.
The bound crosses the 3-isogeny because the isogeny is a bijective
homomorphism on rational points, so characters pull back along it. -/
theorem weilBounded_zeroRepaired_mapToCurve
    (h1 : CharSumBounded sswu.modelPoints1 (sswu.cover1Map isSquare_neg_one)
      (100 * (Fintype.card PallasBaseField : ℝ)))
    (h2 : CharSumBounded sswu.modelPoints2 (sswu.cover2Map isSquare_neg_one)
      (100 * (Fintype.card PallasBaseField : ℝ))) :
    WeilBounded (zeroRepaired mapToCurve) (21/2) := by
  rw [show (21/2 : ℝ) = 10 + 1/2 from by norm_num]
  have h1' : CharSumBounded sswu.modelPoints1 (sswu.cover1Map isSquare_neg_one)
      ((10 : ℝ)^2 * (Fintype.card PallasBaseField : ℝ)) := by
    rw [show ((10 : ℝ)^2) = 100 from by norm_num]
    exact h1
  have h2' : CharSumBounded sswu.modelPoints2 (sswu.cover2Map isSquare_neg_one)
      ((10 : ℝ)^2 * (Fintype.card PallasBaseField : ℝ)) := by
    rw [show ((10 : ℝ)^2) = 100 from by norm_num]
    exact h2
  have hbase := sswu.weilBounded_zeroRepaired isSquare_neg_one
    iso_no_onCurve_y_zero neg_AB_not_isSquare isSignFunction_sgn0
    (by norm_num : (0 : ℝ) < 10)
    (by rw [ZMod.card]; norm_num) h1' h2'
  have hcomp := hbase.comp (AddMonoidHom.mk' iso.map iso_map_add)
    iso_map_bijective
  have hfun : (fun u => (AddMonoidHom.mk' iso.map iso_map_add)
      (zeroRepaired sswu.map u)) = zeroRepaired mapToCurve := by
    funext u
    rcases eq_or_ne u 0 with rfl | hu
    · exact ((congrArg (AddMonoidHom.mk' iso.map iso_map_add)
        (ite_eq_left rfl)).trans (map_zero _)).trans (ite_eq_left rfl).symm
    · simp [zeroRepaired, hu, mapToCurve]
  rw [← hfun]
  exact hcomp

/-- The deployed hash-to-curve construction for Pallas after `hash_to_field`:
add on the iso-curve, apply the isogeny once. -/
def mapHashOutputsToCurve (u₀ u₁ : PallasBaseField) : SWPoint curve :=
  iso.mapHashOutputsToCurve sswu.map u₀ u₁

/-- The construction agrees with mapping each point across and adding on
Pallas — the order `zcash-test-vectors` and `pasta_curves` use — by the
homomorphism. -/
theorem mapHashOutputsToCurve_eq (u₀ u₁ : PallasBaseField) :
    mapHashOutputsToCurve u₀ u₁ = mapToCurve u₀ + mapToCurve u₁ :=
  iso_map_add (sswu.map u₀) (sswu.map u₁)

/-! ### The candidate that the mapping does not take, carried to Pallas's twist

For `u ≠ 0`, `sswu.otherX u` is an abscissa of iso-Pallas's quadratic twist, and
`iso.mapX` carries it to an abscissa of Pallas's twist: no point of Pallas has it
(`not_onCurve_mapX_otherX`). Two facts about the constants make that hold for every
`u ≠ 0`. The kernel abscissa `x₀` of the isogeny is an abscissa of iso-Pallas's twist, and
no `u` gives it (`otherX_ne_x₀`). And `0` is an abscissa of Pallas's twist, and no `u`
gives it either (`mapX_otherX_ne_zero`), because the cubic numerator of the abscissa map
has no root at all (`iso_xnum_ne_zero`). -/

/-- The discriminant of the two quadratics by which a branch could reach the kernel
abscissa is a nonsquare, by Euler's criterion. -/
theorem kernel_discriminant_not_isSquare :
    ¬ IsSquare ((isoCurve.B + isoCurve.A * iso.x₀)
      * (isoCurve.A * iso.x₀ - 3 * isoCurve.B)) := by
  have h : (isoCurve.B + isoCurve.A * iso.x₀) * (isoCurve.A * iso.x₀ - 3 * isoCurve.B)
      = (2993325 : PallasBaseField) := by decide
  rw [h, ZMod.euler_criterion PALLAS_BASE_CARD (by decide : (2993325 : PallasBaseField) ≠ 0)]
  reduce_mod_char
  decide

/-- No `u ≠ 0` has the isogeny's kernel abscissa as the abscissa of the branch that the
mapping does not take. So `iso.mapX` is defined there. -/
theorem otherX_ne_x₀ {u : PallasBaseField} (hu : u ≠ 0) : sswu.otherX u ≠ iso.x₀ :=
  sswu.otherX_ne_of_not_isSquare isSquare_neg_one hu kernel_discriminant_not_isSquare

/- The certificate that the cubic numerator `iso.xnum` has no root is Cardano's, as for
criterion 3 (`Fields.cubic_no_root_of_resolvent_noncube`). In the variable `3·x - 2·x₀` the
numerator is, up to the factor `27`, the depressed cubic `z³ + P·z + Q`
(`ThreeIsogeny.xnum_ne_zero_of_resolvent_noncube`). Its resolvent quadratic is
`t² + Q·t - P³/27`. The certificate is a square root `s` of that quadratic's discriminant,
in the form `27·s² = 27·Q² + 4·P³`, and the resolvent root `w` with `2·w = -Q + s`. If `w`
is not a cube then the cubic has no root.

The two constants were computed with this Sage script, and so was the discriminant
`2993325` of `kernel_discriminant_not_isSquare`:

```
  p  = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
  F  = GF(p)
  A  = F(0x18354a2eb0ea8c9c49be2d7258370742b74134581a27a59f92bb4b0b657a014b)
  B  = F(1265)
  x0 = F(7838456566140329779539982655430940346658055915816802388238595436199677105265)
  v  = 2 * (3 * x0^2 + A)
  u  = 4 * (x0^3 + A*x0 + B)
  P  = 9*v - 3 * x0^2
  Q  = 2 * x0^3 - 9*v*x0 + 27*u
  r  = sqrt(Q^2 + 4 * P^3 / 27)
  s  = min(r, -r, key=ZZ)
  w  = (-Q + s) / 2
  assert w^((p - 1) // 3) != 1
  print(hex(s)); print(hex(w)); print((B + A*x0) * (A*x0 - 3*B))
```

Nothing below trusts the script. `decide` checks the two defining equations of `s` and `w`
for the constants as given, and `iso_xnum_w_not_isCube` evaluates the power that shows `w`
is not a cube. Sage does not specify which square root `sqrt` returns, so the script takes
the one whose least nonnegative representative is smaller. The other would serve as well:
its resolvent root is not a cube either. -/

/-- The resolvent root `w` for the cubic numerator of the isogeny's abscissa map is not a
cube, as for `crit3_w_not_isCube`. -/
theorem iso_xnum_w_not_isCube : ¬ ∃ r : PallasBaseField,
    r^3 = (0x080e792aa2202bd156eea9a53bd391c76fa3a658f7234ca102eb6e60b2cf1a80
      : PallasBaseField) := by
  have hcard : Fintype.card PallasBaseField = PALLAS_BASE_CARD := ZMod.card _
  refine Fields.not_exists_pow_eq_of_pow_ne_one (n := 3) (by rw [hcard]; decide)
    (by decide) ?_
  rw [hcard]
  show (0x080e792aa2202bd156eea9a53bd391c76fa3a658f7234ca102eb6e60b2cf1a80
    : ZMod PALLAS_BASE_CARD) ^ ((PALLAS_BASE_CARD - 1) / 3) ≠ 1
  reduce_mod_char
  decide

/-- The cubic numerator of the isogeny's abscissa map has no root in the field. `s` is a
square root of the resolvent's discriminant and `w` the resolvent root, from the script
above; `decide` checks the defining equation of each. -/
theorem iso_xnum_ne_zero (x : PallasBaseField) : iso.xnum x ≠ 0 :=
  iso.xnum_ne_zero_of_resolvent_noncube (by decide) (by decide)
    (s := 0x101cf255444057a2addd534a77a7238edf474cb1ee46994205d6dcc1659e47fc)
    (w := 0x080e792aa2202bd156eea9a53bd391c76fa3a658f7234ca102eb6e60b2cf1a80)
    (by decide) (by decide) iso_xnum_w_not_isCube x

/-- **The candidate that the mapping does not take, carried across the isogeny, is off
Pallas.** For `u ≠ 0`, no point of Pallas has abscissa `iso.mapX (sswu.otherX u)`. -/
theorem not_onCurve_mapX_otherX {u : PallasBaseField} (hu : u ≠ 0) (Y : PallasBaseField) :
    ¬ OnCurve curve.A curve.B (iso.mapX (sswu.otherX u), Y) :=
  iso.not_onCurve_mapX no_onCurve_y_zero (otherX_ne_x₀ hu)
    (sswu.not_onCurve_otherX_of_ne_zero isSquare_neg_one hu iso_no_onCurve_y_zero) Y

/-- For `u ≠ 0`, that abscissa is not `0`, which is an abscissa of Pallas's twist. -/
theorem mapX_otherX_ne_zero {u : PallasBaseField} (hu : u ≠ 0) :
    iso.mapX (sswu.otherX u) ≠ 0 :=
  iso.mapX_ne_zero (otherX_ne_x₀ hu) (iso_xnum_ne_zero _)

/-- **The map to the abscissas of Pallas's twist**: the abscissa of the simplified SWU
candidate that `mapToCurve` does not take, carried across the isogeny's abscissa map. It
takes no ordinate and fixes no sign, so `u` and `-u` have the same image. At `u = 0` both
candidates are on iso-Pallas, and the theorems below do not apply. -/
def mapToTwistX (u : PallasBaseField) : PallasBaseField := iso.mapX (sswu.otherX u)

/-- For `u ≠ 0`, no point of Pallas has abscissa `mapToTwistX u`. -/
theorem not_onCurve_mapToTwistX {u : PallasBaseField} (hu : u ≠ 0) (Y : PallasBaseField) :
    ¬ OnCurve curve.A curve.B (mapToTwistX u, Y) :=
  not_onCurve_mapX_otherX hu Y

/-- For `u ≠ 0`, `mapToTwistX u` is not `0`. -/
theorem mapToTwistX_ne_zero {u : PallasBaseField} (hu : u ≠ 0) : mapToTwistX u ≠ 0 :=
  mapX_otherX_ne_zero hu

/-- **No point's first coordinate is a value of the map.** For `u ≠ 0` and every `P` of
Pallas's group, the identity included, `P.x ≠ mapToTwistX u`. The identity is stored as
the pair `(0, 0)`, so this takes both facts above: an affine point's abscissa is not a
value of the map, and `0` is not one either. -/
theorem x_ne_mapToTwistX {u : PallasBaseField} (hu : u ≠ 0) (P : SWPoint curve) :
    P.x ≠ mapToTwistX u := by
  intro h
  rcases P.onCurve with hP | hP
  · exact not_onCurve_mapToTwistX hu P.y (h ▸ hP)
  · exact mapToTwistX_ne_zero hu (h ▸ congrArg Prod.fst hP)

/-! ### Fixtures for `mapXY` against `hashtocurve.sage`

The first three `u` values are the script's self-test inputs (`u = 0` exercises
the exceptional `ta = 0` branch). The last two are the field elements its
`hash_to_field` produces for the `hash_to_pallas_jacobian` test vector
(`msg = "Trans rights now!"`, `DST = "z.cash:test-pallas_XMD:BLAKE2b_SSWU_RO_"`),
extracted by running the script with `VERBOSE = True`; they take opposite
`IsSquare` branches. Expected outputs are
`map_to_curve_simple_swu(...).to_affine(IsoEp)` from the same script. -/

example : sswu.mapXY 0 =
    (0x2c150731d26bf03de9585bf1a0c67160f6ca6e5ce0e2b674af333253bca63800,
     0x0333fa3f8cb3bbd6e18f2fba2717db760fa5b179f0e2993f73395bb94a9eabe4) := by
  native_decide

example : sswu.mapXY 1 =
    (0x0bb222fb72c9783337e0e9e1c4282c391407f5f9d9fcc94ace1d677dbf3ba120,
     0x36366437b8048026b50626f004b30dd99389b090d8a502d78f3fbd565fe86477) := by
  native_decide

example : sswu.mapXY
    0x123456789abcdef123456789abcdef123456789abcdef123456789abcdef0123 =
    (0x24f27f64d536dbc39c03c18fda8e65a9a12b7418818ed76c040b83ef97b25723,
     0x03e6c9c2288650534d76b391d26c8ee6e4e99fad1f41b411481fa968f8184a75) := by
  native_decide

example : sswu.mapXY
    0x1bdd4c3fc1169a6d8eb82d66652f44a1e4a73cc1b6da4bba1d95fa6111c85a6f =
    (0x05c3482fe40155e152fdc0be06c4766b67a2b3d8d9bb64ee6137382879dc2160,
     0x3825fb730c259375175ff31b94dc36dcf031b13f3116bda725f1c98717739f1f) := by
  native_decide

example : sswu.mapXY
    0x0dd7332b3108010636107798c0ea89f94c79fb0472cb7b8222c450142802e4af =
    (0x2c6e5aa1a88cd76c8a9d436438d2993244bf7704e4f322a86d0890bd6cee28ab,
     0x0b20c46efea44d15e4828808c86a72789d54328635ba4274d8e9b48d9654f65b) := by
  native_decide

/-! ### The `zcash-test-vectors` group-hash fixture

`zcash-test-vectors` pins `group_hash(b"z.cash:test", b"Trans rights now!")` — the
same `(msg, DST)` pair as the vector above, after `group_hash`'s DST expansion —
to an affine Pallas point:
<https://github.com/zcash/zcash-test-vectors/blob/78321beacb0e0477e33cd002b56585a107c2708c/zcash_test_vectors/orchard/group_hash.py#L143>.
The example pins `mapHashOutputsToCurve` at the vector's two `hash_to_field`
outputs (their `mapXY` coordinates are pinned above) to the reference point,
whose coordinates are quoted in decimal, verbatim from `group_hash.py`. -/

example :
    mapHashOutputsToCurve
        0x1bdd4c3fc1169a6d8eb82d66652f44a1e4a73cc1b6da4bba1d95fa6111c85a6f
        0x0dd7332b3108010636107798c0ea89f94c79fb0472cb7b8222c450142802e4af
      = ⟨10899331951394555178876036573383466686793225972744812919361819919497009261523,
         851679174277466283220362715537906858808436854303373129825287392516025427980,
         Or.inl (by native_decide)⟩ := by
  native_decide

end Pallas

namespace Vesta

/-- `-13` is a quadratic non-residue in the Vesta base field, by Euler's
criterion with the power evaluated by fast modular exponentiation. -/
theorem neg_thirteen_not_isSquare : ¬ IsSquare (-13 : VestaBaseField) := by
  rw [ZMod.euler_criterion PALLAS_SCALAR_CARD (by decide : (-13 : VestaBaseField) ≠ 0)]
  reduce_mod_char
  decide

/-- `-1` is a square in the Vesta base field (`q ≡ 1 (mod 4)`), by Euler's
criterion with the power evaluated by fast modular exponentiation. -/
theorem isSquare_neg_one : IsSquare (-1 : VestaBaseField) := by
  rw [ZMod.euler_criterion PALLAS_SCALAR_CARD (by decide : (-1 : VestaBaseField) ≠ 0)]
  reduce_mod_char

/-- The precomputed resolvent root for RFC 9380's criterion 3 on iso-Vesta is not
a cube, by `not_exists_pow_eq_of_pow_ne_one` with the power evaluated by fast
modular exponentiation, as for `neg_five_not_isCube`. -/
theorem crit3_w_not_isCube : ¬ ∃ u : VestaBaseField,
    u^3 = (0x2236a351e7028c01c80f079ca37fd81fd024e547a51813136e8516e4eaf7d998
      : VestaBaseField) := by
  have hcard : Fintype.card VestaBaseField = PALLAS_SCALAR_CARD := ZMod.card _
  refine Fields.not_exists_pow_eq_of_pow_ne_one (n := 3) (by rw [hcard]; decide)
    (by decide) ?_
  rw [hcard]
  show (0x2236a351e7028c01c80f079ca37fd81fd024e547a51813136e8516e4eaf7d998
    : ZMod PALLAS_SCALAR_CARD) ^ ((PALLAS_SCALAR_CARD - 1) / 3) ≠ 1
  reduce_mod_char
  decide

/-- The deployed simplified-SWU parameters targeting iso-Vesta. -/
def sswu : SSWUParams VestaBaseField where
  E := isoCurve
  A_nonzero := by decide
  Z := -13
  Z_nonsquare := neg_thirteen_not_isSquare
  d := vestaBase
  lam := vestaBase.rootOfUnity
  lam_nonsquare := vestaBase.rootOfUnity_not_isSquare
  θ := 0x2b3483a1ee9a382f53c3808d9e2f235738578ccadf03ac27632cae9872df1b5d
  θ_spec := by decide
  sgn := sgn0
  crit2 := by decide
  crit3 := by
    -- As for Pallas: precomputed Sagemath certificates, checked by `decide`.
    have h := Fields.cubic_no_root_of_resolvent_noncube
      (h2 := (by decide : (2 : VestaBaseField) ≠ 0))
      (h3 := (by decide : (3 : VestaBaseField) ≠ 0))
      (A := isoCurve.A) (q := isoCurve.B + 13)
      (s := 0x046d46a3ce051803901e0f3946ffb03f7e033193409b7d4950c342a8d5efb82d)
      (w := 0x2236a351e7028c01c80f079ca37fd81fd024e547a51813136e8516e4eaf7d998)
      (hs := by decide) (hw := by decide) (hnc := crit3_w_not_isCube)
    intro x hx
    exact h x (by linear_combination hx)
  crit4 := ⟨0x1e004d52293581bcab805716bdb5ebcd8c1742ca68528997460503c7a51dd3e5, by
    -- Clear the divisions first, as for Pallas.
    have h13 : (13 : VestaBaseField) ≠ 0 := by decide
    have hA : isoCurve.A ≠ 0 := by decide
    field_simp [h13, hA]
    decide⟩

/-- `θ` is byte-for-byte `pasta_curves`' `THETA` for `Fq` (`from_raw`
little-endian `u64` limbs, least significant first). -/
example : sswu.θ = 0x632cae9872df1b5d
    + 0x38578ccadf03ac27 * 2^64
    + 0x53c3808d9e2f2357 * 2^128
    + 0x2b3483a1ee9a382f * 2^192 := by decide

/-- `sgn0` is a sign function on the Vesta base field: the modulus is odd. -/
theorem isSignFunction_sgn0 : IsSignFunction (sgn0 (p := PALLAS_SCALAR_CARD)) :=
  haveI : NeZero PALLAS_SCALAR_CARD := ⟨by decide⟩
  CompElliptic.Hashing.isSignFunction_sgn0 (Nat.odd_iff.mpr (by decide))

/-- The deployed `map_to_curve` for Vesta: simplified SWU onto iso-Vesta,
then the 3-isogeny across to Vesta. -/
def mapToCurve (u : VestaBaseField) : SWPoint curve :=
  iso.map (sswu.map u)

/-- The deployed mapping is odd away from `0`: simplified SWU is
(`SSWUParams.map_neg`), and the isogeny commutes with negation
(`ThreeIsogeny.map_neg`). -/
theorem mapToCurve_neg {u : VestaBaseField} (hu : u ≠ 0) :
    mapToCurve (-u) = -(mapToCurve u) := by
  simp only [mapToCurve]
  rw [sswu.map_neg isSignFunction_sgn0 hu]
  exact iso.map_neg (sswu.map u)

/-- The zero-repaired deployed mapping is literally odd — the form the
character-sum analysis consumes. -/
theorem isOdd_zeroRepaired_mapToCurve : IsOdd (zeroRepaired mapToCurve) :=
  isOdd_zeroRepaired fun _ hu => mapToCurve_neg hu

/-- **At most 10 nonzero preimages per point** under the deployed
`mapToCurve`. The isogeny is injective on rational points, so the SSWU fibre
bound carries over. This is the counting interface for the
indifferentiability sampler (zcash/ironwood#198). -/
theorem card_mapToCurve_fibre_le (P : SWPoint curve) :
    (Finset.univ.filter fun u => u ≠ 0 ∧ mapToCurve u = P).card ≤ 10 :=
  card_fibre_comp_le iso_map_bijective.injective
    (fun Q => sswu.card_map_fibre_le isSquare_neg_one Q) P

/-- The zero-repair transport, composed at the deployed mapping: for every
character, the deployed and repaired character sums differ by exactly
`ψ (mapToCurve 0) - 1`. Conclusions about the literally-odd
`zeroRepaired mapToCurve` carry back to the deployed mapping at this `O(1)`
cost. -/
theorem charSum_mapToCurve_sub_zeroRepaired (ψ : AddChar (SWPoint curve) ℂ) :
    ∑ u, ψ (mapToCurve u) - ∑ u, ψ (zeroRepaired mapToCurve u)
      = ψ (mapToCurve 0) - 1 :=
  charSum_sub_zeroRepaired mapToCurve ψ

/-- In norm, the deployed-to-repaired character-sum shift is at most `2`. -/
theorem norm_charSum_mapToCurve_sub_zeroRepaired (ψ : AddChar (SWPoint curve) ℂ) :
    ‖∑ u, ψ (mapToCurve u) - ∑ u, ψ (zeroRepaired mapToCurve u)‖ ≤ 2 :=
  norm_charSum_sub_zeroRepaired mapToCurve ψ

/-- `-A·B` for iso-Vesta is a quadratic non-residue, by Euler's criterion
with the power evaluated by fast modular exponentiation. This puts the
deployed instantiation in the branch of the boundary bookkeeping where all
four extra cover points map to `𝒪`; it is the same fact as the emptiness of
the `w = 0` fibre that `weilbound.sage` checks. -/
theorem neg_AB_not_isSquare :
    ¬ IsSquare (-(isoCurve.A * isoCurve.B) : VestaBaseField) := by
  have h : (-(isoCurve.A * isoCurve.B) : VestaBaseField)
      = 0x3722d4398ccc606a2c8a49902dbae3b72c59d02c5890bd61eb2e37c567e5258 := by
    decide
  rw [h, ZMod.euler_criterion PALLAS_SCALAR_CARD (by decide :
    (0x3722d4398ccc606a2c8a49902dbae3b72c59d02c5890bd61eb2e37c567e5258
      : VestaBaseField) ≠ 0)]
  reduce_mod_char
  decide

/-- **The deployed Weil bound for the Vesta mapping.** Weil's theorem at
the two branch covers of iso-Vesta —the `CharSumBounded` inputs at
`100·#F`; see `Hashing/WeilInstance.lean`— gives
`WeilBounded (zeroRepaired mapToCurve)` at the recorded constant `21/2`.
The bound crosses the 3-isogeny because the isogeny is a bijective
homomorphism on rational points, so characters pull back along it. -/
theorem weilBounded_zeroRepaired_mapToCurve
    (h1 : CharSumBounded sswu.modelPoints1 (sswu.cover1Map isSquare_neg_one)
      (100 * (Fintype.card VestaBaseField : ℝ)))
    (h2 : CharSumBounded sswu.modelPoints2 (sswu.cover2Map isSquare_neg_one)
      (100 * (Fintype.card VestaBaseField : ℝ))) :
    WeilBounded (zeroRepaired mapToCurve) (21/2) := by
  rw [show (21/2 : ℝ) = 10 + 1/2 from by norm_num]
  have h1' : CharSumBounded sswu.modelPoints1 (sswu.cover1Map isSquare_neg_one)
      ((10 : ℝ)^2 * (Fintype.card VestaBaseField : ℝ)) := by
    rw [show ((10 : ℝ)^2) = 100 from by norm_num]
    exact h1
  have h2' : CharSumBounded sswu.modelPoints2 (sswu.cover2Map isSquare_neg_one)
      ((10 : ℝ)^2 * (Fintype.card VestaBaseField : ℝ)) := by
    rw [show ((10 : ℝ)^2) = 100 from by norm_num]
    exact h2
  have hbase := sswu.weilBounded_zeroRepaired isSquare_neg_one
    iso_no_onCurve_y_zero neg_AB_not_isSquare isSignFunction_sgn0
    (by norm_num : (0 : ℝ) < 10)
    (by rw [ZMod.card]; norm_num) h1' h2'
  have hcomp := hbase.comp (AddMonoidHom.mk' iso.map iso_map_add)
    iso_map_bijective
  have hfun : (fun u => (AddMonoidHom.mk' iso.map iso_map_add)
      (zeroRepaired sswu.map u)) = zeroRepaired mapToCurve := by
    funext u
    rcases eq_or_ne u 0 with rfl | hu
    · exact ((congrArg (AddMonoidHom.mk' iso.map iso_map_add)
        (ite_eq_left rfl)).trans (map_zero _)).trans (ite_eq_left rfl).symm
    · simp [zeroRepaired, hu, mapToCurve]
  rw [← hfun]
  exact hcomp

/-- The deployed hash-to-curve construction for Vesta after `hash_to_field`:
add on the iso-curve, apply the isogeny once. -/
def mapHashOutputsToCurve (u₀ u₁ : VestaBaseField) : SWPoint curve :=
  iso.mapHashOutputsToCurve sswu.map u₀ u₁

/-- The construction agrees with mapping each point across and adding on
Vesta — the order `zcash-test-vectors` and `pasta_curves` use — by the
homomorphism. -/
theorem mapHashOutputsToCurve_eq (u₀ u₁ : VestaBaseField) :
    mapHashOutputsToCurve u₀ u₁ = mapToCurve u₀ + mapToCurve u₁ :=
  iso_map_add (sswu.map u₀) (sswu.map u₁)

/-! ### Fixtures for `mapXY` against `hashtocurve.sage`

As for Pallas: the script's three self-test inputs, then the two field
elements of its `hash_to_vesta_jacobian` test vector (`msg = "hello"`,
`DST = "z.cash:test-vesta_XMD:BLAKE2b_SSWU_RO_"`), which take opposite
`IsSquare` branches (in the opposite order to the Pallas vector). -/

example : sswu.mapXY 0 =
    (0x252ca74e8e7b7846cb59112c429e22166fa1dc53f442887ab66e73e89c4736c2,
     0x21ffb2add6ca7e43547fa8e9424a1432962f5631a1421f464641e7595ae22c1c) := by
  native_decide

example : sswu.mapXY 1 =
    (0x17ea828ed62281a1bb3dd72d681ada4ff18f20da82e1e7a022413d7d565a5eff,
     0x163cdc7b7bf3906fd03a189d0ba3a4d8af5ac6cb7a49db6257016680903bcff7) := by
  native_decide

example : sswu.mapXY
    0x123456789abcdef123456789abcdef123456789abcdef123456789abcdef0123 =
    (0x3b45aa24da5eead97e0e822c3a6cd21de7753d6bcb80e86b2a83d7965ae0fdcd,
     0x2c1f0a3607e56114240c198424efc075a8754031486a04daa7d167cbcb2e0f4f) := by
  native_decide

example : sswu.mapXY
    0x02ff3bc53fd8e95662b4614d32237aef43b36e53774401004eac13537507b1ac =
    (0x046a6cd3eb4941e556826c63ea8bd0d7c99d73c4a9bcbce66c8a69f39acb57d9,
     0x03bf12b7e097fc69f44204aaa1f2024573051cc0afdf6c9cc7e613d758eb17d6) := by
  native_decide

example : sswu.mapXY
    0x249ed75088f240d4c420e893e3b9cebfeb151a2a6e3e3f7dad559a98f139fcef =
    (0x3c59d550a420b986f9c65efd30753c1e31e732d8d572bd9805d82ee585e9ce80,
     0x328cde92a9c7c5ff3138cee2e342898ec171f46f6e1f6c40d364196a0eefafbf) := by
  native_decide

/-! ### The composed group-hash fixture

As for Pallas, but against `hashtocurve.sage`'s own `hash_to_vesta_jacobian`
vector. The script prints Jacobian coordinates; the first example below checks
the conversion to affine (`x/z²`, `y/z³`), with the printed `Eq { x, y, z }`
output quoted verbatim, so the pinned point can be compared directly against
the script's output. `zcash-test-vectors` carries no Vesta group-hash vector
yet, because Orchard's group hash targets Pallas — the gap is
<https://github.com/zcash/zcash-test-vectors/issues/132> — and this
`(msg, DST)` pair (`D = b"z.cash:test"`, `msg = b"hello"`, expanded over
`vesta`) is the shape such a vector is expected to take. -/

-- The script's printed Jacobian output, converted to the affine point pinned below.
example :
    ((0x12763505036e0e1a6684b7a7d8d5afb7378cc2b191a95e34f44824a06fcbd08e
        / 0x1b58d4aa4d68c3f4d9916b77c79ff9911597a27f2ee46244e98eb9615172d2ad^2 :
        VestaBaseField),
     (0x0256eafc0188b79bfa7c4b2b393893ddc298e90da500fa4a9aee17c2ea4240e6
        / 0x1b58d4aa4d68c3f4d9916b77c79ff9911597a27f2ee46244e98eb9615172d2ad^3 :
        VestaBaseField))
      = (0x2e983e009cf3b86bc95f91b3411bd6cbd0a87f8c3c3dae80f3f2637084849204,
         0x310fb8f3316d069a1fb9374bdbc0fb1391c864a5208b2a812341db7f50b2e106) := by
  native_decide

example :
    mapHashOutputsToCurve
        0x02ff3bc53fd8e95662b4614d32237aef43b36e53774401004eac13537507b1ac
        0x249ed75088f240d4c420e893e3b9cebfeb151a2a6e3e3f7dad559a98f139fcef
      = ⟨0x2e983e009cf3b86bc95f91b3411bd6cbd0a87f8c3c3dae80f3f2637084849204,
         0x310fb8f3316d069a1fb9374bdbc0fb1391c864a5208b2a812341db7f50b2e106,
         Or.inl (by native_decide)⟩ := by
  native_decide

/-! ### The Halo 2 fixed-generator spot-checks

Halo 2's `Params::new` derives the `2^k` polynomial-commitment generators
(`k = 11` for the Orchard Action circuit) plus `W` and `U` by hash-to-curve
over Vesta with domain prefix `"Halo2-Parameters"`: generator `i` hashes the
five bytes `[0] ++ u32_le(i)`, `W` hashes `[1]`, and `U` hashes `[2]`
(<https://github.com/zcash/halo2/blob/cafc26e269e4b1b123af8f2a0aa36bff6474448e/halo2_proofs/src/poly/commitment.rs#L35-L115>).
These spot-check the generators at indices `0` and `2^{11} - 1`, and `W` and
`U`; the `hash_to_field` outputs and expected points were computed with
`hashtocurve.sage` at `DST = "Halo2-Parameters-vesta_XMD:BLAKE2b_SSWU_RO_"`
and are recorded in the issue above. -/

-- The generator at index `0`.
example :
    mapHashOutputsToCurve
        0x0689c26b8485b6125b554ae564602872c4169750375c764f5f74741d8a6e7241
        0x089aae9d92dd9f5758bd8a7e3cb911a97e8aef5cc81e3c0767c18a5267954aa6
      = ⟨0x3decc7d8be779b2b8505a808c7e8109341ef95101391f5589738bf79d05e0645,
         0x30ac4ee40eb29dca411d3869f0bf452cb569bc56a0d674b998e794ce233f4531,
         Or.inl (by native_decide)⟩ := by
  native_decide

-- The generator at index `2^{11} - 1 = 2047`.
example :
    mapHashOutputsToCurve
        0x0a360980c8054088f9be339559eace1e7e985c3ac942bed952e7aef3103d178e
        0x0b0130d836325841f078cd1e94ba58d25311c47c6e31a6a1239424d36729d592
      = ⟨0x11743a31bb9d8d5259d8101be81cfd6662f8da73d9ccf609cf678a66841a49bd,
         0x3789a55b81d0b4779cb2869130f30043f124695da7b64b08934cc2401f51214c,
         Or.inl (by native_decide)⟩ := by
  native_decide

-- `W`.
example :
    mapHashOutputsToCurve
        0x3942ef4eff2efc40dbabf511bb9d2f4d2d564ae89a155959ee1deef5dbc1a25c
        0x239a4c1aeb9e98b3a5d0909d945babcbed9c34bcfe13501fa71e1968c5a8219d
      = ⟨0x2bbc94ef7b22aebef24f9a4b0cc1831882548b605171366017d45c3e6fd92075,
         0x082b801a6e176239943bfb759fb02138f47a5c8cc4aa7fa0af559fde4e3abd97,
         Or.inl (by native_decide)⟩ := by
  native_decide

-- `U`.
example :
    mapHashOutputsToCurve
        0x08786c60d346bd37392ad60bc4140e7c560ffad514418a9fc907cbfb481f6deb
        0x2da9e3ae3a7ebb742dcb78280b4c38a36819ede1c7ec3093615eb5b8729c2d8f
      = ⟨0x17a8b1830ad3ba49f240c0d0244f6911f6ac5997bba0d5c7cc61bffddcc49d37,
         0x2df4dd8b1be11f9db0176cf4cd0e52ff5528f693211cb7212bf6acd3327782cf,
         Or.inl (by native_decide)⟩ := by
  native_decide

end Vesta

end CompElliptic.Curves.Pasta
