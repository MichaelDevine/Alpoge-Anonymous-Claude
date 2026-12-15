module

public import Proofs.MatrixLinear.MatrixLinearNs1650StepIff8
public import Proofs.WittSubspace.MatrixLinearNs1650ZmodZmod172

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

private theorem convex_measure_exists_lem_126 (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ : Odd ((p : ℤ) ^ n) := ((Fact.out : p.Prime).odd_of_ne_two hp).natCast.pow
  refine ⟨k + 1, (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)⟩
  rw [hk]; ring

omit [Fact p.Prime] in
private theorem zmod_eq_lem_60 {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e : ((2 * h : ℤ) : ZMod (p ^ n)) = ((1 : ℤ) : ZMod (p ^ n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by exact_mod_cast hh)
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by exact_mod_cast e)

private theorem witt_subspace_eq_lem_228 (ι : Type) : PerfectRing (ι → AlgClosureLoc6 p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := AlgClosureLoc6 p) (p := p)).comp_left⟩

private theorem witt_coeff_lt_of_zmod_lem {n : ℕ} {z r : ℤ} (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (AlgClosureLoc6 p)).coeff j = (r : WittVector p (AlgClosureLoc6 p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  have e : (z : WittVector p (AlgClosureLoc6 p)) - r = (k : WittVector p (AlgClosureLoc6 p)) * (p : WittVector p (AlgClosureLoc6 p)) ^ n := by
    rw [← Int.cast_sub, hk]; push_cast; ring
  rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero, e]
  exact fun j hj => WittVector.mul_pow_charP_coeff_zero _ hj

omit [Fact p.Prime] in
private theorem witt_subspace_lt_lem_26 (a : ℕ) (u : IsSubmoduleIffPred42 p m) : matrix_linear_eq_lem_120 (convexMeasureDef_476 a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : MatrixLinearNs806 p m) a, (convexMeasureDef_476 a u).1 v = v := fun v core_arithmetic_eq_lem_15176 => by
    rw [matrix_linear_eq_lem_12624, zmod_iff_lem_72.1 core_arithmetic_eq_lem_15176, zero_smul, add_zero]
  refine le_antisymm ?_ fun v core_arithmetic_eq_lem_15176 => ⟨v, core_arithmetic_eq_lem_15176, fix v core_arithmetic_eq_lem_15176⟩
  rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
  exact (fix v core_arithmetic_eq_lem_15176).symm ▸ core_arithmetic_eq_lem_15176

private abbrev wittWittMvpolyDef (ξ : WittVector p (ι → AlgClosureLoc6 p)) (i : ι) : WittVector p (AlgClosureLoc6 p) :=
  WittVector.map (Pi.evalRingHom (fun _ => AlgClosureLoc6 p) i) ξ

private def wittPrimeDef_10 (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → AlgClosureLoc6 p) : ConvexMeasureNs874 p m ι := [(c • convexMeasureDef_40 1, τ), (-(c • convexMeasureDef_40 1), -τ)]

private def coeffWittDef_2 (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → AlgClosureLoc6 p)) : ConvexMeasureNs874 p m ι :=
  (List.ofFn fun j : Fin (m + 1) => wittPrimeDef_10 p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem witt_subspace_eq_lem_1876 (c : ℤ) (τ : ι → AlgClosureLoc6 p) : norm_ne_zero_of_deriv_inj_lem (wittPrimeDef_10 p m c τ) = matrix_linear_le_lem_2338 (c • (matrix_linear_le_of_matrix_lem_2 τ - matrix_linear_le_of_matrix_lem_2 (-τ))) (convexMeasureDef_40 1) := by
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, convex_measure_eq_lem_1662, convex_measure_eq_lem_4696, convex_measure_eq_lem_4696, neg_smul]
  simp [norm_ne_zero_of_deriv_inj_lem, wittPrimeDef_10]

private theorem abs_sum_mem_lem_8 (l : List (ConvexMeasureNs874 p m ι)) : norm_ne_zero_of_deriv_inj_lem l.flatten = (l.map norm_ne_zero_of_deriv_inj_lem).sum := by
  induction l with
  | nil => simp [norm_ne_zero_of_deriv_inj_lem]
  | cons 𝔴 l ih => rw [List.flatten_cons, convex_measure_eq_lem_3638, ih, List.map_cons, List.sum_cons]

private theorem sum_eq_lem_1244 {J : Type} (s : Finset J) (χ : J → wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) (w : IsSubmoduleIffPred42 p m) :
    matrix_linear_le_lem_2338 (∑ j ∈ s, χ j) w = ∑ j ∈ s, matrix_linear_le_lem_2338 (χ j) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convex_measure_eq_zero_lem_678 w
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, convex_measure_eq_lem_1662, ih]

private theorem witt_subspace_eq_of_witt_lem_40 [CharP (ι → AlgClosureLoc6 p) p] [PerfectRing (ι → AlgClosureLoc6 p) p] (h : ℤ) (ξ : WittVector p (ι → AlgClosureLoc6 p)) :
    norm_ne_zero_of_deriv_inj_lem (coeffWittDef_2 m h ξ) = matrix_linear_le_lem_2338 (IsWittCoeffSumNePred (m + 1) h ξ) (convexMeasureDef_40 1) := by
  rw [coeffWittDef_2, abs_sum_mem_lem_8, List.map_ofFn, List.sum_ofFn, IsWittCoeffSumNePred, sum_eq_lem_1244]
  exact Finset.sum_congr rfl fun j _ => witt_subspace_eq_lem_1876 _ _

namespace MatrixLinearNs850
private theorem witt_subspace_eq_lem_3582 : X.CombinatoricsGraphNs350 0 = X.matrixLinearDef_216 0 := by rw [CombinatoricsGraphNs350, zero_smul, matrix_linear_eq_lem_8248]

private theorem witt_subspace_eq_lem_3430 (u : IsSubmoduleIffPred42 p m) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    X.a (convexMeasureDef_476 0 u) * convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D t) * X.a (convexMeasureDef_476 0 (-u)) = convexMeasureDef_274 ((X.convex_measure_le_lem_54 u).tor p D t) := by
  have lv : X.coreArithmeticDef_2050 (convexMeasureDef_476 0 u) (X.convex_measure_le_lem_54 0) = X.convex_measure_le_lem_54 u := by
    rw [X.matrix_linear_eq_lem_6670 (witt_subspace_lt_lem_26 0 u) (u := u) (by rw [matrix_linear_eq_lem_12624]; simp)]
    simp
  rw [matrix_linear_eq_lem_6324, ← matrix_linear_eq_lem_8248, lv, mul_assoc, ← map_mul, ← matrix_linear_eq_lem_618, add_neg_cancel, matrix_linear_eq_lem_3310, map_one, mul_one]

theorem witt_subspace_eq_of_zmod_lem_8 (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : AlgClosureLoc6 p) : convexMeasureDef_274 (wittZmodDef X.CombinatoricsGraphNs350 D w τ) =
    X.artinGaloisDef_1432 0 ((w * 2⁻¹) • convexMeasureDef_40 1) D τ * X.artinGaloisDef_1432 0 (-((w * 2⁻¹) • convexMeasureDef_40 1)) D (-τ) := by
  by_cases h : τ = 0
  · simp [wittZmodDef, h, convex_measure_eq_lem_7370]
  have h' : -τ ≠ 0 := neg_ne_zero.2 h
  have neg : Units.mk0 (-τ) h' = -1 * Units.mk0 τ h := by ext; simp
  have quot : convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (Units.mk0 τ h)) * convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (Units.mk0 (-τ) h'))⁻¹ =
      convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (-1)) := by
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 2
    ext; simp [h]
  have prod : convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (Units.mk0 (-τ) h')) =
      convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (-1)) * convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (Units.mk0 τ h)) := by
    rw [neg, map_mul, map_mul]
  rw [wittZmodDef, dite_eq_right h, zmodZmodDef_172, witt_subspace_eq_lem_3582, CombinatoricsGraphNs350, artinGaloisDef_1432, artinGaloisDef_1432, dite_eq_right h, dite_eq_right h', prod, map_mul,
    map_mul, map_mul, ← witt_subspace_eq_lem_3430]
  simp only [mul_assoc]
  rw [← mul_assoc (convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (Units.mk0 τ h))), quot]

private theorem witt_subspace_eq_of_zmod_lem {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c) (τ : ι → AlgClosureLoc6 p) (D : ℕ) (i : ι) :
    X.convexMeasureDef_320 (wittPrimeDef_10 p m c τ) D i = convexMeasureDef_274 (wittZmodDef X.CombinatoricsGraphNs350 D w (τ i)) := by
  rw [witt_subspace_eq_of_zmod_lem_8, hc, Int.cast_smul_eq_zsmul]
  simp [convexMeasureDef_320, convexMeasureDef_860, ConvexMeasureNs874.at, wittPrimeDef_10]

private theorem witt_subspace_eq_lem_1988 (l : List (ConvexMeasureNs874 p m ι)) (D : ℕ) (i : ι) :
    X.convexMeasureDef_320 l.flatten D i = (l.map fun 𝔴 => X.convexMeasureDef_320 𝔴 D i).prod := by
  induction l with
  | nil => simp [convexMeasureDef_320, convexMeasureDef_860, ConvexMeasureNs874.at]
  | cons 𝔴 l ih => rw [List.flatten_cons, convex_measure_eq_lem_5886, ih, List.map_cons, List.prod_cons]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem witt_subspace_eq_of_witt_lem (ξ : WittVector p (ι → AlgClosureLoc6 p)) (D : ℕ) (i : ι) :
    X.convexMeasureDef_320 (coeffWittDef_2 m h ξ) D i = convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (wittWittMvpolyDef ξ i)) := by
  rw [coeffWittDef_2, witt_subspace_eq_lem_1988, coeffZmodWittDef, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  exact X.witt_subspace_eq_of_zmod_lem (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [zmod_eq_lem_60 hh]; push_cast; rfl) _ D i

section IsMatrixLinearExistsPred78
variable [CharP (ι → AlgClosureLoc6 p) p] [PerfectRing (ι → AlgClosureLoc6 p) p]
include hh

private theorem witt_subspace_eq_of_witt_lem_26 (ξ : WittVector p (ι → AlgClosureLoc6 p)) (χ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)) :
    CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (wittWittMvpolyDef ξ i)) • X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 1)) D i)
      (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 (IsWittCoeffSumNePred (m + 1) h ξ + χ) (convexMeasureDef_40 1))) := by
  simpa only [X.witt_subspace_eq_of_witt_lem hh, witt_subspace_eq_of_witt_lem_40, convex_measure_eq_lem_1662] using X.convex_measure_eq_lem_2802 (coeffWittDef_2 m h ξ) (matrix_linear_le_lem_2338 χ (convexMeasureDef_40 1))

private theorem witt_subspace_eq_of_witt_lem_28 (ξ : WittVector p (ι → AlgClosureLoc6 p)) :
    CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (wittWittMvpolyDef ξ i)) • (X.CombinatoricsGraphNs350 0).up) (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 (IsWittCoeffSumNePred (m + 1) h ξ) (convexMeasureDef_40 1))) := by
  simpa only [convex_measure_eq_zero_lem_678, convex_measure_eq_lem_2916, add_zero, witt_subspace_eq_lem_3582, matrix_linear_eq_lem_11110] using X.witt_subspace_eq_of_witt_lem_26 hh ξ 0

private theorem witt_subspace_eq_of_witt_lem_52 (hp : p ≠ 2) (ξ ε : WittVector p (ι → AlgClosureLoc6 p)) :
    CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (wittWittMvpolyDef (ξ + ε) i)) • (X.CombinatoricsGraphNs350 0).up)
      fun D i => convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (wittWittMvpolyDef ξ i)) • convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (wittWittMvpolyDef ε i)) • (X.CombinatoricsGraphNs350 0).up :=
  ((X.witt_subspace_eq_of_witt_lem_28 hh (ξ + ε)).trans (X.matrix_linear_prop_lem_920 (witt_subspace_mem_of_witt_lem_32 hp hh ξ ε))).trans
    ((((X.witt_subspace_eq_of_witt_lem_28 hh ε).smul _).trans (X.witt_subspace_eq_of_witt_lem_26 hh ξ _)).symm)
end IsMatrixLinearExistsPred78

variable (hp : p ≠ 2)
include hp
theorem witt_eq_lem_44 : CoreArithmeticNs1194 p (ι := WittVector p (AlgClosureLoc6 p) × WittVector p (AlgClosureLoc6 p))
    (fun D q => convexMeasureDef_274 ((coeffZmodWittDef X.CombinatoricsGraphNs350 D q.2)⁻¹ * (coeffZmodWittDef X.CombinatoricsGraphNs350 D q.1)⁻¹ * coeffZmodWittDef X.CombinatoricsGraphNs350 D (q.1 + q.2)) • (X.CombinatoricsGraphNs350 0).up)
    fun _ _ => (X.CombinatoricsGraphNs350 0).up := by
  obtain ⟨h, hh⟩ := convex_measure_exists_lem_126 hp (m + 1)
  have := witt_subspace_eq_lem_228 (p := p) (WittVector p (AlgClosureLoc6 p) × WittVector p (AlgClosureLoc6 p))
  let ξ : WittVector p (WittVector p (AlgClosureLoc6 p) × WittVector p (AlgClosureLoc6 p) → AlgClosureLoc6 p) := WittVector.mk p fun j q => q.1.coeff j
  let ε : WittVector p (WittVector p (AlgClosureLoc6 p) × WittVector p (AlgClosureLoc6 p) → AlgClosureLoc6 p) := WittVector.mk p fun j q => q.2.coeff j
  have hξ : ∀ q, wittWittMvpolyDef ξ q = q.1 := fun q => WittVector.ext fun _ => rfl
  have hε : ∀ q, wittWittMvpolyDef ε q = q.2 := fun q => WittVector.ext fun _ => rfl
  have matrix_linear_le_lem_250 : ∀ q, wittWittMvpolyDef (ξ + ε) q = q.1 + q.2 := fun q => by rw [← hξ, ← hε]; exact map_add _ _ _
  have key := (X.witt_subspace_eq_of_witt_lem_52 hh hp ξ ε).smul fun D q => convexMeasureDef_274 ((coeffZmodWittDef X.CombinatoricsGraphNs350 D q.2)⁻¹ * (coeffZmodWittDef X.CombinatoricsGraphNs350 D q.1)⁻¹)
  simp only [hξ, hε, matrix_linear_le_lem_250, ← mul_smul, ← map_mul] at key
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, map_one, one_smul] using key

private theorem witt_subspace_prop_lem_668 (r : ℤ) :
    CoreArithmeticNs1194 p (ι := Unit) (fun D _ => convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D r) • (X.CombinatoricsGraphNs350 0).up) fun _ _ => (X.CombinatoricsGraphNs350 r).up := by
  obtain ⟨h, hh⟩ := convex_measure_exists_lem_126 hp (m + 1)
  have := witt_subspace_eq_lem_228 (p := p) Unit
  have key := (X.witt_subspace_eq_of_witt_lem_28 hh (r : WittVector p (Unit → AlgClosureLoc6 p))).trans (X.matrix_linear_prop_lem_920 (witt_mem_lem_8 hp hh r))
  rw [convex_measure_eq_lem_4696] at key
  simpa only [map_intCast, CombinatoricsGraphNs350, Int.cast_smul_eq_zsmul] using key.trans (X.convex_measure_eq_lem_6464 _)

theorem witt_subspace_eq_lem_524 : CoreArithmeticNs1194 p (ι := ℤ) (fun D z => convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D z) • (X.CombinatoricsGraphNs350 0).up) fun _ z => (X.CombinatoricsGraphNs350 z).up := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine CoreArithmeticNs1194.convex_measure_prop_lem_1706 (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have res : ∀ z : {z : ℤ // (z : ZMod (p ^ (m + 1))) = j},
      ((z : ℤ) : ZMod (p ^ (m + 1))) = ((j.val : ℤ) : ZMod (p ^ (m + 1))) := fun z => by simp [z.2]
  refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D z => ?_).trans (((X.witt_subspace_prop_lem_668 hp j.val).comp fun _ _ => ()).trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D z => ?_))
  · rw [witt_eq_of_coeff_lem_22 X.CombinatoricsGraphNs350 D (witt_coeff_lt_of_zmod_lem (res z))]
  · rw [res z]
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
