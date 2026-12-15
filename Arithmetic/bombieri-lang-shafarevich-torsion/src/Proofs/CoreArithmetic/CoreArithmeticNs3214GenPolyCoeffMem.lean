import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace CoreArithmeticNs3744
variable {n : ℕ} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F'] [IsScalarTower ℝ ℂ F']

def poly_coeff_mem_of_mvpoly_lem (c : ℂ) (j : Fin n) : (E n →L[ℝ] F) →L[ℝ] F :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ F (Pi.single j 1) + c • ContinuousLinearMap.apply ℝ F (Pi.single j I))
theorem core_arithmetic_eq_lem_12896 (c : ℂ) (j : Fin n) (L : E n →L[ℝ] F) : poly_coeff_mem_of_mvpoly_lem c j L = (1 / 2 : ℂ) • (L (Pi.single j 1) + c • L (Pi.single j I)) := rfl
def matrix_eq_lem_36 (c : ℂ) (j : Fin n) (f : E n → F) (y : E n) : F := poly_coeff_mem_of_mvpoly_lem c j (fderiv ℝ f y)

variable {c c' : ℂ} {j k : Fin n} {f : E n → F} {y : E n}

theorem abelian_heights_lt_lem_46 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X} (h : ContDiffAt ℝ ∞ f y) : HasFDerivAt f (fderiv ℝ f y) y :=
  (h.differentiableAt (by simp)).hasFDerivAt
theorem deriv_eq_lem_510 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X} (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
  h.fderiv_right (m := ∞) le_rfl
theorem convex_measure_eq_lem_2978 (T : F →L[ℂ] F') (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => T (f z)) y :=
  (T.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem core_arithmetic_eq_lem_8562 {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => φ z • f z) y := hφ.smul h
theorem core_arithmetic_eq_lem_11198 (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (matrix_eq_lem_36 c j f) y :=
  (poly_coeff_mem_of_mvpoly_lem (F := F) c j).contDiff.contDiffAt.comp y (deriv_eq_lem_510 h)

theorem deriv_eq_lem_48 (T : F →L[ℂ] F') (h : ContDiffAt ℝ ∞ f y) : matrix_eq_lem_36 c j (fun z => T (f z)) y = T (matrix_eq_lem_36 c j f y) := by
  have e : fderiv ℝ (fun z => T (f z)) y = (T.restrictScalars ℝ).comp (fderiv ℝ f y) :=
    ((T.restrictScalars ℝ).hasFDerivAt.comp y (abelian_heights_lt_lem_46 h)).fderiv
  rw [matrix_eq_lem_36, e, matrix_eq_lem_36, core_arithmetic_eq_lem_12896, core_arithmetic_eq_lem_12896, map_smul, map_add, map_smul]
  rfl

theorem tot_deg_sum_prod_mem_lem {J : Type} [Fintype J] {g : J → E n → F} (h : ∀ s, ContDiffAt ℝ ∞ (g s) y) :
    matrix_eq_lem_36 c j (fun z => ∑ s, g s z) y = ∑ s, matrix_eq_lem_36 c j (g s) y := by
  rw [matrix_eq_lem_36, (HasFDerivAt.fun_sum fun s _ => abelian_heights_lt_lem_46 (h s)).fderiv, map_sum]
  rfl

theorem core_arithmetic_eq_lem_7956 {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    matrix_eq_lem_36 c j (fun z => φ z • f z) y = φ y • matrix_eq_lem_36 c j f y + matrix_eq_lem_36 c j φ y • f y := by
  rw [matrix_eq_lem_36, ((abelian_heights_lt_lem_46 hφ).fun_smul (abelian_heights_lt_lem_46 h)).fderiv]
  simp only [matrix_eq_lem_36, core_arithmetic_eq_lem_12896, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

theorem deriv_eq_lem_344 [CompleteSpace F] (h : ContDiffAt ℝ ∞ f y) : matrix_eq_lem_36 c j (matrix_eq_lem_36 c' k f) y = matrix_eq_lem_36 c' k (matrix_eq_lem_36 c j f) y := by
  have e : ∀ c j, fderiv ℝ (matrix_eq_lem_36 c j f) y = (poly_coeff_mem_of_mvpoly_lem c j).comp (fderiv ℝ (fderiv ℝ f) y) := fun c j =>
    ((poly_coeff_mem_of_mvpoly_lem (F := F) c j).hasFDerivAt.comp y (abelian_heights_lt_lem_46 (deriv_eq_lem_510 h))).fderiv
  have s := (h.isSymmSndFDerivAt (by simp)).eq
  rw [matrix_eq_lem_36, e, matrix_eq_lem_36, e]
  simp only [core_arithmetic_eq_lem_12896, ContinuousLinearMap.comp_apply]
  rw [s (Pi.single k 1) (Pi.single j 1), s (Pi.single k 1) (Pi.single j I), s (Pi.single k I) (Pi.single j 1), s (Pi.single k I) (Pi.single j I)]
  module

theorem sum_exists_lem_8 (L : E n →L[ℝ] F) (X : E n) : L X = ∑ j, X j • poly_coeff_mem_of_mvpoly_lem (-I) j L + ∑ j, starRingEnd ℂ (X j) • poly_coeff_mem_of_mvpoly_lem I j L := by
  have e : X = ∑ j, ((X j).re • (Pi.single j 1 : E n) + (X j).im • (Pi.single j I : E n)) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]
  conv_lhs => rw [e, map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, core_arithmetic_eq_lem_12896, core_arithmetic_eq_lem_12896, ← algebraMap_smul ℂ (X j).re, ← algebraMap_smul ℂ (X j).im]
  match_scalars <;> apply Complex.ext <;> simp <;> ring

theorem coeff_eq_of_mvpoly_poly_lem_266 (ξ : E n →L[ℝ] ℂ) : ξ = ∑ j, poly_coeff_mem_of_mvpoly_lem (-I) j ξ • mvpoly_poly_tot_deg_le_lem_236 j + ∑ j, poly_coeff_mem_of_mvpoly_lem I j ξ • val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j) := by
  refine ContinuousLinearMap.ext fun X => ?_
  rw [sum_exists_lem_8 ξ X]
  simp [mvpoly_poly_tot_deg_le_lem_236, val_lt_lem_128, mul_comm]

theorem sum_eq_lem_2214 (X : E n →L[ℝ] E n) (j : Fin n) : mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem X = ∑ k, poly_coeff_mem_of_mvpoly_lem I k (mvpoly_poly_tot_deg_le_lem_236 j ∘L X) • val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 k) := by
  have a1 : ∀ k : Fin n, I • (Pi.single k 1 : E n) = Pi.single k I := fun k => by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have a2 : ∀ k : Fin n, I • (Pi.single k I : E n) = -Pi.single k 1 := fun k => by rw [← Pi.single_smul', smul_eq_mul, I_mul_I, Pi.single_neg]
  have a3 : ∀ w, (mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem X) w = (1 / 2 : ℂ) * (X w j + I * X (I • w) j) := fun w => by simp [mvpoly_poly_tot_deg_le_lem_236, norm_sum_le_lem, MatrixLinearNs1444]; ring
  have polynomial_rings_le_lem_1128 : ∀ w, (mvpoly_poly_tot_deg_le_lem_236 j ∘L X) w = X w j := fun _ => rfl
  have h1 : ∀ k, poly_coeff_mem_of_mvpoly_lem (-I) k (mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem X) = 0 := fun k => by
    rw [core_arithmetic_eq_lem_12896, a3, a3, a1, a2, map_neg, Pi.neg_apply]
    simp only [smul_eq_mul]
    linear_combination (1 / 4 * X (Pi.single k 1) j) * I_mul_I
  have h2 : ∀ k, poly_coeff_mem_of_mvpoly_lem I k (mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem X) = poly_coeff_mem_of_mvpoly_lem I k (mvpoly_poly_tot_deg_le_lem_236 j ∘L X) := fun k => by
    rw [core_arithmetic_eq_lem_12896, core_arithmetic_eq_lem_12896, a3, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1128, a1, a2, map_neg, Pi.neg_apply]
    simp only [smul_eq_mul]
    linear_combination (-1 / 4 * X (Pi.single k 1) j) * I_mul_I
  rw [coeff_eq_of_mvpoly_poly_lem_266 (mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem X)]
  simp only [h1, h2, zero_smul, Finset.sum_const_zero, zero_add]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem mvpolyPolySumDef_28 {J : Type} [Fintype J] (u : J → J → F) (h : ∀ s t, u s t = -u t s) : ∑ s, ∑ t, u s t = 0 := by
  have e : ∑ s, ∑ t, u s t = -∑ s, ∑ t, u s t := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => h t s
  have e2 : (2 : ℂ) • ∑ s, ∑ t, u s t = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 e
  exact (smul_eq_zero.1 e2).resolve_left two_ne_zero

section gen
variable {J : Type} [Fintype J] (A : J → F →L[ℂ] F) (κ : J → ℂ) (ι : J → Fin n)
def PolynomialRingsNs64 (f : E n → F) (y : E n) : F := ∑ s, A s (matrix_eq_lem_36 (κ s) (ι s) f y)

theorem sum_eq_lem_2494 (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (PolynomialRingsNs64 A κ ι f) y := ContDiffAt.sum fun s _ => convex_measure_eq_lem_2978 (A s) (core_arithmetic_eq_lem_11198 h)
theorem sum_eq_lem_2010 (T : F →L[ℂ] F) (h : ContDiffAt ℝ ∞ f y) : PolynomialRingsNs64 A κ ι (fun z => T (f z)) y = ∑ s, A s (T (matrix_eq_lem_36 (κ s) (ι s) f y)) :=
  Finset.sum_congr rfl fun s _ => by rw [deriv_eq_lem_48 T h]
theorem sum_eq_lem_1730 {J' : Type} [Fintype J'] {g : J' → E n → F} (h : ∀ s, ContDiffAt ℝ ∞ (g s) y) :
    PolynomialRingsNs64 A κ ι (fun z => ∑ s, g s z) y = ∑ s, PolynomialRingsNs64 A κ ι (g s) y := by
  simp only [PolynomialRingsNs64, tot_deg_sum_prod_mem_lem h, map_sum]
  exact Finset.sum_comm
theorem sum_eq_lem_966 {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    PolynomialRingsNs64 A κ ι (fun z => φ z • f z) y = φ y • PolynomialRingsNs64 A κ ι f y + ∑ s, matrix_eq_lem_36 (κ s) (ι s) φ y • A s (f y) := by
  simp only [PolynomialRingsNs64, core_arithmetic_eq_lem_7956 hφ h, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem deriv_eq_lem_604 {g : E n → F} (h : f =ᶠ[𝓝 y] g) : PolynomialRingsNs64 A κ ι f y = PolynomialRingsNs64 A κ ι g y := by
  simp only [PolynomialRingsNs64, matrix_eq_lem_36, h.fderiv_eq]
theorem core_arithmetic_eq_lem_18978 (T : F →L[ℂ] F) (w : ℂ) (hT : ∀ s, T * A s - A s * T = w • A s) (h : ContDiffAt ℝ ∞ f y) :
    T (PolynomialRingsNs64 A κ ι f y) - PolynomialRingsNs64 A κ ι (fun z => T (f z)) y = w • PolynomialRingsNs64 A κ ι f y := by
  rw [sum_eq_lem_2010 A κ ι T h, PolynomialRingsNs64, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun S : F →L[ℂ] F => S (matrix_eq_lem_36 (κ s) (ι s) f y)) (hT s)
theorem sum_eq_lem_1636 (T : F →L[ℂ] F) (w : J → ℂ) (hT : ∀ s, A s * T + T * A s = w s • 1) (h : ContDiffAt ℝ ∞ f y) :
    T (PolynomialRingsNs64 A κ ι f y) + PolynomialRingsNs64 A κ ι (fun z => T (f z)) y = ∑ s, w s • matrix_eq_lem_36 (κ s) (ι s) f y := by
  rw [sum_eq_lem_2010 A κ ι T h, PolynomialRingsNs64, map_sum, add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun S : F →L[ℂ] F => S (matrix_eq_lem_36 (κ s) (ι s) f y)) (hT s)
theorem core_arithmetic_eq_lem_17166 (T : F →L[ℂ] F) (hT : ∀ s, A s * T + T * A s = 0) (h : ContDiffAt ℝ ∞ f y) :
    PolynomialRingsNs64 A κ ι (fun z => T (f z)) y = -T (PolynomialRingsNs64 A κ ι f y) := by
  have := sum_eq_lem_1636 A κ ι T 0 (fun s => by rw [hT, Pi.zero_apply, zero_smul]) h
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at this
  exact eq_neg_of_add_eq_zero_right this
theorem core_arithmetic_eq_zero_lem_876 [CompleteSpace F] (hA : ∀ s t, A s * A t + A t * A s = 0) (h : ContDiffAt ℝ ∞ f y) : PolynomialRingsNs64 A κ ι (PolynomialRingsNs64 A κ ι f) y = 0 := by
  have e := sum_eq_lem_1730 A κ ι (g := fun s z => A s (matrix_eq_lem_36 (κ s) (ι s) f z)) fun s => convex_measure_eq_lem_2978 (A s) (core_arithmetic_eq_lem_11198 h)
  refine e.trans ?_
  simp only [fun s => sum_eq_lem_2010 A κ ι (A s) (core_arithmetic_eq_lem_11198 (c := κ s) (j := ι s) h)]
  refine mvpolyPolySumDef_28 _ fun s t => ?_
  rw [deriv_eq_lem_344 h]
  exact eq_neg_of_add_eq_zero_left (congrArg (fun S : F →L[ℂ] F => S _) (hA t s))
theorem sum_eq_lem_2512 (hA : ∀ s t, A s * A t + A t * A s = 0) {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    PolynomialRingsNs64 A κ ι (fun z => ∑ t, matrix_eq_lem_36 (κ t) (ι t) φ z • A t (f z)) y = -∑ t, matrix_eq_lem_36 (κ t) (ι t) φ y • A t (PolynomialRingsNs64 A κ ι f y) := by
  rw [sum_eq_lem_1730 A κ ι fun t => core_arithmetic_eq_lem_8562 (core_arithmetic_eq_lem_11198 hφ) (convex_measure_eq_lem_2978 (A t) h)]
  have e : ∀ t, PolynomialRingsNs64 A κ ι (fun z => matrix_eq_lem_36 (κ t) (ι t) φ z • A t (f z)) y =
      -(matrix_eq_lem_36 (κ t) (ι t) φ y • A t (PolynomialRingsNs64 A κ ι f y)) + ∑ s, matrix_eq_lem_36 (κ s) (ι s) (matrix_eq_lem_36 (κ t) (ι t) φ) y • A s (A t (f y)) := fun t => by
    rw [sum_eq_lem_966 A κ ι (core_arithmetic_eq_lem_11198 hφ) (convex_measure_eq_lem_2978 (A t) h), core_arithmetic_eq_lem_17166 A κ ι (A t) (fun s => hA s t) h, smul_neg]
  refine (Finset.sum_congr rfl fun t _ => e t).trans ?_
  rw [Finset.sum_add_distrib, mvpolyPolySumDef_28, add_zero, Finset.sum_neg_distrib]
  intro s t
  rw [deriv_eq_lem_344 hφ, ← smul_neg]
  congr 1
  exact eq_neg_of_add_eq_zero_left (congrArg (fun S : F →L[ℂ] F => S _) (hA t s))
end gen

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V)
def IsMvpolyPolyMvpolyLePred2 : Fin n ⊕ Fin n → E n →L[ℝ] ℂ := Sum.elim mvpoly_poly_tot_deg_le_lem_236 fun j => val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j)
def matrixLinearDef_800 : Fin n ⊕ Fin n → ℂ := Sum.elim (fun _ => -I) fun _ => I
theorem deriv_eq_lem_816 : G.sumDef_238 = PolynomialRingsNs64 G.a (fun _ => -I) id := by
  funext f y
  exact Finset.sum_congr rfl fun j _ => by rw [matrix_eq_lem_36, core_arithmetic_eq_lem_12896, core_arithmetic_eq_zero_lem_70, neg_smul, sub_eq_add_neg]; rfl
theorem matrix_linear_lt_lem_414 : G.matrixLinearDef_544 = PolynomialRingsNs64 G.b (fun _ => I) id := rfl
theorem core_arithmetic_eq_lem_132 : G.IsConvexMeasureEqPred148 = PolynomialRingsNs64 (fun s => G.e (IsMvpolyPolyMvpolyLePred2 s)) matrixLinearDef_800 (Sum.elim id id) := by
  funext f y
  rw [ConvexMeasureNs1070.IsConvexMeasureEqPred148, deriv_eq_lem_816, matrix_linear_lt_lem_414, PolynomialRingsNs64, PolynomialRingsNs64, PolynomialRingsNs64, Fintype.sum_sum_type]
  rfl
theorem polynomial_rings_iff_lem_178 (φ : E n → ℂ) (z : E n) (u : V) : G.e (fderiv ℝ φ z) u = ∑ t, matrix_eq_lem_36 (matrixLinearDef_800 t) (Sum.elim id id t) φ z • G.e (IsMvpolyPolyMvpolyLePred2 t) u := by
  conv_lhs => rw [coeff_eq_of_mvpoly_poly_lem_266 (fderiv ℝ φ z)]
  rw [Fintype.sum_sum_type]
  simp only [map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply]
  rfl
theorem deriv_sum_eq_of_diff_lem {W : E n → E n} {z : E n} (h : DifferentiableAt ℝ W z) (u : V) :
    G.sumDef_80 (fderiv ℝ W z) u = ∑ j, ∑ k, matrix_eq_lem_36 I k (fun z => W z j) z • G.b k (G.a' j u) := by
  rw [ConvexMeasureNs1070.sumDef_80, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : fderiv ℝ (fun z => W z j) z = mvpoly_poly_tot_deg_le_lem_236 j ∘L fderiv ℝ W z := ((mvpoly_poly_tot_deg_le_lem_236 j).hasFDerivAt.comp z h.hasFDerivAt).fderiv
  rw [sum_eq_lem_2214, ← e]
  simp only [map_sum, map_smul, mul_apply_eq_comp, sum_apply, smul_apply]
  rfl
end CoreArithmeticNs3744
open CoreArithmeticNs3744

theorem core_arithmetic_eq_lem_6302 : IsDetNormNeZeroPred → IsSumEqZeroPred20 → IsConvexMeasureEqZeroPred2 := by
  intro _ deriv_sum_eq_of_coeff_lem n V _ _ _ G f y h
  have := FiniteDimensional.complete ℂ V
  obtain ⟨d1, -, -, -, -, -, wt, -⟩ := deriv_sum_eq_of_coeff_lem n V G
  have complexAnalyticDef_42 : ∀ s t : Fin n ⊕ Fin n, G.e (IsMvpolyPolyMvpolyLePred2 s) * G.e (IsMvpolyPolyMvpolyLePred2 t) + G.e (IsMvpolyPolyMvpolyLePred2 t) * G.e (IsMvpolyPolyMvpolyLePred2 s) = 0 := fun s t => G.complexAnalyticDef_42 _ _
  have matrix_det_ne_zero_of_lin_indep_lem_4 : ∀ s t, G.b s * G.b t + G.b t * G.b s = 0 := fun s t => G.complexAnalyticDef_42 _ _
  have poly_prop_of_coeff_lem_4 : ∀ j k, G.b k * G.a' j + G.a' j * G.b k = 0 := fun j k => by
    refine (d1 (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 k)) (Pi.single j 1)).1.trans ?_
    have : val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 k) (Pi.single j 1) - I * val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 k) (I • Pi.single j 1) = 0 := by
      simp [val_lt_lem_128, mvpoly_poly_tot_deg_le_lem_236, ← mul_assoc]
    rw [this, mul_zero, zero_smul]
  have n1 : G.N (G.sumDef_238 f y) - G.sumDef_238 (fun z => G.N (f z)) y = G.sumDef_238 f y := by
    rw [deriv_eq_lem_816, core_arithmetic_eq_lem_18978 _ _ _ G.N 1 (fun j => (wt j).1) h, one_smul]
  have polynomial_rings_not_lem_24 : G.N (G.matrixLinearDef_544 f y) - G.matrixLinearDef_544 (fun z => G.N (f z)) y = -G.matrixLinearDef_544 f y := by
    rw [matrix_linear_lt_lem_414, core_arithmetic_eq_lem_18978 _ _ _ G.N (-1) (fun j => (wt j).2.1) h, neg_one_smul]
  refine ⟨by rw [deriv_eq_lem_816]; exact sum_eq_lem_2494 _ _ _ h, sum_eq_lem_2494 G.b (fun _ => I) id h, by rw [core_arithmetic_eq_lem_132]; exact core_arithmetic_eq_zero_lem_876 _ _ _ complexAnalyticDef_42 h, core_arithmetic_eq_zero_lem_876 G.b (fun _ => I) id matrix_det_ne_zero_of_lin_indep_lem_4 h,
    ?_, n1, polynomial_rings_not_lem_24, ?_, fun X => ?_, fun φ hφ => ⟨?_, ?_⟩, fun φ hφ => sum_eq_lem_966 G.b (fun _ => I) id hφ h, fun W hW => ?_⟩
  · rw [ConvexMeasureNs1070.IsConvexMeasureEqPred148, ConvexMeasureNs1070.IsConvexMeasureEqPred148, map_add, add_sub_add_comm, n1, polynomial_rings_not_lem_24, sub_eq_add_neg]
  · rw [core_arithmetic_eq_lem_132, core_arithmetic_eq_lem_18978 _ _ _ G.h 1 (fun s => ?_) h, one_smul]
    rcases s with j | j
    · exact (wt j).2.2.2.2.1
    · exact (wt j).2.2.2.2.2.1
  · rw [core_arithmetic_eq_lem_132, sum_eq_lem_1636 _ _ _ (G.i X) (fun s => IsMvpolyPolyMvpolyLePred2 s X) (fun s => G.matrixLinearDef_166 _ _) h, sum_exists_lem_8 (fderiv ℝ f y) X, Fintype.sum_sum_type]
    rfl
  · rw [core_arithmetic_eq_lem_132, sum_eq_lem_966 _ _ _ hφ h, polynomial_rings_iff_lem_178]
  · simp only [polynomial_rings_iff_lem_178 G φ]
    rw [core_arithmetic_eq_lem_132]
    exact sum_eq_lem_2512 _ _ _ complexAnalyticDef_42 hφ h
  · have hj : ∀ j, ContDiffAt ℝ ∞ (fun z => W z j) y := fun j => (mvpoly_poly_tot_deg_le_lem_236 j).contDiff.contDiffAt.comp y hW
    have a0 : ∀ j, PolynomialRingsNs64 G.b (fun _ => I) id (fun z => G.a' j (f z)) y = -G.a' j (PolynomialRingsNs64 G.b (fun _ => I) id f y) := fun j =>
      core_arithmetic_eq_lem_17166 _ _ _ _ (poly_prop_of_coeff_lem_4 j) h
    have core_arithmetic_iff_lem_206 : ∀ w u, G.core_arithmetic_iff_lem_206 w u = ∑ j, w j • G.a' j u := fun w u => by
      rw [(d1 0 w).2.2.2, sum_apply]; rfl
    rw [matrix_linear_lt_lem_414, deriv_sum_eq_of_diff_lem G (abelian_heights_lt_lem_46 hW).differentiableAt, deriv_sum_eq_of_diff_lem G (abelian_heights_lt_lem_46 hW).differentiableAt]
    constructor
    · simp only [core_arithmetic_iff_lem_206]
      rw [sum_eq_lem_1730 _ _ _ fun j => core_arithmetic_eq_lem_8562 (hj j) (convex_measure_eq_lem_2978 (G.a' j) h), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e := sum_eq_lem_966 G.b (fun _ => I) id (hj j) (convex_measure_eq_lem_2978 (G.a' j) h)
      rw [a0, smul_neg] at e
      exact (congrArg (· + _) e).trans (neg_add_cancel_comm _ _)
    · have ev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ W z :=
        ((hW.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero
      rw [deriv_eq_lem_604 _ _ _ (ev.mono fun z hz => deriv_sum_eq_of_diff_lem G hz (f z)),
        sum_eq_lem_1730 _ _ _ fun j => ContDiffAt.sum fun k _ => core_arithmetic_eq_lem_8562 (core_arithmetic_eq_lem_11198 (hj j)) (convex_measure_eq_lem_2978 (G.b k) (convex_measure_eq_lem_2978 (G.a' j) h))]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine (sum_eq_lem_2512 G.b (fun _ => I) id matrix_det_ne_zero_of_lin_indep_lem_4 (hj j) (convex_measure_eq_lem_2978 (G.a' j) h)).trans ?_
      simp only [a0, map_neg, smul_neg, Finset.sum_neg_distrib, neg_neg]
      rfl

end ProjectiveVarieties.CoreArithmeticNs3214
