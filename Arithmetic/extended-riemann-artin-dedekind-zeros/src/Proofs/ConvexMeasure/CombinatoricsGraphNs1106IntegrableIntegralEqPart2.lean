module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouvilleNs56Part2
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiLenTensorLiouvilleEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart51
import Proofs.ConvexMeasure.ConvexMeasureNs340LenCoreArithmeticEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs2146TendstoEqMeasurablePart2

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs1106

theorem integrable_integral_eq_lem_38 (p q s : ℝ) : ∫ z, z.1 * z.2 ∂convexMeasureDef_62 p q s = p * q := by
  have m := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
  have i := m.integrable (by norm_num)
  have sq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using (variance_of_integral_eq_zero (X := fun x => x) aemeasurable_id'
      integral_id_gaussianReal).symm.trans (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + s * z.2) = p * q * z.1 ^ 2 + p * s * (z.1 * z.2) :=
    fun z => by ring
  rw [integral_eq_of_cont_lem_6 p q s (by fun_prop)]
  simp_rw [e]
  rw [integral_add, integral_const_mul, integral_const_mul, integral_fun_fst (fun x : ℝ => x ^ 2),
    integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y)]
  · simp [sq, integral_id_gaussianReal]
  exacts [(m.integrable_sq.comp_fst _).const_mul _, (i.mul_prod i).const_mul _]

variable {C R J : Type} {r : PolynomialRingsNs2058 C R} {ρ : CoreArithmeticNs1212 r} {c₀ : C} {r₀ : R}

theorem matrix_linear_eq_zero_lem_1060 (ρ : CoreArithmeticNs1212 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.core_arithmetic_prop_lem_2 k₀ γ c b :=
  (ρ.abs_exists_lem_32 k₀ γ c b).2 <| by rintro _ ⟨y, -, rfl⟩; exact le_sup_right

theorem convex_measure_le_lem_4042 (ρ : CoreArithmeticNs1212 r) (k₀ : Tag R) {γ : ℝ → C} (h : γ 0 = c₀) (c b : ℝ) :
    ρ.core_arithmetic_prop_lem_2 k₀ γ c b ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.abs_exists_lem_32 k₀ γ c b).1 ⟨0, le_rfl, by rw [h, zero_mul, sub_zero]⟩

variable {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : TensorLiouvilleNs56 r pc pr G)
  (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀)
include h hc hr

theorem convex_measure_eq_lem_3336 (ρ : CoreArithmeticNs1212 r) (j : J) :
    ρ.M.rel (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) = 1 := by
  rw [ρ.M.matrix_linear_eq_lem_12718, ρ.matrix_eq_lem_2910, ← hc j, h.exp_norm_eq_lem hc hr j le_rfl]; simp

variable (W : CoreArithmeticNs106 ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩))

theorem convex_measure_eq_lem_6894 (j : J) : W.N.mass_2 = 1 := by
  rw [← ConvexMeasureNs826.sum_mem_lem_2074, ConvexMeasureNs340.convex_measure_eq_lem_2956 W le_sup_right, convex_measure_eq_lem_3336 h hc hr ρ j]; rfl

theorem measurable_exp_eq_lem (j : J) : ConvexMeasureRingNs fun b => W.read Unit (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) 0 b) := by
  refine ConvexMeasureNs2146.convex_measure_prop_of_integrable_lem_2 (fun a b hab => (W.read Unit).monotone
    (ρ.tensor_liouville_le_lem_94 _ _ le_rfl hab)) ((gaussianReal 0 1).map fun z => √(G j j) * z)
    ((memLp_map_measure_iff (by fun_prop) (by fun_prop)).2
      ((memLp_id_gaussianReal' 2 (by norm_num)).const_mul _)) (fun a => ?_) ?_
  · rw [ConvexMeasureNs340.convex_measure_eq_lem_254 W (matrix_linear_eq_zero_lem_1060 ρ _ _ _ _) (convex_measure_le_lem_4042 ρ _ (hc j) _ _),
      h.exp_eq_lem_6 hc hr ρ j, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      Real.exp_zero, one_mul]
    exact ENNReal.toReal_ofReal measureReal_nonneg
  · rw [map_measureReal_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
      probReal_univ]
    exact convex_measure_eq_lem_6894 h hc hr W j

variable {j j' : J} {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
  (hs : q ^ 2 + s ^ 2 = G j' j')
include hp hq hs

theorem convex_measure_eq_lem_3312 (a b : ℝ) : ConvexMeasureNs826.matrixLinearDef_900 (M := W.N) (W.read Unit (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) 0 a) ⊓
    W.read Unit (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j') 0 b)) = IsAbsLePred114 p q s a b := by
  rw [← ConvexMeasureNs340.convex_measure_eq_lem_4902 W (matrix_linear_eq_zero_lem_1060 ρ _ _ _ _) (convex_measure_le_lem_4042 ρ _ (hc j) _ _) (matrix_linear_eq_zero_lem_1060 ρ _ _ _ _)
      (convex_measure_le_lem_4042 ρ _ (hc j') _ _), ← ConvexMeasureNs826.convex_measure_eq_lem_1920,
    ConvexMeasureNs340.convex_measure_eq_lem_254 W (le_inf (matrix_linear_eq_zero_lem_1060 ρ _ _ _ _) (matrix_linear_eq_zero_lem_1060 ρ _ _ _ _))
      (inf_le_left.trans (convex_measure_le_lem_4042 ρ _ (hc j) _ _)), h.tensor_liouville_eq_lem_150 hc hr ρ j j' hp hq hs]
  exact ENNReal.toReal_ofReal measureReal_nonneg

theorem convex_measure_eq_lem_1754 {x y : W.N.F} (hx : ∀ b, x.step b = W.read Unit (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j) 0 b))
    (hy : ∀ b, y.step b = W.read Unit (ρ.core_arithmetic_prop_lem_2 ⟨r₀, 0⟩ (pc j') 0 b)) : CoreArithmeticNs3666.tensorLiouvilleDef_126 x y = G j j' := by
  have law : FilteredRingGrading.complex_analytic_eq_lem_698 x y = convexMeasureDef_62 p q s := FilteredRingGrading.convex_measure_eq_lem_4326 x y fun a b => by
    rw [convex_measure_eq_lem_5330, hx, hy, ConvexMeasureNs826.convex_measure_eq_lem_1920, convex_measure_eq_lem_3312 h hc hr W hp hq hs]
  rw [FilteredRingGrading.integral_eq_lem_164, law, integrable_integral_eq_lem_38, hq]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs1106
