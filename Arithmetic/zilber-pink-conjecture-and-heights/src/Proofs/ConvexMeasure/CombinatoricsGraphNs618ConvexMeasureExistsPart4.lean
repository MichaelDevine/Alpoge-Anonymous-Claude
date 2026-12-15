module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1354
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {h_step_hyp_44734 : Type}

open Classical in
def IsConvexMeasureExistsPred34 {ι : Type} (cls : h_step_hyp_44734 → OnePoint K) (convexMeasureDef_462 : h_step_hyp_44734 → CoreArithmeticNs2402 M) (y : ι → h_step_hyp_44734) (v : OnePoint K) : CoreArithmeticNs2402 M :=
  if h : ∃ i, cls (y i) = v then convexMeasureDef_462 (y h.choose) else 0

open Classical in
def injDef_78 {ι : Type} [Fintype ι] (cls : h_step_hyp_44734 → OnePoint K) (convexMeasureDef_462 : h_step_hyp_44734 → CoreArithmeticNs2402 M) (y : ι → h_step_hyp_44734) : CurveReduction p M :=
  submoduleDef p (Finset.univ.image (cls ∘ y)) (IsConvexMeasureExistsPred34 cls convexMeasureDef_462 y)

variable {p}

theorem convex_measure_eq_of_inj_lem_22 {ι : Type} {cls : h_step_hyp_44734 → OnePoint K} (convexMeasureDef_462 : h_step_hyp_44734 → CoreArithmeticNs2402 M) {y : ι → h_step_hyp_44734}
    (hy : Function.Injective (cls ∘ y)) (i : ι) : IsConvexMeasureExistsPred34 cls convexMeasureDef_462 y (cls (y i)) = convexMeasureDef_462 (y i) := by
  classical
  have h : ∃ i', cls (y i') = cls (y i) := ⟨i, rfl⟩
  unfold IsConvexMeasureExistsPred34
  rw [dif_pos h]
  have hi : h.choose = i := hy h.choose_spec
  rw [hi]

open Classical in
theorem sum_mem_of_inj_lem {ι : Type} [Fintype ι] {cls : h_step_hyp_44734 → OnePoint K} (convexMeasureDef_462 : h_step_hyp_44734 → CoreArithmeticNs2402 M) {y : ι → h_step_hyp_44734}
    (hy : Function.Injective (cls ∘ y)) (f : OnePoint K → CoreArithmeticNs2402 M → ℝ) :
    ∑ v ∈ Finset.univ.image (cls ∘ y), f v (IsConvexMeasureExistsPred34 cls convexMeasureDef_462 y v) = ∑ i, f (cls (y i)) (convexMeasureDef_462 (y i)) := by
  classical
  rw [Finset.sum_image (fun a _ b _ h => hy h)]
  exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp, convex_measure_eq_of_inj_lem_22 convexMeasureDef_462 hy i]

open Classical in
theorem convex_measure_ne_of_inj_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] {cls : h_step_hyp_44734 → OnePoint K} (convexMeasureDef_462 : h_step_hyp_44734 → CoreArithmeticNs2402 M) {y : ι → h_step_hyp_44734}
    (hy : Function.Injective (cls ∘ y)) (i₀ : ι) :
    dist (injDef_78 p cls convexMeasureDef_462 y) (injDef_78 p cls convexMeasureDef_462 fun i : {i // i ≠ i₀} => y i) ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_462 (y i₀)) := by
  classical
  set y' : {i // i ≠ i₀} → h_step_hyp_44734 := fun i => y i with hy'
  have h_inj_hyp_128 : Function.Injective (cls ∘ y') := fun a b h => Subtype.ext (hy h)
  set N := Finset.univ.image (cls ∘ y) with hN
  set N' := Finset.univ.image (cls ∘ y') with hN'
  set z' : OnePoint K → CoreArithmeticNs2402 M := fun v => if v = cls (y i₀) then 0 else IsConvexMeasureExistsPred34 cls convexMeasureDef_462 y v with hz'
  have hnot : cls (y i₀) ∉ N' := by
    simp only [N', Finset.mem_image, Finset.mem_univ, true_and, Function.comp, not_exists]
    intro i hi
    exact i.2 (hy hi)
  have h_mem_hyp_2722 : N = insert (cls (y i₀)) N' := by
    ext v
    simp only [N, N', Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : i = i₀
      · left; rw [h]
      · right; exact ⟨⟨i, h⟩, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨i₀, rfl⟩
      · exact ⟨i, rfl⟩
  have h_step_hyp_48690 : ∀ v ∈ N', z' v = IsConvexMeasureExistsPred34 cls convexMeasureDef_462 y' v := by
    intro v core_arithmetic_eq_lem_15176
    simp only [N', Finset.mem_image, Finset.mem_univ, true_and, Function.comp] at core_arithmetic_eq_lem_15176
    obtain ⟨i, rfl⟩ := core_arithmetic_eq_lem_15176
    have coeff_ne_zero_of_val_lem : cls (y' i) ≠ cls (y i₀) := fun h => i.2 (hy h)
    simp only [z', if_neg coeff_ne_zero_of_val_lem]
    rw [convex_measure_eq_of_inj_lem_22 convexMeasureDef_462 h_inj_hyp_128 i]
    exact convex_measure_eq_of_inj_lem_22 convexMeasureDef_462 hy (i : ι)
  have h0 : z' (cls (y i₀)) = 0 := by simp [z']
  have h_step_hyp_31798 : ∀ ξ : CurveReduction p M, ConvexMeasureNs1422.PolynomialRingsLemmasNs N z' ξ = ConvexMeasureNs1422.PolynomialRingsLemmasNs N' (IsConvexMeasureExistsPred34 cls convexMeasureDef_462 y') ξ := by
    intro ξ
    unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs
    rw [h_mem_hyp_2722, Finset.sum_insert hnot, h0, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, zero_add,
      Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [h_step_hyp_48690 v core_arithmetic_eq_lem_15176]]
  have H := convex_measure_eq_lem_3984 p N (IsConvexMeasureExistsPred34 cls convexMeasureDef_462 y)
  have H' := convex_measure_eq_lem_3984 p N' (IsConvexMeasureExistsPred34 cls convexMeasureDef_462 y')
  have H'' : ConvexMeasureNs1422.ConvexMeasureNs996 N z' (submoduleDef p N' (IsConvexMeasureExistsPred34 cls convexMeasureDef_462 y')) :=
    ⟨H'.fin, fun ξ hξ => (h_step_hyp_31798 ξ).le.trans (H'.le ξ hξ), (h_step_hyp_31798 _).trans H'.eq⟩
  refine (H.integral_le_lem H'').trans (le_of_eq ?_)
  rw [h_mem_hyp_2722, Finset.sum_insert hnot, h0]
  rw [Finset.sum_eq_zero (fun v core_arithmetic_eq_lem_15176 => ?_), add_zero]
  · rw [convex_measure_eq_of_inj_lem_22 convexMeasureDef_462 hy i₀]
    rfl
  · have coeff_ne_zero_of_val_lem : v ≠ cls (y i₀) := fun h => hnot (h ▸ core_arithmetic_eq_lem_15176)
    simp [z', if_neg coeff_ne_zero_of_val_lem]

open Classical in
theorem card_le_lem_26 {ι : Type} [Fintype ι] (cls : h_step_hyp_44734 → OnePoint K) {convexMeasureDef_462 : h_step_hyp_44734 → CoreArithmeticNs2402 M} (y : ι → h_step_hyp_44734) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (val_fld_5684 : ∀ θ, norm_integral_eq_of_measurable_lem (convexMeasureDef_462 θ) ≤ ℓ) : norm_integral_eq_of_measurable_lem (injDef_78 p cls convexMeasureDef_462 y) ≤ Fintype.card ι * ℓ := by
  classical
  unfold injDef_78
  rw [convex_measure_ne_lem_92 p _ _ OnePoint.infty]
  refine (sum_le_lem_898 p _ _ _).trans ?_
  have h1 : ∀ v ∈ Finset.univ.image (cls ∘ y), norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred34 cls convexMeasureDef_462 y v) ≤ ℓ := by
    intro v _
    unfold IsConvexMeasureExistsPred34
    split_ifs
    · exact val_fld_5684 _
    · simpa using hℓ
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  have hc : ((Finset.univ.image (cls ∘ y)).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  exact mul_le_mul_of_nonneg_right hc hℓ

theorem convex_measure_prop_lem_1246 {Θ : Type} [Fintype Θ] [Nonempty Θ] {k : ℕ} (j : Fin k) (F : (Fin k → Θ) → ℝ) :
    (𝔼 x : Fin k → Θ, 𝔼 θ : Θ, F (Function.update x j θ)) = 𝔼 x : Fin k → Θ, F x := by
  classical
  let e : (Fin k → Θ) × Θ ≃ (Fin k → Θ) × Θ :=
    { toFun := fun q => (Function.update q.1 j q.2, q.1 j)
      invFun := fun q => (Function.update q.1 j q.2, q.1 j)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have h1 : (∑ q : (Fin k → Θ) × Θ, F (Function.update q.1 j q.2)) = ∑ q : (Fin k → Θ) × Θ, F q.1 :=
    Equiv.sum_comp e (fun q => F q.1)
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hΘ : (Fintype.card Θ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, h1]
  rw [← Finset.mul_sum]
  field_simp

end AnalyticZeroFree
