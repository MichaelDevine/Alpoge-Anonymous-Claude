import Proofs.ConvexMeasure.ConvexMeasureNs1986LogNormAbs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs1986
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {φ ψ : X → ℝ} {δ δ' : ℝ}

private theorem ncard_sum_mem_lem_2 {Y : Type} {F : Set Y} (hF : F.Finite) (c : ℝ) : ∑ᶠ _x ∈ F, c = F.ncard * c := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card F hF]

theorem convex_measure_prop_lem_1294 (hC : C.IsMvpolyPolyAbsNeZeroPred2) (hφ : C.IsMvpolyPolyLogExistsPred16 φ δ) (hψ : C.IsMvpolyPolyLogExistsPred16 ψ δ') :
    C.IsMvpolyPolyLogExistsPred16 (φ + ψ) (δ + δ') := by
  obtain ⟨a, c, T, hT, h⟩ := (log_norm_abs_iff_lem hC.1).1 hφ
  obtain ⟨a', c', T', hT', h'⟩ := (log_norm_abs_iff_lem hC.1).1 hψ
  refine (log_norm_abs_iff_lem hC.1).2 ⟨a + a', c + c', T ∪ T', hT.union hT', fun z hz => ?_⟩
  rw [mem_union, not_or] at hz
  simp only [Pi.add_apply]
  rw [finsum_mem_add_distrib (hC.2.2.2 _), Finsupp.sum_add_index' (by simp) fun _ _ _ => add_mul _ _ _]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (h z hz.1) (h' z hz.2)))
  congr 1
  ring

theorem convex_measure_eq_lem_4060 (hC : C.IsMvpolyPolyAbsNeZeroPred2) (c : ℝ) (hφ : C.IsMvpolyPolyLogExistsPred16 φ δ) : C.IsMvpolyPolyLogExistsPred16 (c • φ) (c * δ) := by
  obtain ⟨a, b, T, hT, h⟩ := (log_norm_abs_iff_lem hC.1).1 hφ
  refine (log_norm_abs_iff_lem hC.1).2 ⟨c • a, |c| * b, T, hT, fun z hz => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_finsum_mem, Finsupp.sum_smul_index (by simp)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h z hz) (abs_nonneg c))
  simp only [← abs_mul, mul_sub, Finsupp.mul_sum, mul_assoc]

theorem log_norm_sum_mem_lem (sh : IsMvpolyPolyDerivNeZeroPred) (hC : C.IsMvpolyPolyAbsNeZeroPred2) : C.IsMvpolyPolyLogExistsPred16 C.α C.deg_ne_lem := by
  refine (log_norm_abs_iff_lem hC.1).2 ⟨0, 0, _, PolynomialRingsNs84.mvpoly_poly_abs_eq_zero_lem_2 hC.1, fun z hz => ?_⟩
  have h : ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => z), C.α x = ∑ᶠ _x ∈ C.abs_le_lem_6 (fun _ => z), Real.log (1 + ‖z‖ ^ 2) :=
    finsum_mem_congr rfl fun x hx => by rw [MatrixLinearNs626.α, show C.p x = _ from hx.2, PolynomialRingsNs84.euclid_norm_eq_lem_4]
  simp [h, ncard_sum_mem_lem_2 (hC.2.2.2 _), (sh 1 X C hC).2.1 _ hz]

theorem convex_measure_le_lem_3986 (sh : IsMvpolyPolyDerivNeZeroPred) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (hφ : C.IsMvpolyPolyLogExistsPred16 φ δ) (hψ : C.IsMvpolyPolyLogExistsPred16 ψ δ') {T : Set ℂ}
    (hT : T.Finite) {c : ℝ} (h : ∀ z ∉ T, ∀ x ∈ C.abs_le_lem_6 (fun _ => z), φ x ≤ ψ x + c) : δ ≤ δ' := by
  refine convex_measure_le_of_sum_lem_6 hC.1 hφ hψ (hT.union (PolynomialRingsNs84.mvpoly_poly_abs_eq_zero_lem_2 hC.1)) (c := C.deg_ne_lem * c) fun z hz => ?_
  rw [mem_union, not_or] at hz
  have hF := hC.2.2.2 fun _ => z
  rw [← (sh 1 X C hC).2.1 _ hz.2, ← ncard_sum_mem_lem_2 hF, ← finsum_mem_add_distrib hF,
    finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF]
  exact Finset.sum_le_sum fun x hx => h z hz.1 x (hF.mem_toFinset.1 hx)

theorem convex_measure_prop_lem_254 (hC : C.IsMvpolyPolyAbsNeZeroPred2) (hφ : C.IsMvpolyPolyLogExistsPred16 φ δ) {X' : Type} [TopologicalSpace X'] {π : X' → X}
    {d : ℕ} (hπ : C.AbelianHeightsNs8 π d) : (C.pull π).IsMvpolyPolyLogExistsPred16 (φ ∘ π) (d * δ) := by
  obtain ⟨a, c, h⟩ := convex_measure_eq_lem_4060 hC d hφ
  refine ⟨a, c, fun s hs hs' => le_trans (le_of_eq ?_) (h s hs hs')⟩
  have hf : ∀ x ∈ C.abs_le_lem_6 s, (π ⁻¹' {x}).Finite := fun x hx => finite_of_encard_eq_coe (hπ.2 x hx.1)
  have e : (C.pull π).abs_le_lem_6 s = ⋃ x ∈ C.abs_le_lem_6 s, π ⁻¹' {x} := (biUnion_preimage_singleton π (C.abs_le_lem_6 s)).symm
  rw [e, finsum_mem_biUnion (fun x _ y _ hxy => (disjoint_singleton.2 hxy).preimage π) (hC.2.2.2 s) hf]
  congr 3
  refine finsum_mem_congr rfl fun x hx => ?_
  rw [finsum_mem_congr (s := π ⁻¹' {x}) (f := φ ∘ π) (g := fun _ => φ x) rfl fun z hz => congrArg φ hz,
    ncard_sum_mem_lem_2 (hf x hx), ncard, hπ.2 x hx.1]
  simp

end Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs1986
