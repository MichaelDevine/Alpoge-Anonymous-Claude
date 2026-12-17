import Proofs.Measure.MeasureComplexFilterIff

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6187
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1} {φ ψ : X → ℝ} {δ δ' : ℝ}

private theorem sum_eq_lem_894 {Y : Type} {F : Set Y} (hF : F.Finite) (c : ℝ) : ∑ᶠ _x ∈ F, c = F.ncard * c := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card F hF]

theorem aux_lem_24473 (hC : C.mvpolyEvalDef_9) (hφ : C.auxDef_8461 φ δ) (hψ : C.auxDef_8461 ψ δ') :
    C.auxDef_8461 (φ + ψ) (δ + δ') := by
  obtain ⟨a, c, T, hT, h⟩ := (complex_norm_iff_lem hC.1).1 hφ
  obtain ⟨a', c', T', hT', h'⟩ := (complex_norm_iff_lem hC.1).1 hψ
  refine (complex_norm_iff_lem hC.1).2 ⟨a + a', c + c', T ∪ T', hT.union hT', fun z hz => ?_⟩
  rw [mem_union, not_or] at hz
  simp only [Pi.add_apply]
  rw [finsum_mem_add_distrib (hC.2.2.2 _), Finsupp.sum_add_index' (by simp) fun _ _ _ => add_mul _ _ _]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (h z hz.1) (h' z hz.2)))
  congr 1
  ring

theorem aux_lem_18008 (hC : C.mvpolyEvalDef_9) (c : ℝ) (hφ : C.auxDef_8461 φ δ) : C.auxDef_8461 (c • φ) (c * δ) := by
  obtain ⟨a, b, T, hT, h⟩ := (complex_norm_iff_lem hC.1).1 hφ
  refine (complex_norm_iff_lem hC.1).2 ⟨c • a, |c| * b, T, hT, fun z hz => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_finsum_mem, Finsupp.sum_smul_index (by simp)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h z hz) (abs_nonneg c))
  simp only [← abs_mul, mul_sub, Finsupp.mul_sum, mul_assoc]

theorem aux_lem_4288 (sh : mvpolyComplexDerivDef_4) (hC : C.mvpolyEvalDef_9) : C.auxDef_8461 C.α C.aux_sym_377 := by
  refine (complex_norm_iff_lem hC.1).2 ⟨0, 0, _, AuxNs329.mvpoly_eval_eq_zero_of_complex_lem hC.1, fun z hz => ?_⟩
  have h : ∑ᶠ x ∈ C.aux_sym_124 (fun _ => z), C.α x = ∑ᶠ _x ∈ C.aux_sym_124 (fun _ => z), Real.log (1 + ‖z‖ ^ 2) :=
    finsum_mem_congr rfl fun x hx => by rw [aux_sym_2191.α, show C.p x = _ from hx.2, AuxNs329.norm_eq_lem_50]
  simp [h, sum_eq_lem_894 (hC.2.2.2 _), (sh 1 X C hC).2.1 _ hz]

theorem le_of_complex_lem_98 (sh : mvpolyComplexDerivDef_4) (hC : C.mvpolyEvalDef_9) (hφ : C.auxDef_8461 φ δ) (hψ : C.auxDef_8461 ψ δ') {T : Set ℂ}
    (hT : T.Finite) {c : ℝ} (h : ∀ z ∉ T, ∀ x ∈ C.aux_sym_124 (fun _ => z), φ x ≤ ψ x + c) : δ ≤ δ' := by
  refine le_of_complex_sum_lem hC.1 hφ hψ (hT.union (AuxNs329.mvpoly_eval_eq_zero_of_complex_lem hC.1)) (c := C.aux_sym_377 * c) fun z hz => ?_
  rw [mem_union, not_or] at hz
  have hF := hC.2.2.2 fun _ => z
  rw [← (sh 1 X C hC).2.1 _ hz.2, ← sum_eq_lem_894 hF, ← finsum_mem_add_distrib hF,
    finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF]
  exact Finset.sum_le_sum fun x hx => h z hz.1 x (hF.mem_toFinset.1 hx)

theorem aux_lem_4507 (hC : C.mvpolyEvalDef_9) (hφ : C.auxDef_8461 φ δ) {X' : Type} [TopologicalSpace X'] {π : X' → X}
    {d : ℕ} (hπ : C.AuxNs151 π d) : (C.pull π).auxDef_8461 (φ ∘ π) (d * δ) := by
  obtain ⟨a, c, h⟩ := aux_lem_18008 hC d hφ
  refine ⟨a, c, fun s hs hs' => le_trans (le_of_eq ?_) (h s hs hs')⟩
  have hf : ∀ x ∈ C.aux_sym_124 s, (π ⁻¹' {x}).Finite := fun x hx => finite_of_encard_eq_coe (hπ.2 x hx.1)
  have e : (C.pull π).aux_sym_124 s = ⋃ x ∈ C.aux_sym_124 s, π ⁻¹' {x} := (biUnion_preimage_singleton π (C.aux_sym_124 s)).symm
  rw [e, finsum_mem_biUnion (fun x _ y _ hxy => (disjoint_singleton.2 hxy).preimage π) (hC.2.2.2 s) hf]
  congr 3
  refine finsum_mem_congr rfl fun x hx => ?_
  rw [finsum_mem_congr (s := π ⁻¹' {x}) (f := φ ∘ π) (g := fun _ => φ x) rfl fun z hz => congrArg φ hz,
    sum_eq_lem_894 (hf x hx), ncard, hπ.2 x hx.1]
  simp

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6187
