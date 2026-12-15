module
public import Proofs.CoreArithmetic.MatrixLinearNs8CoreArithmeticStruct524

public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

variable {ι B κ : Type*}

private lemma supp_coeff_mem_lem_14 [Fintype ι] [LinearOrder ι] [CommRing B]
    {vertex : (ι → ℤ) → ι} {c : Finset ι → κ → matrixLinearDef_856 ι B} {K : Finset ι} {l : κ}
    {a : ι → ℤ} (ha : a ∈ (matrixLinearDef_1210 vertex c K l).coeff.support) :
    vertex a ∉ K ∧ a ∈ (c (insert (vertex a) K) l).coeff.support := by
  rw [Finsupp.mem_support_iff] at ha ⊢
  simp only [matrixLinearDef_1210, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply] at ha
  by_cases core_arithmetic_eq_lem_15176 : vertex a ∈ K
  · simp [core_arithmetic_eq_lem_15176] at ha
  · exact ⟨core_arithmetic_eq_lem_15176, fun h0 => ha (by simp [core_arithmetic_eq_lem_15176, h0])⟩

private lemma combinatorics_graph_le_lem_48 (i₀ : ι) {a : ι → ℤ} (h : ∃ i, 0 ≤ a i) :
    0 ≤ a (IsMatrixLinearExistsPred502 i₀ a) := by
  simpa [IsMatrixLinearExistsPred502, h] using h.choose_spec

theorem combinatorics_graph_eq_lem_3912 : SuppCoeffStruct := by
  intro ι B κ _ _ _ i₀ n μ c hc hμ hneg
  refine ⟨⟨fun K hK => ?_, fun K l a ha i hi => ?_⟩, fun K l a ha => ?_⟩
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 hK
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_eq_zero.not.2 hl)
    obtain ⟨core_arithmetic_eq_lem_15176, ha⟩ := supp_coeff_mem_lem_14 ha
    have hcard := hc.card_eq (insert (IsMatrixLinearExistsPred502 i₀ a) K) fun h0 => by simp [h0] at ha
    rw [Finset.card_insert_of_notMem core_arithmetic_eq_lem_15176] at hcard
    omega
  · obtain ⟨-, ha⟩ := supp_coeff_mem_lem_14 ha
    by_cases hiv : i = IsMatrixLinearExistsPred502 i₀ a
    · exact hiv ▸ combinatorics_graph_le_lem_48 i₀ (hneg _ l a ha)
    · exact hc.convex_measure_prop_lem_1182 _ l a ha i (by simp [hiv, hi])
  · exact hμ _ l a (supp_coeff_mem_lem_14 ha).2

end Arithmetic2.AbelianHeights.MatrixLinearNs8
