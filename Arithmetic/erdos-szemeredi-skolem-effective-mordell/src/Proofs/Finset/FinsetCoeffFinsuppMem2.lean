module
public import Proofs.Finset.FinsetCardCoeff

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs41

variable {ι B κ : Type*}

private lemma coeff_mem_of_finset_lem_3 [Fintype ι] [LinearOrder ι] [CommRing B]
    {vertex : (ι → ℤ) → ι} {c : Finset ι → κ → auxDef_7772 ι B} {K : Finset ι} {l : κ}
    {a : ι → ℤ} (ha : a ∈ (finsetCardCoeffDef vertex c K l).coeff.support) :
    vertex a ∉ K ∧ a ∈ (c (insert (vertex a) K) l).coeff.support := by
  rw [Finsupp.mem_support_iff] at ha ⊢
  simp only [finsetCardCoeffDef, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply] at ha
  by_cases aux_sym_6589 : vertex a ∈ K
  · simp [aux_sym_6589] at ha
  · exact ⟨aux_sym_6589, fun h0 => ha (by simp [aux_sym_6589, h0])⟩

private lemma aux_le_lem_162 (i₀ : ι) {a : ι → ℤ} (h : ∃ i, 0 ≤ a i) :
    0 ≤ a (auxDef_11437 i₀ a) := by
  simpa [auxDef_11437, h] using h.choose_spec

theorem aux_lem_20912 : finsetCoeffDef_2 := by
  intro ι B κ _ _ _ i₀ n μ c hc hμ hneg
  refine ⟨⟨fun K hK => ?_, fun K l a ha i hi => ?_⟩, fun K l a ha => ?_⟩
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 hK
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_eq_zero.not.2 hl)
    obtain ⟨aux_sym_6589, ha⟩ := coeff_mem_of_finset_lem_3 ha
    have hcard := hc.card_eq (insert (auxDef_11437 i₀ a) K) fun h0 => by simp [h0] at ha
    rw [Finset.card_insert_of_notMem aux_sym_6589] at hcard
    omega
  · obtain ⟨-, ha⟩ := coeff_mem_of_finset_lem_3 ha
    by_cases hiv : i = auxDef_11437 i₀ a
    · exact hiv ▸ aux_le_lem_162 i₀ (hneg _ l a ha)
    · exact hc.aux_sym_7447 _ l a ha i (by simp [hiv, hi])
  · exact hμ _ l a (coeff_mem_of_finset_lem_3 ha).2

end aux_sym_5167.aux_sym_6953.AuxNs41
