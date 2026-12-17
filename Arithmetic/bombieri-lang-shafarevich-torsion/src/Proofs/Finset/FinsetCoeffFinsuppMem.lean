module
public import Proofs.Finset.FinsetCardCoeff

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs41

private theorem coeff_mem_of_finset_lem_2 {ι B κ : Type*} [LinearOrder ι]
    [CommRing B] {c : Finset ι → κ → auxDef_7772 ι B} {J : Finset ι} {l : κ} {a : ι → ℤ}
    (ha : a ∈ (finsetCardSumDef_6 c J l).coeff.support) :
    ∃ j ∈ J, a ∈ (c (J.erase j) l).coeff.support := by
  rw [Finsupp.mem_support_iff] at ha
  simp only [finsetCardSumDef_6, Finset.sum_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at ha
  obtain ⟨j, hj, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact ⟨j, hj, Finsupp.mem_support_iff.2 fun h => aux_sym_8036 (by simp [h])⟩

theorem aux_lem_27191 : finsetDef_452 := by
  intro ι B κ _ _ _ n μ c
  refine ⟨fun hc => ⟨fun J aux_sym_5952 => ?_, fun J l a ha i hi => ?_⟩, fun hc J l a ha => ?_⟩
  · unfold finsetCardSumDef_6 at aux_sym_5952
    obtain ⟨j, hj, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_5952
    rw [← Finset.card_erase_add_one hj, hc.card_eq _ fun h => aux_sym_8036 (by simp [h])]
  · obtain ⟨j, -, ha⟩ := coeff_mem_of_finset_lem_2 ha
    exact hc.aux_sym_7447 _ l a ha i fun hi' => hi (Finset.mem_of_mem_erase hi')
  · obtain ⟨j, -, ha⟩ := coeff_mem_of_finset_lem_2 ha
    exact hc _ l a ha

end aux_sym_5167.aux_sym_6953.AuxNs41
