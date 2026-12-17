module
public import Proofs.MvPolynomial.MvpolyMatrixLinearMap

@[expose] public section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open AuxNs5437

private lemma of_finset_lem_228 {ι B : Type*} [CommRing B] (J : Finset ι) :
    AuxNs6681 J (0 : auxDef_7772 ι B) := by
  simp [AuxNs6681]

private lemma aux_lem_17718 {ι B : Type*} [Fintype ι] [CommRing B] (m : ℤ) :
    coeffSumDef_3 m (0 : auxDef_7772 ι B) := by
  simp [coeffSumDef_3]

theorem aux_lem_20169 : auxDef_6175.{u} := by
  intro aux_sym_6589 ι B _ _ _ C j n m e he hhom
  classical
  have hlift := fun J => aux_sym_6589 ι B C j J m (e J) (he.aux_sym_7447 J) (hhom J)
  refine ⟨fun J => if J.card = n then (hlift J).choose else 0, ⟨fun J aux_sym_5952 => ?_, fun J l => ?_⟩,
    fun J l => ?_, funext fun J => ?_⟩
  · by_contra h
    exact aux_sym_5952 (by simp [h])
  · split_ifs
    · exact (hlift J).choose_spec.1 l
    · exact of_finset_lem_228 J
  · dsimp only
    split_ifs
    · exact (hlift J).choose_spec.2.1 l
    · exact aux_lem_17718 _
  · by_cases h : J.card = n
    · simp only [matrixFinsetDef_11, h, reduceIte]
      exact (hlift J).choose_spec.2.2
    · have he0 : e J = 0 := by
        by_contra h0
        exact h (he.card_eq J h0)
      simp [matrixFinsetDef_11, h, he0]

end aux_sym_5167.aux_sym_6953.AuxNs41
