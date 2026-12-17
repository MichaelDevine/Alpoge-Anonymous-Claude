module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace46
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs2761

def aux_sym_4228 {F : Type} [Field F] [NumberField F] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : AuxNs70 ρ) (ω : AuxNs3590 ρ) (G : ω.AuxNs4382) (hs : ω.aux_decl_392) (hc : ω.aux_sym_223) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] : AuxNs1802 where
  k := F
  r := r
  ι := ι
  ρ := ρ
  homogeneous := hρ
  ω := ω
  G := G
  spanning := hs
  closed := hc
  E := E

theorem aux_sym_6720 {F : Type} [Field F] [NumberField F] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : AuxNs70 ρ) (ω : AuxNs3590 ρ) (G : ω.AuxNs4382) (hs : ω.aux_decl_392) (hc : ω.aux_sym_223) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F) :
    (aux_sym_4228 hρ ω G hs hc E).derivationMvpolyAevalDef (Sum.elim ρ σ) ω.c := by
  let S := aux_sym_4228 hρ ω G hs hc E
  refine ⟨fun (a i : Fin S.ω.g) => if a = i then (1 : S.E) else 0, fun L _ _ _ _ o x ho hx h_step_38859 => ?_⟩
  have aux_sym_7472 : S.ω.auxDef_5983 o x := ⟨ho, hx, fun i => h_step_38859 (Sum.inl i)⟩
  refine ⟨aux_sym_7472, fun D => ⟨fun a => ?_, fun i b hb => ?_⟩⟩
  · symm
    refine (Fintype.sum_eq_single a fun b hb => ?_).trans ?_
    · have h : ¬ a = b := fun h => hb h.symm
      simp only [h, if_false, zero_smul]
    · simp only [if_true, one_smul]
      rfl
  · exact AuxNs3590.aeval_sum_mem_of_derivation_lem S.homogeneous aux_sym_7472 hb i (D.restrictScalars S.k)

end AuxNs2761

open AuxNs2761 in
theorem aux_lem_13443 : AuxNs2761 := by
  intro G hG g F _ _ r ι ι' _ _ ρ hρ ω AuxStruct114 hs hc σ hσ hcard h_step_25798 h_step_15412 E _ _ _ z P hP h_step_20619
  have hσ' : AuxNs70 (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [hρ i, hσ i]
  have h_step_24792 : Fintype.card (ι ⊕ ι') + r + ω.g ≤ g := by
    rw [Fintype.card_sum]; omega
  have hd : ∀ i, (Sum.elim ρ σ i).totalDegree ≤ g := by
    rintro (i | i)
    exacts [h_step_25798 i, h_step_15412 i]
  have hcd : ∀ a b l, (ω.c a b l).totalDegree ≤ g := fun a b l =>
    ((ω.homogeneous a b l).totalDegree_le).trans (by omega)
  have hon : P.aux_sym_7508 (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [P.2.1 i, h_step_20619 i]
  rcases hG (aux_sym_4228 hρ ω AuxStruct114 hs hc E) g ω.g (ι ⊕ ι') (Sum.elim ρ σ) ω.c hσ' (aux_sym_6720 hρ ω AuxStruct114 hs hc E σ) h_step_24792
    hd hcd z P hP hon with ⟨H, hH, h_step_43303⟩ | h
  · exact Or.inl ⟨H, hH, fun b hb i => h_step_43303 b hb (Sum.inr i)⟩
  · refine Or.inr (h.trans (le_of_eq ?_))
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, auxDef_4561, add_assoc]
    rfl

end AuxNs3019.AuxNs3294
