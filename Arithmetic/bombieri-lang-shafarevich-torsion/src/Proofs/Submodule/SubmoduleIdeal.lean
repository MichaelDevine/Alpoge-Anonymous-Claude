module
public import Proofs.General.AuxLemmas569
public import Proofs.Polynomial.PolyIdealLocalization2
public import Proofs.Submodule.SubmoduleIdealLocalRing
public import Proofs.MvPolynomial.MvpolyIdealAlgHom6
public import Proofs.Ideal.IdealLocalizationAlgHom

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs109

open TensorProduct

theorem aux_lem_17432 (h₁ : auxDef_7029)
    (h₂ : auxDef_2832) : auxDef_6634 := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨h₁ k S K L, h₂ k S K L (h₁ k S K L)⟩

theorem aux_lem_6094 (h₁ : idealDef_2)
    (h₂ : idealLocalizationAlgHomDef_2) : idealLocalizationAlgHomDef_6 := by
  intro A _ ι φ σ θ W χ e ch hch hχ hint
  exact h₂ A θ W χ e ch hch hχ fun s a => h₁ A _ _ (hint s a)

theorem aux_lem_30216 (h₁ : idealLocalRingDef_2)
    (h₂ : auxDef_3178) : idealDef_3 :=
  h₂ h₁

theorem aux_lem_29569 (h₁ : idealDef_3)
    (h₂ : submoduleFinsetDef) (h₃ : submoduleFinsetDef_11) : submoduleIdealFinsetDef := by
  intro k A _ _ _ _ _ _ _ σ χ h_step_49337 h_step_5983 hch₁ aux_sym_8036
  have hV : ∀ P ∈ associatedPrimes A (A ⧸ Ideal.span {h_step_5983}),
      ¬ ((Submodule.span k (Set.range χ) : Submodule k A) : Set A) ⊆ P := by
    intro P hP h_step_38647
    have hP1 : P.height = 1 := h₁ A h_step_5983 P aux_sym_8036 hP
    have hprime : P.IsPrime := IsAssociatedPrime.isPrime hP
    have hle : Ideal.span (Set.range χ) ≤ P :=
      Ideal.span_le.mpr fun x hx => h_step_38647 (Submodule.subset_span hx)
    have h2 := h_step_49337 P hprime hle
    rw [hP1] at h2
    exact absurd h2 (by decide)
  obtain ⟨F, hF, hreg⟩ := h₂ k A (A ⧸ Ideal.span {h_step_5983}) _ hV
  have hbot : Submodule.span k (Set.range χ) ≠ ⊥ := fun h =>
    aux_sym_8036 ((Submodule.mem_bot k).mp (h ▸ hch₁))
  obtain ⟨c, h_step_5169, hc0, hcF⟩ := h₃ k A _ F hbot hF
  exact ⟨F, hF, hreg, c, h_step_5169, hc0, hreg c h_step_5169 hcF⟩

theorem aux_lem_13380 (h₁ : idealDef_12)
    (h₂ : localizationAlgHomDef_5) : idealLocalizationAlgHomDef_3 := by
  intro A _ a b ha hb hab
  exact h₂ A a b ha hb (h₁ A a b ha hab)

theorem aux_lem_22602 (h₁ : mvpolyIdealDef_25)
    (h₂ : algHomDef_123) (h₃ : auxDef_5541)
    (h₄ : auxDef_12279) : idealAlgHomDef_7 :=
  h₄ (h₃ h₁ h₂) h₂

theorem aux_lem_12148 (h₁ : localizationAlgHomDef_2) (h₂ : algHomDef_208)
    (h₃ : algHomListDef) (h : auxDef_2819) : idealAlgHomDef_5 :=
  h h₁ h₂ h₃

theorem aux_lem_19095 (h₁ : idealAlgHomDef_5) (h₂ : idealLocalizationAlgHomDef_3) :
    idealLocalizationAlgHomDef_4 := by
  intro D K A _ _ _ _ _ _ _ _ _ _ a b ha hb hab
  obtain ⟨f, hf, hF⟩ := h₁ D K A a b ha hb hab
  refine ⟨f, hf, fun F _ _ hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF F hu
  exact h₂ (F ⊗[D] A) _ _ h1 h2 h3

end aux_sym_5167.aux_sym_6953.AuxNs109
