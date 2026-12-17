module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank9
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886
open NumberField Module

public theorem aux_lem_30098 : AuxNs4712 := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ ψ m m' hC hx hf hs
  classical
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have aux_sym_4336 : ∀ (L'' E'' : Type) [Field L''] [Field E''] [Algebra L'' E''] [Algebra E E'']
      [Algebra E' E''], (algebraMap E' E'').comp ψ = algebraMap E E'' →
        m'.kaehlerAlgHomCoeffDef L'' E'' = m.kaehlerAlgHomCoeffDef L'' E'' := by
    intro L'' E'' _ _ _ _ _ h
    have h' : ∀ e, algebraMap E' E'' (ψ e) = algebraMap E E'' e := fun e => congrArg (· e) h
    simp only [AuxNs1953.kaehlerAlgHomCoeffDef, hf, hx, h']
  have hdesc : ∀ (L₁ : Type) [Field L₁] [NumberField L₁] (a' : L →+* L₁) (L'' E'' : Type) [Field L'']
      [NumberField L''] [Field E''] [Algebra L'' E''] [Algebra E E''] (b : L₁ →+* L''),
      IsCompositumInternal (b.comp (a'.comp (algebraMap K L))) (algebraMap K E) (algebraMap L'' E'')
        (algebraMap E E'') → ∃ f : E' →+* E'', f.comp ψ = algebraMap E E'' ∧
          IsCompositumInternal (b.comp a') (algebraMap L E') (algebraMap L'' E'') f := by
    intro L₁ _ _ a' L'' E'' _ _ _ _ _ b hc
    have hj : letI := (b.comp a').toAlgebra; FiniteDimensional L L'' := by
      letI := (b.comp a').toAlgebra
      haveI : IsScalarTower ℚ L L'' := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
      exact Module.Finite.of_restrictScalars_finite ℚ L L''
    exact AuxNs4712.aux_lem_4996 (b.comp a') (algebraMap L'' E'') (algebraMap E E'') hC hc hj
  have h_step_7145 : ∀ (P Q : ∀ (L'' : Type) [Field L''] [NumberField L''], Set L'' → Prop),
      (∀ (L'' : Type) [Field L''] [NumberField L''] (s : Set L''), P L'' s → Q L'' s) →
      AuxNs50 L E' (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers_2 L'' (𝓞 L'') (m'.kaehlerAlgHomCoeffDef L'' E''))) →
      AuxNs50 K E (fun L'' E'' _ _ _ _ _ =>
        Q L'' (smoothMultipliers_2 L'' (𝓞 L'') (m.kaehlerAlgHomCoeffDef L'' E''))) := by
    rintro P Q hPQ ⟨L₁, _, _, a', h⟩
    refine ⟨L₁, inferInstance, inferInstance, a'.comp (algebraMap K L), ?_⟩
    intro L'' E'' _ _ _ _ _ b hc
    obtain ⟨f, h_step_29611, hf'⟩ := hdesc L₁ a' L'' E'' b hc
    letI : Algebra E' E'' := f.toAlgebra
    have := h L'' E'' b hf'
    beta_reduce at this
    rw [aux_sym_4336 L'' E'' h_step_29611] at this
    exact hPQ _ _ this
  have aux_sym_10764 : ∀ (P : ∀ (L'' : Type) [Field L''] [NumberField L''], Set L'' → Prop),
      AuxNs50 K E (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers_2 L'' (𝓞 L'') (m.kaehlerAlgHomCoeffDef L'' E''))) →
      AuxNs50 L E' (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers_2 L'' (𝓞 L'') (m'.kaehlerAlgHomCoeffDef L'' E''))) := by
    rintro P ⟨L₁, _, _, a, h⟩
    obtain ⟨L₂, _, _, i, i₁, hi⟩ := AuxNs4712.aux_lem_6477 (K := K) (L := L) a
    refine ⟨L₂, inferInstance, inferInstance, i, ?_⟩
    intro L'' E'' _ _ _ _ _ b hc
    letI : Algebra E E'' := ((algebraMap E' E'').comp ψ).toAlgebra
    have hc' : IsCompositumInternal ((b.comp i₁).comp a) (algebraMap K E) (algebraMap L'' E'')
        (algebraMap E E'') := by
      have := AuxNs4712.of_ring_hom_lem_71 hC hc
      rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc] at this
      exact this
    have := h L'' E'' (b.comp i₁) hc'
    beta_reduce at this ⊢
    rw [← aux_sym_4336 L'' E'' rfl] at this
    exact this
  have aux_sym_8921 : ∀ (L'' : Type) [Field L''] [NumberField L''] (s : Set L'') (H : ℝ),
      auxDef_3860 m' s H ↔ auxDef_3860 m s H := by
    intro L'' _ _ s H
    have h_step_4221 : (∑ t : L →+* ℂ, Real.log (m'.integralRingHomAlgHomDef t).toReal / 2) / finrank ℚ L =
        (∑ t : K →+* ℂ, Real.log (m.integralRingHomAlgHomDef t).toReal / 2) / finrank ℚ K := by
      simp only [hs]
      exact AuxNs4712.finrank_ring_hom_eq_of_number_field_lem_5 fun t => Real.log (m.integralRingHomAlgHomDef t).toReal / 2
    unfold auxDef_3860
    rw [h_step_4221]
  exact ⟨⟨fun h => h_step_7145 (fun _ _ _ s => ∃ c ∈ s, c ≠ 0) (fun _ _ _ s => ∃ c ∈ s, c ≠ 0)
      (fun _ _ _ _ h => h) h, fun h => aux_sym_10764 (fun _ _ _ s => ∃ c ∈ s, c ≠ 0) h⟩,
    fun H h => h_step_7145 (fun _ _ _ s => auxDef_3860 m' s H) (fun _ _ _ s => auxDef_3860 m s H)
      (fun L'' _ _ s h => (aux_sym_8921 L'' s H).1 h) h⟩

end aux_sym_5167.aux_sym_6953.AuxNs4886
