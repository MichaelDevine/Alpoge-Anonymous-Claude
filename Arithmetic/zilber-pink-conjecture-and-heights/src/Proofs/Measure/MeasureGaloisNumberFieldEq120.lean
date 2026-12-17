module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_21050 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → aux_sym_1797 → aux_sym_8728 w.D ω} (hG : AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W) :
    ∃ (k : auxDef_4947) (aux_sym_6369 aux_sym_7144 : aux_sym_788), (∀ γ, aux_decl_574 k (X γ) = auxDef_5517 w X pos W γ) ∧ (∀ α, aux_decl_574 k (W α) = W α) ∧
      aux_sym_6369.Is (fun o α => X (pos α) o) ∧ aux_sym_7144.Is (fun o α => W α o) ∧ aux_sym_7144.auxDef_7216 (fun o γ => X γ o) ∧
      aux_sym_6369.auxDef_7216 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) := by
  classical
  obtain ⟨h_step_15480, h_step_22887, h_step_16836⟩ := aux_sym_3104.mp hG.fld_1969
  let e : (κ → aux_sym_8728 w.D ω) → (∀ γ, aux_sym_8728 w.D (aux_sym_4014 γ)) ≃ (∀ γ, aux_sym_8728 w.D (aux_sym_4014 γ)) := fun z =>
    Equiv.piCongrRight fun γ =>
      if h : ∃ α, pos α = γ then Equiv.addRight (zmodDef_268 (w.aux_decl_33 1) (aux_sym_4014 γ) (aux_sym_1850 (w.aux_decl_33 1) (z h.choose)))
      else Equiv.refl _
  obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := aux_lem_23983 hG.aux_sym_3607 h_step_16836 e
  have h_step_723 : ∀ γ, aux_decl_574 k (X γ) = auxDef_5517 w X pos W γ := by
    intro γ
    funext o
    have h1 : aux_decl_574 k (X γ) o = e (fun α => W α o) (fun γ => X γ o) γ := congrFun (congrFun aux_sym_6640 o) γ
    rw [h1]
    by_cases h : ∃ α, pos α = γ
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_pos h]
      unfold auxDef_5517
      rw [dif_pos h]
      rfl
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_neg h]
      unfold auxDef_5517
      rw [dif_neg h]
      rfl
  have h_step_4176 : ∀ α, aux_decl_574 k (W α) = W α := fun α => funext fun o => congrFun (congrFun aux_sym_969 o) α
  let sp : ((∀ γ, aux_sym_8728 w.D (aux_sym_4014 γ)) × (κ → aux_sym_8728 w.D ω)) ≃
      ((∀ α, aux_sym_8728 w.D (aux_sym_4014 (pos α))) × ((∀ γ : {γ // γ ∉ Set.range pos}, aux_sym_8728 w.D (aux_sym_4014 γ.1)) ×
        (κ → aux_sym_8728 w.D ω))) :=
    ((Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range pos) (fun γ => aux_sym_8728 w.D (aux_sym_4014 γ))).prodCongr
      (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.piCongrLeft' (fun γ : Set.range pos => aux_sym_8728 w.D (aux_sym_4014 γ.1))
          (Equiv.ofInjective pos hG.inj).symm).prodCongr (Equiv.refl _)))
  have hu : AuxNs2909 (aux_sym_352 (fun o α => X (pos α) o)
      (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) :=
    aux_sym_1069.aux_lem_17925 hG.fld_1969 sp
  obtain ⟨h_step_36518, -, h_step_50880⟩ := aux_sym_3104.mp hu
  obtain ⟨aux_sym_6369, hBX, h_step_34770⟩ := AuxNs2909.aux_lem_17258 h_step_36518 h_step_50880
  obtain ⟨aux_sym_7144, h_step_41714, h_step_4033⟩ := AuxNs2909.aux_lem_17258 h_step_22887 h_step_16836.symm
  exact ⟨k, aux_sym_6369, aux_sym_7144, h_step_723, h_step_4176, hBX, h_step_41714, h_step_4033, h_step_34770⟩

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830
