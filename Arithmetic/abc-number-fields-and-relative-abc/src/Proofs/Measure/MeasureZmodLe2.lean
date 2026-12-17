import Proofs.Measure.MeasureZmodExp4

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_384
open aux_sym_4249 aux_sym_4249.AuxNs1028

theorem aux_le_lem_7950 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun ω => A ω ∨ B ω) ≤ aux_sym_297 A + aux_sym_297 B := by
  show aux_sym_7730.real {ω | A ω ∨ B ω} ≤ aux_sym_7730.real {ω | A ω} + aux_sym_7730.real {ω | B ω}
  exact (measureReal_mono (fun ω h => h : {ω | A ω ∨ B ω} ⊆ {ω | A ω} ∪ {ω | B ω})).trans
    (measureReal_union_le _ _)

theorem aux_sym_2714 : zmodDef_196 := by
  intro σ _ _ q _ Z Z' E p π h aux_sym_5944
  refine ⟨h.1, ?_⟩
  refine (AuxNs594.aux_le_lem_3747 (B := fun ω => (∃ α, E α ω ≠ (Z α ω : ZMod q)) ∨ ∃ α,
      Z α ω ≠ Z' α ω)
    fun ω hω => ?_).trans ((aux_le_lem_7950 _ _).trans (add_le_add h.2 aux_sym_5944))
  obtain ⟨α, hα⟩ := hω
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, by rw [hz]; exact hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem aux_sym_5349 : zmodDef_23 := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.aux_sym_352 (aux_sym_1256.Loc.aux_decl_151 hl)).comp
      (fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q))
  exact ⟨h.1.aux_decl_574 g, (aux_sym_1256.aux_eq_lem_7317 g hA).le.trans h.2⟩

theorem aux_sym_10800 : zmodDef_167 := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs aux_sym_5944
  refine ⟨h.1.comp (aux_sym_1256.aux_lem_30302 Φ hs), ?_⟩
  refine (AuxNs594.aux_le_lem_3747 fun ω hω => ?_).trans h.2
  by_contra hcon
  have e : (fun α => E α ω) = fun α => (Z α ω : ZMod q) :=
    funext fun α => by_contra fun aux_sym_8036 => hcon ⟨α, aux_sym_8036⟩
  obtain ⟨β, hβ⟩ := hω
  exact hβ (congrFun ((congrArg Φ e).trans (aux_sym_5944 ω)) β)

theorem aux_lem_9003 : zmodDef_13 := by
  intro σ _ _ q _ Z E p α γ β χ h aux_sym_8036 hu
  have aux_sym_5944 : ∀ ω, AuxNs594.auxDef_6973 α γ (β : ZMod q) (χ : ZMod q) (fun δ => (Z δ ω : ZMod q)) =
      fun δ => (aux_sym_6009 Z α γ β χ δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [AuxNs594.auxDef_6973, aux_sym_6009]
    · simp [AuxNs594.auxDef_6973, aux_sym_6009, Function.update_apply, hδ]
  have H := aux_sym_10800 q Z E p (aux_sym_6009 Z α γ β χ) _ h (AuxNs594.aux_surjective_lem_35 aux_sym_8036 hu _) aux_sym_5944
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => AuxNs594.auxDef_6973 α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ
      simp [AuxNs594.auxDef_6973]
    · simp [AuxNs594.auxDef_6973, Function.update_apply, hδ]
  rw [hE]
  exact H

theorem aux_lem_24170 : zmodDef_70 := by
  intro σ _ _ q _ Z E' p α γ β χ aux_sym_8036 hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have h_step_5859 : IsUnit b' := isUnit_iff_exists_inv.2 ⟨(β : ZMod q), by rw [mul_comm]; exact hb'⟩
  have aux_sym_5944 : ∀ ω, AuxNs594.auxDef_6973 α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (aux_sym_6009 Z α γ β χ δ ω : ZMod q)) =
      fun δ => (Z δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [AuxNs594.auxDef_6973, aux_sym_6009, Function.update_apply, aux_sym_8036.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [AuxNs594.auxDef_6973, aux_sym_6009, Function.update_apply, hδ]
  refine ⟨fun δ ω => AuxNs594.auxDef_6973 α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    aux_sym_10800 q (aux_sym_6009 Z α γ β χ) E' p Z _ h (AuxNs594.aux_surjective_lem_35 aux_sym_8036 h_step_5859 _) aux_sym_5944, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [AuxNs594.auxDef_6973, Function.update_apply, aux_sym_8036.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [AuxNs594.auxDef_6973, Function.update_apply, hδ]

theorem aux_lem_17796 : zmodDef_189 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact aux_sym_10800 q Z E p (Z ∘ e) Φ h hs fun ω => rfl

end aux_sym_5167.E.aux_sym_384
