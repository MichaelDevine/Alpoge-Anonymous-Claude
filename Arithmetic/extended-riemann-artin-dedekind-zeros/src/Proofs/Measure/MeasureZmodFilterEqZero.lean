module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureLinIndepZmodEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs38

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem zmod_log_eq_zero_lem (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : aux_sym_1797 → aux_sym_8954 𝓔 N) (D : aux_sym_1797 → (AuxStruct196 κ m → ZMod N₁)) (B' : aux_sym_1797 → aux_sym_2880 (κ := κ) Q),
      AuxNs2909 (fun o => (X₀ o, D o, B' o)) →
      ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y fun o => zmodFinsetDef_5 (X₀ o) (D o)).aux_sym_181 = 0 ∧ AuxNs3846 ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y fun o => zmodFinsetDef_5 (X₀ o) (D o)) ∧ aux_sym_34 (aux_sym_352 X₀ D) ((aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y fun o => zmodFinsetDef_5 (X₀ o) (D o)) ∧
      ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y
            (fun o => zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (zmodFinsetDef_12 1 (B' o) (X₀ o)) (D o))).aux_sym_181 = 0 ∧
      aux_sym_34 (aux_sym_352 (fun o => zmodFinsetDef_12 1 (B' o) (X₀ o)) D) ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y
            (fun o => zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (zmodFinsetDef_12 1 (B' o) (X₀ o)) (D o))) := by
  refine ⟨0, 0, ?_⟩
  intro w sc g _ ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 _ 𝓔 _ aux_sym_2776 _ _ Q _ _ _ J N₁ _ _ _ X₀ D B' hU
  have hU' : AuxNs2909 (aux_sym_352 B' (aux_sym_352 X₀ D)) := by
    let e : aux_sym_8954 𝓔 N × ((AuxStruct196 κ m → ZMod N₁) × aux_sym_2880 (κ := κ) Q) ≃ aux_sym_2880 (κ := κ) Q × (aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod N₁)) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun p => (p.2.1, p.2.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact AuxNs207.aux_lem_24513 (aux_lem_11283 e.bijective) _ hU
  obtain ⟨-, hXD, -⟩ := (aux_sym_3104).1 hU'
  have hf : Function.Bijective (fun p : aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod N₁) => (zmodFinsetDef_5 p.1 p.2, p.2)) := by
    constructor
    · rintro ⟨x, d⟩ ⟨x', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have h2 : x.2 = x'.2 := by
        funext α
        have h3 := congrFun (congrArg Prod.snd h1) α
        simp only [zmodFinsetDef_5, zmodDef_292] at h3
        exact add_right_cancel h3
      have h_step_51736 : (zmodFinsetDef_5 x d).1 = (zmodFinsetDef_5 x' d).1 := congrArg Prod.fst h1
      have h0 : x.1 = x'.1 := h_step_51736
      exact Prod.ext (Prod.ext h0 h2) rfl
    · rintro ⟨z, d⟩
      refine ⟨((z.1, fun α => z.2 α - (((d α).val : ℕ) : ZMod N)), d), ?_⟩
      refine Prod.ext (Prod.ext rfl (funext fun α => ?_)) rfl
      simp only [zmodFinsetDef_5, zmodDef_292]
      exact sub_add_cancel _ _
  have h_step_45997 : AuxNs2909 (fun o => zmodFinsetDef_5 (X₀ o) (D o)) :=
    aux_sym_1069.aux_sym_9113 (E := (fun o => zmodFinsetDef_5 (X₀ o) (D o))) (E' := D)
      (AuxNs2909.comp hXD (aux_lem_11283 hf))
  let B'' : aux_sym_1797 → aux_sym_2880 (κ := κ) Q := fun o => zmodFinsetDef_12 1 (B' o) (X₀ o)
  have hV : AuxNs2909 (aux_sym_352 B'' (aux_sym_352 X₀ D)) := by
    have h := AuxNs2909.aux_lem_5600 hU' (fun p : aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod N₁) =>
      (fun α => (((1 : ℤ) * finsetDef_400 𝓔 N p.1 α : ℤ) : ZMod (Q α.2)) : aux_sym_2880 (κ := κ) Q))
    exact h
  obtain ⟨h_step_18922, h_step_40462, h_step_7789⟩ := (aux_sym_3104).1 hV
  obtain ⟨-, h_step_32482, -⟩ := (aux_sym_3104).1 h_step_40462
  have h_step_32438 : Indep B'' D := h_step_7789.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h; exact h.2)
  have h_step_29481 : AuxNs2909 (aux_sym_352 B'' D) := (aux_sym_3104).2 ⟨h_step_18922, h_step_32482, h_step_32438⟩
  let F : ∀ α : AuxStruct196 κ m, AuxStruct302 w (ZMod (Q α.2)) := fun α => (J α).toAuxStruct96.toAuxStruct302
  let aux_sym_4576 : aux_sym_1797 → aux_sym_2880 (κ := κ) Q := fun o => zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (B'' o) (D o)
  have h_step_44201 : AuxNs2909 aux_sym_4576 := by
    have h := AuxNs2909.aux_lem_5600 h_step_29481 (fun d : AuxStruct196 κ m → ZMod N₁ =>
      (fun α => (((d α).val : ℕ) : ZMod (Q α.2)) : aux_sym_2880 (κ := κ) Q))
    exact ((aux_sym_3104).1 h).1
  refine ⟨(aux_sym_5996 (N := N) 𝓔 F).mean _ h_step_45997, aux_lem_17726 ((aux_sym_5996 (N := N) 𝓔 F).mean _ h_step_45997),
    aux_sym_34.mono ((aux_sym_5996 (N := N) 𝓔 F).fix _ h_step_45997) ?_, (AuxStruct302.aux_decl_151 F).mean aux_sym_4576 h_step_44201, aux_sym_34.mono ((AuxStruct302.aux_decl_151 F).fix aux_sym_4576 h_step_44201) ?_⟩
  · intro ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h
    show zmodFinsetDef_5 (X₀ ω) (D ω) = zmodFinsetDef_5 (X₀ ω') (D ω')
    rw [h.1, h.2]
  · intro ω ω' h
    have h_step_48525 : (aux_sym_352 B'' D ω).1 = (aux_sym_352 B'' D ω').1 := congrArg Prod.fst h
    have h2' : (aux_sym_352 B'' D ω).2 = (aux_sym_352 B'' D ω').2 := congrArg Prod.snd h
    have h1 : B'' ω = B'' ω' := h_step_48525
    have h2 : D ω = D ω' := h2'
    show zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (B'' ω) (D ω) =
      zmodDef_292 (Q := fun α : AuxStruct196 κ m => Q α.2) (q := fun _ => N₁) (B'' ω') (D ω')
    rw [h1, h2]

end aux_sym_10207.Filter.MeasureZmodNs38
