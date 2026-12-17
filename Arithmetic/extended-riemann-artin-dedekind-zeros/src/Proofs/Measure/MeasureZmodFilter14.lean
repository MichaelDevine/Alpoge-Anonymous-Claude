module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs79

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem aux_decl_459 {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (X₀ : aux_sym_1797 → aux_sym_8954 𝓔 N) (D : aux_sym_1797 → (AuxStruct196 κ m → ZMod N₁)) (B' : aux_sym_1797 → aux_sym_2880 (κ := κ) Q)
    (h : AuxNs2909 (fun o => (X₀ o, D o, B' o))) :
    AuxNs2909 (aux_sym_352 B' (fun o => zmodFinsetDef_5 (X₀ o) (D o))) ∧
    Loc X₀ ∧ Loc D ∧ Loc B' ∧ Loc (fun o => zmodFinsetDef_12 1 (B' o) (X₀ o)) ∧
    Indep (aux_sym_352 X₀ D) B' ∧ Indep X₀ (aux_sym_352 (fun o => zmodFinsetDef_12 1 (B' o) (X₀ o)) D) ∧
    auxDef_10189 (aux_sym_352 (fun o => zmodFinsetDef_12 1 (B' o) (X₀ o)) X₀) (aux_sym_352 B' X₀) ∧
    auxDef_10189 (aux_sym_352 B' X₀) (aux_sym_352 (fun o => zmodFinsetDef_12 1 (B' o) (X₀ o)) X₀) := by
  classical
  have hL : Loc (fun o => (X₀ o, D o, B' o)) := h.1
  have h_step_14939 : ∀ (b : aux_sym_2880 (κ := κ) Q) (x : aux_sym_8954 𝓔 N), zmodFinsetDef_12 (-1) (zmodFinsetDef_12 1 b x) x = b := by
    intro b x
    funext α
    simp only [zmodFinsetDef_12]
    push_cast
    ring
  have h_step_17912 : ∀ (b : aux_sym_2880 (κ := κ) Q) (x : aux_sym_8954 𝓔 N), zmodFinsetDef_12 1 (zmodFinsetDef_12 (-1) b x) x = b := by
    intro b x
    funext α
    simp only [zmodFinsetDef_12]
    push_cast
    ring
  let e₁ : aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod N₁) × aux_sym_2880 (κ := κ) Q ≃
      (aux_sym_2880 (κ := κ) Q × aux_sym_8954 𝓔 N) × (AuxStruct196 κ m → ZMod N₁) :=
    { toFun := fun p => ((p.2.2, zmodFinsetDef_5 p.1 p.2.1), p.2.1)
      invFun := fun q => ((q.1.2.1, fun α => q.1.2.2 α - ((q.2 α).val : ZMod N)), q.2, q.1.1)
      left_inv := by
        rintro ⟨⟨e, r⟩, d, b⟩
        show ((e, fun α => r α + ((d α).val : ZMod N) - ((d α).val : ZMod N)), d, b) = ((e, r), d, b)
        simp only [add_sub_cancel_right]
      right_inv := by
        rintro ⟨⟨b, ⟨e, r⟩⟩, d⟩
        show ((b, (e, fun α => r α - ((d α).val : ZMod N) + ((d α).val : ZMod N))), d) = ((b, (e, r)), d)
        simp only [sub_add_cancel] }
  have h1 : AuxNs2909 (aux_sym_352 (aux_sym_352 B' (fun o => zmodFinsetDef_5 (X₀ o) (D o))) D) := aux_lem_17925 h e₁
  let e₂ : aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod N₁) × aux_sym_2880 (κ := κ) Q ≃
      aux_sym_8954 𝓔 N × aux_sym_2880 (κ := κ) Q × (AuxStruct196 κ m → ZMod N₁) :=
    { toFun := fun p => (p.1, zmodFinsetDef_12 1 p.2.2 p.1, p.2.1)
      invFun := fun q => (q.1, q.2.2, zmodFinsetDef_12 (-1) q.2.1 q.1)
      left_inv := by
        rintro ⟨x, d, b⟩
        show (x, d, zmodFinsetDef_12 (-1) (zmodFinsetDef_12 1 b x) x) = (x, d, b)
        rw [h_step_14939]
      right_inv := by
        rintro ⟨x, c, d⟩
        show (x, zmodFinsetDef_12 1 (zmodFinsetDef_12 (-1) c x) x, d) = (x, c, d)
        rw [h_step_17912] }
  have h2 : AuxNs2909 (aux_sym_352 X₀ (aux_sym_352 (fun o => zmodFinsetDef_12 1 (B' o) (X₀ o)) D)) := aux_lem_17925 h e₂
  have h3 : AuxNs2909 (aux_sym_352 (aux_sym_352 X₀ D) B') := aux_lem_17925 h (Equiv.prodAssoc _ _ _).symm
  refine ⟨aux_sym_9113 h1, Loc.aux_decl_1006 hL (fun _ _ hh => congrArg Prod.fst hh),
    Loc.aux_decl_1006 hL (fun _ _ hh => congrArg (fun p => p.2.1) hh),
    Loc.aux_decl_1006 hL (fun _ _ hh => congrArg (fun p => p.2.2) hh),
    Loc.aux_decl_1006 hL (fun _ _ hh => congrArg (fun p => zmodFinsetDef_12 1 p.2.2 p.1) hh),
    (aux_sym_3104.1 h3).2.2, (aux_sym_3104.1 h2).2.2, ?_, ?_⟩
  · intro ω ω' hh
    simp only [aux_sym_352, Prod.mk.injEq] at hh ⊢
    exact ⟨by rw [hh.1, hh.2], hh.2⟩
  · intro ω ω' hh
    simp only [aux_sym_352, Prod.mk.injEq] at hh ⊢
    refine ⟨?_, hh.2⟩
    rw [← h_step_14939 (B' ω) (X₀ ω), hh.1, hh.2, h_step_14939]

end aux_sym_10207.Filter.MeasureZmodNs79
