module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs6057

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {a b c d : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (a α)] [∀ α, NeZero (b α)] [∀ α, NeZero (c α)] [∀ α, NeZero (d α)]

theorem zmod_lem_124 (v : AuxNs269) :
    AuxNs234 (fun p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) => zmodDef_66 p.2 (aux_decl_980 v (lift p.1))) := by
  intro x
  have e : {p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) // zmodDef_66 p.2 (aux_decl_980 v (lift p.1)) = x} ≃
      (∀ α, ZMod (a α)) :=
    { toFun := fun p => p.1.1
      invFun := fun Z => ⟨(Z, fun α => x α - ((aux_decl_980 v (lift Z) α : ℤ) : ZMod (b α))), by
        funext α; simp [zmodDef_66]⟩
      left_inv := by
        rintro ⟨⟨Z, A⟩, hp⟩
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext α
        have h1 := congrFun hp α
        simp only [zmodDef_66] at h1
        simp [← h1]
      right_inv := fun Z => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem of_zmod_lem_128 (v : AuxNs269) (P : aux_sym_1797 → (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)))
    (R : aux_sym_1797 → (∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) (hPR : AuxNs2909 fun o => (P o, R o)) :
    AuxNs2909 fun o => (zmodDef_66 (P o).2 (aux_decl_980 v (lift (P o).1)), zmodDef_66 (R o).2 (aux_decl_980 v (lift (R o).1))) := by
  have hg : ∀ {a' b' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (a' α)] [∀ α, NeZero (b' α)],
      AuxNs234 (fun p : (∀ α, ZMod (a' α)) × (∀ α, ZMod (b' α)) => zmodDef_66 p.2 (aux_decl_980 v (lift p.1))) :=
    fun {a' b'} _ _ => zmod_lem_124 (a := a') (b := b') v
  have aux_sym_8200 : AuxNs234 (fun aux_sym_9366 : ((∀ α, ZMod (a α)) × (∀ α, ZMod (b α))) × ((∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) =>
      (zmodDef_66 aux_sym_9366.1.2 (aux_decl_980 v (lift aux_sym_9366.1.1)), zmodDef_66 aux_sym_9366.2.2 (aux_decl_980 v (lift aux_sym_9366.2.1)))) := by
    rintro ⟨x, y⟩
    have e : {aux_sym_9366 : ((∀ α, ZMod (a α)) × (∀ α, ZMod (b α))) × ((∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) //
        (zmodDef_66 aux_sym_9366.1.2 (aux_decl_980 v (lift aux_sym_9366.1.1)), zmodDef_66 aux_sym_9366.2.2 (aux_decl_980 v (lift aux_sym_9366.2.1))) = (x, y)} ≃
        {p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) // zmodDef_66 p.2 (aux_decl_980 v (lift p.1)) = x} ×
        {p : (∀ α, ZMod (c α)) × (∀ α, ZMod (d α)) // zmodDef_66 p.2 (aux_decl_980 v (lift p.1)) = y} :=
      { toFun := fun aux_sym_9366 => (⟨aux_sym_9366.1.1, congrArg Prod.fst aux_sym_9366.2⟩, ⟨aux_sym_9366.1.2, congrArg Prod.snd aux_sym_9366.2⟩)
        invFun := fun st => ⟨(st.1.1, st.2.1), Prod.ext st.1.2 st.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := hg (a' := a) (b' := b) x
    have h2 := hg (a' := c) (b' := d) y
    simp only [Fintype.card_prod] at h1 h2 ⊢
    rw [Nat.card_congr e, Nat.card_prod, ← h1, ← h2]
    ring
  exact aux_lem_24513 aux_sym_8200 (fun o => (P o, R o)) hPR

end aux_sym_10207.aux_sym_86.AuxNs6057
