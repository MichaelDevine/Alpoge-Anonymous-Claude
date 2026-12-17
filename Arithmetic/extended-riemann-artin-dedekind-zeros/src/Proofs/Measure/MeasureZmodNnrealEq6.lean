module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureNnrealFinsetEq2
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3428

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem zmod_eq_lem_133 {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] (F : ∀ s, AuxStruct302 w (ZMod (Q s)))
    (X : aux_sym_1797 → ∀ s, ZMod (Q s)) (hX : AuxNs2909 X) :
    (AuxStruct302.box (AuxStruct302.aux_decl_151 fun i => F (Sum.inl i)) (AuxStruct302.aux_decl_151 fun i => F (Sum.inr i))).Y
        (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (X o)) = (AuxStruct302.aux_decl_151 F).Y X := by
  have hZ' := (aux_iff_lem_1763 (E := fun s o => X o s)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) hZ'.2
    (x := fun s => (F s).Y fun o => X o s)
    (fun s => ⟨aux_lem_25551 w.A.prod ((F s).mean _ (hZ'.1 s)), (F s).fix _ (hZ'.1 s)⟩)
  have hsplit := finset_eq_lem_92 hK hmem
  have hL : (AuxStruct302.box (AuxStruct302.aux_decl_151 fun i => F (Sum.inl i)) (AuxStruct302.aux_decl_151 fun i => F (Sum.inr i))).Y
        (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (X o)) =
      aux_sym_4518 Finset.univ (fun i => (F (Sum.inl i)).Y fun o => X o (Sum.inl i)) ⊞₂
        aux_sym_4518 Finset.univ (fun i => (F (Sum.inr i)).Y fun o => X o (Sum.inr i)) := rfl
  have hR : (AuxStruct302.aux_decl_151 F).Y X = aux_sym_4518 Finset.univ (fun s => (F s).Y fun o => X o s) := rfl
  rw [hL, hR, hsplit]

theorem zmod_lem_68 {Q q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] [∀ s, NeZero (q s)] :
    AuxNs234 (fun z : (∀ s, ZMod (Q s)) × (∀ s, ZMod (q s)) => zmodDef_292 z.1 z.2) := by
  intro c
  have e : {z : (∀ s, ZMod (Q s)) × (∀ s, ZMod (q s)) // zmodDef_292 z.1 z.2 = c} ≃ (∀ s, ZMod (q s)) :=
    { toFun := fun z => z.1.2
      invFun := fun b => ⟨(fun s => c s - ((b s).val : ZMod (Q s)), b), by
        funext s; simp [zmodDef_292]⟩
      left_inv := by
        rintro ⟨⟨W, b⟩, h⟩
        subst h
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext s; simp [zmodDef_292]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

instance h_step_23887 {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (s : σ ⊕ σ) :
    NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

theorem zmod_lem_40 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)]
    (F : ∀ s, AuxStruct302 w (ZMod (Q s))) (y : AuxStruct302 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) {δ : ℝ}
    (h : Le (fun (b : (∀ α, ZMod (Q (Sum.inl α))) × (∀ α, ZMod (Q (Sum.inr α))))
        (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (zmodDef_292 b.1 d.1, zmodDef_292 b.2 d.2))
      (AuxStruct302.box (AuxStruct302.aux_decl_151 fun α => F (Sum.inl α)) (AuxStruct302.aux_decl_151 fun α => F (Sum.inr α))) y δ) :
    Le zmodDef_292 (AuxStruct302.aux_decl_151 F)
      (aux_sym_254 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (aux_sym_1256.aux_lem_18682 _) y) δ := by
  obtain ⟨-, hle⟩ := h
  refine ⟨fun d => ?_, fun A X h_step_34477 => ?_⟩
  · have e : (fun a : (∀ s, ZMod (Q s)) => zmodDef_292 a d) =
        ⇑(Equiv.addRight (fun s => ((d s).val : ZMod (Q s)))) := by
      funext a; rfl
    exact e ▸ Equiv.bijective _
  · have hU : AuxNs2909 (fun o => ((Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (A o),
        (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o))) :=
      aux_lem_24513 (AuxNs207.aux_lem_18682 (Equiv.prodCongr (Equiv.sumPiEquivProdPi fun s => ZMod (Q s))
        (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)))) _ h_step_34477
    have key := hle (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (A o))
      (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o)) hU
    have hA : AuxNs2909 A := aux_lem_24513 AuxNs207.aux_lem_22755 _ h_step_34477
    have hA' : AuxNs2909 (fun o => zmodDef_292 (A o) (X o)) :=
      aux_lem_24513 (zmod_lem_68 (Q := Q) (q := Sum.elim q q')) _ h_step_34477
    rw [← zmod_eq_lem_133 F A hA, ← zmod_eq_lem_133 F (fun o => zmodDef_292 (A o) (X o)) hA']
    exact key

end aux_sym_10207.AuxNs3428
