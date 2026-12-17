module

public import Proofs.Measure.MeasureZmodLog4
public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Topology.ZmodFilterDist4
public import Proofs.Finset.NnrealFinsetProdEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1388.ZmodNnrealNs5

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

def zmodDef_237 (N : ℕ) (τ : Type) (q : ℕ) : (∀ _k : τ × Fin N, ZMod q) ≃ (Box fun _ : Fin N × τ => q) where
  toFun X p := X (p.2, p.1)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

def zmodDef_175 {w : AuxNs1686} (N : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q]
    (y : AuxStruct302 w (Box fun _ : τ => q)) : AuxStruct302 w (∀ _k : τ × Fin N, ZMod q) :=
  AuxNs207.aux_sym_254 (zmodDef_237 N τ q) (AuxNs207.aux_lem_18682 (zmodDef_237 N τ q)) (auxDef_7160 N y)

theorem of_nnreal_lem_338 {w : AuxNs1686} {sc : AuxStruct286} {N : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q]
    {p : τ → ℕ → ℝ → ℝ≥0} {y : AuxStruct302 w (Box fun _ : Fin N × τ => q)} {lo U δ : ℝ}
    (h : aux_sym_7357.AuxNs6750 sc (fun k : Fin N × τ => p k.2) y lo U δ) :
    aux_sym_7357.AuxNs6750 sc (fun k : τ × Fin N => p k.1) (AuxNs207.aux_sym_254 (zmodDef_237 N τ q) (AuxNs207.aux_lem_18682 _) y) lo U δ := by
  intro Q _ hQ h_step_42729 J
  have hi := h (fun k : Fin N × τ => Q (k.2, k.1)) (fun k => hQ (k.2, k.1)) (fun k => h_step_42729 (k.2, k.1))
    (fun k => J (k.2, k.1))
  have hcard : (Fintype.card (Fin N × τ) : ℝ) = Fintype.card (τ × Fin N) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
  rw [hcard] at hi
  let f : (∀ k : τ × Fin N, ZMod (Q k)) ≃ (∀ k : Fin N × τ, ZMod (Q (k.2, k.1))) :=
    { toFun := fun a k => a (k.2, k.1)
      invFun := fun b k => b (k.2, k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hl := ZmodFilterNs4.aux_lem_5657 (act := zmodDef_292) (act' := zmodDef_292) f (zmodDef_237 N τ q) (fun _ _ => rfl) hi
  refine ZmodFilterNs4.aux_lem_15319 (fun A hA => ?_) hl
  exact NnrealFinsetNs2.aux_eq_lem_1052 (Equiv.prodComm τ (Fin N)) (fun k => (J k).toAuxStruct96.toAuxStruct302) A hA

end aux_sym_10207.AuxNs259.AuxNs1388.ZmodNnrealNs5
