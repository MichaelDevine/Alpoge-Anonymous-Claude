import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyMatrixComplexMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037.aux_sym_10384
namespace aux_sym_8298

variable (K : AuxStruct41) (aux_sym_2417 : mvpolyComplexCoeffDef_10) (pf : mvpolyMatrixDetDef_26) (pl : matrixComplexDef_20) {Γ : AuxStruct232} {s N c e : Γ.α → ℕ} {Z : Γ.α → Set ℂ}
  {F : ∀ a, aux_sym_6570 (s a) (N a) ℂ} {z : ∀ a, Fin (e a) → aux_sym_384 (s a) (N a) → ℂ} {m : ∀ a, Fin (N a) × Fin (N a) → Fin (e a) → ℂ}
  (hs : aux_sym_4937 Γ s) (hN : aux_sym_4937 Γ N) (he : aux_sym_4937 Γ e)
include K hs hN

theorem aux_sym_3895 : aux_sym_6522 Γ fun a => aux_sym_384 (s a) (N a) := aux_sym_10172 K (aux_sym_7006 K (aux_lem_11114 K hs (aux_sym_2745 1))) (aux_sym_7006 K hN)

include he

theorem aux_sym_62 (aux_sym_5944 : aux_sym_1601 Γ Z) (hz : aux_sym_3583 Γ fun a (u : Fin (e a) × aux_sym_384 (s a) (N a)) => z a u.1 u.2)
    (hm : aux_sym_3583 Γ fun a (u : (Fin (N a) × Fin (N a)) × Fin (e a)) => m a u.1 u.2) :
    aux_sym_4950 Γ fun a => ∀ t, (∀ q, z a t q ∈ Z a) ∧ ∀ u, m a u t ∈ Z a := by
  refine aux_sym_5436 K (aux_sym_7006 K he) fun Δ σ μ t ht => aux_sym_5420 K (aux_sym_5436 K (aux_sym_9633 K μ (aux_sym_3895 K hs hN) :) fun Θ τ μ' q hq => ?_)
    (aux_sym_5436 K (aux_sym_9633 K μ (aux_sym_10172 K (aux_sym_7006 K hN) (aux_sym_7006 K hN)) :) fun Θ τ μ' u hu => ?_)
  · exact (aux_sym_7331 K (aux_decl_406 K μ μ' :) aux_sym_5944 (e2 K (aux_decl_406 K μ μ' :) hz (aux_sym_2382 K μ' ht :) hq :) :)
  · exact (aux_sym_7331 K (aux_decl_406 K μ μ' :) aux_sym_5944 (e2 K (aux_decl_406 K μ μ' :) hm hu (aux_sym_2382 K μ' ht :) :) :)

include pf pl

theorem aux_sym_105 (hF : aux_sym_3715 Γ F) (hz : aux_sym_3583 Γ fun a (u : Fin (e a) × aux_sym_384 (s a) (N a)) => z a u.1 u.2)
    (hm : aux_sym_3583 Γ fun a (u : (Fin (N a) × Fin (N a)) × Fin (e a)) => m a u.1 u.2) :
    aux_sym_4950 Γ fun a => ∀ (Y : Fin (N a) → Fin (N a) → ℂ) u, ∑ t, m a u t * eval (z a t) (mvpolyMatrixSumDef_6 Y (F a)) = Y u.1 u.2 := by
  refine aux_decl_43 K (aux_sym_7006 K hN) (aux_sym_7006 K hN) fun Δ σ μ Y hY => aux_sym_5436 K (aux_sym_9633 K μ (aux_sym_10172 K (aux_sym_7006 K hN) (aux_sym_7006 K hN)) :) fun Θ τ μ' u hu => ?_
  have hA := (((pl Δ _ _ (aux_sym_4826 K μ hs :) (aux_sym_4826 K μ hN :)).2 _ (aux_sym_5409 K μ hF :)).1 Y hY).2
  have M := aux_decl_406 K μ μ'
  refine eq K (aux_decl_436 K (aux_sym_9633 K M (aux_sym_7006 K he) :) fun Ξ ρ μ'' t ht => ?_) (aux_sym_2443 K μ' hY hu :)
  have M' := aux_decl_406 K M μ''
  have hA' := aux_sym_5409 K (aux_decl_406 K μ' μ'' :) hA
  exact (aux_sym_255 K (e2 K M' hm (aux_sym_2382 K μ'' hu :) ht :)
    (((pf.1 Ξ _ (aux_sym_9633 K M' (aux_sym_3895 K hs hN) :)).2.2.1 _ _ hA' hA').2.2.2.2 _ (row K M' hz ht :)) :)

include aux_sym_2417

theorem aux_sym_162 (hc : aux_sym_4937 Γ c) (aux_sym_5944 : aux_sym_1601 Γ Z) (hF : aux_sym_3715 Γ F) (hz : aux_sym_3583 Γ fun a (u : Fin (e a) × aux_sym_384 (s a) (N a)) => z a u.1 u.2)
    {l : ∀ a, Fin (N a)} (hl : AuxStruct54 Γ l) :
    aux_sym_4950 Γ fun a => auxDef_76 (Z a) (e a) (aux_sym_10420 (c a) fun t => aux_sym_2944 (F a) (z a t)) (X (l a) ^ e a) := by
  have hG : aux_sym_8188 Γ fun a t => aux_sym_2944 (F a) (z a t) := aux_sym_8905 K (G := fun a t => aux_sym_2944 (F a) (z a t)) fun Δ σ μ t ht =>
    (((pl Δ _ _ (aux_sym_4826 K μ hs :) (aux_sym_4826 K μ hN :)).2 _ (aux_sym_5409 K μ hF :)).2.1 _ (row K μ hz ht :) :)
  have hX := (pf.1 Γ _ (aux_sym_7006 K hN)).1 l hl
  exact (aux_sym_2417.2.1 Γ _ (aux_sym_6838 K (aux_sym_7006 K he) (aux_sym_10172 K (aux_sym_4196 K (aux_sym_7006 K he) hc) (aux_sym_4196 K (aux_sym_7006 K hN) hc))) N _ hN
    ((pf.2 Γ _ (aux_sym_7006 K he) N _ hN hG).2 c hc) Z e _ aux_sym_5944 he (((pf.1 Γ _ (aux_sym_7006 K hN)).2.2.1 _ _ hX hX).2.2.2.1 e he) :)

theorem aux_decl_173 (hc : aux_sym_4937 Γ c) (aux_sym_5944 : aux_sym_1601 Γ Z) (hF : aux_sym_3715 Γ F) : aux_sym_4950 Γ fun a => matrixCoeffEvalDef (Z a) (c a) (e a) (F a) := by
  unfold matrixCoeffEvalDef
  refine aux_sym_5420 K ((aux_sym_2417.1 Γ _ (aux_sym_3895 K hs hN)).2 Z F e aux_sym_5944 hF he).1 (aux_sym_8863 K (aux_sym_3895 K hs hN) (aux_sym_7006 K he) fun Δ σ μ z hz =>
    aux_sym_8863 K (aux_sym_9633 K μ (aux_sym_7006 K he) :) (aux_sym_9633 K μ (aux_sym_10172 K (aux_sym_7006 K hN) (aux_sym_7006 K hN)) :) fun Θ τ μ' m hm => ?_)
  have M := aux_decl_406 K μ μ'
  have hz' := aux_sym_1632 K μ' hz
  have a1 := aux_sym_62 K (z := fun b => z (τ b)) (Z := fun b => Z (σ (τ b))) (aux_sym_4826 K M hs :) (aux_sym_4826 K M hN :) (aux_sym_4826 K M he :) (pS K M aux_sym_5944 :) hz' hm
  have a2 := aux_sym_105 K pf pl (z := fun b => z (τ b)) (aux_sym_4826 K M hs :) (aux_sym_4826 K M hN :) (aux_sym_4826 K M he :) (aux_sym_5409 K M hF :) hz' hm
  refine aux_sym_5420 K a1 (aux_sym_5420 K a2 (aux_sym_5436 K (aux_sym_9633 K M (aux_sym_7006 K hN) :) fun Ξ ρ μ'' l hl => ?_))
  have M' := aux_decl_406 K M μ''
  exact (aux_sym_162 K aux_sym_2417 pf pl (z := fun b => z (τ (ρ b))) (Z := fun b => Z (σ (τ (ρ b)))) (aux_sym_4826 K M' hs :) (aux_sym_4826 K M' hN :) (aux_sym_4826 K M' he :)
    (aux_sym_4826 K M' hc :) (pS K M' aux_sym_5944 :) (aux_sym_5409 K M' hF :) (aux_sym_1632 K μ'' hz' :) hl :)

end aux_sym_8298

theorem aux_lem_25250 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → matrixComplexDef_20 → auxDef_14254 :=
  fun f aux_sym_2417 pf pl Γ _ _ hs hN _ _ _ _ he hT hk hG hy _ =>
    (aux_sym_8298.aux_decl_173 f.toAuxStruct41 aux_sym_2417 pf pl hs hN he hk ((aux_sym_2417.1 Γ _ (aux_sym_7006 f.toAuxStruct41 hT)).1 _ hy) ((pl Γ _ _ hs hN).1 _ hG) :)

end aux_sym_7646.E
