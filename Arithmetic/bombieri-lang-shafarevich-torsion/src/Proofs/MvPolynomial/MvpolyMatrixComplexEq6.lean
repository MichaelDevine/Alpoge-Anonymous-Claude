import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyMatrixComplexMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037 aux_sym_4033.aux_sym_7037.aux_sym_10384 aux_sym_8298

theorem aux_sym_5753.aux_decl_21 (K : AuxStruct41) (aux_sym_4658 : complexDef_230) (aux_sym_2417 : mvpolyComplexCoeffDef_10) (pl : matrixComplexDef_20) {Γ : AuxStruct232} {s N T p e : Γ.α → ℕ} {F : ∀ a, aux_sym_6570 (s a) (N a) ℂ}
    {y : ∀ a, Fin (T a) → ℂ} {w : ∀ a, Fin (p a) → ℂ} (hs : aux_sym_4937 Γ s) (hN : aux_sym_4937 Γ N) (hT : aux_sym_4937 Γ T) (hp : aux_sym_4937 Γ p) (he : aux_sym_4937 Γ e)
    (hF : aux_sym_3715 Γ F) (hy : aux_sym_3583 Γ y) (hw : aux_sym_3583 Γ w) : aux_sym_4950 Γ fun a => ∃ g g' : Fin (N a) → Fin (N a) → ℂ,
      Matrix.of g * Matrix.of g' = 1 ∧ (∀ i j, aux_sym_9507 (e a) (y a) (g i j)) ∧
        ∀ α, (aux_sym_6299 g (F a)).coeff α ∈ {t | aux_sym_9507 (e a) (w a) t} := by
  have t := aux_sym_7006 K hN
  refine aux_sym_8863 K t t fun Δ σ μ g hg => aux_sym_8863 K (aux_sym_9633 K μ t :) (aux_sym_9633 K μ t :) fun Θ τ μ' g' hg' => ?_
  have M := aux_decl_406 K μ μ'
  have a1 := aux_lem_3202 K (aux_sym_9633 K M t :) (g := fun b => Matrix.of (g (τ b))) (g' := fun b => Matrix.of (g' b)) (aux_sym_1632 K μ' hg :) hg'
  have aux_sym_5944 : aux_sym_1601 Δ fun b => {t | aux_sym_9507 (e (σ b)) (w (σ b)) t} := aux_sym_10749 K (Z := fun b => {t | aux_sym_9507 (e (σ b)) (w (σ b)) t})
    fun Ξ ρ μ'' c hc => ((aux_sym_4658 Ξ _ (aux_sym_9633 K (aux_decl_406 K μ μ'' :) (aux_sym_7006 K hp) :) _ _ c (aux_sym_4826 K (aux_decl_406 K μ μ'' :) he :) (aux_sym_1632 K (aux_decl_406 K μ μ'' :) hw :) hc).2.2 :)
  have a3 := ((aux_sym_2417.1 Δ _ (aux_sym_9633 K μ (aux_sym_10172 K (aux_sym_7006 K (aux_lem_11114 K hs (aux_sym_2745 1))) t) :)).2 _ _ _ aux_sym_5944
    (((pl Δ _ _ (aux_sym_4826 K μ hs :) (aux_sym_4826 K μ hN :)).2 _ (aux_sym_5409 K μ hF :)).1 g hg).1 (aux_sym_4826 K μ he :)).1
  have a2 : aux_sym_4950 Δ fun b => ∀ i j, aux_sym_9507 (e (σ b)) (y (σ b)) (g b i j) := by
    refine aux_sym_5436 K (aux_sym_9633 K μ t :) fun Ξ ρ m i hi => aux_sym_5436 K (aux_sym_9633 K (aux_decl_406 K μ m :) t :) fun Ψ π m' j hj => ?_
    have M' := aux_decl_406 K (aux_decl_406 K μ m :) m'
    exact ((aux_sym_4658 Ψ _ (aux_sym_9633 K M' (aux_sym_7006 K hT) :) _ _ _ (aux_sym_4826 K M' he :) (aux_sym_1632 K M' hy :) (e2 K (aux_decl_406 K m m' :) hg (aux_sym_2382 K m' hi :) hj :)).2.2 :)
  exact (aux_sym_5420 K a1 (aux_sym_6514 K μ' (aux_sym_5420 K a2 a3) :) :)

theorem aux_lem_6021 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → matrixComplexDef_20 → complexDef_391 :=
  fun f aux_sym_2417 _ pl Γ _ _ hs hN _ _ _ _ _ hT hk hG hy _ _ _ hp hw =>
    (aux_sym_5753.aux_decl_21 f.toAuxStruct41 f.fld_1182 aux_sym_2417 pl hs hN hT hp hk ((pl Γ _ _ hs hN).1 _ hG) hy hw :)

end aux_sym_7646.E
