import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldAlgHom2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix30
import Proofs.General.AuxLeLemmas90
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs3504.W
open IntermediateField GT Set aux_sym_9017 aux_sym_9017.AuxNs4671
open AuxNs5946 (aux_sym_7787)

theorem top (aux_sym_7649 : aux_sym_9017.auxDef_12162) (sub : aux_sym_9017.auxDef_6731) (aux_sym_9054 : aux_sym_9017.AuxNs5791) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (aux_sym_8860 : aux_sym_9017.auxDef_14185) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (aux_sym_5256 : aux_sym_9017.auxDef_2537) : AuxNs2186.W.auxDef_6280 := by
  rintro ⟨f, fb, hf⟩
  obtain ⟨M, M0, aux_sym_7035⟩ : ∃ M : ℕ → ℕ, M 0 = 1 ∧ ∀ n, M (n + 1) = f n (M n) * M n :=
    ⟨fun n => Nat.rec 1 (fun n p => f n p * p) n, rfl, fun _ => rfl⟩
  have up : ∀ d m j, 0 < j → AuxNs2186.aux_sym_10576 d m → AuxNs2186.aux_sym_10576 d (j * m) := fun d m j aux_sym_3336 h k K _ _ _ _ _ fg aux_sym_3431 t gt => by
    have l := h k K fg aux_sym_3431 t gt
    obtain ⟨σ, _, _, z, D, aux_sym_4243, -⟩ := id l
    exact ((aux_sym_8551 k K aux_sym_4243.fg σ z D aux_sym_4243 m).2.2.2.2.1 l).1 j aux_sym_3336
  have hM : ∀ n, 0 < M n ∧ ∀ d < n, AuxNs2186.aux_sym_10576 d (M n) := fun n => by
    induction n with
    | zero => exact ⟨M0 ▸ one_pos, fun d o => absurd o d.not_lt_zero⟩
    | succ n ih =>
      obtain ⟨aux_sym_1305, h⟩ := hf n _ ih.1 ih.2
      rw [aux_sym_7035]
      refine ⟨Nat.mul_pos aux_sym_1305 ih.1, fun d o => ?_⟩
      rcases (Nat.lt_succ_iff.1 o).lt_or_eq with o | rfl
      · exact up d _ _ aux_sym_1305 (ih.2 d o)
      · rw [mul_comm]
        exact up d _ _ ih.1 h
  intro n m hm k K _ _ _ _ z D aux_sym_3431 gt tb du
  have t : Algebra.trdeg k K = n := tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)
  have lv : AuxNs34 k K (M (n + 1)) := by
    obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra aux_sym_7787 F) := by
      have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
      exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
        ⟨(IsAlgClosed.lift : aux_sym_7787 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
    have := aux_sym_7755 k F
    obtain ⟨L, _, _, _, _, j, fr⟩ := aux_sym_4751.2 k K gt.1 F
    exact AuxNs2186.AuxNs5783.of_alg_hom_lem_207 aux_sym_7649 aux_sym_8860 aux_sym_8551 j gt.1 aux_sym_3431 fr (AuxNs2186.AuxNs776.aux_lem_1162 aux_sym_7649 aux_sym_9054 aux_sym_8860 aux_sym_8551 ((hM (n + 1)).2 n n.lt_succ_self) (aux_sym_4751.1 k F L K j gt.1 aux_sym_3431 fr).1
      (fr.2.trans t) (sub k F L K j gt (AuxNs3543.aux_lem_3165 j fr.1 gt.1) (AuxNs3543.aux_lem_24894 _ fr.1)))
  have g := AuxNs2186.AuxNs5783.aux_sym_2134 aux_sym_7649 aux_sym_4751 aux_sym_8860 aux_sym_8551 aux_sym_5256 k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ aux_sym_3431
    (M (n + 1)) (hM (n + 1)).1 lv m (by rw [Fintype.card_fin]; exact (aux_sym_2926 fb M0 aux_sym_7035 n).trans hm)
  refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨x, p, y, q, rfl⟩
  exact ⟨x, y, AuxNs2186.AuxNs5783.aux_decl_305 (aux_sym_9017.aux_iff_lem_279.1 p), AuxNs2186.AuxNs5783.aux_decl_305 (aux_sym_9017.aux_iff_lem_279.1 q), rfl⟩
end AuxNs2186.AuxNs3504.W
