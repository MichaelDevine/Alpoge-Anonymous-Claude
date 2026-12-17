import Proofs.MvPolynomial.MvpolyMatrixDet19
set_option autoImplicit false

namespace AuxNs3482.C.AuxNs1804
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs333
open Fintype (card)
variable {γ γ' τ α : Type} {g g' : ℕ} {p : AuxStruct153 γ τ} {P Q : AuxNs3009 γ}

theorem aux_lem_31 (h : aux_sym_360 g p) : auxDef_1846 g fun Ω _ c => p Ω c = 0 := by
  obtain ⟨R, b, e⟩ := h
  refine ⟨Empty, (sumAlgEquiv ℤ τ γ R).support, inferInstance, inferInstance,
    fun a => rename .inl ((sumAlgEquiv ℤ τ γ R).coeff a), by simp, fun a => aux_lem_32102 (coeff_of_mvpoly_lem_4 b _) _, fun Ω _ c => ?_⟩
  simp only [mvpolyAevalDef_79, aeval_eq_of_mvpoly_lem_203, e, aux_sym_3256, exists_const]
theorem card_eval_ne_zero_lem [Fintype τ] (h : aux_sym_360 g p) : auxDef_1846 (g + card τ + 2) fun Ω _ c => ∃ x, eval x (p Ω c) ≠ 0 := by
  obtain ⟨R, b, e⟩ := h
  refine ⟨Option τ, Unit, inferInstance, inferInstance,
    fun _ => rename (Sum.elim (fun t => .inr (some t)) .inl) R * X (.inr none) - 1, by rw [Fintype.card_option]; omega,
    fun _ => aux_lem_6453 (by omega) (aux_lem_22836 (aux_lem_18098 (aux_lem_32102 b _) (mvpoly_lem_228 _)) (aux_lem_6453 (Nat.zero_le _) mvpoly_lem_108)), fun Ω _ c => ?_⟩
  have k : ∀ y : Option τ → Ω, aeval (Sum.elim c y) (rename (Sum.elim (fun t => .inr (some t)) .inl) R :
      MvPolynomial (γ ⊕ Option τ) ℤ) = eval (fun t => y (some t)) (p Ω c) := fun y => by
    rw [e, mvpoly_aeval_eq_lem_121, aeval_eq_of_mvpoly_lem_8 (w := Sum.elim (fun t => y (some t)) c) (by rintro (a | a) <;> rfl)]
  simp only [mvpolyAevalDef_79, map_sub, map_mul, map_one, aeval_X, k, Sum.elim_inr, sub_eq_zero, forall_const]
  exact ⟨fun ⟨x, h⟩ => ⟨fun o => o.elim (eval x (p Ω c))⁻¹ x, by simpa only [Option.elim] using mul_inv_cancel₀ h⟩,
    fun ⟨y, h⟩ => ⟨_, left_ne_zero_of_mul_eq_one h⟩⟩
theorem aux_lem_8745 (h : auxDef_1846 g P) (h' : auxDef_1846 g' Q) : auxDef_1846 (g + g') fun Ω _ c => P Ω c ∧ Q Ω c := by
  obtain ⟨ι, κ, _, _, Y, n, s, e⟩ := h
  obtain ⟨ι', κ', _, _, Y', n', s', e'⟩ := h'
  refine ⟨ι ⊕ ι', κ ⊕ κ', inferInstance, inferInstance,
    Sum.elim (fun i => rename (Sum.map id .inl) (Y i)) fun i => rename (Sum.map id .inr) (Y' i),
    by rw [Fintype.card_sum]; omega, ?_, fun Ω _ c => ?_⟩
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun i => aux_lem_6453 (Nat.le_add_right _ _) (aux_lem_32102 (s i) _), fun i => aux_lem_6453 (Nat.le_add_left _ _) (aux_lem_32102 (s' i) _)⟩
  · simp only [e, e', mvpolyAevalDef_79, Sum.forall, Sum.elim_inl, Sum.elim_inr, aux_lem_4806, Function.comp_id]
    exact ⟨fun ⟨⟨y, h⟩, y', h'⟩ => ⟨Sum.elim y y', by rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; exact ⟨h, h'⟩⟩,
      fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩⟩
theorem card_lem_150 [Fintype α] {P : α → AuxNs3009 γ} (h : ∀ i, auxDef_1846 g (P i)) : auxDef_1846 (card α * g) fun Ω _ c => ∀ i, P i Ω c := by
  choose ι κ a b Y n s e using h
  refine ⟨Σ i, ι i, Σ i, κ i, inferInstance, inferInstance, fun k => rename (Sum.map id (Sigma.mk k.1)) (Y k.1 k.2), ?_,
    fun k => aux_lem_6453 (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨k.1⟩)) (aux_lem_32102 (s _ _) _), fun Ω _ c => ?_⟩
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => n i
  · simp only [e, mvpolyAevalDef_79, Sigma.forall, aux_lem_4806, Function.comp_id]
    refine ⟨fun h => ?_, fun ⟨z, h⟩ i => ⟨_, h i⟩⟩
    choose y h using h
    exact ⟨fun k => y k.1 k.2, fun i => by rw [show (fun k : Σ i, ι i => y k.1 k.2) ∘ Sigma.mk i = y i from rfl]; exact h i⟩
theorem aux_lem_2763 [Fintype α] {P : AuxNs3009 (γ ⊕ α)} (h : auxDef_1846 g P) : auxDef_1846 (g + card α) fun Ω _ c => ∃ y, P Ω (Sum.elim c y) := by
  obtain ⟨ι, κ, _, b, Y, n, s, e⟩ := h
  refine ⟨α ⊕ ι, κ, inferInstance, b, fun i => rename (Equiv.sumAssoc γ α ι) (Y i), by rw [Fintype.card_sum]; omega,
    fun i => aux_lem_6453 (Nat.le_add_right _ _) (aux_lem_32102 (s i) _), fun Ω _ c => ?_⟩
  simp only [e, mvpolyAevalDef_79, aeval_eq_of_mvpoly_lem_38]
  exact ⟨fun ⟨y, y', h⟩ => ⟨Sum.elim y y', by rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; exact h⟩, fun ⟨z, h⟩ => ⟨_, _, h⟩⟩
theorem aux_lem_17666 (j : γ → γ') (h : auxDef_1846 g P) : auxDef_1846 g fun Ω _ c => P Ω (c ∘ j) := by
  obtain ⟨ι, κ, a, b, Y, n, s, e⟩ := h
  refine ⟨ι, κ, a, b, fun i => rename (Sum.map j id) (Y i), n, fun i => aux_lem_32102 (s i) _, fun Ω _ c => ?_⟩
  simp only [e, mvpolyAevalDef_79, aux_lem_4806, Function.comp_id]

theorem aux_sym_3724 : aux_sym_4686 where
  mono h := fun ⟨ι, κ, a, b, Y, n, s, e⟩ => ⟨ι, κ, a, b, Y, n.trans h, fun i => aux_lem_6453 h (s i), e⟩
  iff h := fun ⟨ι, κ, a, b, Y, n, s, e⟩ => ⟨ι, κ, a, b, Y, n, s, fun Ω _ c => (h Ω c).symm.trans (e Ω c)⟩
  zero := aux_lem_31
  ne := card_eval_ne_zero_lem
  and := aux_lem_8745
  all := card_lem_150
  ex := aux_lem_2763
  aux_sym_9758 := aux_lem_17666

end AuxNs3482.C.AuxNs1804
