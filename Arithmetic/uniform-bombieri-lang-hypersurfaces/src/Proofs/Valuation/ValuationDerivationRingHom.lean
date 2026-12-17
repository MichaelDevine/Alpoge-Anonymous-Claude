import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEq2
set_option autoImplicit false

namespace AuxNs2186.AuxNs2093.C
open aux_sym_9017 aux_sym_9017.AuxNs572.AuxNs57 AuxNs5267.aux_sym_2504.J
theorem of_ring_hom_lem_132 {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} (lo : IsLocalHom φ) {a a' : L} {b b' : S}
    (h : aux_sym_6687 φ a b) (h' : aux_sym_6687 φ a' b') (n : b' ≠ 0) : aux_sym_6687 φ (a / a') (b / b') := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨m', rfl⟩ := h'
  obtain ⟨v, e⟩ := (lo.1 _ n.isUnit).exists_right_inv
  have e1 : a / a' = a * v := by rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right (congrArg Subtype.val e : a' * v = 1)]
  have e2 := congrArg φ e
  rw [map_mul, map_one] at e2
  rw [e1, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right e2, ← map_mul]
  exact ⟨mul_mem m v.2, rfl⟩
theorem aux_sym_299 {S τ : Type} [Field S] [Fintype τ] {v : τ → S} (n : ∀ i, v i ≠ 0) (γ : τ → ℕ) (g P J : S) {θ : S} (aux_sym_517 : θ ≠ 0) (r : ℕ) :
    g / (∏ i, v i) * ∏ i, v i = g ∧ g ^ r * P / (∏ i, v i ^ γ i) * (J / ∏ i, v i) / θ * θ = g ^ r * P / (∏ i, v i ^ (γ i + 1)) * J ∧
      g / (∏ i, v i) * J = g * (J / ∏ i, v i) := by
  refine ⟨div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => n i), ?_, by ring⟩
  simp only [div_mul_cancel₀ _ aux_sym_517, pow_succ, Finset.prod_mul_distrib]
  ring
variable (aux_sym_9394 : cardDef_144) {k L σ : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] {u : σ → L} {E : σ → Derivation k L L}
  (f : AuxStruct153 u E) {U : ValuationSubring L} (d : aux_sym_10287 k U) {Θ a b m : L} (h_step_43669 : Θ ≠ 0) (aux_sym_6568 : ∀ g, aux_sym_6738 E U 1 g 1 → U.valuation g ≤ U.valuation Θ) {n r : ℕ}
  (H : ∀ β ≠ (0 : L), U.valuation a < U.valuation β ^ n ∨ U.valuation a ≤ U.valuation β ^ n ∧ aux_sym_6738 E U 1 (b * Θ) (U.valuation β ^ r) →
    aux_sym_6738 E U 1 m (U.valuation β))
include aux_sym_9394 f d h_step_43669 aux_sym_6568
theorem aux_sym_3389 {β : L} (h_step_31829 : β ≠ 0) (h : aux_sym_6738 E U 1 m (U.valuation β)) : U.valuation (m / Θ) ≤ U.valuation β := by
  have p := (Valuation.pos_iff U.valuation).2 h_step_31829
  have := aux_sym_6568 _ (((aux_sym_9394 k L f.fg σ u E f U d).2.2 _ _ _ h).2.2 β⁻¹ 1 (by rw [map_inv₀, inv_mul_cancel₀ p.ne']))
  rw [map_mul, map_inv₀, inv_mul_le_iff₀ p] at this
  rwa [map_div₀, div_le_iff₀ ((Valuation.pos_iff _).2 h_step_43669)]
include H
theorem aux_sym_8407 {γ : U.ValueGroup} (h_step_18614 : γ ≠ 0) (h : U.valuation a < γ ^ n) : U.valuation (m / Θ) ≤ γ := by
  obtain ⟨β, rfl⟩ := U.valuation_surjective γ
  have h_step_31829 := (Valuation.ne_zero_iff _).1 h_step_18614
  exact aux_sym_3389 aux_sym_9394 f d h_step_43669 aux_sym_6568 h_step_31829 (H β h_step_31829 (.inl h))
theorem aux_sym_6691 (aux_sym_9242 : auxDef_14280) (n0 : 0 < n) {γ : U.ValueGroup} (h_step_18614 : γ ≠ 0) (h : U.valuation a ≤ γ ^ n) (h' : U.valuation b ≤ γ ^ r) :
    U.valuation (m / Θ) ≤ γ := by
  obtain ⟨β, rfl⟩ := U.valuation_surjective γ
  have h_step_31829 := (Valuation.ne_zero_iff _).1 h_step_18614
  obtain ⟨-, aux_sym_5336, aux_sym_5555⟩ := aux_sym_9394 k L f.fg σ u E f U d
  by_cases c : aux_sym_6738 E U 1 Θ 1
  · exact aux_sym_3389 aux_sym_9394 f d h_step_43669 aux_sym_6568 h_step_31829 (H β h_step_31829 (.inr ⟨h, (aux_sym_5555 _ _ _ c).2.2 b _ (by rwa [mul_one])⟩))
  obtain ⟨z, i, aux_sym_3308, un⟩ := (aux_sym_9242 k L f.fg σ u E f U d).resolve_left fun x => c (x Θ)
  have p := (Valuation.pos_iff U.valuation).2 un.1
  have q := (Valuation.pos_iff U.valuation).2 h_step_43669
  have t := H (β / z i) (div_ne_zero h_step_31829 un.1) (.inl (h.trans_lt (pow_lt_pow_left₀ (by
    rw [map_div₀, lt_div_iff₀ p]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 h_step_18614) un.2.1) zero_le n0.ne')))
  rw [aux_sym_5336 z i _ _ _ aux_sym_3308 un, pow_one] at c t
  rw [one_mul, not_le] at c
  have s := un.2.2 (aux_sym_7980 E z / Θ) (by rwa [map_div₀, div_lt_one₀ q])
  rw [map_div₀, div_le_iff₀ q] at s
  rw [map_div₀, div_le_iff₀ q]
  refine (t.trans (mul_le_mul_right s _)).trans_eq ?_
  rw [map_div₀, ← mul_assoc, div_mul_cancel₀ _ p.ne']
end AuxNs2186.AuxNs2093.C
