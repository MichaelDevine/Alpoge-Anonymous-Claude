import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs3602
open Submodule Set
theorem aux_sym_1457 : aux_sym_9017.auxDef_1838 := by
  intro Ω R _ _ _ _ _ κ _ _ y D aux_sym_4243 M x θ e N aux_sym_5355 τ _ δ V m ρ hδ fg m0
  have o : 1 ∈ aux_sym_251 Ω x := subset_span (aux_sym_5355.mem (.inl rfl))
  have aux_sym_3055 : 1 ∈ aux_sym_9497 Ω (D ·) x := by
    have : ∀ b : Option κ, ∃ i, x i = b.elim 1 y := fun b => aux_sym_5355.mem (by
      cases b
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    choose J aux_sym_5952 using this
    exact subset_span ⟨J, aux_lem_25567 (D ·) (x ∘ J) (aux_sym_5952 none) (fun a => (D a).map_one_eq_zero) fun a b => (congrArg (D a) (aux_sym_5952 (some b))).trans (aux_sym_4243.dual a b)⟩
  obtain ⟨c, d, d0, d1, h⟩ := aux_sym_4865 x rfl o aux_sym_5355.top aux_sym_5355.ne δ hδ fg
  obtain ⟨l, hl⟩ : ∃ l, l = ρ * (Fintype.card κ + 1) + 3 * c * ρ := ⟨_, rfl⟩
  have b : ∀ i ≤ ρ, c * (3 * (ρ - i)) + 3 * c * i ≤ m * l - i * m * (Fintype.card κ + 1) := fun i hi => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' m0
    rw [Nat.add_sub_cancel_left, hl]
    refine Nat.le_sub_of_add_le (Nat.le.intro (k := (m + 1) * t * (Fintype.card κ + 1) + m * (3 * c * (i + t))) ?_)
    ring
  refine ⟨l, fun i => (aux_sym_251 Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ (m * l) * d ^ (3 * (ρ - i)))), hl ▸ Nat.le_add_right _ _, ?_, ?_,
    d ^ (3 * (ρ - 0)), aux_sym_1403 o (pm d1 _) (((Nat.le_add_right _ _).trans (b 0 (Nat.zero_le _))).trans (Nat.sub_le _ _)), pow_ne_zero _ d0, 1, aux_sym_9003 o _, mul_one _⟩
  · rintro i hi v aux_sym_6589 _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h (m * l) (3 * (ρ - (i + 1))) (3 * c * i) v aux_sym_6589 u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro i hi _ ⟨u, hu, rfl⟩
    have := mul_mem_mul (mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ (m * l))) (aux_sym_9003 aux_sym_3055 (i * m))) (aux_sym_1403 o (aux_decl_370 (pm d1 (3 * (ρ - i))) hu) (b i hi))
    rw [mul_one, ← mul_assoc] at this
    exact this
end aux_sym_9017.AuxNs3602
