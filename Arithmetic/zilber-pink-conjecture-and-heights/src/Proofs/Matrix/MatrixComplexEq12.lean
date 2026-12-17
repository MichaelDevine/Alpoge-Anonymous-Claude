import Proofs.NumberField.NumberFieldMatrixPrime3
import Proofs.General.AuxLeLemmas198
import Proofs.Matrix.MatrixLinearMapIdeal

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718.AuxNs6154
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_5566 aux_sym_6671.L
open aux_sym_6671.Lie (AuxNs120)

theorem aux_sym_205 (aux_sym_3546 : aux_sym_10863) {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} (σ : Std H) : ∃ f : aux_sym_5046 n ℂ → Fin n → Fin n,
    ∀ g g', AuxNs120 H.L g → AuxNs120 H.L g' → f g = f g' → g * g'⁻¹ ∈ G H ⊤ ⊤ := by
  obtain ⟨_, -, nb, -⟩ := aux_sym_3546 n l H σ
  obtain ⟨c1, -, h1⟩ := σ.aux_sym_9587
  obtain ⟨c2, h2⟩ := aux_lem_14711 (H := H)
  have u : ∀ c : ℕ, IsUnit (c.factorial : ℂ) := fun c => (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨γ, δ⟩ := h1 c1 le_rfl ℂ (u _)
  have a : ∀ g : aux_sym_5046 n ℂ, ∃ f : Fin n → Fin n, AuxNs120 H.L g → ∃ (w : aux_sym_10.auxDef_3015 l) (s s' : aux_sym_5046 n ℂ), (∀ b, H.wt (f b) = w (H.wt b)) ∧
      aux_sym_9970 H w s s' ∧ s' * g ∈ G H ⊤ ⊤ := fun g => by
    refine (em (AuxNs120 H.L g)).elim (fun h => ?_) fun h => ⟨id, fun a => (h a).elim⟩
    obtain ⟨g', e⟩ := h.1.exists_right_inv
    obtain ⟨w, aux_sym_3055, s, s', s1, s2⟩ := γ.aux_decl_795 δ (h2 c2 le_rfl ℂ (u _)) h.2 e
    choose f hf using aux_sym_3055.1
    exact ⟨f, fun _ => ⟨w, s, s', hf, s1, s2⟩⟩
  choose f hf using a
  refine ⟨f, fun g g' h h' e => ?_⟩
  obtain ⟨w, s, s', p, q, r⟩ := hf g h
  obtain ⟨v, t, t', p', q', r'⟩ := hf g' h'
  obtain rfl : w = v := σ.aux_eq_lem_16246 fun b => (p b).symm.trans (e ▸ p' b)
  obtain ⟨rfl, rfl⟩ := aux_sym_9970.aux_lem_361 δ (fun b => ⟨_, p b⟩) q q'
  obtain ⟨k, aux_sym_8407, aux_sym_6691, -⟩ := γ.aux_lem_3476 r'
  have := (nb s ⟨IsUnit.of_mul_eq_one _ q.inv, q.hm⟩).2 _ (mul_mem r aux_sym_8407)
  rwa [inv_eq_right_inv q.inv, ← mul_assoc, ← mul_assoc, q.inv, one_mul, mul_assoc,
    ← inv_eq_right_inv (show g' * (k * s') = 1 by rw [← mul_assoc, mul_eq_one_comm, ← mul_assoc, aux_sym_6691])] at this
theorem aux_lem_20885 (aux_sym_3546 : aux_sym_10863) : auxDef_14203 := fun n l H σ R b s => by
  obtain ⟨f, hf⟩ := aux_sym_205 aux_sym_3546 σ
  obtain ⟨_, -, nb, -⟩ := aux_sym_3546 n l H σ
  refine ⟨(n ^ n).factorial, AuxNs4961.up (AuxNs4961.aux_sym_3081 b (AuxNs4961.aux_sym_9569 (j := 0) b s.1 s.1)), Nat.factorial_pos _, fun g h => ⟨?_, (nb g h).2⟩,
    fun g => (finFunctionFinEquiv (f g)).castLE (Nat.self_le_factorial _), fun g g' h h' e =>
      hf g g' h h' (finFunctionFinEquiv.injective (Fin.castLE_injective _ e))⟩
  have aux_sym_9569 : ∀ i, AuxNs120 H.L (g ^ i) := fun i => ⟨h.1.pow i, i.rec ((pow_zero g).symm ▸ aux_lem_25729) fun i a => (pow_succ g i).symm ▸ aux_sym_10576.mul a h.2⟩
  have k : ∀ i j, i < j → j ≤ n ^ n → f (g ^ j) = f (g ^ i) → g ^ (n ^ n).factorial ∈ G H ⊤ ⊤ := fun i j lt le e => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
    have := hf _ _ (aux_sym_9569 _) (aux_sym_9569 _) e
    rw [pow_add, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (aux_sym_9569 i).1)] at this
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (m := d) (n := n ^ n) (by omega) (by omega)
    rw [hc, pow_mul]
    exact pow_mem this c
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n ^ n + 1) => f (g ^ i.1)) (by simp)
  exact ne.lt_or_gt.elim (fun a => k i j a j.is_le e.symm) fun a => k j i a i.is_le e

end aux_sym_4729.AuxNs5718.AuxNs6154
