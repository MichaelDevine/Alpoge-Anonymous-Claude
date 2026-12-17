import Proofs.Polynomial.PolyMatrixDetLe5
import Proofs.NumberField.NumberFieldFinrankRingHomNeZero
import Proofs.General.AuxModule36

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 AuxNs2315 Height Module

variable {g M : ℕ}

theorem aux_lem_17403 {e : ℕ} (he : e ≠ 0) (hL : auxDef_1091 g e ≤ M) (h₄ : 4 ∣ M) :
    finrankDef_4 g M (auxDef_4242 g - 1 / e) fun d => auxDef_12352 g M e * d := by
  have hpos : 0 < auxDef_12458 g := by
    unfold auxDef_12458 aux_sym_5756
    positivity
  have hlt : 512 * 4 ^ g * e * aux_decl_564 g * g ^ 2 * (g + 1).factorial < M := by
    unfold auxDef_1091 at hL
    omega
  have hM : M ≠ 0 := by omega
  obtain ⟨S, _, X, hA, decay, aux_sym_9646, s, n, hX⟩ := complex_eq_lem_371 (g := g) (M := M)
    ((Nat.le_add_right _ _).trans hL) (even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h₄))
  rintro Ω h_step_54887 L L' _ _ _ _ _ i y w ⟨κ, hy⟩ ⟨κ', hw⟩
  obtain ⟨χ, hχ, ne⟩ := aux_ne_zero_lem_614 aux_lem_27458 aux_lem_12432 hM h₄ h_step_54887
  obtain ⟨ξ, hξ, h₀, h₁, h₂⟩ := hX Ω h_step_54887
  have hD : 0 < auxDef_4242 g := by
    unfold auxDef_4242
    omega
  have hle : 4 ^ g ≤ 4 * auxDef_4242 g * (4 ^ g * e) :=
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero he)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have card : Fintype.card (aux_sym_6119 (Fin g) 2) + (4 * auxDef_4242 g * (4 ^ g * e) - 4 ^ g) =
      4 * auxDef_4242 g * (4 ^ g * e) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
    omega
  have aux_sym_10202 : ((4 ^ g * e : ℕ) : ℝ) * (16 * Real.pi * aux_decl_564 g * g ^ 2 / M ^ 2) <
      Real.pi / (32 * (g + 1).factorial) := by
    have a : ((512 * 4 ^ g * e * aux_decl_564 g * g ^ 2 * (g + 1).factorial : ℕ) : ℝ) < (M : ℝ) ^ 2 := by
      exact_mod_cast hlt.trans_le (Nat.le_self_pow two_ne_zero M)
    have b := mul_lt_mul_of_pos_left a Real.pi_pos
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast at b ⊢
    linarith
  have h := X.aux_lem_1237 hA (decay χ hχ) aux_sym_9646 aux_sym_10202 card L' i _ 1 (w ^ 4) s ξ hξ κ 1 (n * κ' ^ 4) (h₀.trans hy)
    (h₁.trans (funext fun _ => by simp)) (h₂.trans (funext fun f => by simp [hw, mul_pow, mul_assoc])) fun c => by
      rw [h₀, aux_eq_lem_6215 h_step_54887.1]
      exact mul_ne_zero (Complex.exp_ne_zero _) (ne c)
  have m : (0 : ℝ) < finrank L L' := Nat.cast_pos.2 finrank_pos
  have d : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have f : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by rw [← finrank_mul_finrank ℚ L L', Nat.cast_mul]
  have k : logHeight (algebraMap L L' ∘ y) = finrank L L' * logHeight y := by
    have := aux_sym_9224.aux_sym_4554.finrank_of_ring_hom_lem (algebraMap L L') y
    rw [f, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  rw [logHeight_pow, k, f, Nat.cast_sub hle] at h
  beta_reduce
  rw [numberFieldFinrankDef_41, div_add' _ _ _ m.ne', le_div_iff₀ m, auxDef_12352]
  generalize auxDef_629 (auxDef_6241 (aux_sym_7746 g M) (4 * auxDef_4242 g) 0 (4 ^ g * e)) = c at h ⊢
  push_cast at h
  have e₁ : (1 : ℝ) ≤ e := Nat.one_le_cast.2 (Nat.pos_of_ne_zero he)
  have e₂ : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  generalize (4 : ℝ) ^ g = E at h e₂
  have p := mul_nonneg (zero_le_one.trans e₂) (mul_nonneg m.le (logHeight_nonneg y))
  have q : (1 : ℝ) ≤ 4 * (E * e) := by nlinarith
  have r := le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (mul_pos d m).le) q
  have u : (e : ℝ) * (1 / e) = 1 := mul_one_div_cancel (by positivity)
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le q)
  have v : 4 * (E * e) * ((auxDef_4242 g - 1 / e) * logHeight y * finrank L L') =
      (4 * auxDef_4242 g * (E * e) - 4 * E * (e * (1 / e))) * (finrank L L' * logHeight y) := by ring
  rw [v, u]
  linarith

private theorem computable_lem_766 : Computable aux_decl_564 := by
  unfold aux_decl_564
  fun_prop

theorem computable_lem_410 : Computable₂ auxDef_1091 := by
  have h : ∀ g e R : ℕ × ℕ → ℕ, Computable g → Computable e → Computable R → (∀ p, aux_decl_564 (g p) = R p) →
      Computable fun p => auxDef_1091 (g p) (e p) := fun g e R _ _ _ hR => by
    simp only [auxDef_1091, auxDef_12458, aux_sym_5756, hR]
    repeat' with_reducible first
      | assumption | exact aux_sym_9224.aux_sym_7783.const _ | apply aux_sym_9224.aux_sym_7783.add | apply aux_sym_9224.aux_sym_7783.mul | apply aux_sym_9224.aux_sym_7783.pow | apply aux_sym_9224.aux_sym_7783.aux_decl_18
  exact h _ _ _ .fst .snd (computable_lem_766.comp .fst) fun _ => rfl

theorem computable_lem_871 : Computable fun x : ℕ × ℕ × ℕ => auxDef_12352 x.1 x.2.1 x.2.2 := by
  have h₁ : ∀ g M R : ℕ × ℕ × ℕ → ℕ, Computable g → Computable M → Computable R → (∀ p, aux_decl_564 (g p) = R p) →
      Computable fun p => aux_sym_7746 (g p) (M p) := fun g M R _ _ _ hR => by
    simp only [aux_sym_7746, hR]
    repeat' with_reducible first
      | assumption | exact aux_sym_9224.aux_sym_7783.const _ | apply aux_sym_9224.aux_sym_7783.add | apply aux_sym_9224.aux_sym_7783.mul | apply aux_sym_9224.aux_sym_7783.pow | apply aux_sym_9224.aux_sym_7783.aux_decl_18
  have h₂ : ∀ A k g e : ℕ × ℕ × ℕ → ℕ, Computable A → Computable k → Computable g → Computable e →
      Computable fun p => auxDef_6241 (A p) (4 * k p) 0 (4 ^ g p * e p) := fun A k g e _ _ _ _ => by
    unfold auxDef_6241
    repeat' with_reducible first
      | assumption | exact aux_sym_9224.aux_sym_7783.const _ | apply aux_sym_9224.aux_sym_7783.add | apply aux_sym_9224.aux_sym_7783.mul | apply aux_sym_9224.aux_sym_7783.pow
  have h₃ : Computable auxDef_4242 := by
    unfold auxDef_4242
    fun_prop
  have h₄ := h₂ _ _ _ _
    (h₁ _ _ _ .fst (Computable.fst.comp .snd) (computable_lem_766.comp .fst) fun _ => rfl) (h₃.comp .fst) .fst
    (Computable.snd.comp .snd)
  exact (computable_lem_870.comp h₄).of_eq fun _ => rfl

end AuxNs4304
