import Proofs.General.Card8
set_option autoImplicit false
namespace aux_sym_3620
open aux_sym_9078

def aux_sym_1315 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
namespace aux_sym_1315
variable {f f' : ℕ → ℕ} {c c' : ℕ}
theorem const (a : ℕ) : aux_sym_1315 a fun _ => a := fun _ hX => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hX a)
theorem aux_decl_6 : aux_sym_1315 1 fun X => X := fun X _ => by simp
theorem mul (h : aux_sym_1315 c f) (h' : aux_sym_1315 c' f') : aux_sym_1315 (c + c') fun X => f X * f' X := fun X hX => by
  rw [pow_add]; exact Nat.mul_le_mul (h X hX) (h' X hX)
theorem add (h : aux_sym_1315 c f) (h' : aux_sym_1315 c' f') : aux_sym_1315 (max c c' + 1) fun X => f X + f' X := fun X hX => by
  have a : f X ≤ X ^ max c c' := (h X hX).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have b : f' X ≤ X ^ max c c' := (h' X hX).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have := Nat.mul_le_mul_left (X ^ max c c') hX
  rw [pow_succ]
  show f X + f' X ≤ _
  omega
theorem pow (h : aux_sym_1315 c f) (n : ℕ) : aux_sym_1315 (c * n) fun X => f X ^ n := fun X hX => by
  rw [pow_mul]; exact Nat.pow_le_pow_left (h X hX) n
theorem ex (h : aux_sym_1315 c f) : ∃ c', c' = c ∧ ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c' := ⟨c, rfl, h⟩
end aux_sym_1315

theorem aux_sym_2248 {σ : Type} {f : MvPolynomial σ ℤ} {b b' : ℕ} (h : aux_sym_3096.aux_sym_4958 f b (2 ^ b)) (hb : b ≤ b') : aux_sym_3096.aux_sym_4958 f b' (2 ^ b') :=
  fun t ρ h1 h2 => (h t ρ h1 h2).trans (mul_le_mul (pow_le_pow_right₀ one_le_two hb) (pow_le_pow_right₀ h1 hb)
    (by positivity) (by positivity))
theorem mvpoly_lem_94 {σ : Type} (i : σ) {n Y : ℕ} (h : n + 1 ≤ Y) : aux_sym_3096.aux_sym_4958 (MvPolynomial.X i ^ n - 1) Y (2 ^ Y) := fun t ρ h1 h2 => by
  rw [map_sub, map_pow, MvPolynomial.aeval_X, map_one]
  have a : ‖t i ^ n‖ ≤ ρ ^ Y := by
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (h2 i) n).trans (pow_le_pow_right₀ h1 (by omega))
  have b : 1 ≤ ρ ^ Y := one_le_pow₀ h1
  have c : (2 : ℝ) ≤ 2 ^ Y := le_self_pow₀ one_le_two (by omega)
  have d := norm_sub_le (t i ^ n) 1
  rw [norm_one] at d
  nlinarith
theorem log_sum_lem_10 (M : ℕ) : ∃ C : ℕ, C = (M + 1) * M ∧ ∑ p ∈ Finset.range (M + 1), Real.log p ≤ C := ⟨_, rfl, by
  have := Finset.sum_le_card_nsmul (Finset.range (M + 1)) (fun p : ℕ => Real.log p) (M : ℝ) fun p hp =>
    (Real.log_le_self (Nat.cast_nonneg p)).trans (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)))
  simpa using this⟩

variable {g M b b' c c' : ℕ}
theorem aux_sym_8606.mono (h : aux_sym_8606 g M b) (hb : b ≤ b') : aux_sym_8606 g M b' := by
  have aux_sym_3389 : (0 : ℝ) < b := Nat.cast_pos.2 (h.aux_sym_233.trans_le h.le.1)
  have aux_sym_1749 : (b : ℝ) ≤ b' := Nat.cast_le.2 hb
  have bi : 1 / (b' : ℝ) ≤ 1 / b := one_div_le_one_div_of_le aux_sym_3389 aux_sym_1749
  refine ⟨h.low, ⟨h.le.1.trans hb, h.le.2.trans hb⟩, h.dvd, h.aux_sym_5190, h.aux_sym_7594, h.as, ⟨h.red.1, h.red.2.1, h.red.2.2.trans
    (by exact_mod_cast hb)⟩, h.base, fun τ hτ => ?_, fun τ k _ c₀ y h1 h2 h3 => (h.sz τ k c₀ y h1 h2 h3).trans ?_,
    fun c => ?_, fun e c => ?_⟩
  · obtain ⟨⟨i, h1⟩, h2, h3⟩ := h.decay τ hτ
    have s0 : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => (hτ.1.2.diag_pos (i := i)).le
    exact ⟨⟨i, bi.trans h1⟩, fun i => (h2 i).trans aux_sym_1749, fun T hT => (h3 T hT).trans (by gcongr)⟩
  · have aux_sym_7933 : 0 ≤ Real.log |(NumberField.discr k : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
    have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast    Module.finrank_pos
    gcongr
  · obtain ⟨P, p0, p1, p2⟩ := h.aux_sym_2024 c
    exact ⟨P, p0, aux_sym_2248 p1 hb, p2⟩
  · obtain ⟨P, p0, p1, p2⟩ := h.aux_sym_9384 e c
    exact ⟨P, p0, p1.trans hb, p2⟩
theorem AuxNs6837.mono (h : AuxNs6837 g M b) (hb : b ≤ b') : AuxNs6837 g M b' := fun τ k η h1 h2 =>
  let ⟨N, n1, aux_sym_6544⟩ := h τ k η h1 h2
  ⟨N, n1, aux_sym_6544.trans (pow_le_pow_right₀ (by have := h2.1; have : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _; linarith) hb)⟩
theorem AuxNs2930.mono (h : AuxNs2930 g M b) (hb : b ≤ b') : AuxNs2930 g M b' := fun c₀ =>
  let ⟨𝓔, e0, e1⟩ := h c₀
  ⟨𝓔, fun f hf => aux_sym_2248 (e0 f hf) hb, e1⟩
theorem AuxNs3916.mono (h : AuxNs3916 g M b) (hb : b ≤ b') : AuxNs3916 g M b' := ⟨h.1.mono hb, h.2.1.mono hb, h.2.2.mono hb⟩
theorem AuxNs4246.mono (h : AuxNs4246 g M c) (hc : c ≤ c') : AuxNs4246 g M c' := fun τ k N h1 h2 => by
  have aux_sym_7933 : 0 ≤ Real.log (3 * N) := by exact_mod_cast Real.log_natCast_nonneg (3 * N)
  have w : (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c' :=
    pow_le_pow_right₀ (by have : 0 ≤ Module.finrank ℚ k * Real.log (3 * N) := by positivity
                          linarith) hc
  rcases h τ k N h1 h2 with ⟨a, s, s0, hs⟩ | ⟨𝔫, X, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩
  · exact Or.inl ⟨a.trans w, s, s0, fun i => ⟨(hs i).1, (hs i).2.1, fun σ => ((hs i).2.2 σ).trans (Real.exp_le_exp.2 w)⟩⟩
  · exact Or.inr ⟨𝔫, X, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912.trans w⟩
end aux_sym_3620
