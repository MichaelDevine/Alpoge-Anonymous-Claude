import Proofs.NumberField.NumberFieldDistExpDefs9

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388.aux_sym_190.AuxNs2514
open aux_sym_4249

variable {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (h : K.AuxNs2514)
include h

theorem aux_le_lem_3416 : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.fld_374
theorem aux_le_lem_5674 : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.aux_le_lem_3416
theorem aux_lt_lem_1298 : (0 : ℝ) < K.Q := one_pos.trans_le h.aux_le_lem_5674
theorem aux_le_lem_7795 : (n : ℝ) ≤ K.Q := by exact_mod_cast h.aux_sym_9024
theorem aux_lt_lem_883 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.aux_lt_lem_1298 i
theorem aux_le_lem_73 (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.aux_le_lem_5674
theorem aux_le_lem_42 {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.aux_le_lem_5674 hij
theorem aux_le_lem_2126 {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.aux_le_lem_3416 (h.aux_lt_lem_883 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.aux_le_lem_42 hij
theorem aux_le_lem_7539 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.aux_le_lem_2126 hij
theorem aux_le_lem_971 (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.aux_le_lem_73 i
theorem aux_le_lem_4201 : 1 ≤ K.J := (h.aux_le_lem_73 60).trans h.aux_sym_1946
theorem aux_lt_lem_956 : 0 < K.J := one_pos.trans_le h.aux_le_lem_4201
theorem aux_le_lem_6335 : 1 ≤ K.lam := (h.aux_le_lem_73 60).trans h.aux_sym_6560
theorem aux_sym_9855 : 0 < K.lam := one_pos.trans_le h.aux_le_lem_6335
theorem aux_le_lem_17 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤
    x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.aux_lt_lem_883 j) (h.aux_lt_lem_883 i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.aux_le_lem_2126 hij) hx
theorem aux_lem_21413 (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) =
    x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.aux_lt_lem_883 a).ne'
  have h₂ := (h.aux_lt_lem_883 i).ne'
  rw [e, pow_add]
  field_simp
omit h in
theorem aux_eq_lem_12762 (i : ℕ) : K.aux_sym_5656 i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
theorem aux_eq_lem_16061 : K.aux_sym_5656 0 = K.lam := by rw [aux_eq_lem_12762, pow_zero, div_one]
theorem aux_lt_lem_457 (i : ℕ) : 0 < K.aux_sym_5656 i := div_pos h.aux_sym_9855 (h.aux_lt_lem_883 i)
theorem aux_le_lem_9100 {i j : ℕ} (hij : i ≤ j) : K.aux_sym_5656 j ≤ K.aux_sym_5656 i :=
  div_le_div_of_nonneg_left h.aux_sym_9855.le (h.aux_lt_lem_883 i) (h.aux_le_lem_42 hij)
theorem aux_le_lem_760 {i j : ℕ} (hij : i < j) : 100 * K.aux_sym_5656 j ≤ K.aux_sym_5656 i := h.aux_le_lem_17 h.aux_sym_9855.le hij
theorem aux_eq_lem_9808 {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.aux_sym_5656 j = K.aux_sym_5656 i :=
  h.aux_lem_21413 _ e
theorem aux_eq_lem_13852 (i : ℕ) : K.Q * K.aux_sym_5656 (i + 1) = K.aux_sym_5656 i := by
  simpa using h.aux_eq_lem_9808 (a := 1) (i := i) rfl
omit h in
theorem aux_eq_lem_7133 (i j : ℕ) : K.aux_sym_5656 i * K.aux_sym_5656 j = K.aux_sym_5656 (i + j) * K.lam := by
  simp only [aux_eq_lem_12762, pow_add]
  ring
theorem aux_le_lem_8983 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.aux_sym_5656 i :=
  le_trans ((one_le_div (h.aux_lt_lem_883 60)).2 h.aux_sym_6560) (h.aux_le_lem_9100 hi)
theorem aux_sym_9473 : 0 < K.L := div_pos h.aux_lt_lem_956 (h.aux_lt_lem_883 13)
theorem aux_eq_lem_1769 : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.aux_lt_lem_883 13).ne'
omit h in
theorem aux_eq_lem_15160 (i : ℕ) : K.L * K.aux_sym_5656 i = K.aux_sym_5656 (i + 13) * K.J := by
  simp only [aux_eq_lem_12762, aux_sym_190.L, pow_add]
  ring
theorem aux_le_lem_3550 : K.S.aux_sym_79 ≤ 1 := h.tr.1.trans ((div_le_one (h.aux_lt_lem_883 60)).2 (h.aux_le_lem_73 60))
theorem aux_le_lem_2487 : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.aux_lt_lem_883 60)).2 (h.aux_le_lem_73 60))
theorem aux_lt_lem_780 : 0 < K.D₀ := h.aux_lt_lem_956.trans_le h.low.2.2.1
theorem aux_le_lem_2325 : K.S.aux_sym_5341 ≤ K.μ := (le_mul_of_one_le_left h.aux_sym_5341.1 (h.aux_le_lem_73 20)).trans
    h.aux_sym_5341.2.1
theorem aux_le_lem_9047 : 0 ≤ K.μ := h.aux_sym_5341.1.trans h.aux_le_lem_2325
theorem aux_le_lem_1147 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.aux_lt_lem_780.le (h.aux_le_lem_6335.trans h.low.2.2.2))
      (h.aux_lt_lem_883 20).le).trans
    h.aux_sym_5341.2.2
theorem aux_le_lem_5942 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.aux_lt_lem_883 20).le).trans h.aux_le_lem_1147).trans
    (mul_le_of_le_one_left h.aux_le_lem_9047 h.aux_le_lem_2487)
theorem aux_le_lem_3133 : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.aux_le_lem_73 20) h.aux_le_lem_4201).trans
    h.aux_le_lem_5942
theorem card_lt_lem_9 {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.card := hx.trans_lt h.aux_sym_7415
theorem aux_le_lem_9556 : 1 ≤ K.ρ := by exact_mod_cast h.aux_le_lem_6335.trans h.low.2.2.2
omit h in
theorem aux_eq_lem_14825 : K.sig ^ 2 = K.S.κ := Real.sq_sqrt K.S.fld_2906
theorem aux_le_lem_9301 : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.aux_sym_9855
  obtain ⟨h₁, h₂⟩ := h.aux_sym_10288
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem aux_lem_27493 : 0 < K.sig := lt_of_lt_of_le (by linarith [h.aux_sym_9855]) h.aux_le_lem_9301.1
theorem aux_le_lem_1047 : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) :=
        mul_le_mul h.aux_le_lem_7795 h.aux_sym_10288.2 K.S.fld_2906 h.aux_lt_lem_1298.le
    _ = _ := by ring
theorem aux_le_lem_3465 : K.aux_sym_5656 4 ≤ (⌈K.aux_sym_5656 4⌉₊ : ℝ) ∧ (⌈K.aux_sym_5656 4⌉₊ : ℝ) ≤ 2 * K.aux_sym_5656 4 ∧ 0 < ⌈K.aux_sym_5656 4⌉₊ ∧
    ⌈K.aux_sym_5656 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.aux_lt_lem_457 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.aux_lt_lem_457 4).le, h.aux_le_lem_8983 (i := 4) (by norm_num)]
  · exact ((h.aux_le_lem_9100 (Nat.zero_le 4)).trans_eq aux_eq_lem_16061).trans h.low.2.2.2

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388.aux_sym_190.AuxNs2514
