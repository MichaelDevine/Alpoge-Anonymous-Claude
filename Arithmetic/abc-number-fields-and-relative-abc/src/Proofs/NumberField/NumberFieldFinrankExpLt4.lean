import Proofs.General.ExpLogCard
import Proofs.General.AuxLemmas1399

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open NumberField Module
open aux_sym_5167.E (aux_sym_5687)

private theorem aux_lt_lem_782 {X e s N : ℕ} (h : e * X + s < N) : 2 ^ s * X ^ e < 2 ^ N := by
  have h₁ : X ^ e ≤ 2 ^ (X * e) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left X.lt_two_pow_self.le e
  calc 2 ^ s * X ^ e ≤ 2 ^ s * 2 ^ (X * e) := Nat.mul_le_mul_left _ h₁
    _ = 2 ^ (s + X * e) := (pow_add 2 s (X * e)).symm
    _ < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by rw [mul_comm X e]; omega)

private theorem log_le_lem_473 {y : ℕ} (hy : y ≠ 0) :
    2 ^ Nat.log 2 y ≤ y ∧ y < 2 * 2 ^ Nat.log 2 y := by
  refine ⟨Nat.pow_log_le_self 2 hy, ?_⟩
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) y
  rwa [pow_succ, mul_comm] at h

private theorem aux_le_lem_757 {Q j : ℕ} (hQ : 100 ≤ Q) (h : 2 ^ j ≤ 2 * Q ^ 42) :
    j ≤ Q ^ 2 := by
  have h₀ : 42 * Q + 1 < Q ^ 2 := by nlinarith
  have h₁ : 2 ^ 1 * Q ^ 42 < 2 ^ (Q ^ 2) := aux_lt_lem_782 h₀
  rw [pow_one] at h₁
  exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega : 2 ^ j < 2 ^ (Q ^ 2))).le

private theorem aux_le_lem_655 {X n p : ℕ} (hX : 100 ≤ X) (hn : 1 ≤ n) (h_step_42654 : n ≤ X)
    (hp : 2 ^ p ≤ 8 * (X ^ (200 * n)) ^ 4) : p + 1 ≤ X ^ 4 := by
  have h_step_55679 : n * X ≤ X ^ 2 := by nlinarith
  have hX₂ : 10000 ≤ X ^ 2 := by nlinarith
  have h_step_24210 : 1 ≤ n * X := Nat.mul_pos hn (by omega)
  have h₀ : 200 * n * 4 * X + 4 < X ^ 4 := by nlinarith [Nat.mul_le_mul hX₂ h_step_55679]
  have h₁ : 2 ^ 4 * X ^ (200 * n * 4) < 2 ^ (X ^ 4) := aux_lt_lem_782 h₀
  rw [← pow_mul] at hp
  rw [show (2 : ℕ) ^ 4 = 16 by norm_num] at h₁
  have h₂ : 2 ^ (p + 1) < 2 ^ (X ^ 4) := by
    rw [pow_succ]
    omega
  have h₃ := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h₂
  omega

private theorem finrank_log_le_of_number_field_lem_17 (F : Type) [Field F] [NumberField F] :
    (aux_decl_193 F : ℝ) ≤ 3 * (1 + Real.log (finrank ℚ F)) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 (finrank ℚ F) = k := ⟨_, rfl⟩
  have h_step_24235 : (aux_decl_193 F : ℝ) = k + 2 := by
    unfold aux_decl_193
    rw [hk]
    push_cast
    ring
  rw [h_step_24235]
  rcases Nat.lt_or_ge 1 (finrank ℚ F) with h | h
  · have h₁ : 2 ^ (k - 1) < finrank ℚ F := by
      have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
      rwa [hk, Nat.pred_eq_sub_one] at this
    have h₂ : (2 : ℝ) ^ (k - 1) < (finrank ℚ F : ℝ) := by exact_mod_cast h₁
    have h₃ := Real.log_lt_log (by positivity) h₂
    rw [Real.log_pow] at h₃
    have h₄ := Real.log_two_gt_d9
    have h₅ : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ k - 1 + 1)
    have h₆ : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h₄.le h₆]
  · have hk₀ : k = 0 := by
      rw [← hk]
      exact Nat.clog_of_right_le_one h 2
    rw [hk₀]
    push_cast
    linarith

private theorem aux_le_lem_100 {n p r Q V X : ℕ} (hn : 1 ≤ n) (hX : 1 ≤ X) (h_step_12133 : Q ≤ X)
    (hV : V ≤ X ^ 13) (hp : p + 1 ≤ X ^ 4) (hr : r + 1 ≤ X ^ 2) :
    Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ X ^ (200 * n) :=
  calc Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n)
      ≤ X ^ 100 * X ^ 13 * ((X ^ 4) ^ n * (X ^ 2) ^ n) := by gcongr
    _ = X ^ (113 + 6 * n) := by ring
    _ ≤ X ^ (200 * n) := Nat.pow_le_pow_right hX (by omega)

private theorem aux_sym_10940 {n X U : ℕ} (hX : 100 ≤ X) (h_step_42654 : n ≤ X) (hn : 1 ≤ n)
    (hU : X ^ (200 * n) = U) : 10 ^ 6 * (aux_sym_5687 2000 n + 1) ^ 3 ≤ U ^ 60 := by
  have h_step_11741 : aux_sym_5687 2000 n ≤ n + 2000 := by
    unfold aux_sym_5687
    omega
  have hX₂ : 10000 ≤ X ^ 2 := by nlinarith
  have hX₃ : 1000000 ≤ X ^ 3 := by nlinarith
  have h_step_33849 : aux_sym_5687 2000 n + 1 ≤ X ^ 3 := by nlinarith
  have h₁₀ : 10 ^ 6 ≤ X ^ 3 := by
    norm_num
    exact hX₃
  calc 10 ^ 6 * (aux_sym_5687 2000 n + 1) ^ 3 ≤ X ^ 3 * (X ^ 3) ^ 3 :=
        Nat.mul_le_mul h₁₀ (Nat.pow_le_pow_left h_step_33849 3)
    _ = X ^ 12 := by ring
    _ ≤ X ^ (200 * n * 60) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    _ = U ^ 60 := by rw [← hU, pow_mul]

private theorem aux_le_lem_1305 {Q c n K E B U : ℕ} {a : ℝ} (ha : 1 ≤ a) (hca : (c : ℝ) ≤ 2 * a)
    (hQ : 1 ≤ Q) (hE : 12000 * n * K ≤ E) (hB : B = (2 * Q) ^ E)
    (hU : (Q * c) ^ (200 * n) = U) : (U : ℝ) ^ (60 * K) ≤ B * a ^ E := by
  have e₁ : (U : ℝ) ^ (60 * K) = (Q : ℝ) ^ (12000 * n * K) * (c : ℝ) ^ (12000 * n * K) := by
    rw [← hU, Nat.cast_pow, Nat.cast_mul, ← pow_mul, mul_pow]
    have e : 200 * n * (60 * K) = 12000 * n * K := by ring
    rw [e]
  have e₂ : (B : ℝ) = (2 * (Q : ℝ)) ^ E := by
    rw [hB]
    push_cast
    ring
  have hQ₁ : (1 : ℝ) ≤ 2 * Q := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  rw [e₁, e₂]
  calc (Q : ℝ) ^ (12000 * n * K) * (c : ℝ) ^ (12000 * n * K)
      ≤ (Q : ℝ) ^ (12000 * n * K) * (2 * a) ^ (12000 * n * K) := by gcongr
    _ = (2 * (Q : ℝ)) ^ (12000 * n * K) * a ^ (12000 * n * K) := by ring
    _ ≤ (2 * (Q : ℝ)) ^ E * a ^ E := by gcongr

private theorem aux_le_lem_4795 {Q c n K E B U : ℕ} {a : ℝ} (ha : 1 ≤ a) (hca : (c : ℝ) ≤ 2 * a)
    (hQ : 2 ≤ Q)
    (hK : n + 1 ≤ K) (h_step_8498 : E = 12000 * n * K ^ 2) (hB : B = (2 * Q) ^ E)
    (hU : (Q * c) ^ (200 * n) = U) :
    ((U : ℝ) ^ 60 * 3 ^ (100 * n ^ 2)) ^ K ≤ B * a ^ E := by
  have hsum : 12000 * n * K + 100 * n ^ 2 * K ≤ E := by
    rw [h_step_8498]
    calc _ ≤ 12000 * n * K * (n + 1) := by nlinarith [Nat.zero_le (n ^ 2 * K)]
      _ ≤ 12000 * n * K * K := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h₃ : (2 * Q) ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) ≤ B := by
    rw [hB]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans
      ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) hsum))
  rw [mul_pow, ← pow_mul, ← pow_mul]
  calc _ ≤ ((2 * Q) ^ (12000 * n * K) : ℕ) * a ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) :=
        mul_le_mul_of_nonneg_right (aux_le_lem_1305 ha hca (by omega) le_rfl rfl hU) (by positivity)
    _ = ((2 * Q) ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) : ℕ) * a ^ (12000 * n * K) := by
      push_cast; ring
    _ ≤ B * a ^ E := mul_le_mul (Nat.cast_le.2 h₃)
        (pow_le_pow_right₀ ha ((Nat.le_add_right _ _).trans hsum)) (by positivity) (by positivity)

private theorem aux_le_lem_9731 (F : Type) [Field F] [NumberField F] : 0 ≤ numberFieldFinrankLogDef_102 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem finrank_log_le_of_number_field_lem_10 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have h : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  linarith [Real.log_nonneg h]

private theorem finrank_log_le_of_number_field_lem_5 (F : Type) [Field F] [NumberField F] :
    0 ≤ logDef_110 F ∧
      logDef_110 F ≤ 5 * (1 + Real.log (finrank ℚ F)) + 2 * numberFieldFinrankLogDef_102 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hd₀ : (0 : ℝ) < finrank ℚ F := by linarith
  have hL := Real.log_nonneg hd
  have hD := aux_le_lem_9731 F
  have e : Real.log (3 * finrankExpDef F) =
      Real.log 6 + 2 * Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F := by
    unfold finrankExpDef
    rw [show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F) by ring]
    rw [Real.log_mul (mul_pos (by norm_num) (pow_pos hd₀ 2)).ne' (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (pow_pos hd₀ 2).ne', Real.log_pow, Real.log_exp]
    push_cast
    ring
  have h₆ : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  have h_step_8865 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  unfold logDef_110
  rw [e]
  constructor <;> linarith

private theorem aux_le_lem_7242 {r n c d X : ℕ} (hr : r ≤ 40 * n * d) (hd : d ≤ 3 * c)
    (hnc : 100 * (n * c) ≤ X) (hX : 100 ≤ X) : r + 1 ≤ X ^ 2 := by
  have h₁ : 40 * n * d ≤ 120 * (n * c) :=
    calc 40 * n * d ≤ 40 * n * (3 * c) := Nat.mul_le_mul_left _ hd
      _ = 120 * (n * c) := by ring
  have h₂ : 100 * X ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right X hX
  omega

private theorem aux_lem_23 {q u b a D s f e J : ℝ} (hq : 0 ≤ q) (hs : s ≤ 5 * a + 2 * D)
    (h₀ : 0 ≤ 5 * a + 9 * a ^ 2 + f) (h₁ : 5 * a + 9 * a ^ 2 + f ≤ u ^ 3) (h_step_22354 : q ≤ u)
    (h₃ : 3 * q ≤ b) (hD : 0 ≤ D) (h_step_12282 : u ^ 4 ≤ e) (aux_sym_5952 : b * D + e ≤ J) :
    q * (s + (9 * a ^ 2 + D) + f) ≤ J := by
  have hu : 0 ≤ u := hq.trans h_step_22354
  have h₄ := mul_le_mul_of_nonneg_left hs hq
  have h₅ : q * (5 * a + 9 * a ^ 2 + f) ≤ u ^ 4 :=
    calc q * (5 * a + 9 * a ^ 2 + f) ≤ u * u ^ 3 := mul_le_mul h_step_22354 h₁ h₀ hu
      _ = u ^ 4 := by ring
  have h₆ := mul_le_mul_of_nonneg_right h₃ hD
  linarith

private theorem aux_lem_239 {w s ℓ a D u b e J : ℝ} (hw : 0 ≤ w) (hs : s ≤ 5 * a + 2 * D)
    (hℓ : ℓ ≤ u ^ 13) (hau : a ≤ u) (h_step_22072 : u ≤ u ^ 13) (hu : 24 * u ^ 13 ≤ u ^ 14)
    (h_step_12282 : u ^ 14 ≤ e) (he : 0 ≤ e) (hb : 1 ≤ b) (hD : 0 ≤ D) (aux_sym_5952 : b * D + e ≤ J) :
    4 * (w * (s + ℓ)) ≤ 10 * w * J := by
  have h₁ := mul_le_mul_of_nonneg_right hb hD
  have h₂ : 4 * (s + ℓ) ≤ 10 * J := by linarith
  calc 4 * (w * (s + ℓ)) = w * (4 * (s + ℓ)) := by ring
    _ ≤ w * (10 * J) := mul_le_mul_of_nonneg_left h₂ hw
    _ = 10 * w * J := by ring

theorem aux_lem_17439 : auxDef_11197 := by
  intro F _ _ n m J hn hnm aux_sym_5952
  have hm : 1 ≤ m := hn.trans_le hnm
  obtain ⟨Q, hQ⟩ : ∃ Q, 100 * m ^ 3 = Q := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, aux_sym_5167.E.AuxNs6720.auxDef_154 n * 530 = K := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, auxDef_5922 n = E := ⟨_, rfl⟩
  obtain ⟨B, aux_sym_6184⟩ : ∃ B, auxDef_10138 n m = B := ⟨_, rfl⟩
  have h_step_8498 : E = 12000 * n * K ^ 2 := by
    rw [← hE, ← hK]
    rfl
  have hB : B = (2 * Q) ^ E := by
    rw [← aux_sym_6184, auxDef_10138, hE, ← hQ]
    congr 1
    ring
  unfold numberFieldFinrankLogDef_71 at aux_sym_5952
  rw [hE, aux_sym_6184] at aux_sym_5952
  rw [hQ, aux_sym_6184]
  have h_step_53575 : 100 ≤ Q := by
    have := Nat.one_le_pow 3 m hm
    omega
  have h_step_46134 : 100 * n ≤ Q := by
    rw [← hQ]
    exact Nat.mul_le_mul_left 100 (hnm.trans (Nat.le_self_pow (by norm_num) m))
  have h_step_16473 : n ≤ Q := by omega
  have aux_sym_2065 : n + 4 ≤ K := by
    rw [← hK, aux_sym_5167.E.AuxNs6720.auxDef_154]
    omega
  have hK₂ : K ≤ K ^ 2 := Nat.le_self_pow two_ne_zero K
  have h_step_49224 : 100 ≤ E := by
    rw [h_step_8498]
    nlinarith
  have h_step_1730 : 12000 * n * K ≤ E := by
    rw [h_step_8498]
    exact Nat.mul_le_mul_left _ hK₂
  refine ⟨?_, ?_⟩
  · rw [hB]
    calc Q ^ 13 ≤ (2 * Q) ^ 13 := Nat.pow_le_pow_left (by omega) 13
      _ ≤ (2 * Q) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨a, h_step_6211⟩ : ∃ a, 1 + Real.log (finrank ℚ F) = a := ⟨_, rfl⟩
  obtain ⟨D, h_step_29743⟩ : ∃ D, numberFieldFinrankLogDef_102 F = D := ⟨_, rfl⟩
  rw [h_step_6211, h_step_29743] at aux_sym_5952
  have ha : 1 ≤ a := h_step_6211 ▸ finrank_log_le_of_number_field_lem_10 F
  have hD : 0 ≤ D := h_step_29743 ▸ aux_le_lem_9731 F
  obtain ⟨c, hc⟩ : ∃ c, ⌈a⌉₊ = c := ⟨_, rfl⟩
  have hac : a ≤ c := hc ▸ Nat.le_ceil a
  have hc₁ : 1 ≤ c := by exact_mod_cast ha.trans hac
  have hca : (c : ℝ) ≤ 2 * a := by
    have := hc ▸ Nat.ceil_lt_add_one (zero_le_one.trans ha)
    linarith
  have h_step_24235 : aux_decl_193 F ≤ 3 * c := by
    have h := finrank_log_le_of_number_field_lem_17 F
    rw [h_step_6211] at h
    have h' : (aux_decl_193 F : ℝ) ≤ 3 * c := h.trans (by linarith)
    exact_mod_cast h'
  obtain ⟨X, hX⟩ : ∃ X, Q * c = X := ⟨_, rfl⟩
  have h_step_12133 : Q ≤ X := hX ▸ Nat.le_mul_of_pos_right Q hc₁
  have h_step_31711 : 100 * c ≤ X := hX ▸ Nat.mul_le_mul_right c h_step_53575
  have hnc : 100 * n * c ≤ X := hX ▸ Nat.mul_le_mul_right c h_step_46134
  have h_step_33784 : 100 ≤ X := h_step_53575.trans h_step_12133
  have h_step_42654 : n ≤ X := h_step_16473.trans h_step_12133
  have h_step_26865 : 100 * X ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right X h_step_33784
  obtain ⟨U, hU⟩ : ∃ U, X ^ (200 * n) = U := ⟨_, rfl⟩
  have h_step_26043 : X ^ 2 ≤ U := hU ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_36681 : X ≤ U := (Nat.le_self_pow two_ne_zero X).trans h_step_26043
  have h_step_45723 : 400 ≤ U := by omega
  have hU₁ : (1 : ℝ) ≤ U := by exact_mod_cast (by omega : 1 ≤ U)
  have h_step_32526 : (400 : ℝ) ≤ U := by exact_mod_cast h_step_45723
  obtain ⟨V, hV⟩ : ∃ V, 10 ^ 13 * n ^ 6 * aux_decl_193 F ^ 2 = V := ⟨_, rfl⟩
  have h_step_21079 : 2 ≤ aux_decl_193 F := by
    unfold aux_decl_193
    omega
  have h_step_39105 : V ≤ X ^ 13 := by
    have h₁ : n ^ 6 ≤ n ^ 13 := Nat.pow_le_pow_right hn (by norm_num)
    have h₂ : c ^ 2 ≤ c ^ 13 := Nat.pow_le_pow_right hc₁ (by norm_num)
    rw [← hV, ← hX]
    calc 10 ^ 13 * n ^ 6 * aux_decl_193 F ^ 2 ≤ 10 ^ 13 * n ^ 6 * (3 * c) ^ 2 := by gcongr
      _ = 9 * 10 ^ 13 * (n ^ 6 * c ^ 2) := by ring
      _ ≤ 100 ^ 13 * (n ^ 13 * c ^ 13) := by
        gcongr
        norm_num
      _ = (100 * n) ^ 13 * c ^ 13 := by ring
      _ ≤ (Q * c) ^ 13 := by
        rw [mul_pow Q]
        gcongr
  have h_step_7537 : 8 ≤ V := by
    have hx : 1 ≤ n ^ 6 * aux_decl_193 F ^ 2 := Nat.mul_pos (pow_pos hn 6) (pow_pos (by omega) 2)
    rw [← hV, mul_assoc]
    calc 8 ≤ 10 ^ 13 * 1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ hx
  obtain ⟨p, hp⟩ : ∃ p, Nat.log 2 (8 * U ^ 4) = p := ⟨_, rfl⟩
  obtain ⟨j₀, hj⟩ : ∃ j₀, Nat.log 2 (2 * Q ^ 42) = j₀ := ⟨_, rfl⟩
  obtain ⟨hp₁, hp₂⟩ :=
    hp ▸ log_le_lem_473 (y := 8 * U ^ 4) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)).ne'
  obtain ⟨hj₁, hj₂⟩ :=
    hj ▸ log_le_lem_473 (y := 2 * Q ^ 42) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 42)).ne'
  have hpX : p + 1 ≤ X ^ 4 := aux_le_lem_655 h_step_33784 hn h_step_42654 (hU ▸ hp₁)
  have h_step_40890 : ∀ r : ℕ, r ≤ 40 * n * aux_decl_193 F →
      Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U := by
    intro r hr
    have hr₂ : r + 1 ≤ X ^ 2 :=
      aux_le_lem_7242 hr h_step_24235 (by rw [← mul_assoc]; exact hnc) h_step_33784
    exact hU ▸ aux_le_lem_100 hn (by omega) h_step_12133 h_step_39105 hpX hr₂
  have h_step_2030 : (U : ℝ) ^ (60 * K) ≤ B * a ^ E :=
    aux_le_lem_1305 ha hca (by omega) h_step_1730 hB (hX ▸ hU)
  have hB₁ : (1 : ℝ) ≤ B := by
    have : 1 ≤ B := hB ▸ Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hJs : (B : ℝ) * D + B * a ^ E ≤ J := by
    rw [← mul_add]
    exact aux_sym_5952
  have hBD : 0 ≤ (B : ℝ) * D := mul_nonneg (by linarith) hD
  obtain ⟨t, hUt, aux_sym_9582, h_step_47722⟩ := AuxNs6095.aux_lem_24531 n ((U : ℝ) ^ 60) J hn (one_le_pow₀ hU₁) (by
    rw [hK]
    exact (aux_le_lem_4795 ha hca (by omega) (by omega) h_step_8498 hB (hX ▸ hU)).trans (by linarith))
  have hcU : (c : ℝ) ≤ U := by exact_mod_cast (by omega : c ≤ U)
  have haU : a ≤ U := hac.trans hcU
  have h_step_27764 : (U : ℝ) ≤ (U : ℝ) ^ 2 := le_self_pow₀ hU₁ (by norm_num)
  have h_step_832 : 400 * (U : ℝ) ^ 2 ≤ (U : ℝ) ^ 3 := by
    rw [show (U : ℝ) ^ 3 = U * U ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right h_step_32526 (by positivity)
  have h_step_29993 : (U : ℝ) ^ 4 ≤ (U : ℝ) ^ (60 * K) := pow_le_pow_right₀ hU₁ (by omega)
  have h_step_3545 : (U : ℝ) ^ 14 ≤ (U : ℝ) ^ (60 * K) := pow_le_pow_right₀ hU₁ (by omega)
  have h_step_55636 : 24 * (U : ℝ) ^ 13 ≤ (U : ℝ) ^ 14 := by
    rw [show (U : ℝ) ^ 14 = U * U ^ 13 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_step_7848 : (U : ℝ) ≤ (U : ℝ) ^ 13 := le_self_pow₀ hU₁ (by norm_num)
  obtain ⟨h_step_11691, hS₁⟩ := finrank_log_le_of_number_field_lem_5 F
  rw [h_step_6211, h_step_29743] at hS₁
  have aux_sym_2575 : aux_sym_9469 F = 9 * a ^ 2 + D := by
    rw [← h_step_6211, ← h_step_29743]
    rfl
  have h_step_24349 : numberFieldDef_55 F n ≤ (U : ℝ) := by
    have h₁ : 100 * n * aux_decl_193 F ≤ X ^ 2 :=
      calc 100 * n * aux_decl_193 F ≤ 100 * n * (3 * c) := Nat.mul_le_mul_left _ h_step_24235
        _ = 3 * (100 * n * c) := by ring
        _ ≤ 100 * X := by omega
        _ ≤ X ^ 2 := h_step_26865
    have h₂ : (100 * n * aux_decl_193 F) ^ (n + 3) ≤ U :=
      calc (100 * n * aux_decl_193 F) ^ (n + 3) ≤ (X ^ 2) ^ (n + 3) := Nat.pow_le_pow_left h₁ _
        _ = X ^ (2 * n + 6) := by ring
        _ ≤ X ^ (200 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = U := hU
    unfold numberFieldDef_55
    exact_mod_cast h₂
  have h_step_39099 : 0 ≤ numberFieldDef_55 F n := by
    unfold numberFieldDef_55
    positivity
  have h_step_7095 : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U :=
      hU ▸ (Nat.pow_le_pow_left h_step_12133 100).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast this
  have h_step_13960 : 3 * (Q : ℝ) ^ 100 ≤ B := by
    have : 3 * Q ^ 100 ≤ B := by
      rw [hB]
      calc 3 * Q ^ 100 ≤ 2 ^ 100 * Q ^ 100 := Nat.mul_le_mul_right _ (by norm_num)
        _ = (2 * Q) ^ 100 := (mul_pow 2 Q 100).symm
        _ ≤ (2 * Q) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hsize : (Q : ℝ) ^ 100 * (logDef_110 F + aux_sym_9469 F + numberFieldDef_55 F n) ≤ J := by
    rw [aux_sym_2575]
    have ha₂ : a ^ 2 ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) haU 2
    have h₁ : 5 * a + 9 * a ^ 2 + numberFieldDef_55 F n ≤ (U : ℝ) ^ 3 := by linarith
    have h₀ : 0 ≤ 5 * a + 9 * a ^ 2 + numberFieldDef_55 F n := by
      have := sq_nonneg a
      linarith
    exact aux_lem_23 (by positivity) hS₁ h₀ h₁ h_step_7095 h_step_13960 hD (h_step_29993.trans h_step_2030) hJs
  have h_step_14343 : Real.log (((U ^ 13 : ℕ) : ℝ) + 1) ≤ (U : ℝ) ^ 13 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((U ^ 13 : ℕ) : ℝ) + 1 by positivity)
    push_cast at this ⊢
    linarith
  have hlift : 4 * numberFieldLogDef_23 F n (U ^ 13) ≤ V * J := by
    have hw : (0 : ℝ) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * (aux_decl_193 F : ℝ) ^ 2 := by positivity
    have hVr : (V : ℝ) = 10 * (10 ^ 12 * (n : ℝ) ^ 6 * (aux_decl_193 F : ℝ) ^ 2) := by
      rw [← hV]
      push_cast
      ring
    unfold numberFieldLogDef_23
    rw [hVr]
    exact aux_lem_239 hw hS₁ h_step_14343 haU h_step_7848 h_step_55636 (h_step_3545.trans h_step_2030) (by linarith) hB₁ hD hJs
  have h_step_52426 : aux_decl_193 F ≤ U := by omega
  have aux_sym_8921 : aux_sym_5225 F ≤ t := by
    have h₁ : 10 * a ≤ (X : ℝ) := by
      have : ((100 * c : ℕ) : ℝ) ≤ X := by exact_mod_cast h_step_31711
      push_cast at this
      linarith
    have h₂ : (X : ℝ) ^ 2 ≤ U := by exact_mod_cast h_step_26043
    have h₃ : aux_sym_5225 F = 100 * a ^ 2 := by
      rw [← h_step_6211]
      rfl
    rw [h₃]
    calc 100 * a ^ 2 = (10 * a) ^ 2 := by ring
      _ ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h₁ 2
      _ ≤ U := h₂
      _ ≤ (U : ℝ) ^ 60 := le_self_pow₀ hU₁ (by norm_num)
      _ ≤ _ := hUt
  have h_step_38340 : numberFieldFinrankLogDef_102 F ≤ aux_sym_9469 F := by
    rw [aux_sym_2575, h_step_29743]
    have := sq_nonneg a
    linarith
  have h_step_29544 : 10 ^ 6 * ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 ≤ t := by
    have h₁ : ((10 ^ 6 * (aux_sym_5687 2000 n + 1) ^ 3 : ℕ) : ℝ) ≤ ((U ^ 60 : ℕ) : ℝ) := by
      exact_mod_cast aux_sym_10940 h_step_33784 h_step_42654 hn hU
    push_cast at h₁
    have e : (10 : ℝ) ^ 6 = 1000000 := by norm_num
    rw [e]
    exact h₁.trans hUt
  exact ⟨V, U, p, j₀, t, ⟨h_step_53575, hn, h_step_16473, h_step_7537, hUt⟩,
    ⟨by omega, hp₁, by omega, hj₁, aux_le_lem_757 h_step_53575 hj₁⟩, h_step_40890, ⟨h_step_52426, aux_sym_8921⟩,
    ⟨hlift, h_step_11691, h_step_38340, hsize⟩, ⟨h_step_29544, aux_sym_9582, h_step_47722⟩⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
