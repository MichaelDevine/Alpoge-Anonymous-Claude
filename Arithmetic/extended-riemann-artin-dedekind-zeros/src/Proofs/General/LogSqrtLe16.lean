module

public import Proofs.General.SqrtLe9

@[expose] public section

namespace aux_sym_10207.AuxNs200.AuxNs1625.LogSqrtNs6

theorem log_le_lem_761 {h T : ℝ} (hh : 1 ≤ h) (hT : 100 ≤ T) : 1 ≤ Real.log (h * T) := by
  rw [Real.le_log_iff_exp_le (mul_pos (by linarith) (by linarith))]
  have := Real.exp_one_lt_d9
  nlinarith

theorem aux_le_lem_9651 {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10000) : Real.sqrt η ≤ 1 / 100 ∧ η ≤ Real.sqrt η := by
  have hs : Real.sqrt η ≤ 1 / 100 := by
    calc Real.sqrt η ≤ Real.sqrt ((1 / 100) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 100 := Real.sqrt_sq (by norm_num)
  refine ⟨hs, ?_⟩
  have := Real.mul_self_sqrt h0.le
  have := Real.sqrt_nonneg η
  nlinarith

theorem aux_le_lem_6737 {ε s n q C : ℝ} (hε0 : 0 ≤ ε) (hs : 0 ≤ s) (hn : 1 ≤ n) (hq : 20 * n ≤ q) (hC : C ≤ n)
    (h : (ε + s) * n * q ^ 2 ≤ n ^ 2) : C * ε ≤ 1 / 400 := by
  have aux_sym_1930 : 0 ≤ n := by linarith
  have aux_sym_1323 : ε * n * q ^ 2 ≤ n ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) aux_sym_1930) (sq_nonneg _)) h
  have aux_sym_1492 : ε * n * (20 * n) ^ 2 ≤ ε * n * q ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hq 2) (mul_nonneg hε0 aux_sym_1930)
  have aux_sym_4257 : ε * (400 * n) * n ^ 2 ≤ 1 * n ^ 2 := by nlinarith
  have aux_sym_9620 : ε * (400 * n) ≤ 1 := le_of_mul_le_mul_right aux_sym_4257 (pow_pos (by linarith) 2)
  nlinarith [mul_le_mul_of_nonneg_right hC hε0]

theorem aux_lem_99 {lo C n a q q₁ L : ℝ} (h_step_14704 : 0 < L) (aux_sym_9303 : L ≤ 1) (h_step_9951 : 0 ≤ C * n) (hn : 0 ≤ n) (ha : 0 ≤ a)
    (hdiff : q - q₁ ≤ C * n) (hlo : lo + (C + 20) * n + 4 * a ≤ q * L) : lo ≤ (q₁ - 3 * a - 8 * n) * L := by
  have h1 : (q - C * n) * L ≤ q₁ * L := mul_le_mul_of_nonneg_right (by linarith) h_step_14704.le
  have h2 : (3 * a + 8 * n) * L ≤ 3 * a + 8 * n := mul_le_of_le_one_right (by linarith) aux_sym_9303
  have h3 : C * n * L ≤ C * n := mul_le_of_le_one_right h_step_9951 aux_sym_9303
  nlinarith

theorem aux_le_lem_9037 {S D C h W ρ X Θ : ℝ} (hΘ : 100 ≤ Θ) (hS0 : 0 ≤ S) (hS : S ≤ 2 * Θ) (hD0 : 0 ≤ D)
    (hD : D ≤ h * Θ) (aux_sym_9176 : 0 ≤ C) (h_step_36125 : C ≤ Θ) (hh : 0 ≤ h) (h_step_30850 : 0 ≤ W) (hW : W ≤ Θ) (h_step_22640 : 0 ≤ ρ)
    (hρ : ρ ≤ 2 * Θ) (h_step_54353 : 0 ≤ X) (hX : X ≤ 2 * Θ) :
    0 ≤ S * D + C * h * W * ρ * X ∧ S * D + C * h * W * ρ * X + h ≤ h * Θ ^ 6 := by
  have h_step_23845 : 0 ≤ Θ := by linarith
  have t1 : S * D ≤ 2 * Θ * (h * Θ) := mul_le_mul hS hD hD0 (by linarith)
  have p1 : 0 ≤ C * h := mul_nonneg aux_sym_9176 hh
  have p2 : 0 ≤ C * h * W := mul_nonneg p1 h_step_30850
  have aux_sym_838 : 0 ≤ C * h * W * ρ := mul_nonneg p2 h_step_22640
  have t2 : C * h * W * ρ * X ≤ Θ * h * Θ * (2 * Θ) * (2 * Θ) := by
    have a1 := mul_le_mul_of_nonneg_right h_step_36125 hh
    have a2 := mul_le_mul a1 hW h_step_30850 (mul_nonneg h_step_23845 hh)
    have a3 := mul_le_mul a2 hρ h_step_22640 (mul_nonneg (mul_nonneg h_step_23845 hh) h_step_23845)
    exact mul_le_mul a3 hX h_step_54353 (mul_nonneg (mul_nonneg (mul_nonneg h_step_23845 hh) h_step_23845) (by linarith))
  refine ⟨add_nonneg (mul_nonneg hS0 hD0) (mul_nonneg aux_sym_838 h_step_54353), ?_⟩
  have h_step_8675 : 10000 ≤ Θ ^ 2 := by nlinarith
  have h_step_26633 : 0 ≤ h * Θ ^ 4 := mul_nonneg hh (by positivity)
  have aux_sym_5336 : h * Θ ^ 4 * 10000 ≤ h * Θ ^ 4 * Θ ^ 2 := mul_le_mul_of_nonneg_left h_step_8675 h_step_26633
  have aux_sym_5555 : h * 1 ≤ h * Θ ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hh
  have aux_sym_3657 : h * Θ ^ 2 ≤ h * Θ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hh
  nlinarith

theorem aux_le_lem_5023 {N D Y C h W n ε E Θ : ℝ} (hΘ : 100 ≤ Θ) (aux_sym_6804 : 0 ≤ N) (hN : N ≤ Θ ^ 451)
    (hD : D ≤ h * Θ ^ 6) (hY : 0 ≤ Y) (aux_sym_9176 : 0 ≤ C) (hC : C ≤ Θ) (hh : 0 ≤ h) (h_step_30850 : 0 ≤ W) (hW : W ≤ Θ)
    (aux_sym_1930 : 0 ≤ n) (hn : n ≤ Θ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (h_step_4308 : 0 ≤ E) (hE : E ≤ Θ) :
    N * (D - Y) + C * h * W * N * (n ^ 2 + ε * n * E ^ 2) ≤ h * Θ ^ 700 := by
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  have aux_sym_8279 : 0 ≤ h * Θ ^ 6 := mul_nonneg hh (by positivity)
  have p1 : N * (D - Y) ≤ Θ ^ 451 * (h * Θ ^ 6) :=
    (mul_le_mul_of_nonneg_left (by linarith) aux_sym_6804).trans (mul_le_mul_of_nonneg_right hN aux_sym_8279)
  have a1 : n ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ aux_sym_1930 hn 2
  have a2 : ε * n * E ^ 2 ≤ 1 * Θ * Θ ^ 2 :=
    mul_le_mul (mul_le_mul hε hn aux_sym_1930 zero_le_one) (pow_le_pow_left₀ h_step_4308 hE 2) (sq_nonneg _) (by positivity)
  have a3 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have aux_sym_6438 : n ^ 2 + ε * n * E ^ 2 ≤ 2 * Θ ^ 3 := by nlinarith
  have aux_sym_6135 : 0 ≤ n ^ 2 + ε * n * E ^ 2 := by positivity
  have p2 : C * h * W * N * (n ^ 2 + ε * n * E ^ 2) ≤ Θ * h * Θ * Θ ^ 451 * (2 * Θ ^ 3) := by
    have aux_sym_8407 := mul_le_mul_of_nonneg_right hC hh
    have aux_sym_6691 := mul_le_mul aux_sym_8407 hW h_step_30850 (mul_nonneg h_step_23845 hh)
    have aux_sym_5404 := mul_le_mul aux_sym_6691 hN aux_sym_6804 (mul_nonneg (mul_nonneg h_step_23845 hh) h_step_23845)
    exact mul_le_mul aux_sym_5404 aux_sym_6438 aux_sym_6135 (by positivity)
  have k : Θ ^ 457 + 2 * Θ ^ 456 ≤ Θ ^ 700 := by
    have e1 : Θ ^ 457 = Θ ^ 456 * Θ := pow_succ _ _
    have e2 : Θ ^ 458 = Θ ^ 456 * Θ ^ 2 := by ring
    have c1 : Θ ^ 456 * Θ + 2 * Θ ^ 456 ≤ Θ ^ 456 * Θ ^ 2 := by
      have : 0 ≤ Θ ^ 456 := by positivity
      have q : Θ + 2 ≤ Θ ^ 2 := by nlinarith
      calc Θ ^ 456 * Θ + 2 * Θ ^ 456 = Θ ^ 456 * (Θ + 2) := by ring
        _ ≤ Θ ^ 456 * Θ ^ 2 := mul_le_mul_of_nonneg_left q this
    have c2 : Θ ^ 458 ≤ Θ ^ 700 := pow_le_pow_right₀ h_step_36657 (by norm_num)
    calc Θ ^ 457 + 2 * Θ ^ 456 = Θ ^ 456 * Θ + 2 * Θ ^ 456 := by rw [e1]
      _ ≤ Θ ^ 456 * Θ ^ 2 := c1
      _ = Θ ^ 458 := by ring
      _ ≤ Θ ^ 700 := c2
  have k' := mul_le_mul_of_nonneg_left k hh
  nlinarith

theorem aux_le_lem_3716 {Θ T o s : ℝ} (hΘ : 100 ≤ Θ) (hT : 1 ≤ T) (h_step_35932 : Θ ^ 228 ≤ T ^ (3 / 20 : ℝ)) (h_step_6475 : 0 ≤ o)
    (ho : o ≤ T ^ (-(13 / 20 : ℝ))) (hs0 : 0 ≤ s) (hs : s ≤ Θ ^ 226) :
    Θ * o + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    s * (Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    s * (Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ)) ≤
      Θ ^ 300 * (o + T ^ (-(9 / 10 : ℝ))) := by
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have key : ∀ x, x ≤ Θ ^ 227 * T ^ (-(13 / 20 : ℝ)) + 3 * Θ ^ 226 * T ^ (-(9 / 10 : ℝ)) →
      x ≤ T ^ (-(1 / 2 : ℝ)) := fun x hx => SqrtNs6.aux_sym_6813 hΘ hT h_step_35932 hx
  have ha0 : 0 ≤ T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  have aux_sym_989 : 0 ≤ T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  generalize T ^ (-(13 / 20 : ℝ)) = a at *
  generalize T ^ (-(9 / 10 : ℝ)) = b at *
  have h_step_3540 : Θ ≤ Θ ^ 227 := le_self_pow₀ h_step_36657 (by norm_num)
  have h_step_53819 : 1 ≤ Θ ^ 226 := one_le_pow₀ h_step_36657
  have h_step_45931 : Θ ^ 227 = Θ ^ 226 * Θ := pow_succ _ _
  have h_step_13920 : Θ * o ≤ Θ * a := mul_le_mul_of_nonneg_left ho h_step_23845
  have h_step_11001 : Θ * a ≤ Θ ^ 227 * a := mul_le_mul_of_nonneg_right h_step_3540 ha0
  have hb : b ≤ Θ ^ 226 * b := by nlinarith
  have h2 : Θ * o + b + b ≤ Θ ^ 227 * a + 3 * Θ ^ 226 * b := by nlinarith
  have h3 : s * (Θ * o + b + b) ≤ Θ ^ 226 * (Θ * o + b + b) :=
    mul_le_mul_of_nonneg_right hs (by nlinarith)
  refine ⟨key _ (by linarith), key _ h2, key _ ?_, ?_⟩
  · have : Θ ^ 226 * (Θ * o + b + b) ≤ Θ ^ 226 * (Θ * a + b + b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : Θ ^ 226 * (Θ * a + b + b) = Θ ^ 227 * a + 2 * (Θ ^ 226 * b) := by rw [h_step_45931]; ring
    nlinarith
  · have e : Θ ^ 226 * (Θ * o + b + b) = Θ ^ 227 * o + 2 * (Θ ^ 226 * b) := by rw [h_step_45931]; ring
    have h_step_50067 : Θ ^ 227 ≤ Θ ^ 300 := pow_le_pow_right₀ h_step_36657 (by norm_num)
    have aux_sym_2364 : 4 * Θ ^ 226 ≤ Θ ^ 227 := by rw [h_step_45931]; nlinarith
    have aux_sym_1323 : Θ ^ 227 * o ≤ Θ ^ 300 * o := mul_le_mul_of_nonneg_right h_step_50067 h_step_6475
    have aux_sym_1492 : 4 * Θ ^ 226 * b ≤ Θ ^ 300 * b := mul_le_mul_of_nonneg_right (aux_sym_2364.trans h_step_50067) aux_sym_989
    nlinarith

theorem aux_le_lem_87 {n δ δ₁ η s C : ℝ} (hn : 0 ≤ n) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁) (hs : 0 ≤ s) (hη : η ≤ s)
    (hC : 600 ≤ C) :
    Real.sqrt (30 * n * (2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η)) ≤ Real.sqrt (C * n * (δ + δ₁ + s)) := by
  apply Real.sqrt_le_sqrt
  have hX : 0 ≤ n * (δ + δ₁ + s) := mul_nonneg hn (by linarith)
  have aux_sym_5336 : 30 * n * (2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η) ≤ 480 * (n * (δ + δ₁ + s)) := by
    have : 2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η ≤ 16 * (δ + δ₁ + s) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hn]
  have aux_sym_5555 : 480 * (n * (δ + δ₁ + s)) ≤ C * (n * (δ + δ₁ + s)) := mul_le_mul_of_nonneg_right (by linarith) hX
  calc _ ≤ 480 * (n * (δ + δ₁ + s)) := aux_sym_5336
    _ ≤ C * (n * (δ + δ₁ + s)) := aux_sym_5555
    _ = C * n * (δ + δ₁ + s) := by ring

theorem aux_sym_5050 {Θ T N s : ℝ} (hΘ : 100 ≤ Θ) (hT : 1 ≤ T) (h_step_16290 : Θ ^ 460 ≤ T ^ (1 / 2000 : ℝ)) (aux_sym_6804 : 0 ≤ N)
    (hN : N ≤ Θ ^ 451) (hs0 : 0 ≤ s) (hs : s ≤ Θ ^ 226) :
    N ≤ T ^ (1 / 2000 : ℝ) ∧ (Θ ^ 18) ^ 13 * s ≤ Θ ^ 700 ∧ (Θ ^ 18) ^ 11 * N ≤ Θ ^ 700 ∧
      2 * N * T⁻¹ ≤ T ^ (-(1 / 2 : ℝ)) := by
  have h_step_36657 : 1 ≤ Θ := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_37352 : Θ ^ 451 ≤ Θ ^ 460 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  refine ⟨hN.trans (h_step_37352.trans h_step_16290), ?_, ?_, ?_⟩
  · rw [← pow_mul]
    calc Θ ^ (18 * 13) * s ≤ Θ ^ (18 * 13) * Θ ^ 226 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = Θ ^ 460 := by rw [← pow_add]
      _ ≤ Θ ^ 700 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  · rw [← pow_mul]
    calc Θ ^ (18 * 11) * N ≤ Θ ^ (18 * 11) * Θ ^ 451 := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = Θ ^ 649 := by rw [← pow_add]
      _ ≤ Θ ^ 700 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  · have e : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) * T⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add aux_sym_4786]; norm_num
    have h_step_31885 : Θ ^ 452 = Θ ^ 451 * Θ := pow_succ _ _
    have aux_sym_5336 : 2 * N ≤ Θ ^ 452 := by
      have : 0 ≤ Θ ^ 451 := by positivity
      nlinarith
    have aux_sym_5555 : Θ ^ 452 ≤ T ^ (1 / 2000 : ℝ) := (pow_le_pow_right₀ h_step_36657 (by norm_num)).trans h_step_16290
    have aux_sym_3657 : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [e]
    exact mul_le_mul_of_nonneg_right (aux_sym_5336.trans (aux_sym_5555.trans aux_sym_3657)) (inv_nonneg.mpr aux_sym_4786.le)

theorem aux_le_lem_9991 {U t Θ : ℝ} (hΘ : 100 ≤ Θ) (ht : Θ ^ 9 ≤ t) (aux_sym_8118 : t / 8 ≤ U) (aux_sym_3777 : U ≤ t / 4) :
    t / 32 ≤ U ∧ U ≤ t / 2 ∧ t / 32 ≤ U - 3 * Θ ∧ U - 3 * Θ ≤ t / 2 ∧ t / 32 ≤ U - 3 * Θ - Θ ^ 6 ∧
      U - 3 * Θ - Θ ^ 6 ≤ t / 2 ∧ U ≤ t := by
  have h_step_36657 : 1 ≤ Θ := by linarith
  have aux_sym_1340 : Θ ^ 9 = Θ ^ 8 * Θ := pow_succ _ _
  have h_step_21241 : 100 * Θ ^ 8 ≤ Θ ^ 9 := by
    rw [aux_sym_1340]; nlinarith [pow_pos (show (0 : ℝ) < Θ by linarith) 8]
  have aux_sym_5336 : Θ ≤ Θ ^ 8 := le_self_pow₀ h_step_36657 (by norm_num)
  have aux_sym_7150 : Θ ^ 6 ≤ Θ ^ 8 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have aux_sym_5270 : 0 ≤ Θ ^ 6 := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem aux_le_lem_1859 {D h T₁ Q C E n : ℝ} (hh : 0 ≤ h) (hT₁ : 0 ≤ T₁) (hQ : 1 ≤ Q) (hE : 0 ≤ E) (hn : 1 ≤ n)
    (hC : 0 ≤ C) (h_step_11342 : D + h ≤ T₁ + C * h * Q * (E + n ^ 2)) :
    max D 0 + h ≤ T₁ + (C + 600) * h * Q * (E + n ^ 2) := by
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have h_step_852 : 1 ≤ Q * (E + n ^ 2) := by nlinarith
  have k : h ≤ h * (Q * (E + n ^ 2)) := by nlinarith
  have aux_sym_5270 : 0 ≤ C * (h * (Q * (E + n ^ 2))) := mul_nonneg hC (by nlinarith)
  have e1 : C * h * Q * (E + n ^ 2) = C * (h * (Q * (E + n ^ 2))) := by ring
  have e2 : (C + 600) * h * Q * (E + n ^ 2) = C * (h * (Q * (E + n ^ 2))) + 600 * (h * (Q * (E + n ^ 2))) := by
    ring
  rcases le_total D 0 with hD | hD
  · rw [max_eq_right hD]; nlinarith
  · rw [max_eq_left hD]; nlinarith

end aux_sym_10207.AuxNs200.AuxNs1625.LogSqrtNs6
