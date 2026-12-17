module

public import Proofs.Measure.MeasureGaloisNumberField97

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs205.LogNs12

variable {B T : ℝ}

def AuxNs5186 (B T x : ℝ) (i j : ℕ) : Prop := 0 ≤ x ∧ x ≤ B ^ i * T ^ j

theorem AuxNs5186.mono (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j i' j' : ℕ} (h : AuxNs5186 B T x i j)
    (hi : i ≤ i') (hj : j ≤ j') : AuxNs5186 B T x i' j' :=
  ⟨h.1, h.2.trans (mul_le_mul (pow_le_pow_right₀ hB hi) (pow_le_pow_right₀ (by linarith) hj)
    (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))⟩

theorem AuxNs5186.mul (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : AuxNs5186 B T x i j)
    (hy : AuxNs5186 B T y k l) : AuxNs5186 B T (x * y) (i + k) (j + l) := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  calc x * y ≤ (B ^ i * T ^ j) * (B ^ k * T ^ l) :=
        mul_le_mul hx.2 hy.2 hy.1 (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    _ = B ^ (i + k) * T ^ (j + l) := by ring

theorem AuxNs5186.add (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : AuxNs5186 B T x i j)
    (hy : AuxNs5186 B T y k l) : AuxNs5186 B T (x + y) (max i k) (max j l + 1) := by
  have hx' := hx.mono hB hT (le_max_left i k) (le_max_left j l)
  have hy' := hy.mono hB hT (le_max_right i k) (le_max_right j l)
  have h0 : 0 ≤ B ^ max i k * T ^ max j l :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  refine ⟨add_nonneg hx.1 hy.1, ?_⟩
  calc x + y ≤ B ^ max i k * T ^ max j l + B ^ max i k * T ^ max j l := add_le_add hx'.2 hy'.2
    _ ≤ T * (B ^ max i k * T ^ max j l) := by nlinarith
    _ = B ^ max i k * T ^ (max j l + 1) := by ring

theorem AuxNs5186.pow (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : AuxNs5186 B T x i j) (n : ℕ) :
    AuxNs5186 B T (x ^ n) (i * n) (j * n) := by
  refine ⟨pow_nonneg hx.1 n, ?_⟩
  calc x ^ n ≤ (B ^ i * T ^ j) ^ n := pow_le_pow_left₀ hx.1 hx.2 n
    _ = B ^ (i * n) * T ^ (j * n) := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem AuxNs5186.aux_lem_7976 (hT : 2 ≤ T) (a : ℕ) : AuxNs5186 B T (T ^ a) 0 a :=
  ⟨pow_nonneg (by linarith) a, by simp⟩

theorem AuxNs5186.aux_sym_363 (hB : 1 ≤ B) : AuxNs5186 B T B 1 0 := ⟨by linarith, by simp⟩

theorem AuxNs5186.small {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ T) : AuxNs5186 B T x 0 1 :=
  ⟨h0, by simpa using h⟩

theorem AuxNs5186.aux_sym_224 {x y : ℝ} {i j : ℕ} (h0 : 0 ≤ x) (h : x ≤ y) (hy : AuxNs5186 B T y i j) :
    AuxNs5186 B T x i j :=
  ⟨h0, h.trans hy.2⟩

theorem AuxNs5186.aux_decl_95 {x : ℝ} {i j : ℕ} (h1 : 1 ≤ x) (hx : AuxNs5186 B T x i j) :
    AuxNs5186 B T (Real.log x) i j :=
  hx.aux_sym_224 (Real.log_nonneg h1) ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))

theorem AuxNs5186.aux_lem_267 (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : AuxNs5186 B T x i j)
    (hy : AuxNs5186 B T y k l) : AuxNs5186 B T (x / y⁻¹) (i + k) (j + l) := by
  rw [div_inv_eq_mul]
  exact hx.mul hB hT hy

theorem AuxNs5186.aux_lem_32142 (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ}
    (hx : AuxNs5186 B T x i j) (hy : AuxNs5186 B T y k l) (n : ℕ) :
    AuxNs5186 B T (x / y⁻¹ ^ n) (i + k * n) (j + l * n) := by
  rw [inv_pow, div_inv_eq_mul]
  exact hx.mul hB hT (hy.pow hB hT n)

theorem AuxNs5186.aux_lem_8993 (hB : 1 ≤ B) (hT : 2 ≤ T) {x y z : ℝ} {i j k l : ℕ}
    (hx : AuxNs5186 B T x i j) (hyz : AuxNs5186 B T (y * z) k l) (n : ℕ) :
    AuxNs5186 B T (x / (y⁻¹ / z) ^ n) (i + k * n) (j + l * n) := by
  rw [div_eq_mul_inv y⁻¹, ← mul_inv, inv_pow, div_inv_eq_mul]
  exact hx.mul hB hT (hyz.pow hB hT n)

theorem AuxNs5186.aux_lem_324 (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : AuxNs5186 B T x i j) {c' : ℕ}
    (hi : i ≤ c') (hj : j ≤ c') : x ≤ (B * T) ^ c' := by
  rw [mul_pow]
  exact (hx.mono hB hT hi hj).2

theorem AuxNs5186.aux_lem_563 (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : AuxNs5186 B T x i j) {m : ℕ}
    (hi : i ≤ 1) (hj : j ≤ m) : x ≤ B * T ^ m := by
  simpa using (hx.mono hB hT hi hj).2

theorem aux_le_lem_4392 {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x / y⁻¹ := by
  rw [div_inv_eq_mul]
  exact one_le_mul_of_one_le_of_one_le hx hy

theorem aux_le_lem_5216 {x y N : ℝ} (hx : 1 ≤ x) (hy : 31 ≤ y) (hN : 1 ≤ N) :
    1 ≤ x / (31 * y⁻¹ / N) ∧ x / (31 * y⁻¹ / N) ≤ x * (N * y) := by
  have e : x / (31 * y⁻¹ / N) = x * (N * y) / 31 := by
    rw [div_div_eq_mul_div, div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have h1 : 31 ≤ N * y := by nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0:ℝ) ≤ y)]
  have h2 : 31 ≤ x * (N * y) := by
    nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ N * y)]
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · linarith

theorem aux_le_lem_2686 {x y : ℝ} (hx : 1 ≤ x) (hy : 31 ≤ y) :
    1 ≤ x / (31 * y⁻¹) ∧ x / (31 * y⁻¹) ≤ x * y := by
  have e : x / (31 * y⁻¹) = x * y / 31 := by
    rw [div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have h2 : 31 ≤ x * y := by nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ y)]
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · linarith

theorem aux_le_lem_456 {T : ℝ} (hT : 100 ≤ T) {k : ℕ} (hk : 3 ≤ k) : (T ^ k)⁻¹ ≤ 1 / 10 ^ 6 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  calc (10:ℝ) ^ 6 = 100 ^ 3 := by norm_num
    _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    _ ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk

theorem log_lem_63 {d aux_sym_9065 : ℝ} {c cH : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d) (hdc : d ≤ aux_sym_9065)
    (h_step_14040 : aux_sym_9065 ≤ T) :
    AuxNs5186 B T (B * T ^ cH + aux_sym_9065 * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))
      1 (2 * cH + c + 20) := by
  have aux_sym_10464 : (2:ℝ) ≤ T := by linarith
  have aux_sym_9572 : (1:ℝ) ≤ T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ aux_sym_9572
  have aux_sym_4735 : (1:ℝ) ≤ T ^ (c + 10) := one_le_pow₀ aux_sym_9572
  have h2 : AuxNs5186 B T 2 0 1 := AuxNs5186.small (by norm_num) aux_sym_10464
  have hP2 := (AuxNs5186.aux_lem_7976 (B := B) aux_sym_10464 cH).add hB aux_sym_10464 h2
  have aux_sym_10160 : AuxNs5186 B T aux_sym_9065 0 1 := AuxNs5186.small (by linarith) h_step_14040
  have h_step_21392 := (h2.mul hB aux_sym_10464 hP2).aux_lem_267 hB aux_sym_10464 (AuxNs5186.aux_lem_7976 aux_sym_10464 (c + 10))
  have h1 : (1:ℝ) ≤ 2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹ := aux_le_lem_4392 (by linarith) aux_sym_4735
  exact (((AuxNs5186.aux_sym_363 hB).mul hB aux_sym_10464 (AuxNs5186.aux_lem_7976 aux_sym_10464 cH)).add hB aux_sym_10464
    ((aux_sym_10160.mul hB aux_sym_10464 hP2).mul hB aux_sym_10464 (h_step_21392.aux_decl_95 h1))).mono hB aux_sym_10464 (by omega) (by omega)

theorem aux_le_lem_9449 {T N : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (aux_sym_6804 : 0 ≤ N)
    (hN : N ≤ T ^ 2) :
    N * (31 * (T ^ (c + 10))⁻¹) + (T ^ c)⁻¹ / 2 ≤ 1 / 10 ∧
      3600 * N * (31 * (T ^ (c + 10))⁻¹) ≤ (T ^ c)⁻¹ := by
  have aux_sym_4786 : (0:ℝ) < T := by linarith
  have aux_sym_9572 : (1:ℝ) ≤ T := by linarith
  have hsplit : (T ^ (c + 10))⁻¹ = (T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹) := by
    rw [show c + 10 = c + (2 + 8) by omega, pow_add, pow_add, mul_inv, mul_inv]
  have ha0 : 0 ≤ (T ^ c)⁻¹ := inv_nonneg.2 (pow_nonneg aux_sym_4786.le _)
  have aux_sym_4153 : (T ^ c)⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (hT.trans (le_self_pow₀ aux_sym_9572 (by omega)))
  have h_step_16365 : N * (T ^ 2)⁻¹ ≤ 1 := by
    calc N * (T ^ 2)⁻¹ ≤ T ^ 2 * (T ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hN (inv_nonneg.2 (pow_nonneg aux_sym_4786.le _))
      _ = 1 := mul_inv_cancel₀ (pow_pos aux_sym_4786 2).ne'
  have h_step_29698 : 0 ≤ N * (T ^ 2)⁻¹ := mul_nonneg aux_sym_6804 (inv_nonneg.2 (pow_nonneg aux_sym_4786.le _))
  have hq : (T ^ 8)⁻¹ ≤ 1 / 10 ^ 6 := aux_le_lem_456 hT (by norm_num)
  have aux_sym_2439 : 0 ≤ (T ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg aux_sym_4786.le _)
  have aux_sym_8200 : N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul h_step_16365 hq aux_sym_2439 zero_le_one
  have h_step_1915 : 0 ≤ N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹ := mul_nonneg h_step_29698 aux_sym_2439
  rw [hsplit]
  constructor
  · have e : N * (31 * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹))) =
        31 * ((T ^ c)⁻¹ * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) := by ring
    rw [e]
    nlinarith [mul_le_mul aux_sym_4153 aux_sym_8200 h_step_1915 (by norm_num : (0:ℝ) ≤ 1 / 100)]
  · have e : 3600 * N * (31 * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹))) =
        (T ^ c)⁻¹ * (111600 * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) := by ring
    rw [e]
    calc (T ^ c)⁻¹ * (111600 * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) ≤ (T ^ c)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) ha0
      _ = (T ^ c)⁻¹ := mul_one _

end aux_sym_10207.AuxNs205.LogNs12

namespace aux_sym_10207.AuxNs205.LogNs5

open aux_sym_10207.AuxNs205.LogNs12

theorem aux_le_lem_6696 {T B Λ : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hc : 1 ≤ c)
    (aux_sym_1661 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    (T ^ c)⁻¹ ≤ 1 / T ∧ (T ^ c'')⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 ∧ (B * T ^ c'' / (T ^ c)⁻¹) ^ 20 ≤ Λ ∧
      T ≤ B * T ^ c'' ∧ (T ^ c'')⁻¹ ≤ (T ^ (4 * (c + 10) + 4))⁻¹ := by
  have aux_sym_10464 : (2:ℝ) ≤ T := by linarith
  have aux_sym_9572 : (1:ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0:ℝ) < T := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [one_div]
    exact inv_anti₀ aux_sym_4786 (le_self_pow₀ aux_sym_9572 (by omega))
  · rw [div_eq_mul_inv, ← mul_inv, inv_pow]
    refine inv_anti₀ (pow_pos (mul_pos (pow_pos aux_sym_4786 _) aux_sym_4786) 4) ?_
    rw [← pow_succ, ← pow_mul]
    exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  · have h := (((AuxNs5186.aux_sym_363 (T := T) hB).mul hB aux_sym_10464 (AuxNs5186.aux_lem_7976 aux_sym_10464 c'')).aux_lem_267 hB aux_sym_10464
      (AuxNs5186.aux_lem_7976 aux_sym_10464 c)).pow hB aux_sym_10464 20
    exact (h.aux_lem_324 hB aux_sym_10464 (by omega) (by omega)).trans hΛ
  · exact (AuxNs5186.small (B := B) aux_sym_4786.le le_rfl).aux_lem_563 hB aux_sym_10464 (by omega) (by omega)
  · exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 (by omega))

theorem log_le_lem_494 {T B d aux_sym_9065 Λ : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d) (hdc : d ≤ aux_sym_9065)
    (h_step_14040 : aux_sym_9065 ≤ T) (aux_sym_1661 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    d * (8 * (T ^ cH + 2) * (B * T ^ cH + aux_sym_9065 * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))) /
      (T ^ (c + 10))⁻¹ ^ 3 ≤ Λ := by
  have aux_sym_10464 : (2:ℝ) ≤ T := by linarith
  have hI := log_lem_63 (c := c) (cH := cH) hT hB hd hdc h_step_14040
  have hd' : AuxNs5186 B T d 0 1 := AuxNs5186.small (by linarith) (hdc.trans h_step_14040)
  have h_step_21241 : AuxNs5186 B T 8 0 1 := AuxNs5186.small (by norm_num) (by linarith)
  have h2 : AuxNs5186 B T 2 0 1 := AuxNs5186.small (by norm_num) aux_sym_10464
  have hP2 := (AuxNs5186.aux_lem_7976 (B := B) aux_sym_10464 cH).add hB aux_sym_10464 h2
  have h := (hd'.mul hB aux_sym_10464 ((h_step_21241.mul hB aux_sym_10464 hP2).mul hB aux_sym_10464 hI)).aux_lem_32142 hB aux_sym_10464
    (AuxNs5186.aux_lem_7976 aux_sym_10464 (c + 10)) 3
  exact (h.aux_lem_324 hB aux_sym_10464 (by omega) (by omega)).trans hΛ

theorem log_le_lem_585 {T B d aux_sym_9065 Λ : ℝ} {c cH c'' c' aux_sym_9054 : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hdn : (aux_sym_9054 : ℝ) = d)
    (hd : 1 ≤ d) (hdc : d ≤ aux_sym_9065) (h_step_14040 : aux_sym_9065 ≤ T) (aux_sym_1661 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c')
    (hΛ : (B * T) ^ c' ≤ Λ) :
    d * (8 * (aux_sym_9054 * (T ^ cH + 2)) * (aux_sym_9054 : ℝ) ^ 3 * (aux_sym_9054 * (B * T ^ cH) + aux_sym_9065 * aux_sym_9054 * (aux_sym_9054 * (T ^ cH + 2)) *
        Real.log (2 * (aux_sym_9054 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹))) / 1 ^ 3 ≤ Λ ∧
      2 * (aux_sym_9054 * (T ^ cH + 2)) ≤ B * T ^ c'' ∧
      aux_sym_9054 * (B * T ^ cH) + aux_sym_9065 * aux_sym_9054 * (aux_sym_9054 * (T ^ cH + 2)) * Real.log (2 * (aux_sym_9054 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹) ≤
        B * T ^ c'' ∧
      20 * aux_sym_9054 * (T ^ (c + 10))⁻¹ ≤ (T ^ c)⁻¹ / T ^ 2 := by
  have aux_sym_10464 : (2:ℝ) ≤ T := by linarith
  have aux_sym_9572 : (1:ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0:ℝ) < T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ aux_sym_9572
  have aux_sym_4735 : (1:ℝ) ≤ T ^ (c + 10) := one_le_pow₀ aux_sym_9572
  have h2 : AuxNs5186 B T 2 0 1 := AuxNs5186.small (by norm_num) aux_sym_10464
  have h_step_21241 : AuxNs5186 B T 8 0 1 := AuxNs5186.small (by norm_num) (by linarith)
  have hd' : AuxNs5186 B T d 0 1 := AuxNs5186.small (by linarith) (hdc.trans h_step_14040)
  have hn : AuxNs5186 B T (aux_sym_9054 : ℝ) 0 1 := AuxNs5186.small (Nat.cast_nonneg _) (by rw [hdn]; linarith)
  have aux_sym_10160 : AuxNs5186 B T aux_sym_9065 0 1 := AuxNs5186.small (by linarith) h_step_14040
  have hP2 := (AuxNs5186.aux_lem_7976 (B := B) aux_sym_10464 cH).add hB aux_sym_10464 h2
  have h_step_38524 := hn.mul hB aux_sym_10464 hP2
  have h1 : (1:ℝ) ≤ 2 * (aux_sym_9054 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹ :=
    aux_le_lem_4392 (by rw [hdn]; nlinarith) aux_sym_4735
  have aux_sym_5952 := (hn.mul hB aux_sym_10464 ((AuxNs5186.aux_sym_363 hB).mul hB aux_sym_10464 (AuxNs5186.aux_lem_7976 aux_sym_10464 cH))).add hB aux_sym_10464
    (((aux_sym_10160.mul hB aux_sym_10464 hn).mul hB aux_sym_10464 h_step_38524).mul hB aux_sym_10464
      (((h2.mul hB aux_sym_10464 h_step_38524).aux_lem_267 hB aux_sym_10464 (AuxNs5186.aux_lem_7976 aux_sym_10464 (c + 10))).aux_decl_95 h1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [one_pow, div_one]
    exact ((hd'.mul hB aux_sym_10464 (((h_step_21241.mul hB aux_sym_10464 h_step_38524).mul hB aux_sym_10464 (hn.pow hB aux_sym_10464 3)).mul hB aux_sym_10464 aux_sym_5952)).aux_lem_324
      hB aux_sym_10464 (by omega) (by omega)).trans hΛ
  · exact (h2.mul hB aux_sym_10464 h_step_38524).aux_lem_563 hB aux_sym_10464 (by omega) (by omega)
  · exact aux_sym_5952.aux_lem_563 hB aux_sym_10464 (by omega) (by omega)
  · have hsplit : (T ^ (c + 10))⁻¹ = (T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T⁻¹ * (T ^ 7)⁻¹)) := by
      rw [show c + 10 = c + (2 + (1 + 7)) by omega, pow_add, pow_add, pow_add, pow_one, mul_inv, mul_inv,
        mul_inv]
    rw [hsplit, div_eq_mul_inv]
    have ha : 0 ≤ (T ^ c)⁻¹ * (T ^ 2)⁻¹ :=
      mul_nonneg (inv_nonneg.2 (pow_nonneg aux_sym_4786.le _)) (inv_nonneg.2 (pow_nonneg aux_sym_4786.le _))
    have hdt : (aux_sym_9054 : ℝ) * T⁻¹ ≤ 1 := by
      calc (aux_sym_9054 : ℝ) * T⁻¹ ≤ T * T⁻¹ :=
            mul_le_mul_of_nonneg_right (by rw [hdn]; linarith) (inv_nonneg.2 aux_sym_4786.le)
        _ = 1 := mul_inv_cancel₀ aux_sym_4786.ne'
    have hq : (T ^ 7)⁻¹ ≤ 1 / 10 ^ 6 := aux_le_lem_456 hT (by norm_num)
    have aux_sym_2439 : 0 ≤ (T ^ 7)⁻¹ := inv_nonneg.2 (pow_nonneg aux_sym_4786.le _)
    have aux_sym_8200 : (aux_sym_9054 : ℝ) * T⁻¹ * (T ^ 7)⁻¹ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul hdt hq aux_sym_2439 zero_le_one
    calc 20 * (aux_sym_9054 : ℝ) * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T⁻¹ * (T ^ 7)⁻¹)))
        = (T ^ c)⁻¹ * (T ^ 2)⁻¹ * (20 * ((aux_sym_9054 : ℝ) * T⁻¹ * (T ^ 7)⁻¹)) := by ring
      _ ≤ (T ^ c)⁻¹ * (T ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith) ha
      _ = (T ^ c)⁻¹ * (T ^ 2)⁻¹ := mul_one _

theorem aux_le_lem_8879 {T N : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (aux_sym_6804 : 0 ≤ N) (hN : N ≤ T ^ 2) :
    N * (31 * (T ^ (c + 10))⁻¹) + (T ^ c)⁻¹ / 2 ≤ 1 / 10 ∧ 3600 * N * (31 * (T ^ (c + 10))⁻¹) ≤ (T ^ c)⁻¹ :=
  aux_le_lem_9449 hT hc aux_sym_6804 hN

theorem log_lem_36 {T B d aux_sym_9065 Λ N : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d)
    (hdc : d ≤ aux_sym_9065) (h_step_14040 : aux_sym_9065 ≤ T) (hN1 : 1 ≤ N) (hN : N ≤ T ^ 2) (aux_sym_1661 : 2 * cH + 5 * c + 50 ≤ c'')
    (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    MeasureGaloisNs163.logDef_21 d aux_sym_9065 N (2 * (T ^ cH + 2))
      (B * T ^ cH + aux_sym_9065 * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))
      (31 * (T ^ (c + 10))⁻¹) (T ^ c)⁻¹ (B * T ^ c'') Λ := by
  have aux_sym_10464 : (2:ℝ) ≤ T := by linarith
  have aux_sym_9572 : (1:ℝ) ≤ T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ aux_sym_9572
  have hE : (31:ℝ) ≤ T ^ (c + 10) := by
    have : T ≤ T ^ (c + 10) := le_self_pow₀ aux_sym_9572 (by omega)
    linarith
  have hI := log_lem_63 (c := c) (cH := cH) hT hB hd hdc h_step_14040
  have h2 : AuxNs5186 B T 2 0 1 := AuxNs5186.small (by norm_num) aux_sym_10464
  have h4 : AuxNs5186 B T 4 0 1 := AuxNs5186.small (by norm_num) (by linarith)
  have h_step_21241 : AuxNs5186 B T 8 0 1 := AuxNs5186.small (by norm_num) (by linarith)
  have hd' : AuxNs5186 B T d 0 1 := AuxNs5186.small (by linarith) (hdc.trans h_step_14040)
  have aux_sym_10160 : AuxNs5186 B T aux_sym_9065 0 1 := AuxNs5186.small (by linarith) h_step_14040
  have hN' : AuxNs5186 B T N 0 2 := (AuxNs5186.aux_lem_7976 aux_sym_10464 2).aux_sym_224 (by linarith) hN
  have hP2 := (AuxNs5186.aux_lem_7976 (B := B) aux_sym_10464 cH).add hB aux_sym_10464 h2
  have hA := hN'.mul hB aux_sym_10464 ((h2.mul hB aux_sym_10464 hP2).add hB aux_sym_10464 h2)
  have hA1 : (1:ℝ) ≤ N * (2 * (T ^ cH + 2) + 2) := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have aux_sym_1386 := aux_le_lem_5216 (x := 2 * (N * (2 * (T ^ cH + 2) + 2))) (by linarith) hE hN1
  have aux_sym_9303 := (((h2.mul hB aux_sym_10464 hA).mul hB aux_sym_10464 (hN'.mul hB aux_sym_10464 (AuxNs5186.aux_lem_7976 aux_sym_10464 (c + 10)))).aux_sym_224
    (by linarith [aux_sym_1386.1]) aux_sym_1386.2).aux_decl_95 aux_sym_1386.1
  have aux_sym_5952 := (hN'.mul hB aux_sym_10464 hI).add hB aux_sym_10464 (((aux_sym_10160.mul hB aux_sym_10464 hN').mul hB aux_sym_10464 hA).mul hB aux_sym_10464 aux_sym_9303)
  have hA2 := hN'.mul hB aux_sym_10464 ((h2.mul hB aux_sym_10464 hA).add hB aux_sym_10464 h2)
  have h_step_54556 : (1:ℝ) ≤ N * (2 * (N * (2 * (T ^ cH + 2) + 2)) + 2) :=
    one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have aux_sym_5010 := aux_le_lem_2686 (x := 2 * (N * (2 * (N * (2 * (T ^ cH + 2) + 2)) + 2))) (by linarith) hE
  have hL2 := (((h2.mul hB aux_sym_10464 hA2).mul hB aux_sym_10464 (AuxNs5186.aux_lem_7976 aux_sym_10464 (c + 10))).aux_sym_224
    (by linarith [aux_sym_5010.1]) aux_sym_5010.2).aux_decl_95 aux_sym_5010.1
  have hK := (hN'.mul hB aux_sym_10464 aux_sym_5952).add hB aux_sym_10464 (((aux_sym_10160.mul hB aux_sym_10464 hN').mul hB aux_sym_10464 hA2).mul hB aux_sym_10464 hL2)
  unfold MeasureGaloisNs163.logDef_21
  refine ⟨aux_sym_5952.1, ?_, ?_, ?_, ?_⟩
  · exact ((hd'.mul hB aux_sym_10464 (((h_step_21241.mul hB aux_sym_10464 hA).mul hB aux_sym_10464 (hN'.pow hB aux_sym_10464 3)).mul hB aux_sym_10464 aux_sym_5952)).aux_lem_8993
      hB aux_sym_10464 ((AuxNs5186.aux_lem_7976 aux_sym_10464 c).mul hB aux_sym_10464 (h4.mul hB aux_sym_10464 hN')) 3).aux_lem_324 hB aux_sym_10464 (by omega) (by omega)
      |>.trans hΛ
  · exact ((hd'.mul hB aux_sym_10464 (((h_step_21241.mul hB aux_sym_10464 hA2).mul hB aux_sym_10464 (hN'.pow hB aux_sym_10464 3)).mul hB aux_sym_10464 hK)).aux_lem_8993
      hB aux_sym_10464 ((AuxNs5186.aux_lem_7976 aux_sym_10464 c).mul hB aux_sym_10464 h4) 3).aux_lem_324 hB aux_sym_10464 (by omega) (by omega) |>.trans hΛ
  · exact (h2.mul hB aux_sym_10464 hA2).aux_lem_563 hB aux_sym_10464 (by omega) (by omega)
  · exact hK.aux_lem_563 hB aux_sym_10464 (by omega) (by omega)

end aux_sym_10207.AuxNs205.LogNs5
