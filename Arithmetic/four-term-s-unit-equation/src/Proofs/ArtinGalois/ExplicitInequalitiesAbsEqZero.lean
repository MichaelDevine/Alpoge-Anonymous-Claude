import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLePart12

noncomputable section

namespace Arithmetic2.LevelSeven.ExplicitInequalities

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304
open Classical MvPolynomial IntermediateField NumberField Height Module

namespace ArtinGaloisNs772

lemma abs_eq_zero_lem_90 (a : ℤ) : (a % 2 = 0 ∧ a ^ 2 % 4 = 0) ∨ (a % 2 = 1 ∧ a ^ 2 % 4 = 1) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' a
  · left
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [this]; omega
  · right
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [this]; omega

lemma artin_galois_exists_lem_1008 (a : ℤ) (h : a % 2 = 1) : ∃ t, a ^ 2 = 8 * t + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self k
  exact ⟨t, by rw [hk]; linear_combination 4 * ht⟩

lemma coprime_eq_zero_lem (a : ℤ) (h : a % 2 = 1) : IsCoprime a 2 :=
  ⟨1, -(a / 2), by omega⟩

lemma artin_galois_not_of_coprime_lem {a b : ℤ} (h : IsCoprime a b) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    False := by
  have := h.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero ha) (Int.dvd_of_emod_eq_zero hb)
  rcases Int.isUnit_iff.mp this with h2 | h2 <;> norm_num at h2

lemma artin_galois_exists_of_coprime_lem {a b c : ℤ} (h : IsCoprime a b) (hab : a * b = c ^ 2) (ha : 0 < a) :
    ∃ a0, a = a0 ^ 2 := by
  obtain ⟨a0, h0 | h0⟩ := Int.sq_of_isCoprime h hab
  · exact ⟨a0, h0⟩
  · nlinarith [sq_nonneg a0]

lemma artin_galois_exists_lem_196 {e M Y : ℤ} (he : e ≠ 0) (h : e ^ 2 * M = Y ^ 2) : ∃ t, M = t ^ 2 := by
  have hd : e ^ 2 ∣ Y ^ 2 := ⟨M, h.symm⟩
  obtain ⟨t, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hd
  refine ⟨t, ?_⟩
  have : e ^ 2 * (M - t ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) he
  · linarith

lemma reduce (m n k : ℤ) (hmn : IsCoprime m n) (hn : n ≠ 0) (hpos : 0 < m ^ 2 - n ^ 2)
    (hk : (m ^ 2 - n ^ 2) * (m ^ 2 + 7 * n ^ 2) = k ^ 2) :
    ∃ x y d z : ℤ, IsCoprime x y ∧ y ≠ 0 ∧ y % 2 = 0 ∧ x ^ 2 ≤ m ^ 2 ∧
      x ^ 2 - y ^ 2 = d ^ 2 ∧ x ^ 2 + 7 * y ^ 2 = z ^ 2 := by
  have h_coprime_hyp_16 : IsCoprime (m ^ 2) n := hmn.pow_left
  have h_le_hyp_9096 : 0 ≤ n ^ 2 := sq_nonneg n
  by_cases hodd : m % 2 = 1 ∧ n % 2 = 1
  · obtain ⟨t1, core_arithmetic_eq_lem_1284⟩ := artin_galois_exists_lem_1008 m hodd.1
    obtain ⟨t2, polynomial_rings_eq_lem_2624⟩ := artin_galois_exists_lem_1008 n hodd.2
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = t1 - t2 := ⟨_, rfl⟩
    have h_dvd_hyp_98 : m ^ 2 - n ^ 2 = 8 * κ := by rw [hκ]; linarith
    have h_eq_hyp_8048 : m ^ 2 + 7 * n ^ 2 = 8 * (κ + n ^ 2) := by linarith
    have h_lt_hyp_1132 : 0 < κ := by linarith
    have core_arithmetic_eq_lem_1694 : (8 : ℤ) ^ 2 ∣ k ^ 2 := ⟨κ * (κ + n ^ 2), by rw [← hk, h_dvd_hyp_98, h_eq_hyp_8048]; ring⟩
    obtain ⟨k', rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp core_arithmetic_eq_lem_1694
    have mvpoly_poly_tot_deg_le_lem_206 : κ * (κ + n ^ 2) = k' ^ 2 := by
      have h_le_hyp_118 : (64 : ℤ) * (κ * (κ + n ^ 2)) = 64 * k' ^ 2 := by
        rw [h_dvd_hyp_98, h_eq_hyp_8048] at hk; linear_combination hk
      exact mul_left_cancel₀ (by norm_num) h_le_hyp_118
    have hcop : IsCoprime κ (κ + n ^ 2) := by
      have h1 : IsCoprime (8 * κ) n := by
        have := h_coprime_hyp_16.add_mul_left_left (-n)
        rwa [show m ^ 2 + n * -n = 8 * κ by linarith] at this
      have h2 : IsCoprime κ n := h1.of_isCoprime_of_dvd_left (dvd_mul_left κ 8)
      have h3 : IsCoprime κ (n ^ 2) := h2.pow_right
      have := h3.add_mul_right_right 1
      rwa [show n ^ 2 + 1 * κ = κ + n ^ 2 by ring] at this
    obtain ⟨a0, ha0⟩ := artin_galois_exists_of_coprime_lem hcop mvpoly_poly_tot_deg_le_lem_206 h_lt_hyp_1132
    obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩ := artin_galois_exists_of_coprime_lem hcop.symm (by rw [mul_comm]; exact mvpoly_poly_tot_deg_le_lem_206) (by positivity)
    refine ⟨matrix_linear_eq_lem_4104, a0, n, m, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : IsCoprime (a0 ^ 2) (matrix_linear_eq_lem_4104 ^ 2) := by rw [← ha0, ← polynomial_rings_eq_lem_496]; exact hcop
      exact ((this.of_isCoprime_of_dvd_left (dvd_pow_self a0 two_ne_zero)).of_isCoprime_of_dvd_right
        (dvd_pow_self matrix_linear_eq_lem_4104 two_ne_zero)).symm
    · rintro rfl; simp at ha0; linarith
    · have := abs_eq_zero_lem_90 a0; have := abs_eq_zero_lem_90 matrix_linear_eq_lem_4104; have := abs_eq_zero_lem_90 n
      omega
    · linarith
    · linarith
    · linarith
  · have hX : (m ^ 2 - n ^ 2) % 2 = 1 := by
      have := abs_eq_zero_lem_90 m; have := abs_eq_zero_lem_90 n
      have coeff_ne_zero_of_val_lem : ¬ (m % 2 = 0 ∧ n % 2 = 0) := fun h => artin_galois_not_of_coprime_lem hmn h.1 h.2
      omega
    have hc : IsCoprime (m ^ 2 - n ^ 2) (m ^ 2 + 7 * n ^ 2) := by
      have c1 : IsCoprime (m ^ 2 - n ^ 2) n := by
        have := h_coprime_hyp_16.add_mul_left_left (-n)
        rwa [show m ^ 2 + n * -n = m ^ 2 - n ^ 2 by ring] at this
      have c2 : IsCoprime (m ^ 2 - n ^ 2) (2 ^ 3) := (coprime_eq_zero_lem _ hX).pow_right
      have matrix_linear_eq_lem_12938 : IsCoprime (m ^ 2 - n ^ 2) (2 ^ 3 * n ^ 2) := c2.mul_right c1.pow_right
      have := matrix_linear_eq_lem_12938.add_mul_right_right 1
      rwa [show 2 ^ 3 * n ^ 2 + 1 * (m ^ 2 - n ^ 2) = m ^ 2 + 7 * n ^ 2 by ring] at this
    obtain ⟨d0, core_arithmetic_exists_lem_828⟩ := artin_galois_exists_of_coprime_lem hc hk hpos
    obtain ⟨z0, h_step_hyp_21172⟩ := artin_galois_exists_of_coprime_lem hc.symm (by rw [mul_comm]; exact hk) (by positivity)
    refine ⟨m, n, d0, z0, hmn, hn, ?_, le_refl _, core_arithmetic_exists_lem_828, h_step_hyp_21172⟩
    have := abs_eq_zero_lem_90 m; have := abs_eq_zero_lem_90 n; have := abs_eq_zero_lem_90 d0
    omega


lemma coprime_prop_lem_38 {X y Z : ℤ} (h_step_hyp_11366 : IsCoprime X y) (IsConvexMeasureExistsPred82 : Z ^ 2 = X ^ 2 + 7 * y ^ 2) :
    IsCoprime X Z := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hpX h_step_hyp_57490
  have hX : (p : ℤ) ∣ X := Int.natCast_dvd.mpr hpX
  have hZ' : (p : ℤ) ∣ Z := Int.natCast_dvd.mpr h_step_hyp_57490
  have hunit : ∀ w : ℤ, (p : ℤ) ∣ w → IsCoprime X w → False := by
    intro w hw hc
    have := hc.isUnit_of_dvd' hX hw
    rw [Int.isUnit_iff] at this
    rcases this with h | h
    · have : p = 1 := by exact_mod_cast h
      exact hp.one_lt.ne' this
    · have : (0 : ℤ) ≤ p := by positivity
      omega
  have h7 : (p : ℤ) ∣ 7 * y ^ 2 := by
    have : 7 * y ^ 2 = Z * Z - X * X := by linear_combination -IsConvexMeasureExistsPred82
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left hZ' _) (dvd_mul_of_dvd_left hX _)
  rcases Int.Prime.dvd_mul hp h7 with h | h
  · have h_le_hyp_1826 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).mp (by simpa using h)
    subst h_le_hyp_1826
    obtain ⟨X', rfl⟩ := hX
    obtain ⟨Z', rfl⟩ := hZ'
    have hy2 : ((7 : ℕ) : ℤ) ∣ y ^ 2 := ⟨Z' ^ 2 - X' ^ 2, by
      push_cast at IsConvexMeasureExistsPred82 ⊢
      have h' : 7 * (y ^ 2 - 7 * (Z' ^ 2 - X' ^ 2)) = 0 := by linear_combination -IsConvexMeasureExistsPred82
      omega⟩
    exact hunit y (Int.Prime.dvd_pow' hp hy2) h_step_hyp_11366
  · have hy : (p : ℤ) ∣ y := Int.Prime.dvd_pow' hp (Int.natCast_dvd.mpr h)
    exact hunit y hy h_step_hyp_11366

theorem core_arithmetic_eq_lem_18102 (N : ℕ) : ∀ m n k : ℤ, m.natAbs = N → IsCoprime m n → n ≠ 0 →
    (m ^ 2 - n ^ 2) * (m ^ 2 + 7 * n ^ 2) = k ^ 2 → m ^ 2 = n ^ 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro m n k hN hmn hn hk
  by_contra coeff_ne_zero_of_val_lem
  have hpos : 0 < m ^ 2 - n ^ 2 := by
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · exfalso
      have h7 : 0 < m ^ 2 + 7 * n ^ 2 := by positivity
      nlinarith [sq_nonneg k]
    · linarith
  obtain ⟨x, y, d, z, hxy, hy0, h_eventually_hyp_136, hxm, hd, hz⟩ := reduce m n k hmn hn hpos hk
  obtain ⟨X, h_step_hyp_53260⟩ : ∃ X, X = |x| := ⟨_, rfl⟩
  have hX2 : X ^ 2 = x ^ 2 := by rw [h_step_hyp_53260]; exact sq_abs x
  have h_step_hyp_11366 : IsCoprime X y := by
    rcases abs_choice x with h | h <;> rw [h_step_hyp_53260, h]
    exacts [hxy, hxy.neg_left]
  have h_step_hyp_44488 : X % 2 = 1 := by
    by_contra h
    exact artin_galois_not_of_coprime_lem h_step_hyp_11366 (by omega) h_eventually_hyp_136
  have h_step_hyp_61424 : 0 < X := by
    have : 0 ≤ X := by rw [h_step_hyp_53260]; exact abs_nonneg x
    omega
  have hdy : IsCoprime d y := by
    have h1 : IsCoprime (X ^ 2) y := h_step_hyp_11366.pow_left
    rw [show X ^ 2 = d ^ 2 + y * y by linear_combination hX2 + hd] at h1
    exact (h1.of_add_mul_left_left).of_isCoprime_of_dvd_left (dvd_pow_self d two_ne_zero)
  have h_step_hyp_18286 : d % 2 = 1 := by
    have := abs_eq_zero_lem_90 d; have := abs_eq_zero_lem_90 X; have := abs_eq_zero_lem_90 y
    have : d ^ 2 + y ^ 2 = X ^ 2 := by linear_combination -hX2 - hd
    omega
  have matrix_linear_exists_lem_288 : PythagoreanTriple d y X := by
    unfold PythagoreanTriple; linear_combination -hX2 - hd
  obtain ⟨g, h, matrix_linear_eq_lem_5466, hyg, h_eq_hyp_3916, hgh, coreArithmeticDef_1500, -⟩ := PythagoreanTriple.coprime_classification' matrix_linear_exists_lem_288
    (Int.isCoprime_iff_gcd_eq_one.mp hdy) h_step_hyp_18286 h_step_hyp_61424
  have hg0 : g ≠ 0 := by rintro rfl; simp at hyg; exact hy0 hyg
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rintro rfl; simp at hyg; exact hy0 hyg
  have h_eq_hyp_2772 : X % 4 = 1 := by
    have := abs_eq_zero_lem_90 g; have := abs_eq_zero_lem_90 h
    omega
  obtain ⟨Z, h_step_hyp_32496⟩ : ∃ Z, Z = |z| := ⟨_, rfl⟩
  have hZ2 : Z ^ 2 = X ^ 2 + 7 * y ^ 2 := by
    rw [h_step_hyp_32496, sq_abs]; linear_combination -hz - hX2
  have h_lt_hyp_1574 : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy0))
  have h_diff_hyp : 0 ≤ Z := by rw [h_step_hyp_32496]; exact abs_nonneg z
  have h_eq_hyp_4346 : X < Z := by nlinarith
  have h_step_hyp_37218 : Z % 2 = 1 := by
    have := abs_eq_zero_lem_90 Z; have := abs_eq_zero_lem_90 X; have := abs_eq_zero_lem_90 y
    omega
  obtain ⟨P, hP⟩ : ∃ P, Z - X = 2 * P := ⟨(Z - X) / 2, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Z + X = 2 * Q := ⟨(Z + X) / 2, by omega⟩
  have hXe : X = Q - P := by linarith
  have h_step_hyp_56416 : Z = P + Q := by linarith
  have hP0 : 0 < P := by linarith
  have h_ne_zero_hyp_604 : 0 < Q := by linarith
  have hPQ : P * Q = 7 * (g * h) ^ 2 := by
    have h4 : 4 * (P * Q) = 4 * (7 * (g * h) ^ 2) := by
      have h' := hZ2
      rw [hXe, h_step_hyp_56416, hyg] at h'; linear_combination h'
    exact mul_left_cancel₀ (by norm_num) h4
  have h_coprime_hyp_10 : IsCoprime P Q := by
    obtain ⟨a, b, hab⟩ := coprime_prop_lem_38 h_step_hyp_11366 hZ2
    exact ⟨b - a, a + b, by rw [hXe, h_step_hyp_56416] at hab; linear_combination hab⟩
  have h7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hsplit : ∃ i j : ℤ, X = i ^ 2 - 7 * j ^ 2 ∧ i * j = g * h ∧ IsCoprime i j ∧ i ≠ 0 := by
    rcases h7.dvd_or_dvd ⟨(g * h) ^ 2, hPQ⟩ with ⟨P', rfl⟩ | ⟨Q', rfl⟩
    · have h1 : P' * Q = (g * h) ^ 2 := by
        have : 7 * (P' * Q) = 7 * (g * h) ^ 2 := by linear_combination hPQ
        exact mul_left_cancel₀ (by norm_num) this
      have hc : IsCoprime P' Q := h_coprime_hyp_10.of_isCoprime_of_dvd_left (dvd_mul_left P' 7)
      obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := artin_galois_exists_of_coprime_lem hc h1 (by linarith)
      obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := artin_galois_exists_of_coprime_lem hc.symm (by rw [mul_comm]; exact h1) h_ne_zero_hyp_604
      have hsq : (i0 * ideal_zmod_eventually_lem) ^ 2 = (g * h) ^ 2 := by rw [mul_pow, ← matrix_linear_eq_zero_lem_1390, ← hj0, ← h1]; ring
      have hij : IsCoprime i0 ideal_zmod_eventually_lem := by
        have : IsCoprime (i0 ^ 2) (ideal_zmod_eventually_lem ^ 2) := by rw [← matrix_linear_eq_zero_lem_1390, ← hj0]; exact hc.symm
        exact
          (this.of_isCoprime_of_dvd_left (dvd_pow_self i0 two_ne_zero)).of_isCoprime_of_dvd_right
          (dvd_pow_self ideal_zmod_eventually_lem two_ne_zero)
      have h_step_hyp_4400 : i0 ≠ 0 := by rintro rfl; simp at matrix_linear_eq_zero_lem_1390; linarith
      rcases (Commute.all _ _).sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
      · exact ⟨i0, ideal_zmod_eventually_lem, by rw [hXe, matrix_linear_eq_zero_lem_1390, hj0], he, hij, h_step_hyp_4400⟩
      · exact ⟨i0, -ideal_zmod_eventually_lem, by rw [hXe, matrix_linear_eq_zero_lem_1390, hj0]; ring, by linear_combination -he, hij.neg_right, h_step_hyp_4400⟩
    · exfalso
      have h1 : P * Q' = (g * h) ^ 2 := by
        have : 7 * (P * Q') = 7 * (g * h) ^ 2 := by linear_combination hPQ
        exact mul_left_cancel₀ (by norm_num) this
      have hc : IsCoprime P Q' := h_coprime_hyp_10.of_isCoprime_of_dvd_right (dvd_mul_left Q' 7)
      obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := artin_galois_exists_of_coprime_lem hc h1 hP0
      obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := artin_galois_exists_of_coprime_lem hc.symm (by rw [mul_comm]; exact h1) (by linarith)
      have h_step_hyp_24492 : X = 7 * ideal_zmod_eventually_lem ^ 2 - i0 ^ 2 := by rw [hXe, matrix_linear_eq_zero_lem_1390, hj0]
      have := abs_eq_zero_lem_90 i0; have := abs_eq_zero_lem_90 ideal_zmod_eventually_lem
      omega
  obtain ⟨i, j, h_step_hyp_24492, hij, -, matrix_linear_eq_zero_lem_1390⟩ := hsplit
  obtain ⟨e, k, ⟨f, rfl⟩, ⟨l, rfl⟩, rfl⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (show i ∣ g * h from ⟨j, hij.symm⟩)
  have he0 : e ≠ 0 := left_ne_zero_of_mul matrix_linear_eq_zero_lem_1390
  have hj : j = f * l := by
    have : (e * k) * (j - f * l) = 0 := by linear_combination hij
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' matrix_linear_eq_zero_lem_1390
    · linarith
  subst hj
  have heq : e ^ 2 * (k ^ 2 - f ^ 2) = l ^ 2 * (k ^ 2 + 7 * f ^ 2) := by
    linear_combination h_eq_hyp_3916 - h_step_hyp_24492
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := right_ne_zero_of_mul hg0
  have h_ne_zero_hyp_608 : l ≠ 0 := right_ne_zero_of_mul infPlaceFinPlaceDiscrDef
  obtain ⟨t, ht⟩ := artin_galois_exists_lem_196 he0 (show e ^ 2 * ((k ^ 2 - f ^ 2) * (k ^ 2 + 7 * f ^ 2)) =
    (l * (k ^ 2 + 7 * f ^ 2)) ^ 2 by linear_combination (k ^ 2 + 7 * f ^ 2) * heq)
  have hkf : IsCoprime k f := by
    have hc : IsCoprime (e * f) (k * l) := Int.isCoprime_iff_gcd_eq_one.mpr hgh
    exact ((hc.of_isCoprime_of_dvd_left (dvd_mul_left f e)).of_isCoprime_of_dvd_right
      (dvd_mul_right k l)).symm
  have h_ne_hyp_194 : k ^ 2 ≤ (k * l) ^ 2 :=
    Int.natAbs_le_iff_sq_le.mp (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right k l) infPlaceFinPlaceDiscrDef)
  have hg1 : 0 < (e * f) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hg0))
  have h_step_hyp_41760 : (k * l) ^ 2 < X ^ 2 := by
    rw [h_eq_hyp_3916]; nlinarith [sq_nonneg (k * l), sq_nonneg ((k * l) ^ 2)]
  have artin_galois_eq_lem_8704 : k ^ 2 < m ^ 2 := by linarith
  have hlt : k.natAbs < N := by rw [← hN]; exact Int.natAbs_lt_iff_sq_lt.mpr artin_galois_eq_lem_8704
  have h_eq_hyp_1438 := ih _ hlt k f t rfl hkf core_arithmetic_eq_zero_lem_46 ht
  rw [h_eq_hyp_1438, sub_self, mul_zero] at heq
  have hf2 : 0 < f ^ 2 := lt_of_le_of_ne (sq_nonneg f) (Ne.symm (pow_ne_zero 2 core_arithmetic_eq_zero_lem_46))
  have : l ^ 2 * (f ^ 2 + 7 * f ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h_ne_zero_hyp_608) (by
      have h_dvd_hyp_98 : 0 < f ^ 2 + 7 * f ^ 2 := by linarith
      exact h_dvd_hyp_98.ne')
  exact this heq.symm


lemma artin_galois_ne_lem_74 (t : ℚ) : t ^ 2 ≠ 2 := by
  intro h
  have hs : IsSquare ((2 : ℤ) : ℚ) := ⟨t, by push_cast; rw [← h]; ring⟩
  obtain ⟨r, hr⟩ := Rat.isSquare_intCast_iff.mp hs
  have h1 : r ≤ 1 := by nlinarith
  have h2 : -1 ≤ r := by nlinarith
  interval_cases r <;> norm_num at hr

lemma artin_galois_exists_lem_654 (t v : ℚ) (h : (t ^ 2 - 1) * (t ^ 2 + 7) = v ^ 2) : t ^ 2 = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = t.num := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = t.den := ⟨_, rfl⟩
  have h_eq_hyp_1548 : n ≠ 0 := by rw [hn]; exact_mod_cast t.den_nz
  have core_arithmetic_le_lem_1142 : (n : ℚ) ≠ 0 := by exact_mod_cast h_eq_hyp_1548
  have hmt : (m : ℚ) = t * n := by rw [hm, hn]; push_cast; exact (Rat.mul_den_eq_num t).symm
  have hsq : IsSquare (((m ^ 2 - n ^ 2) * (m ^ 2 + 7 * n ^ 2) : ℤ) : ℚ) :=
    ⟨v * n ^ 2, by push_cast; rw [hmt]; linear_combination (n : ℚ) ^ 4 * h⟩
  obtain ⟨k, hk⟩ := Rat.isSquare_intCast_iff.mp hsq
  have hcop : IsCoprime m n := by
    rw [Int.isCoprime_iff_nat_coprime, hm, hn, Int.natAbs_natCast]; exact t.reduced
  have hmn := core_arithmetic_eq_lem_18102 _ m n k rfl hcop h_eq_hyp_1548 (by rw [hk]; ring)
  have h' : (m : ℚ) ^ 2 = (n : ℚ) ^ 2 := by exact_mod_cast hmn
  rw [hmt] at h'
  have h2 : (n : ℚ) ^ 2 * (t ^ 2 - 1) = 0 := by linear_combination h'
  rcases mul_eq_zero.mp h2 with h1 | h1
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) core_arithmetic_le_lem_1142
  · linarith

lemma artin_galois_exists_lem_596 (w be d n : ℚ) (hbe : be ≠ 0) (e1 : be ^ 2 = (w ^ 2 - 4 * w + 2) ^ 2 * n)
    (e2 : d ^ 2 = w * (w - 4) * (w - 2) ^ 2 * n) :
    w ≠ 1 ∧ (w ≠ 2 → ∃ r, w * (w - 4) = r ^ 2) := by
  have h_step_hyp_49240 : 0 < be ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hbe))
  refine ⟨?_, fun core_arithmetic_exists_lem_718 => ?_⟩
  · rintro rfl
    norm_num at e1 e2
    nlinarith [sq_nonneg d]
  · have hq : w ^ 2 - 4 * w + 2 ≠ 0 := by
      intro h0
      have : be ^ 2 = 0 := by rw [e1, h0]; ring
      exact hbe (pow_eq_zero_iff two_ne_zero |>.mp this)
    have h_eq_hyp_2336 : (w - 2) * be ≠ 0 := mul_ne_zero (sub_ne_zero.mpr core_arithmetic_exists_lem_718) hbe
    refine ⟨d * (w ^ 2 - 4 * w + 2) / ((w - 2) * be), ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 h_eq_hyp_2336)]
    linear_combination w * (w - 4) * (w - 2) ^ 2 * e1 - (w ^ 2 - 4 * w + 2) ^ 2 * e2

lemma artin_galois_not_lem_52 (w be d d' n n' : ℚ) (hbe : be ≠ 0) (hw0 : w ≠ 0)
    (e1 : be ^ 2 = (w ^ 2 - 4 * w + 2) ^ 2 * n) (e2 : d ^ 2 = w * (w - 4) * (w - 2) ^ 2 * n)
    (h_step_hyp_50370 : be ^ 2 = ((2 / w) ^ 2 - 4 * (2 / w) + 2) ^ 2 * n')
    (h_finrank_eq_hyp_16 : d' ^ 2 = (2 / w) * (2 / w - 4) * (2 / w - 2) ^ 2 * n') : False := by
  obtain ⟨h1, h2⟩ := artin_galois_exists_lem_596 w be d n hbe e1 e2
  obtain ⟨h_eq_hyp_8490, h2'⟩ := artin_galois_exists_lem_596 (2 / w) be d' n' hbe h_step_hyp_50370 h_finrank_eq_hyp_16
  have core_arithmetic_exists_lem_718 : w ≠ 2 := by rintro rfl; norm_num at h_eq_hyp_8490
  obtain ⟨r, hr⟩ := h2 core_arithmetic_exists_lem_718
  obtain ⟨s, hs⟩ := h2' (by
    intro h
    apply h1
    rw [div_eq_iff hw0] at h
    linarith)
  have ht : (s * w / 2) ^ 2 = 1 - 2 * w := by
    have : s ^ 2 * w ^ 2 = 4 - 8 * w := by
      rw [← hs]; field_simp; ring
    linear_combination this / 4
  have := artin_galois_exists_lem_654 (s * w / 2) (2 * r) (by rw [ht]; linear_combination 4 * hr)
  rw [ht] at this
  exact hw0 (by linarith)


lemma artin_galois_eq_lem_4680 {R : Type*} [CommRing R] (x y W : R) (h : (x + y) ^ 2 = W * x * y) :
    (x ^ 4 + y ^ 4) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * (x ^ 4 * y ^ 4) ∧
    (x ^ 4 - y ^ 4) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * (x ^ 4 * y ^ 4) := by
  have h1 : x ^ 4 + y ^ 4 = (W ^ 2 - 4 * W + 2) * (x ^ 2 * y ^ 2) := by
    linear_combination (x ^ 2 + y ^ 2 + (W - 2) * x * y) * h
  constructor
  · rw [h1]; ring
  · linear_combination (x ^ 4 + y ^ 4 + (W ^ 2 - 4 * W + 2) * (x ^ 2 * y ^ 2)) * h1

lemma artin_galois_not_lem_12 {R : Type*} [Field R] [CharZero R] (W : R) (be d n : ℚ) (hbe : be ≠ 0)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n) (hW : W ^ 2 + 2 = 0) : False := by
  have h : ((8 * d ^ 2 - 9 * be ^ 2 : ℚ) : R) = 0 := by
    push_cast
    linear_combination 8 * e2 - 9 * e1 + (n : R) * (-W ^ 2 + 8 * W - 18) * hW
  have h' : (8 * d ^ 2 - 9 * be ^ 2 : ℚ) = 0 := by exact_mod_cast h
  apply artin_galois_ne_lem_74 (4 * d / (3 * be))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero three_ne_zero hbe))]
  linear_combination 2 * h'

lemma artin_galois_not_lem_30 {R : Type*} [Field R] [CharZero R] (W : R) (be d n : ℚ) (hbe : be ≠ 0)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n) (hW : W ^ 2 - 4 * W + 8 = 0) :
    False := by
  have h : ((9 * d ^ 2 - 8 * be ^ 2 : ℚ) : R) = 0 := by
    push_cast
    linear_combination 9 * e2 - 8 * e1 + (n : R) * (W ^ 2 - 4 * W - 4) * hW
  have h' : (9 * d ^ 2 - 8 * be ^ 2 : ℚ) = 0 := by exact_mod_cast h
  apply artin_galois_ne_lem_74 (3 * d / (2 * be))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hbe))]
  linear_combination h'

lemma matrix_linear_prop_of_matrix_lem {R : Type*} [Field R] [CharZero R] (W W' : R) (be d d' n n' : ℚ) (hbe : be ≠ 0)
    (h_step_hyp_848 : W * W' = 2)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n)
    (h_step_hyp_50370 : (be : R) ^ 2 = (W' ^ 2 - 4 * W' + 2) ^ 2 * n')
    (h_finrank_eq_hyp_16 : (d' : R) ^ 2 = W' * (W' - 4) * (W' - 2) ^ 2 * n') : False := by
  have h_ne_zero_hyp_1542 : (be : R) ^ 2 ≠ 0 := pow_ne_zero 2 (Rat.cast_ne_zero.mpr hbe)
  have h_prod_ne_zero_hyp_6 : W ≠ 0 := by rintro rfl; simp at h_step_hyp_848
  have hq : W ^ 2 - 4 * W + 2 ≠ 0 := by intro h0; apply h_ne_zero_hyp_1542; rw [e1, h0]; ring
  have hn : (n : R) ≠ 0 := by intro h0; apply h_ne_zero_hyp_1542; rw [e1, h0]; ring
  have hx : (W' ^ 2 - 4 * W' + 2) * W ^ 2 = 2 * (W ^ 2 - 4 * W + 2) := by
    linear_combination (W' * W + 2 - 4 * W) * h_step_hyp_848
  have h_lt_hyp_894 : W ^ 4 * n = 4 * n' := by
    have key : (W ^ 2 - 4 * W + 2) ^ 2 * (W ^ 4 * n - 4 * n') = 0 := by
      linear_combination (-W ^ 4) * e1 + W ^ 4 * h_step_hyp_50370 +
        (n' : R) * ((W' ^ 2 - 4 * W' + 2) * W ^ 2 + 2 * (W ^ 2 - 4 * W + 2)) * hx
    rcases mul_eq_zero.mp key with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hq
    · linear_combination h
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℚ, W ^ 4 = ρ := ⟨4 * n' / n, by
    push_cast; rw [eq_div_iff hn]; linear_combination h_lt_hyp_894⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℚ, (W ^ 2 - 4 * W + 2) ^ 2 = τ := ⟨be ^ 2 / n, by
    push_cast; rw [eq_div_iff hn]; linear_combination -e1⟩
  obtain ⟨c, hc⟩ : ∃ c : ℚ, 2 * W ^ 3 - 5 * W ^ 2 + 4 * W = c := ⟨(ρ + 4 - τ) / 4, by
    push_cast; linear_combination (1 / 4 : R) * hρ - (1 / 4 : R) * hτ⟩
  have matrixLinearDef_1242 : ((2 * c ^ 2 - 40 * c + 34 * ρ + 64 : ℚ) : R) * W +
      ((5 * c ^ 2 - 4 * c * ρ - 16 * c - 45 * ρ : ℚ) : R) = 0 := by
    push_cast
    linear_combination (4 * (c : R) + 45 - 34 * W) * hρ +
      (16 - 5 * (c : R) + (20 - 2 * (c : R)) * W + 17 * W ^ 2) * hc
  by_cases hL : (2 * c ^ 2 - 40 * c + 34 * ρ + 64 : ℚ) = 0
  · have hf : 4 * (W ^ 2 + 2) * (W ^ 2 - 4 * W + 8) * (2 * W ^ 2 - 2 * W + 1) = 0 := by
      have h0 : ((2 * c ^ 2 - 40 * c + 34 * ρ + 64 : ℚ) : R) = 0 := by rw [hL]; simp
      push_cast at h0
      linear_combination h0 + (2 * ((c : R) + (2 * W ^ 3 - 5 * W ^ 2 + 4 * W)) - 40) * hc +
        34 * hρ
    rcases mul_eq_zero.mp hf with hf | hf
    · rcases mul_eq_zero.mp hf with hf | hf
      · rcases mul_eq_zero.mp hf with hf | hf
        · norm_num at hf
        · exact artin_galois_not_lem_12 W be d n hbe e1 e2 hf
      · exact artin_galois_not_lem_30 W be d n hbe e1 e2 hf
    · have h_dvd_hyp_98 : (W' ^ 2 - 4 * W' + 8) * W ^ 2 = 0 := by
        linear_combination 4 * hf + (W' * W + 2 - 4 * W) * h_step_hyp_848
      rcases mul_eq_zero.mp h_dvd_hyp_98 with h_dvd_hyp_98 | h_dvd_hyp_98
      · exact artin_galois_not_lem_30 W' be d' n' hbe h_step_hyp_50370 h_finrank_eq_hyp_16 h_dvd_hyp_98
      · exact h_prod_ne_zero_hyp_6 (pow_eq_zero_iff two_ne_zero |>.mp h_dvd_hyp_98)
  · obtain ⟨w, hw⟩ : ∃ w : ℚ, W = w :=
      ⟨-(5 * c ^ 2 - 4 * c * ρ - 16 * c - 45 * ρ) / (2 * c ^ 2 - 40 * c + 34 * ρ + 64), by
        rw [Rat.cast_div, eq_div_iff (Rat.cast_ne_zero.mpr hL)]
        push_cast at matrixLinearDef_1242 ⊢
        linear_combination matrixLinearDef_1242⟩
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact h_prod_ne_zero_hyp_6 hw
    have hW' : W' = ((2 / w : ℚ) : R) := by
      push_cast; rw [← hw, eq_div_iff h_prod_ne_zero_hyp_6]; linear_combination h_step_hyp_848
    rw [hw] at e1 e2
    rw [hW'] at h_step_hyp_50370 h_finrank_eq_hyp_16
    exact artin_galois_not_lem_52 w be d d' n n' hbe hw0 (by exact_mod_cast e1) (by exact_mod_cast e2)
      (by exact_mod_cast h_step_hyp_50370) (by exact_mod_cast h_finrank_eq_hyp_16)

end ArtinGaloisNs772
theorem ArtinGaloisNs772 : CoreArithmeticStruct392 := by
  intro R _ _ u hu hY
  obtain ⟨σ, α, A, B, C, E, hα, hA, hB, hC, hE, h1, h2⟩ := hY
  obtain ⟨hsum, coeff_ne_zero_of_val_lem, h_step_hyp_18170⟩ := hu
  beta_reduce at hA hB hC hE
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    rw [← hsum, ← Equiv.sum_comp σ u, Fin.sum_univ_four]
  have h_lt_hyp_96 : (u (σ 0) : R) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by exact_mod_cast hs
  have hbe : u (σ 0) + u (σ 1) ≠ 0 := h_step_hyp_18170 _ _ (σ.injective.ne (by decide))
  have h_step_hyp_11710 : ∀ i, (u i : R) ≠ 0 := fun i => Rat.cast_ne_zero.mpr (coeff_ne_zero_of_val_lem i)
  have h_ne_zero_hyp_1368 : A ≠ 0 := by rintro rfl; apply h_step_hyp_11710 (σ 0); linear_combination -hA
  have hB0 : B ≠ 0 := by rintro rfl; apply h_step_hyp_11710 (σ 1); linear_combination -hB
  have val_fld_5594 : C ≠ 0 := by rintro rfl; apply h_step_hyp_11710 (σ 2); linear_combination hC
  have h_step_hyp_4904 : E ≠ 0 := by rintro rfl; apply h_step_hyp_11710 (σ 3); linear_combination hE
  have hAB : A ^ 2 * B ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 h_ne_zero_hyp_1368) (pow_ne_zero 2 hB0)
  have hCE : C ^ 2 * E ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 val_fld_5594) (pow_ne_zero 2 h_step_hyp_4904)
  obtain ⟨W, h_eq_hyp_5796⟩ : ∃ W : R, W = α ^ 2 * A ^ 2 * B ^ 2 / (C ^ 2 * E ^ 2) := ⟨_, rfl⟩
  obtain ⟨W', h_step_hyp_50552⟩ : ∃ W' : R, W' = α ^ 2 * C ^ 2 * E ^ 2 / (A ^ 2 * B ^ 2) := ⟨_, rfl⟩
  have h_step_hyp_848 : W * W' = 2 := by
    rw [h_eq_hyp_5796, h_step_hyp_50552, div_mul_div_comm, div_eq_iff (mul_ne_zero hCE hAB)]
    linear_combination (A ^ 2 * B ^ 2 * C ^ 2 * E ^ 2) * hα
  have hxy : (C ^ 2 + E ^ 2) ^ 2 = W * C ^ 2 * E ^ 2 := by
    rw [h2, h_eq_hyp_5796, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hCE]; ring
  have hab : (A ^ 2 + B ^ 2) ^ 2 = W' * A ^ 2 * B ^ 2 := by
    rw [h1, h_step_hyp_50552, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hAB]; ring
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := ArtinGaloisNs772.artin_galois_eq_lem_4680 (C ^ 2) (E ^ 2) W hxy
  obtain ⟨h_step_hyp_16214, h_step_hyp_21878⟩ := ArtinGaloisNs772.artin_galois_eq_lem_4680 (A ^ 2) (B ^ 2) W' hab
  have matrix_linear_prop_lem_1058 : (C ^ 2) ^ 4 = -(u (σ 2) : R) := by rw [← hC]; ring
  have witt_subspace_eq_lem_2668 : (E ^ 2) ^ 4 = -(u (σ 3) : R) := by rw [← hE]; ring
  have core_arithmetic_le_lem_6554 : (A ^ 2) ^ 4 = (u (σ 0) : R) := by rw [← hA]; ring
  have h_eq_hyp_6982 : (B ^ 2) ^ 4 = (u (σ 1) : R) := by rw [← hB]; ring
  rw [matrix_linear_prop_lem_1058, witt_subspace_eq_lem_2668] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  rw [core_arithmetic_le_lem_6554, h_eq_hyp_6982] at h_step_hyp_16214 h_step_hyp_21878
  apply ArtinGaloisNs772.matrix_linear_prop_of_matrix_lem W W' (u (σ 0) + u (σ 1)) (u (σ 2) - u (σ 3)) (u (σ 0) - u (σ 1))
    (u (σ 2) * u (σ 3)) (u (σ 0) * u (σ 1)) hbe h_step_hyp_848
  · push_cast
    linear_combination witt_subspace_eq_lem_336 + ((u (σ 0) : R) + u (σ 1) - u (σ 2) - u (σ 3)) * h_lt_hyp_96
  · push_cast; linear_combination core_arithmetic_exists_lem_182
  · push_cast; linear_combination h_step_hyp_16214
  · push_cast; linear_combination h_step_hyp_21878

end Arithmetic2.LevelSeven.ExplicitInequalities
