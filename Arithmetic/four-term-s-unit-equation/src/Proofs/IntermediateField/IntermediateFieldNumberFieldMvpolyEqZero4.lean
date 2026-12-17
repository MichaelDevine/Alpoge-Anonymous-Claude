import Proofs.Valuation.ValuationDerivationPoly5

noncomputable section

namespace aux_sym_5167.aux_sym_6426.AuxNs3439

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899
open Classical MvPolynomial IntermediateField NumberField Height Module

namespace AuxNs1864

lemma aux_eq_zero_lem_518 (a : ℤ) : (a % 2 = 0 ∧ a ^ 2 % 4 = 0) ∨ (a % 2 = 1 ∧ a ^ 2 % 4 = 1) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' a
  · left
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [this]; omega
  · right
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [this]; omega

lemma aux_eq_lem_16159 (a : ℤ) (h : a % 2 = 1) : ∃ t, a ^ 2 = 8 * t + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self k
  exact ⟨t, by rw [hk]; linear_combination 4 * ht⟩

lemma aux_lem_9499 (a : ℤ) (h : a % 2 = 1) : IsCoprime a 2 :=
  ⟨1, -(a / 2), by omega⟩

lemma aux_lem_3481 {a b : ℤ} (h : IsCoprime a b) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    False := by
  have := h.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero ha) (Int.dvd_of_emod_eq_zero hb)
  rcases Int.isUnit_iff.mp this with h2 | h2 <;> norm_num at h2

lemma aux_eq_lem_11894 {a b c : ℤ} (h : IsCoprime a b) (hab : a * b = c ^ 2) (ha : 0 < a) :
    ∃ a0, a = a0 ^ 2 := by
  obtain ⟨a0, h0 | h0⟩ := Int.sq_of_isCoprime h hab
  · exact ⟨a0, h0⟩
  · nlinarith [sq_nonneg a0]

lemma aux_eq_lem_3318 {e M Y : ℤ} (he : e ≠ 0) (h : e ^ 2 * M = Y ^ 2) : ∃ t, M = t ^ 2 := by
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
  have h_step_24870 : IsCoprime (m ^ 2) n := hmn.pow_left
  have h_step_32460 : 0 ≤ n ^ 2 := sq_nonneg n
  by_cases hodd : m % 2 = 1 ∧ n % 2 = 1
  · obtain ⟨t1, aux_sym_799⟩ := aux_eq_lem_16159 m hodd.1
    obtain ⟨t2, aux_sym_4050⟩ := aux_eq_lem_16159 n hodd.2
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = t1 - t2 := ⟨_, rfl⟩
    have h_step_21241 : m ^ 2 - n ^ 2 = 8 * κ := by rw [hκ]; linarith
    have h_step_46257 : m ^ 2 + 7 * n ^ 2 = 8 * (κ + n ^ 2) := by linarith
    have h_step_28070 : 0 < κ := by linarith
    have aux_sym_969 : (8 : ℤ) ^ 2 ∣ k ^ 2 := ⟨κ * (κ + n ^ 2), by rw [← hk, h_step_21241, h_step_46257]; ring⟩
    obtain ⟨k', rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp aux_sym_969
    have aux_sym_8200 : κ * (κ + n ^ 2) = k' ^ 2 := by
      have h_step_504 : (64 : ℤ) * (κ * (κ + n ^ 2)) = 64 * k' ^ 2 := by
        rw [h_step_21241, h_step_46257] at hk; linear_combination hk
      exact mul_left_cancel₀ (by norm_num) h_step_504
    have hcop : IsCoprime κ (κ + n ^ 2) := by
      have h1 : IsCoprime (8 * κ) n := by
        have := h_step_24870.add_mul_left_left (-n)
        rwa [show m ^ 2 + n * -n = 8 * κ by linarith] at this
      have h2 : IsCoprime κ n := h1.of_isCoprime_of_dvd_left (dvd_mul_left κ 8)
      have h3 : IsCoprime κ (n ^ 2) := h2.pow_right
      have := h3.add_mul_right_right 1
      rwa [show n ^ 2 + 1 * κ = κ + n ^ 2 by ring] at this
    obtain ⟨a0, ha0⟩ := aux_eq_lem_11894 hcop aux_sym_8200 h_step_28070
    obtain ⟨aux_sym_3389, aux_sym_989⟩ := aux_eq_lem_11894 hcop.symm (by rw [mul_comm]; exact aux_sym_8200) (by positivity)
    refine ⟨aux_sym_3389, a0, n, m, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : IsCoprime (a0 ^ 2) (aux_sym_3389 ^ 2) := by rw [← ha0, ← aux_sym_989]; exact hcop
      exact ((this.of_isCoprime_of_dvd_left (dvd_pow_self a0 two_ne_zero)).of_isCoprime_of_dvd_right
        (dvd_pow_self aux_sym_3389 two_ne_zero)).symm
    · rintro rfl; simp at ha0; linarith
    · have := aux_eq_zero_lem_518 a0; have := aux_eq_zero_lem_518 aux_sym_3389; have := aux_eq_zero_lem_518 n
      omega
    · linarith
    · linarith
    · linarith
  · have hX : (m ^ 2 - n ^ 2) % 2 = 1 := by
      have := aux_eq_zero_lem_518 m; have := aux_eq_zero_lem_518 n
      have aux_sym_8036 : ¬ (m % 2 = 0 ∧ n % 2 = 0) := fun h => aux_lem_3481 hmn h.1 h.2
      omega
    have hc : IsCoprime (m ^ 2 - n ^ 2) (m ^ 2 + 7 * n ^ 2) := by
      have c1 : IsCoprime (m ^ 2 - n ^ 2) n := by
        have := h_step_24870.add_mul_left_left (-n)
        rwa [show m ^ 2 + n * -n = m ^ 2 - n ^ 2 by ring] at this
      have c2 : IsCoprime (m ^ 2 - n ^ 2) (2 ^ 3) := (aux_lem_9499 _ hX).pow_right
      have aux_sym_10146 : IsCoprime (m ^ 2 - n ^ 2) (2 ^ 3 * n ^ 2) := c2.mul_right c1.pow_right
      have := aux_sym_10146.add_mul_right_right 1
      rwa [show 2 ^ 3 * n ^ 2 + 1 * (m ^ 2 - n ^ 2) = m ^ 2 + 7 * n ^ 2 by ring] at this
    obtain ⟨d0, aux_sym_6653⟩ := aux_eq_lem_11894 hc hk hpos
    obtain ⟨z0, h_step_18726⟩ := aux_eq_lem_11894 hc.symm (by rw [mul_comm]; exact hk) (by positivity)
    refine ⟨m, n, d0, z0, hmn, hn, ?_, le_refl _, aux_sym_6653, h_step_18726⟩
    have := aux_eq_zero_lem_518 m; have := aux_eq_zero_lem_518 n; have := aux_eq_zero_lem_518 d0
    omega


lemma aux_lem_30866 {X y Z : ℤ} (h_step_9984 : IsCoprime X y) (aux_sym_5944 : Z ^ 2 = X ^ 2 + 7 * y ^ 2) :
    IsCoprime X Z := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hpX h_step_50881
  have hX : (p : ℤ) ∣ X := Int.natCast_dvd.mpr hpX
  have hZ' : (p : ℤ) ∣ Z := Int.natCast_dvd.mpr h_step_50881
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
    have : 7 * y ^ 2 = Z * Z - X * X := by linear_combination -aux_sym_5944
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left hZ' _) (dvd_mul_of_dvd_left hX _)
  rcases Int.Prime.dvd_mul hp h7 with h | h
  · have h_step_6784 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).mp (by simpa using h)
    subst h_step_6784
    obtain ⟨X', rfl⟩ := hX
    obtain ⟨Z', rfl⟩ := hZ'
    have hy2 : ((7 : ℕ) : ℤ) ∣ y ^ 2 := ⟨Z' ^ 2 - X' ^ 2, by
      push_cast at aux_sym_5944 ⊢
      have h' : 7 * (y ^ 2 - 7 * (Z' ^ 2 - X' ^ 2)) = 0 := by linear_combination -aux_sym_5944
      omega⟩
    exact hunit y (Int.Prime.dvd_pow' hp hy2) h_step_9984
  · have hy : (p : ℤ) ∣ y := Int.Prime.dvd_pow' hp (Int.natCast_dvd.mpr h)
    exact hunit y hy h_step_9984

theorem aux_sym_7831 (N : ℕ) : ∀ m n k : ℤ, m.natAbs = N → IsCoprime m n → n ≠ 0 →
    (m ^ 2 - n ^ 2) * (m ^ 2 + 7 * n ^ 2) = k ^ 2 → m ^ 2 = n ^ 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro m n k hN hmn hn hk
  by_contra aux_sym_8036
  have hpos : 0 < m ^ 2 - n ^ 2 := by
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · exfalso
      have h7 : 0 < m ^ 2 + 7 * n ^ 2 := by positivity
      nlinarith [sq_nonneg k]
    · linarith
  obtain ⟨x, y, d, z, hxy, hy0, h_step_31420, hxm, hd, hz⟩ := reduce m n k hmn hn hpos hk
  obtain ⟨X, h_step_47152⟩ : ∃ X, X = |x| := ⟨_, rfl⟩
  have hX2 : X ^ 2 = x ^ 2 := by rw [h_step_47152]; exact sq_abs x
  have h_step_9984 : IsCoprime X y := by
    rcases abs_choice x with h | h <;> rw [h_step_47152, h]
    exacts [hxy, hxy.neg_left]
  have h_step_39292 : X % 2 = 1 := by
    by_contra h
    exact aux_lem_3481 h_step_9984 (by omega) h_step_31420
  have h_step_54353 : 0 < X := by
    have : 0 ≤ X := by rw [h_step_47152]; exact abs_nonneg x
    omega
  have hdy : IsCoprime d y := by
    have h1 : IsCoprime (X ^ 2) y := h_step_9984.pow_left
    rw [show X ^ 2 = d ^ 2 + y * y by linear_combination hX2 + hd] at h1
    exact (h1.of_add_mul_left_left).of_isCoprime_of_dvd_left (dvd_pow_self d two_ne_zero)
  have h_step_16154 : d % 2 = 1 := by
    have := aux_eq_zero_lem_518 d; have := aux_eq_zero_lem_518 X; have := aux_eq_zero_lem_518 y
    have : d ^ 2 + y ^ 2 = X ^ 2 := by linear_combination -hX2 - hd
    omega
  have aux_sym_2202 : PythagoreanTriple d y X := by
    unfold PythagoreanTriple; linear_combination -hX2 - hd
  obtain ⟨g, h, aux_sym_4448, hyg, h_step_22154, hgh, aux_sym_5649, -⟩ := PythagoreanTriple.coprime_classification' aux_sym_2202
    (Int.isCoprime_iff_gcd_eq_one.mp hdy) h_step_16154 h_step_54353
  have hg0 : g ≠ 0 := by rintro rfl; simp at hyg; exact hy0 hyg
  have aux_sym_8602 : h ≠ 0 := by rintro rfl; simp at hyg; exact hy0 hyg
  have h_step_15949 : X % 4 = 1 := by
    have := aux_eq_zero_lem_518 g; have := aux_eq_zero_lem_518 h
    omega
  obtain ⟨Z, h_step_28647⟩ : ∃ Z, Z = |z| := ⟨_, rfl⟩
  have hZ2 : Z ^ 2 = X ^ 2 + 7 * y ^ 2 := by
    rw [h_step_28647, sq_abs]; linear_combination -hz - hX2
  have h_step_38271 : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy0))
  have h_step_1054 : 0 ≤ Z := by rw [h_step_28647]; exact abs_nonneg z
  have h_step_24688 : X < Z := by nlinarith
  have h_step_32865 : Z % 2 = 1 := by
    have := aux_eq_zero_lem_518 Z; have := aux_eq_zero_lem_518 X; have := aux_eq_zero_lem_518 y
    omega
  obtain ⟨P, hP⟩ : ∃ P, Z - X = 2 * P := ⟨(Z - X) / 2, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Z + X = 2 * Q := ⟨(Z + X) / 2, by omega⟩
  have hXe : X = Q - P := by linarith
  have h_step_49927 : Z = P + Q := by linarith
  have hP0 : 0 < P := by linarith
  have h_step_17208 : 0 < Q := by linarith
  have hPQ : P * Q = 7 * (g * h) ^ 2 := by
    have h4 : 4 * (P * Q) = 4 * (7 * (g * h) ^ 2) := by
      have h' := hZ2
      rw [hXe, h_step_49927, hyg] at h'; linear_combination h'
    exact mul_left_cancel₀ (by norm_num) h4
  have h_step_16574 : IsCoprime P Q := by
    obtain ⟨a, b, hab⟩ := aux_lem_30866 h_step_9984 hZ2
    exact ⟨b - a, a + b, by rw [hXe, h_step_49927] at hab; linear_combination hab⟩
  have h7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hsplit : ∃ i j : ℤ, X = i ^ 2 - 7 * j ^ 2 ∧ i * j = g * h ∧ IsCoprime i j ∧ i ≠ 0 := by
    rcases h7.dvd_or_dvd ⟨(g * h) ^ 2, hPQ⟩ with ⟨P', rfl⟩ | ⟨Q', rfl⟩
    · have h1 : P' * Q = (g * h) ^ 2 := by
        have : 7 * (P' * Q) = 7 * (g * h) ^ 2 := by linear_combination hPQ
        exact mul_left_cancel₀ (by norm_num) this
      have hc : IsCoprime P' Q := h_step_16574.of_isCoprime_of_dvd_left (dvd_mul_left P' 7)
      obtain ⟨aux_sym_3336, hj0⟩ := aux_eq_lem_11894 hc h1 (by linarith)
      obtain ⟨i0, aux_sym_8999⟩ := aux_eq_lem_11894 hc.symm (by rw [mul_comm]; exact h1) h_step_17208
      have hsq : (i0 * aux_sym_3336) ^ 2 = (g * h) ^ 2 := by rw [mul_pow, ← aux_sym_8999, ← hj0, ← h1]; ring
      have hij : IsCoprime i0 aux_sym_3336 := by
        have : IsCoprime (i0 ^ 2) (aux_sym_3336 ^ 2) := by rw [← aux_sym_8999, ← hj0]; exact hc.symm
        exact
          (this.of_isCoprime_of_dvd_left (dvd_pow_self i0 two_ne_zero)).of_isCoprime_of_dvd_right
          (dvd_pow_self aux_sym_3336 two_ne_zero)
      have h_step_3861 : i0 ≠ 0 := by rintro rfl; simp at aux_sym_8999; linarith
      rcases (Commute.all _ _).sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
      · exact ⟨i0, aux_sym_3336, by rw [hXe, aux_sym_8999, hj0], he, hij, h_step_3861⟩
      · exact ⟨i0, -aux_sym_3336, by rw [hXe, aux_sym_8999, hj0]; ring, by linear_combination -he, hij.neg_right, h_step_3861⟩
    · exfalso
      have h1 : P * Q' = (g * h) ^ 2 := by
        have : 7 * (P * Q') = 7 * (g * h) ^ 2 := by linear_combination hPQ
        exact mul_left_cancel₀ (by norm_num) this
      have hc : IsCoprime P Q' := h_step_16574.of_isCoprime_of_dvd_right (dvd_mul_left Q' 7)
      obtain ⟨i0, aux_sym_8999⟩ := aux_eq_lem_11894 hc h1 hP0
      obtain ⟨aux_sym_3336, hj0⟩ := aux_eq_lem_11894 hc.symm (by rw [mul_comm]; exact h1) (by linarith)
      have h_step_21688 : X = 7 * aux_sym_3336 ^ 2 - i0 ^ 2 := by rw [hXe, aux_sym_8999, hj0]
      have := aux_eq_zero_lem_518 i0; have := aux_eq_zero_lem_518 aux_sym_3336
      omega
  obtain ⟨i, j, h_step_21688, hij, -, aux_sym_8999⟩ := hsplit
  obtain ⟨e, k, ⟨f, rfl⟩, ⟨l, rfl⟩, rfl⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (show i ∣ g * h from ⟨j, hij.symm⟩)
  have he0 : e ≠ 0 := left_ne_zero_of_mul aux_sym_8999
  have hj : j = f * l := by
    have : (e * k) * (j - f * l) = 0 := by linear_combination hij
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' aux_sym_8999
    · linarith
  subst hj
  have heq : e ^ 2 * (k ^ 2 - f ^ 2) = l ^ 2 * (k ^ 2 + 7 * f ^ 2) := by
    linear_combination h_step_22154 - h_step_21688
  have aux_sym_706 : f ≠ 0 := right_ne_zero_of_mul hg0
  have h_step_17229 : l ≠ 0 := right_ne_zero_of_mul aux_sym_8602
  obtain ⟨t, ht⟩ := aux_eq_lem_3318 he0 (show e ^ 2 * ((k ^ 2 - f ^ 2) * (k ^ 2 + 7 * f ^ 2)) =
    (l * (k ^ 2 + 7 * f ^ 2)) ^ 2 by linear_combination (k ^ 2 + 7 * f ^ 2) * heq)
  have hkf : IsCoprime k f := by
    have hc : IsCoprime (e * f) (k * l) := Int.isCoprime_iff_gcd_eq_one.mpr hgh
    exact ((hc.of_isCoprime_of_dvd_left (dvd_mul_left f e)).of_isCoprime_of_dvd_right
      (dvd_mul_right k l)).symm
  have h_step_22961 : k ^ 2 ≤ (k * l) ^ 2 :=
    Int.natAbs_le_iff_sq_le.mp (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right k l) aux_sym_8602)
  have hg1 : 0 < (e * f) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hg0))
  have h_step_36846 : (k * l) ^ 2 < X ^ 2 := by
    rw [h_step_22154]; nlinarith [sq_nonneg (k * l), sq_nonneg ((k * l) ^ 2)]
  have aux_sym_9143 : k ^ 2 < m ^ 2 := by linarith
  have hlt : k.natAbs < N := by rw [← hN]; exact Int.natAbs_lt_iff_sq_lt.mpr aux_sym_9143
  have h_step_8367 := ih _ hlt k f t rfl hkf aux_sym_706 ht
  rw [h_step_8367, sub_self, mul_zero] at heq
  have hf2 : 0 < f ^ 2 := lt_of_le_of_ne (sq_nonneg f) (Ne.symm (pow_ne_zero 2 aux_sym_706))
  have : l ^ 2 * (f ^ 2 + 7 * f ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h_step_17229) (by
      have h_step_21241 : 0 < f ^ 2 + 7 * f ^ 2 := by linarith
      exact h_step_21241.ne')
  exact this heq.symm


lemma aux_ne_lem_116 (t : ℚ) : t ^ 2 ≠ 2 := by
  intro h
  have hs : IsSquare ((2 : ℤ) : ℚ) := ⟨t, by push_cast; rw [← h]; ring⟩
  obtain ⟨r, hr⟩ := Rat.isSquare_intCast_iff.mp hs
  have h1 : r ≤ 1 := by nlinarith
  have h2 : -1 ≤ r := by nlinarith
  interval_cases r <;> norm_num at hr

lemma aux_eq_lem_10507 (t v : ℚ) (h : (t ^ 2 - 1) * (t ^ 2 + 7) = v ^ 2) : t ^ 2 = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = t.num := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = t.den := ⟨_, rfl⟩
  have h_step_8984 : n ≠ 0 := by rw [hn]; exact_mod_cast t.den_nz
  have aux_sym_1930 : (n : ℚ) ≠ 0 := by exact_mod_cast h_step_8984
  have hmt : (m : ℚ) = t * n := by rw [hm, hn]; push_cast; exact (Rat.mul_den_eq_num t).symm
  have hsq : IsSquare (((m ^ 2 - n ^ 2) * (m ^ 2 + 7 * n ^ 2) : ℤ) : ℚ) :=
    ⟨v * n ^ 2, by push_cast; rw [hmt]; linear_combination (n : ℚ) ^ 4 * h⟩
  obtain ⟨k, hk⟩ := Rat.isSquare_intCast_iff.mp hsq
  have hcop : IsCoprime m n := by
    rw [Int.isCoprime_iff_nat_coprime, hm, hn, Int.natAbs_natCast]; exact t.reduced
  have hmn := aux_sym_7831 _ m n k rfl hcop h_step_8984 (by rw [hk]; ring)
  have h' : (m : ℚ) ^ 2 = (n : ℚ) ^ 2 := by exact_mod_cast hmn
  rw [hmt] at h'
  have h2 : (n : ℚ) ^ 2 * (t ^ 2 - 1) = 0 := by linear_combination h'
  rcases mul_eq_zero.mp h2 with h1 | h1
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) aux_sym_1930
  · linarith

lemma aux_ne_lem_148 (w be d n : ℚ) (hbe : be ≠ 0) (e1 : be ^ 2 = (w ^ 2 - 4 * w + 2) ^ 2 * n)
    (e2 : d ^ 2 = w * (w - 4) * (w - 2) ^ 2 * n) :
    w ≠ 1 ∧ (w ≠ 2 → ∃ r, w * (w - 4) = r ^ 2) := by
  have h_step_43565 : 0 < be ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hbe))
  refine ⟨?_, fun aux_sym_5848 => ?_⟩
  · rintro rfl
    norm_num at e1 e2
    nlinarith [sq_nonneg d]
  · have hq : w ^ 2 - 4 * w + 2 ≠ 0 := by
      intro h0
      have : be ^ 2 = 0 := by rw [e1, h0]; ring
      exact hbe (pow_eq_zero_iff two_ne_zero |>.mp this)
    have h_step_13367 : (w - 2) * be ≠ 0 := mul_ne_zero (sub_ne_zero.mpr aux_sym_5848) hbe
    refine ⟨d * (w ^ 2 - 4 * w + 2) / ((w - 2) * be), ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 h_step_13367)]
    linear_combination w * (w - 4) * (w - 2) ^ 2 * e1 - (w ^ 2 - 4 * w + 2) ^ 2 * e2

lemma aux_lem_25516 (w be d d' n n' : ℚ) (hbe : be ≠ 0) (hw0 : w ≠ 0)
    (e1 : be ^ 2 = (w ^ 2 - 4 * w + 2) ^ 2 * n) (e2 : d ^ 2 = w * (w - 4) * (w - 2) ^ 2 * n)
    (h_step_44587 : be ^ 2 = ((2 / w) ^ 2 - 4 * (2 / w) + 2) ^ 2 * n')
    (h_step_21217 : d' ^ 2 = (2 / w) * (2 / w - 4) * (2 / w - 2) ^ 2 * n') : False := by
  obtain ⟨h1, h2⟩ := aux_ne_lem_148 w be d n hbe e1 e2
  obtain ⟨h_step_48525, h2'⟩ := aux_ne_lem_148 (2 / w) be d' n' hbe h_step_44587 h_step_21217
  have aux_sym_5848 : w ≠ 2 := by rintro rfl; norm_num at h_step_48525
  obtain ⟨r, hr⟩ := h2 aux_sym_5848
  obtain ⟨s, hs⟩ := h2' (by
    intro h
    apply h1
    rw [div_eq_iff hw0] at h
    linarith)
  have ht : (s * w / 2) ^ 2 = 1 - 2 * w := by
    have : s ^ 2 * w ^ 2 = 4 - 8 * w := by
      rw [← hs]; field_simp; ring
    linear_combination this / 4
  have := aux_eq_lem_10507 (s * w / 2) (2 * r) (by rw [ht]; linear_combination 4 * hr)
  rw [ht] at this
  exact hw0 (by linarith)


lemma aux_eq_lem_7541 {R : Type*} [CommRing R] (x y W : R) (h : (x + y) ^ 2 = W * x * y) :
    (x ^ 4 + y ^ 4) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * (x ^ 4 * y ^ 4) ∧
    (x ^ 4 - y ^ 4) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * (x ^ 4 * y ^ 4) := by
  have h1 : x ^ 4 + y ^ 4 = (W ^ 2 - 4 * W + 2) * (x ^ 2 * y ^ 2) := by
    linear_combination (x ^ 2 + y ^ 2 + (W - 2) * x * y) * h
  constructor
  · rw [h1]; ring
  · linear_combination (x ^ 4 + y ^ 4 + (W ^ 2 - 4 * W + 2) * (x ^ 2 * y ^ 2)) * h1

lemma aux_lem_5732 {R : Type*} [Field R] [CharZero R] (W : R) (be d n : ℚ) (hbe : be ≠ 0)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n) (hW : W ^ 2 + 2 = 0) : False := by
  have h : ((8 * d ^ 2 - 9 * be ^ 2 : ℚ) : R) = 0 := by
    push_cast
    linear_combination 8 * e2 - 9 * e1 + (n : R) * (-W ^ 2 + 8 * W - 18) * hW
  have h' : (8 * d ^ 2 - 9 * be ^ 2 : ℚ) = 0 := by exact_mod_cast h
  apply aux_ne_lem_116 (4 * d / (3 * be))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero three_ne_zero hbe))]
  linear_combination 2 * h'

lemma aux_lem_14826 {R : Type*} [Field R] [CharZero R] (W : R) (be d n : ℚ) (hbe : be ≠ 0)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n) (hW : W ^ 2 - 4 * W + 8 = 0) :
    False := by
  have h : ((9 * d ^ 2 - 8 * be ^ 2 : ℚ) : R) = 0 := by
    push_cast
    linear_combination 9 * e2 - 8 * e1 + (n : R) * (W ^ 2 - 4 * W - 4) * hW
  have h' : (9 * d ^ 2 - 8 * be ^ 2 : ℚ) = 0 := by exact_mod_cast h
  apply aux_ne_lem_116 (3 * d / (2 * be))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hbe))]
  linear_combination h'

lemma aux_sym_216 {R : Type*} [Field R] [CharZero R] (W W' : R) (be d d' n n' : ℚ) (hbe : be ≠ 0)
    (h_step_698 : W * W' = 2)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n)
    (h_step_44587 : (be : R) ^ 2 = (W' ^ 2 - 4 * W' + 2) ^ 2 * n')
    (h_step_21217 : (d' : R) ^ 2 = W' * (W' - 4) * (W' - 2) ^ 2 * n') : False := by
  have h_step_42425 : (be : R) ^ 2 ≠ 0 := pow_ne_zero 2 (Rat.cast_ne_zero.mpr hbe)
  have h_step_30850 : W ≠ 0 := by rintro rfl; simp at h_step_698
  have hq : W ^ 2 - 4 * W + 2 ≠ 0 := by intro h0; apply h_step_42425; rw [e1, h0]; ring
  have hn : (n : R) ≠ 0 := by intro h0; apply h_step_42425; rw [e1, h0]; ring
  have hx : (W' ^ 2 - 4 * W' + 2) * W ^ 2 = 2 * (W ^ 2 - 4 * W + 2) := by
    linear_combination (W' * W + 2 - 4 * W) * h_step_698
  have h_step_22640 : W ^ 4 * n = 4 * n' := by
    have key : (W ^ 2 - 4 * W + 2) ^ 2 * (W ^ 4 * n - 4 * n') = 0 := by
      linear_combination (-W ^ 4) * e1 + W ^ 4 * h_step_44587 +
        (n' : R) * ((W' ^ 2 - 4 * W' + 2) * W ^ 2 + 2 * (W ^ 2 - 4 * W + 2)) * hx
    rcases mul_eq_zero.mp key with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hq
    · linear_combination h
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℚ, W ^ 4 = ρ := ⟨4 * n' / n, by
    push_cast; rw [eq_div_iff hn]; linear_combination h_step_22640⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℚ, (W ^ 2 - 4 * W + 2) ^ 2 = τ := ⟨be ^ 2 / n, by
    push_cast; rw [eq_div_iff hn]; linear_combination -e1⟩
  obtain ⟨c, hc⟩ : ∃ c : ℚ, 2 * W ^ 3 - 5 * W ^ 2 + 4 * W = c := ⟨(ρ + 4 - τ) / 4, by
    push_cast; linear_combination (1 / 4 : R) * hρ - (1 / 4 : R) * hτ⟩
  have aux_sym_8385 : ((2 * c ^ 2 - 40 * c + 34 * ρ + 64 : ℚ) : R) * W +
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
        · exact aux_lem_5732 W be d n hbe e1 e2 hf
      · exact aux_lem_14826 W be d n hbe e1 e2 hf
    · have h_step_21241 : (W' ^ 2 - 4 * W' + 8) * W ^ 2 = 0 := by
        linear_combination 4 * hf + (W' * W + 2 - 4 * W) * h_step_698
      rcases mul_eq_zero.mp h_step_21241 with h_step_21241 | h_step_21241
      · exact aux_lem_14826 W' be d' n' hbe h_step_44587 h_step_21217 h_step_21241
      · exact h_step_30850 (pow_eq_zero_iff two_ne_zero |>.mp h_step_21241)
  · obtain ⟨w, hw⟩ : ∃ w : ℚ, W = w :=
      ⟨-(5 * c ^ 2 - 4 * c * ρ - 16 * c - 45 * ρ) / (2 * c ^ 2 - 40 * c + 34 * ρ + 64), by
        rw [Rat.cast_div, eq_div_iff (Rat.cast_ne_zero.mpr hL)]
        push_cast at aux_sym_8385 ⊢
        linear_combination aux_sym_8385⟩
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact h_step_30850 hw
    have hW' : W' = ((2 / w : ℚ) : R) := by
      push_cast; rw [← hw, eq_div_iff h_step_30850]; linear_combination h_step_698
    rw [hw] at e1 e2
    rw [hW'] at h_step_44587 h_step_21217
    exact aux_lem_25516 w be d d' n n' hbe hw0 (by exact_mod_cast e1) (by exact_mod_cast e2)
      (by exact_mod_cast h_step_44587) (by exact_mod_cast h_step_21217)

end AuxNs1864
theorem AuxNs1864 : auxDef_10628 := by
  intro R _ _ u hu hY
  obtain ⟨σ, α, A, B, C, E, hα, hA, hB, hC, hE, h1, h2⟩ := hY
  obtain ⟨hsum, aux_sym_8036, h_step_16059⟩ := hu
  beta_reduce at hA hB hC hE
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    rw [← hsum, ← Equiv.sum_comp σ u, Fin.sum_univ_four]
  have h_step_2664 : (u (σ 0) : R) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by exact_mod_cast hs
  have hbe : u (σ 0) + u (σ 1) ≠ 0 := h_step_16059 _ _ (σ.injective.ne (by decide))
  have h_step_10306 : ∀ i, (u i : R) ≠ 0 := fun i => Rat.cast_ne_zero.mpr (aux_sym_8036 i)
  have h_step_37854 : A ≠ 0 := by rintro rfl; apply h_step_10306 (σ 0); linear_combination -hA
  have hB0 : B ≠ 0 := by rintro rfl; apply h_step_10306 (σ 1); linear_combination -hB
  have aux_sym_9176 : C ≠ 0 := by rintro rfl; apply h_step_10306 (σ 2); linear_combination hC
  have h_step_4308 : E ≠ 0 := by rintro rfl; apply h_step_10306 (σ 3); linear_combination hE
  have hAB : A ^ 2 * B ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 h_step_37854) (pow_ne_zero 2 hB0)
  have hCE : C ^ 2 * E ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 aux_sym_9176) (pow_ne_zero 2 h_step_4308)
  obtain ⟨W, h_step_33335⟩ : ∃ W : R, W = α ^ 2 * A ^ 2 * B ^ 2 / (C ^ 2 * E ^ 2) := ⟨_, rfl⟩
  obtain ⟨W', h_step_44747⟩ : ∃ W' : R, W' = α ^ 2 * C ^ 2 * E ^ 2 / (A ^ 2 * B ^ 2) := ⟨_, rfl⟩
  have h_step_698 : W * W' = 2 := by
    rw [h_step_33335, h_step_44747, div_mul_div_comm, div_eq_iff (mul_ne_zero hCE hAB)]
    linear_combination (A ^ 2 * B ^ 2 * C ^ 2 * E ^ 2) * hα
  have hxy : (C ^ 2 + E ^ 2) ^ 2 = W * C ^ 2 * E ^ 2 := by
    rw [h2, h_step_33335, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hCE]; ring
  have hab : (A ^ 2 + B ^ 2) ^ 2 = W' * A ^ 2 * B ^ 2 := by
    rw [h1, h_step_44747, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hAB]; ring
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := AuxNs1864.aux_eq_lem_7541 (C ^ 2) (E ^ 2) W hxy
  obtain ⟨h_step_14288, h_step_19344⟩ := AuxNs1864.aux_eq_lem_7541 (A ^ 2) (B ^ 2) W' hab
  have aux_sym_4986 : (C ^ 2) ^ 4 = -(u (σ 2) : R) := by rw [← hC]; ring
  have aux_sym_8291 : (E ^ 2) ^ 4 = -(u (σ 3) : R) := by rw [← hE]; ring
  have aux_sym_10581 : (A ^ 2) ^ 4 = (u (σ 0) : R) := by rw [← hA]; ring
  have h_step_40029 : (B ^ 2) ^ 4 = (u (σ 1) : R) := by rw [← hB]; ring
  rw [aux_sym_4986, aux_sym_8291] at aux_sym_1323 aux_sym_1492
  rw [aux_sym_10581, h_step_40029] at h_step_14288 h_step_19344
  apply AuxNs1864.aux_sym_216 W W' (u (σ 0) + u (σ 1)) (u (σ 2) - u (σ 3)) (u (σ 0) - u (σ 1))
    (u (σ 2) * u (σ 3)) (u (σ 0) * u (σ 1)) hbe h_step_698
  · push_cast
    linear_combination aux_sym_1323 + ((u (σ 0) : R) + u (σ 1) - u (σ 2) - u (σ 3)) * h_step_2664
  · push_cast; linear_combination aux_sym_1492
  · push_cast; linear_combination h_step_14288
  · push_cast; linear_combination h_step_19344

end aux_sym_5167.aux_sym_6426.AuxNs3439
