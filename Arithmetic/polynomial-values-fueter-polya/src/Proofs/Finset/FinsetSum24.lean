module
public import Proofs.Finset.FinsetSum25

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518

namespace AuxNs5513

def aux_sym_5842 {ι : Type*} (k : ℕ) (a : ℝ) (aux_sym_8085 aux_sym_1409 : Finset ι) (c : ι → ℝ) (p d : ι → ℕ) (s t : ℝ) : ℝ :=
  a * s ^ 2 * t ^ k + ∑ i ∈ aux_sym_8085, c i * t ^ d i + ∑ i ∈ aux_sym_1409, c i * s ^ p i * t ^ d i

theorem aux_le_lem_1310 {σ Y : ℝ} (hσ : 0 < σ) (hY : 1 ≤ Y) (h_step_53145 : σ ≤ Y) {k p j : ℕ} (hp : 1 ≤ p)
    (hpj : p + j ≤ k + 1) (aux_sym_8036 : ¬ (p = 1 ∧ j = k)) :
    Y * ((2 * σ) ^ p * Y ^ j) ≤ 2 ^ p * (σ * (1 + σ)) * Y ^ k := by
  have h_step_13760 : 0 ≤ Y ^ k := by positivity
  rcases Nat.lt_or_ge p 2 with h | h
  · obtain rfl : p = 1 := by omega
    have hj : j + 1 ≤ k := by omega
    have h1 : Y ^ (j + 1) ≤ Y ^ k := pow_le_pow_right₀ hY hj
    calc Y * ((2 * σ) ^ 1 * Y ^ j) = 2 * σ * Y ^ (j + 1) := by ring
      _ ≤ 2 * σ * Y ^ k := by gcongr
      _ ≤ 2 ^ 1 * (σ * (1 + σ)) * Y ^ k := by
        have h3 : 0 ≤ σ ^ 2 * Y ^ k := by positivity
        nlinarith [h3]
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have hj : q + j + 1 ≤ k := by omega
    have h1 : σ ^ q ≤ Y ^ q := pow_le_pow_left₀ hσ.le h_step_53145 q
    have h2 : Y ^ (q + j + 1) ≤ Y ^ k := pow_le_pow_right₀ hY hj
    calc Y * ((2 * σ) ^ (q + 2) * Y ^ j) = 2 ^ (q + 2) * σ ^ 2 * (σ ^ q * Y ^ (j + 1)) := by ring
      _ ≤ 2 ^ (q + 2) * σ ^ 2 * (Y ^ q * Y ^ (j + 1)) := by gcongr
      _ = 2 ^ (q + 2) * σ ^ 2 * Y ^ (q + j + 1) := by ring
      _ ≤ 2 ^ (q + 2) * σ ^ 2 * Y ^ k := by gcongr
      _ ≤ 2 ^ (q + 2) * (σ * (1 + σ)) * Y ^ k := by gcongr; nlinarith

theorem aux_sym_216 {ι : Type*} (k : ℕ) (a : ℝ) (ha : a ≠ 0) (aux_sym_8085 aux_sym_1409 : Finset ι) (c : ι → ℝ) (p d : ι → ℕ)
    (hSA : ∀ i ∈ aux_sym_8085, c i ≠ 0) (hinj : Set.InjOn d aux_sym_8085)
    (hSR : ∀ i ∈ aux_sym_1409, 1 ≤ p i ∧ p i + d i ≤ k + 1 ∧ ¬ (p i = 1 ∧ d i = k)) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B σ G : ℝ) (s t : Fin 2 → ℝ), C ≤ B → C ≤ σ * B → σ ≤ B →
      G ≤ σ ^ 2 * B ^ k → 0 < s 0 * s 1 → 0 < t 0 * t 1 → (∀ i, σ ≤ |s i| ∧ |s i| ≤ 2 * σ ∧
        e * B ≤ |t i| ∧ e * |t i| ≤ B ∧ |aux_sym_5842 k a aux_sym_8085 aux_sym_1409 c p d (s i) (t i)| ≤ G) →
      |s 0 - s 1| ≤ C * (G / (σ * B ^ k) + |t 0 - t 1| * σ / B) := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = e ^ 2 := ⟨_, rfl⟩
  have h_step_22640 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨aux_sym_8795, aux_sym_9778, hA⟩ := sum_le_of_finset_lem_111 aux_sym_8085 c d h_step_22640 hSA hinj
  obtain ⟨aux_sym_8323, h_step_11496⟩ : ∃ x : ℝ, x = ∑ i ∈ aux_sym_1409, |c i| * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨h_step_34593, hKP⟩ : ∃ x : ℝ, x = ∑ i ∈ aux_sym_1409, |c i| * p i * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨h_step_30871, h_step_23481⟩ : ∃ x : ℝ, x = ∑ i ∈ aux_sym_1409, |c i| * d i * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨h_step_44178, h_step_31141⟩ : ∃ x : ℝ, x = 4 * k * |a| + max aux_sym_8795 0 * (1 + 4 * |a| + aux_sym_8323) + h_step_30871 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ x : ℝ, x = |a| * ρ ^ k := ⟨_, rfl⟩
  have ha0 : 0 < |a| := abs_pos.mpr ha
  have h_step_14704 : 0 < L := by rw [hL]; positivity
  have h_step_56007 : 0 ≤ aux_sym_8323 := by rw [h_step_11496]; exact Finset.sum_nonneg fun i _ => by positivity
  have h_step_30521 : 0 ≤ h_step_34593 := by rw [hKP]; exact Finset.sum_nonneg fun i _ => by positivity
  have h_step_1026 : 0 ≤ h_step_30871 := by rw [h_step_23481]; exact Finset.sum_nonneg fun i _ => by positivity
  have h_step_18047 : 0 ≤ max aux_sym_8795 0 := le_max_right _ _
  have h_step_44501 : 0 ≤ h_step_44178 := by rw [h_step_31141]; positivity
  have aux_sym_2439 : 0 ≤ (h_step_34593 + 2 + h_step_44178) / L := by positivity
  refine ⟨2 + |aux_sym_9778| + (h_step_34593 + 2 + h_step_44178) / L, by linarith [abs_nonneg aux_sym_9778], ?_⟩
  intro B σ G s t hB h_step_31218 hσ hG hs _ht h_step_31441
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = 2 + |aux_sym_9778| + (h_step_34593 + 2 + h_step_44178) / L := ⟨_, rfl⟩
  rw [← hC] at hB h_step_31218 ⊢
  have aux_sym_7773 : h_step_34593 + 2 + h_step_44178 ≤ C * L := by
    have h1 : (h_step_34593 + 2 + h_step_44178) / L * L = h_step_34593 + 2 + h_step_44178 := div_mul_cancel₀ _ h_step_14704.ne'
    have h2 : 0 ≤ (2 + |aux_sym_9778|) * L := by positivity
    rw [hC, add_mul, h1]; linarith
  have aux_sym_2752 : 2 ≤ C := by rw [hC]; linarith [abs_nonneg aux_sym_9778]
  have h_step_20556 : aux_sym_9778 ≤ C := by rw [hC]; linarith [le_abs_self aux_sym_9778]
  obtain ⟨h_step_3922, h_step_49107, h_step_12917, h_step_11802, aux_sym_10642⟩ := h_step_31441 0
  obtain ⟨h_step_48669, h_step_36286, h_step_4052, h_step_11952, hv1⟩ := h_step_31441 1
  have hB0 : 0 < B := by linarith
  have h_step_41279 : 0 < σ := by
    by_contra hn
    rw [not_lt] at hn
    linarith [mul_le_mul_of_nonneg_right hn hB0.le]
  have he1 : e ≤ 1 := by
    have h1 : e * (e * B) ≤ B := le_trans (mul_le_mul_of_nonneg_left h_step_12917 he.le) h_step_11802
    by_contra hn
    rw [not_le] at hn
    have h3 : 1 < e * e := one_lt_mul_of_lt_of_le hn hn.le
    have h4 : B < (e * e) * B := lt_mul_of_one_lt_left hB0 h3
    rw [mul_assoc] at h4
    linarith
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = B / e := ⟨_, rfl⟩
  have aux_sym_2192 : B ≤ Y := by rw [hY, le_div_iff₀ he]; exact mul_le_of_le_one_right hB0.le he1
  have h_step_33655 : 0 < Y := by linarith
  have h_step_40752 : 1 ≤ Y := by linarith
  have h_step_53145 : σ ≤ Y := by linarith
  have htY : ∀ i, |t i| ≤ Y := fun i => by
    rw [hY, le_div_iff₀ he]; linarith [(h_step_31441 i).2.2.2.1]
  have h_step_34778 : ∀ i, ρ * Y ≤ |t i| := fun i => by
    have h1 : ρ * Y = e * B := by rw [hρ, hY]; field_simp
    rw [h1]; exact (h_step_31441 i).2.2.1
  have h_step_51719 : C ≤ σ * Y := le_trans h_step_31218 (mul_le_mul_of_nonneg_left aux_sym_2192 h_step_41279.le)
  have h_step_16762 : C ≤ Y := le_trans hB aux_sym_2192
  have h_step_50724 : 1 + σ ≤ σ * Y := by
    have h2 : σ * 2 ≤ σ * Y := mul_le_mul_of_nonneg_left (by linarith) h_step_41279.le
    linarith
  have h_step_25757 : (1 + σ) * C ≤ 2 * (σ * Y) := by
    have h2 : σ * C ≤ σ * Y := mul_le_mul_of_nonneg_left h_step_16762 h_step_41279.le
    have h3 : (1 + σ) * C = C + σ * C := by ring
    linarith
  have h_step_41509 : 0 ≤ G := le_trans (abs_nonneg _) aux_sym_10642
  have h_step_52789 : G ≤ σ ^ 2 * Y ^ k :=
    le_trans hG (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0.le aux_sym_2192 k) (by positivity))
  have hw1 : ∀ i ∈ aux_sym_1409, Y * ((2 * σ) ^ p i * Y ^ d i) ≤ 2 ^ p i * (σ * (1 + σ)) * Y ^ k :=
    fun i hi => aux_le_lem_1310 h_step_41279 h_step_40752 h_step_53145 (hSR i hi).1 (hSR i hi).2.1 (hSR i hi).2.2
  have aux_sym_5848 : ∀ i ∈ aux_sym_1409, (2 * σ) ^ p i * Y ^ d i ≤ 2 ^ p i * σ ^ 2 * Y ^ k := fun i hi => by
    have h3 : 2 ^ p i * (σ * (1 + σ)) * Y ^ k ≤ Y * (2 ^ p i * σ ^ 2 * Y ^ k) := by
      have h4 : 0 ≤ (2 : ℝ) ^ p i * σ * Y ^ k := by positivity
      calc 2 ^ p i * (σ * (1 + σ)) * Y ^ k = (2 ^ p i * σ * Y ^ k) * (1 + σ) := by ring
        _ ≤ (2 ^ p i * σ * Y ^ k) * (σ * Y) := mul_le_mul_of_nonneg_left h_step_50724 h4
        _ = Y * (2 ^ p i * σ ^ 2 * Y ^ k) := by ring
    exact le_of_mul_le_mul_left (le_trans (hw1 i hi) h3) h_step_33655
  have aux_sym_2720 : ∀ i, ∀ n : ℕ, |s i| ^ n ≤ (2 * σ) ^ n := fun i n =>
    pow_le_pow_left₀ (abs_nonneg _) (h_step_31441 i).2.1 n
  have htp : ∀ i, ∀ n : ℕ, |t i| ^ n ≤ Y ^ n := fun i n => pow_le_pow_left₀ (abs_nonneg _) (htY i) n
  obtain ⟨aux_sym_2937, hPR⟩ : ∃ x : ℝ, x = ∑ i ∈ aux_sym_1409, c i * finsetSumDef_110 (s 0) (s 1) (p i) * t 0 ^ d i := ⟨_, rfl⟩
  obtain ⟨aux_sym_3342, h_step_31429⟩ : ∃ x : ℝ, x = ∑ i ∈ aux_sym_8085, c i * finsetSumDef_110 (t 0) (t 1) (d i) := ⟨_, rfl⟩
  obtain ⟨aux_sym_447, hQR⟩ : ∃ x : ℝ, x = ∑ i ∈ aux_sym_1409, c i * s 1 ^ p i * finsetSumDef_110 (t 0) (t 1) (d i) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = a * (s 0 + s 1) * t 0 ^ k + aux_sym_2937 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = a * s 1 ^ 2 * finsetSumDef_110 (t 0) (t 1) k + aux_sym_3342 + aux_sym_447 := ⟨_, rfl⟩
  have aux_sym_8526 : aux_sym_5842 k a aux_sym_8085 aux_sym_1409 c p d (s 0) (t 0) - aux_sym_5842 k a aux_sym_8085 aux_sym_1409 c p d (s 1) (t 1) =
      (s 0 - s 1) * P + (t 0 - t 1) * Q := by
    have eA : ∑ i ∈ aux_sym_8085, c i * t 0 ^ d i - ∑ i ∈ aux_sym_8085, c i * t 1 ^ d i = (t 0 - t 1) * aux_sym_3342 := by
      rw [← Finset.sum_sub_distrib, h_step_31429, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (c i) * aux_eq_lem_9695 (t 0) (t 1) (d i)
    have aux_sym_3783 : ∑ i ∈ aux_sym_1409, c i * s 0 ^ p i * t 0 ^ d i - ∑ i ∈ aux_sym_1409, c i * s 1 ^ p i * t 1 ^ d i =
        (s 0 - s 1) * aux_sym_2937 + (t 0 - t 1) * aux_sym_447 := by
      rw [← Finset.sum_sub_distrib, hPR, hQR, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (c i * t 0 ^ d i) * aux_eq_lem_9695 (s 0) (s 1) (p i) +
        (c i * s 1 ^ p i) * aux_eq_lem_9695 (t 0) (t 1) (d i)
    have aux_sym_8077 := aux_eq_lem_9695 (t 0) (t 1) k
    simp only [aux_sym_5842]
    rw [hP, hQ]
    linear_combination eA + aux_sym_3783 + (a * s 1 ^ 2) * aux_sym_8077
  have h_step_50769 : 2 * σ * Y * |aux_sym_2937| ≤ h_step_34593 * (σ * (1 + σ)) * Y ^ k := by
    have h1 : 2 * σ * Y * |aux_sym_2937| ≤
        ∑ i ∈ aux_sym_1409, 2 * σ * Y * (|c i| * |finsetSumDef_110 (s 0) (s 1) (p i)| * |t 0| ^ d i) := by
      rw [← Finset.mul_sum, hPR]
      refine mul_le_mul_of_nonneg_left
        (le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)) (by positivity)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_mul, abs_pow]
    refine le_trans h1 ?_
    rw [hKP, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hq := aux_le_lem_1432 (h_step_31441 0).2.1 (h_step_31441 1).2.1 (p i)
    calc 2 * σ * Y * (|c i| * |finsetSumDef_110 (s 0) (s 1) (p i)| * |t 0| ^ d i)
        = |c i| * ((2 * σ) * |finsetSumDef_110 (s 0) (s 1) (p i)|) * (Y * |t 0| ^ d i) := by ring
      _ ≤ |c i| * (p i * (2 * σ) ^ p i) * (Y * Y ^ d i) := by
          gcongr
          exact htY 0
      _ = |c i| * p i * (Y * ((2 * σ) ^ p i * Y ^ d i)) := by ring
      _ ≤ |c i| * p i * (2 ^ p i * (σ * (1 + σ)) * Y ^ k) :=
          mul_le_mul_of_nonneg_left (hw1 i hi) (by positivity)
      _ = |c i| * p i * 2 ^ p i * (σ * (1 + σ)) * Y ^ k := by ring
  have h_step_23759 : |aux_sym_2937| ≤ L * σ * Y ^ k := by
    have hpos : 0 < 2 * σ * Y := by positivity
    have h_step_13760 : 0 ≤ Y ^ k := by positivity
    have h1 : 2 * σ * Y * (C * |aux_sym_2937|) ≤ 2 * σ * Y * (h_step_34593 * σ * Y ^ k) := by
      calc 2 * σ * Y * (C * |aux_sym_2937|) = C * (2 * σ * Y * |aux_sym_2937|) := by ring
        _ ≤ C * (h_step_34593 * (σ * (1 + σ)) * Y ^ k) := by gcongr
        _ = (h_step_34593 * σ * Y ^ k) * ((1 + σ) * C) := by ring
        _ ≤ (h_step_34593 * σ * Y ^ k) * (2 * (σ * Y)) := by gcongr
        _ = 2 * σ * Y * (h_step_34593 * σ * Y ^ k) := by ring
    have h2 : C * |aux_sym_2937| ≤ h_step_34593 * σ * Y ^ k := le_of_mul_le_mul_left h1 hpos
    have h3 : h_step_34593 * σ * Y ^ k ≤ (C * L) * σ * Y ^ k := by gcongr; linarith
    have h4 : C * |aux_sym_2937| ≤ C * (L * σ * Y ^ k) := by linarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  have hsub : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have hsum : |s 0 + s 1| = |s 0| + |s 1| := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos (by linarith)]
    · rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg (by linarith)]; ring
  have h_step_7688 : 2 * (L * σ * Y ^ k) ≤ |a * (s 0 + s 1) * t 0 ^ k| := by
    rw [abs_mul, abs_mul, abs_pow, hsum, hL]
    have h1 : (ρ * Y) ^ k ≤ |t 0| ^ k := pow_le_pow_left₀ (by positivity) (h_step_34778 0) k
    have h2 : 2 * σ ≤ |s 0| + |s 1| := by linarith
    calc 2 * (|a| * ρ ^ k * σ * Y ^ k) = |a| * (2 * σ) * (ρ * Y) ^ k := by ring
      _ ≤ |a| * (|s 0| + |s 1|) * |t 0| ^ k := by gcongr
  have hPb : L * σ * Y ^ k ≤ |P| := by
    have h1 := abs_add_le P (-aux_sym_2937)
    rw [abs_neg, show P + -aux_sym_2937 = a * (s 0 + s 1) * t 0 ^ k by rw [hP]; ring] at h1
    linarith
  have hA1 : |∑ i ∈ aux_sym_8085, c i * t 1 ^ d i| ≤ (1 + 4 * |a| + aux_sym_8323) * (σ ^ 2 * Y ^ k) := by
    have hR1 : |∑ i ∈ aux_sym_1409, c i * s 1 ^ p i * t 1 ^ d i| ≤ aux_sym_8323 * (σ ^ 2 * Y ^ k) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [h_step_11496, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |c i| * |s 1| ^ p i * |t 1| ^ d i ≤ |c i| * ((2 * σ) ^ p i * Y ^ d i) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (aux_sym_2720 1 (p i)) (htp 1 (d i)) (by positivity)
              (by positivity)) (abs_nonneg _)
        _ ≤ |c i| * (2 ^ p i * σ ^ 2 * Y ^ k) := mul_le_mul_of_nonneg_left (aux_sym_5848 i hi) (abs_nonneg _)
        _ = |c i| * 2 ^ p i * (σ ^ 2 * Y ^ k) := by ring
    have hM1 : |a * s 1 ^ 2 * t 1 ^ k| ≤ 4 * |a| * (σ ^ 2 * Y ^ k) := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |a| * |s 1| ^ 2 * |t 1| ^ k ≤ |a| * (2 * σ) ^ 2 * Y ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left (aux_sym_2720 1 2) (abs_nonneg _)) (htp 1 k)
              (by positivity) (by positivity)
        _ = 4 * |a| * (σ ^ 2 * Y ^ k) := by ring
    have e1 : ∑ i ∈ aux_sym_8085, c i * t 1 ^ d i =
        aux_sym_5842 k a aux_sym_8085 aux_sym_1409 c p d (s 1) (t 1) - a * s 1 ^ 2 * t 1 ^ k -
        ∑ i ∈ aux_sym_1409, c i * s 1 ^ p i * t 1 ^ d i := by
      simp only [aux_sym_5842]; ring
    rw [e1]
    have h4 := hsub (aux_sym_5842 k a aux_sym_8085 aux_sym_1409 c p d (s 1) (t 1) - a * s 1 ^ 2 * t 1 ^ k)
      (∑ i ∈ aux_sym_1409, c i * s 1 ^ p i * t 1 ^ d i)
    have h5 := hsub (aux_sym_5842 k a aux_sym_8085 aux_sym_1409 c p d (s 1) (t 1)) (a * s 1 ^ 2 * t 1 ^ k)
    linarith
  have hQb : Y * |Q| ≤ h_step_44178 * (σ ^ 2 * Y ^ k) := by
    have aux_sym_1386 : Y * |a * s 1 ^ 2 * finsetSumDef_110 (t 0) (t 1) k| ≤ 4 * k * |a| * (σ ^ 2 * Y ^ k) := by
      rw [abs_mul, abs_mul, abs_pow]
      have hq := aux_le_lem_1432 (htY 0) (htY 1) k
      calc Y * (|a| * |s 1| ^ 2 * |finsetSumDef_110 (t 0) (t 1) k|)
          = |a| * |s 1| ^ 2 * (Y * |finsetSumDef_110 (t 0) (t 1) k|) := by ring
        _ ≤ |a| * (2 * σ) ^ 2 * (k * Y ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (aux_sym_2720 1 2) (abs_nonneg _)) hq (by positivity)
              (by positivity)
        _ = 4 * k * |a| * (σ ^ 2 * Y ^ k) := by ring
    have aux_sym_5010 : Y * |aux_sym_3342| ≤ max aux_sym_8795 0 * ((1 + 4 * |a| + aux_sym_8323) * (σ ^ 2 * Y ^ k)) := by
      have h1 := hA Y (t 0) (t 1) (by linarith) (htY 0) (htY 1) (h_step_34778 1)
      rw [← h_step_31429] at h1
      calc Y * |aux_sym_3342| ≤ aux_sym_8795 * |∑ i ∈ aux_sym_8085, c i * t 1 ^ d i| := h1
        _ ≤ max aux_sym_8795 0 * |∑ i ∈ aux_sym_8085, c i * t 1 ^ d i| :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ ≤ max aux_sym_8795 0 * ((1 + 4 * |a| + aux_sym_8323) * (σ ^ 2 * Y ^ k)) := mul_le_mul_of_nonneg_left hA1 h_step_18047
    have hq3 : Y * |aux_sym_447| ≤ h_step_30871 * (σ ^ 2 * Y ^ k) := by
      rw [hQR, h_step_23481, Finset.sum_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h_step_33655.le) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_pow]
      have hq := aux_le_lem_1432 (htY 0) (htY 1) (d i)
      calc Y * (|c i| * |s 1| ^ p i * |finsetSumDef_110 (t 0) (t 1) (d i)|)
          = |c i| * |s 1| ^ p i * (Y * |finsetSumDef_110 (t 0) (t 1) (d i)|) := by ring
        _ ≤ |c i| * (2 * σ) ^ p i * (d i * Y ^ d i) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (aux_sym_2720 1 (p i)) (abs_nonneg _)) hq (by positivity)
              (by positivity)
        _ = |c i| * d i * ((2 * σ) ^ p i * Y ^ d i) := by ring
        _ ≤ |c i| * d i * (2 ^ p i * σ ^ 2 * Y ^ k) :=
            mul_le_mul_of_nonneg_left (aux_sym_5848 i hi) (by positivity)
        _ = |c i| * d i * 2 ^ p i * (σ ^ 2 * Y ^ k) := by ring
    have h4 : |Q| ≤ |a * s 1 ^ 2 * finsetSumDef_110 (t 0) (t 1) k| + |aux_sym_3342| + |aux_sym_447| := by
      rw [hQ]
      linarith [abs_add_le (a * s 1 ^ 2 * finsetSumDef_110 (t 0) (t 1) k) aux_sym_3342,
        abs_add_le (a * s 1 ^ 2 * finsetSumDef_110 (t 0) (t 1) k + aux_sym_3342) aux_sym_447]
    have h5 := mul_le_mul_of_nonneg_left h4 h_step_33655.le
    rw [h_step_31141]
    linarith
  have h_step_10082 : |s 0 - s 1| * |P| ≤ 2 * G + |t 0 - t 1| * |Q| := by
    have h1 : (s 0 - s 1) * P =
        (aux_sym_5842 k a aux_sym_8085 aux_sym_1409 c p d (s 0) (t 0) - aux_sym_5842 k a aux_sym_8085 aux_sym_1409 c p d (s 1) (t 1)) -
        (t 0 - t 1) * Q := by rw [aux_sym_8526]; ring
    rw [← abs_mul, h1]
    have h2 := hsub (aux_sym_5842 k a aux_sym_8085 aux_sym_1409 c p d (s 0) (t 0) - aux_sym_5842 k a aux_sym_8085 aux_sym_1409 c p d (s 1) (t 1))
      ((t 0 - t 1) * Q)
    have h3 := hsub (aux_sym_5842 k a aux_sym_8085 aux_sym_1409 c p d (s 0) (t 0)) (aux_sym_5842 k a aux_sym_8085 aux_sym_1409 c p d (s 1) (t 1))
    rw [abs_mul] at h2
    linarith
  have h_step_37835 : |s 0 - s 1| * (L * σ * Y ^ (k + 1)) ≤
      2 * G * Y + h_step_44178 * |t 0 - t 1| * (σ ^ 2 * Y ^ k) := by
    have h1 : |s 0 - s 1| * (L * σ * Y ^ k) ≤ |s 0 - s 1| * |P| :=
      mul_le_mul_of_nonneg_left hPb (abs_nonneg _)
    have h2 : |t 0 - t 1| * (Y * |Q|) ≤ |t 0 - t 1| * (h_step_44178 * (σ ^ 2 * Y ^ k)) :=
      mul_le_mul_of_nonneg_left hQb (abs_nonneg _)
    have h3 : |s 0 - s 1| * (L * σ * Y ^ (k + 1)) = Y * (|s 0 - s 1| * (L * σ * Y ^ k)) := by ring
    have h4 := mul_le_mul_of_nonneg_left (le_trans h1 h_step_10082) h_step_33655.le
    rw [h3]
    linarith
  have hW : |s 0 - s 1| ≤ C * (G / (σ * Y ^ k) + |t 0 - t 1| * σ / Y) := by
    have hpos : 0 < L * σ * Y ^ (k + 1) := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    have e1 : C * (G / (σ * Y ^ k) + |t 0 - t 1| * σ / Y) * (L * σ * Y ^ (k + 1)) =
        (C * L) * (G * Y + |t 0 - t 1| * (σ ^ 2 * Y ^ k)) := by
      have h_step_11397 := h_step_41279.ne'
      have h_step_29079 := h_step_33655.ne'
      field_simp
      ring
    rw [e1]
    have h1 : 0 ≤ G * Y := by positivity
    have h2 : 0 ≤ |t 0 - t 1| * (σ ^ 2 * Y ^ k) := by positivity
    have h3 : 2 * (G * Y) ≤ (C * L) * (G * Y) := mul_le_mul_of_nonneg_right (by linarith) h1
    have h4 : h_step_44178 * (|t 0 - t 1| * (σ ^ 2 * Y ^ k)) ≤ (C * L) * (|t 0 - t 1| * (σ ^ 2 * Y ^ k)) :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    linarith
  refine le_trans hW (mul_le_mul_of_nonneg_left ?_ (by linarith))
  gcongr

end AuxNs5513

end aux_sym_5167.AuxNs288.AuxNs4518
