module
public import Proofs.Weierstrass.WeierstrassDetPrime

namespace AuxNs3019

open WeierstrassCurve

private lemma of_prime_lem_130 (h_step_14704 : primeDef_98) {A B : ℤ}
    (hd : aux_sym_2112 A B ≠ 0) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {Q : auxDef_2138 A B}
    (hQ : ¬ auxDef_1959 p Q) (m : ℕ) : ¬ auxDef_1959 p (m • Q) := by
  have h0 : ¬ auxDef_1959 p (0 : auxDef_2138 A B) := fun h => h
  have hneg : ¬ auxDef_1959 p (-Q) := by
    simpa using h_step_14704 A B hd p hp h5 0 Q h0 hQ
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    rw [succ_nsmul, ← sub_neg_eq_add]
    exact h_step_14704 A B hd p hp h5 _ _ ih hneg

private lemma aux_lem_13286 (h_step_14704 : primeDef_98)
    (aux_sym_9303 : primeDef_88) (hL2 : primeDef_7) {A B : ℤ} (hd : aux_sym_2112 A B ≠ 0)
    (hr : aux_sym_1463 A B) {p : ℕ} (hp : p ∈ finsetDef_144 A B) (P : auxDef_2138 A B)
    (m : ℕ) : ¬ auxDef_1959 p (m • (58).factorial • P) := by
  simp only [finsetDef_144, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hdvd, -⟩, h5, h_step_1224⟩ := hp
  have h_step_53786 : (p : ℤ) ∣ aux_sym_2112 A B := Int.natCast_dvd.mpr hdvd
  by_cases hA : (p : ℤ) ∣ A
  · have h12 := hL2 A B hd p hpp h5 h_step_53786 hA (hr p hpp) P
    obtain ⟨c, hc⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have he : m • (58).factorial • P = (m * c) • (12 • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact of_prime_lem_130 h_step_14704 hd hpp h5 h12 _
  · have hmul := aux_sym_9303 A B hd p hpp h5 h_step_53786 hA P
    obtain ⟨c, hc⟩ : (padicValInt p (aux_sym_2112 A B) + 2).factorial ∣ (58).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have he : m • (58).factorial • P =
        (m * c) • ((padicValInt p (aux_sym_2112 A B) + 2).factorial • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact of_prime_lem_130 h_step_14704 hd hpp h5 hmul _

private lemma aux_le_lem_9236 (c : ℕ) :
    (160 * c + 2) * (160 * c + 2) ≤ 4 ^ (160 * c + 1) := by
  have h := Nat.lt_two_pow_self (n := 160 * c + 1)
  have h4 : (4 : ℕ) ^ (160 * c + 1) = 2 ^ (160 * c + 1) * 2 ^ (160 * c + 1) := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  exact Nat.mul_le_mul h h

private lemma aux_le_lem_9869 (c : ℕ) :
    160 * c * (160 * c + 2) + 2 ≤ (160 * c + 2) * (160 * c + 2) := by
  nlinarith

private lemma aux_le_lem_1659 {N c j J aux_sym_8737 aux_sym_2554 S : ℝ} (hN : 160 * c * j + 2 ≤ N) (hc : 0 ≤ c)
    (hj : 0 ≤ j) (aux_sym_5952 : 0 ≤ J) (hCf : aux_sym_2554 ≤ c) (h_step_42243 : J / 20 - aux_sym_8737 ≤ S)
    (h_step_16363 : N * (N - 1) / 2 * S ≤ aux_sym_2554 * (4 * N) * j * J) : J ≤ 20 * N * |aux_sym_8737| := by
  have hcj : 0 ≤ c * j := mul_nonneg hc hj
  have hN1 : 1 ≤ N - 1 := by nlinarith
  have ha : 0 ≤ N * (N - 1) / 2 := by nlinarith
  have h_step_7190 : 0 < N := by linarith
  have h1 : N * (N - 1) / 2 * (J / 20 - aux_sym_8737) ≤ c * (4 * N) * j * J := by
    calc N * (N - 1) / 2 * (J / 20 - aux_sym_8737) ≤ N * (N - 1) / 2 * S :=
          mul_le_mul_of_nonneg_left h_step_42243 ha
      _ ≤ aux_sym_2554 * (4 * N) * j * J := h_step_16363
      _ ≤ c * (4 * N) * j * J := by
        have : 0 ≤ (4 * N) * j * J := by positivity
        nlinarith
  have h2 : (N - 1) / 2 * (J / 20 - aux_sym_8737) ≤ c * 4 * j * J := by
    have : N * ((N - 1) / 2 * (J / 20 - aux_sym_8737)) ≤ N * (c * 4 * j * J) := by nlinarith
    exact le_of_mul_le_mul_left this h_step_7190
  have hCs : (N - 1) / 2 * aux_sym_8737 ≤ (N - 1) / 2 * |aux_sym_8737| :=
    mul_le_mul_of_nonneg_left (le_abs_self aux_sym_8737) (by linarith)
  have h_step_20931 : 0 ≤ c * j * J := mul_nonneg hcj aux_sym_5952
  have h3 : J / 40 ≤ (N - 1) / 2 * |aux_sym_8737| := by nlinarith
  nlinarith [abs_nonneg aux_sym_8737]

private lemma aux_eq_lem_2700 : auxDef_10102 = 160 * aux_sym_8617 + 2 := rfl

private lemma aux_lem_18402 (K : ℕ) :
    (aux_sym_7948 K : ℝ) =
      20 * ((4 ^ (auxDef_10102 - 1) : ℕ) : ℝ) * (aux_sym_10097 K : ℝ) := by
  rw [aux_sym_7948]
  generalize auxDef_10102 - 1 = m
  push_cast
  ring

private lemma aux_le_lem_6339 {K : ℕ} (aux_sym_5944 : auxDef_12938)
    (h_step_20398 : primeLogFinsetDef_9 aux_sym_8617) (h_step_14704 : primeDef_98) (aux_sym_9303 : primeDef_88)
    (hL2 : primeDef_7) (h_step_44589 : logSumDef_22 (aux_sym_10097 K)) {A B : ℤ}
    (hd : aux_sym_2112 A B ≠ 0) (hr : aux_sym_1463 A B)
    (aux_sym_5952 : (aux_sym_7948 K : ℝ) < logDef_64 A B) {P : auxDef_2138 A B}
    (hP : IsOfFinAddOrder P) :
    addOrderOf P ≤ (58).factorial * (2 * 4 ^ auxDef_10102) := by
  have hJ' := aux_lem_18402 K
  set c : ℕ := aux_sym_8617 with h_step_12036
  set j : ℕ := auxDef_10102 with h_step_9722
  have hjc : j = 160 * c + 2 := aux_eq_lem_2700
  set n : ℕ := 4 ^ (j - 1) with h_step_51294
  have hj1 : j - 1 = 160 * c + 1 := by omega
  have hnj : j * j ≤ n := by rw [h_step_51294, hj1, hjc]; exact aux_le_lem_9236 c
  set Q : auxDef_2138 A B := (58).factorial • P with h_step_15839
  have hQ : IsOfFinAddOrder Q := hP.nsmul
  have h_step_21006 : 0 < addOrderOf Q := hQ.addOrderOf_pos
  have h_step_23192 : addOrderOf Q ≤ 2 * 4 ^ j := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    let e := Fintype.equivFin (Fin j → Fin 4)
    have hcard : Fintype.card (Fin j → Fin 4) = 4 ^ j := by simp
    have hidx : ∀ b, (e b : ℕ) + 1 ≤ 4 ^ j := fun b => by
      have := (e b).isLt
      omega
    let aux_sym_8060 : (Fin j → Fin 4) → auxDef_2138 A B := fun b => ((e b : ℕ) + 1) • Q
    have aux_sym_8036 : ∀ b, aux_sym_8060 b ≠ 0 := fun b =>
      nsmul_ne_zero_of_lt_addOrderOf (by omega) (by have := hidx b; omega)
    have hinj : Function.Injective (fun b => (aux_sym_8060 b).xRep) := by
      intro b b' hxy
      rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxy with h | h
      · have h' : (e b : ℕ) + 1 = (e b' : ℕ) + 1 :=
          nsmul_injOn_Iio_addOrderOf (by have := hidx b; simp only [Set.mem_Iio]; omega)
            (by have := hidx b'; simp only [Set.mem_Iio]; omega) h
        exact e.injective (Fin.ext (by omega))
      · have h0 : ((e b : ℕ) + 1 + ((e b' : ℕ) + 1)) • Q = 0 := by
          rw [add_nsmul]
          exact eq_neg_iff_add_eq_zero.mp h
        have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
        have := hidx b
        have := hidx b'
        omega
    have hT : ∀ p ∈ finsetDef_144 A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ aux_sym_2112 A B ∧
        ∀ b (i : ℕ), ¬ auxDef_1959 p ((2 ^ i) • aux_sym_8060 b) := by
      intro p hp
      have hp' := hp
      simp only [finsetDef_144, Finset.mem_filter, Nat.mem_primeFactors] at hp'
      refine ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1, fun b i => ?_⟩
      have he : (2 ^ i) • aux_sym_8060 b = (2 ^ i * ((e b : ℕ) + 1)) • (58).factorial • P := by
        simp only [aux_sym_8060, h_step_15839, smul_smul]
        rw [mul_assoc]
      rw [he]
      exact aux_lem_13286 h_step_14704 aux_sym_9303 hL2 hd hr hp P _
    have h_step_16363 := h_step_20398 A B hd j (by omega) aux_sym_8060 aux_sym_8036 hinj (finsetDef_144 A B) hT
    have aux_sym_6647 : ∑ b, filterDef_7 (aux_sym_8060 b) = 0 :=
      Finset.sum_eq_zero fun b _ => (aux_sym_5944 A B hd (aux_sym_8060 b)).2 hQ.nsmul
    rw [aux_sym_6647, mul_zero, zero_add] at h_step_16363
    have h4 : (4 : ℝ) ^ j = 4 * (n : ℝ) := by
      rw [h_step_51294]
      push_cast
      rw [← pow_succ', show j - 1 + 1 = j by omega]
    have h_step_6129 : (4 : ℝ) ^ (j - 1) = (n : ℝ) := by rw [h_step_51294]; push_cast; rfl
    rw [h4, h_step_6129] at h_step_16363
    have h_step_45970 : 160 * c * j + 2 ≤ n := by
      have := aux_le_lem_9869 c
      rw [← hjc] at this
      exact le_trans this hnj
    have aux_sym_3331 : 160 * (c : ℝ) * (j : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h_step_45970
    have h_step_35628 : 0 ≤ logDef_64 A B :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    have aux_sym_2965 := aux_le_lem_1659 aux_sym_3331 (Nat.cast_nonneg c) (Nat.cast_nonneg j) h_step_35628 le_rfl
      (h_step_44589 A B hd hr) h_step_16363
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at aux_sym_2965
    linarith
  have hdvd : addOrderOf P ∣ (58).factorial * addOrderOf Q := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [mul_comm, ← smul_smul, ← h_step_15839, addOrderOf_nsmul_eq_zero]
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) h_step_21006) hdvd).trans
    (Nat.mul_le_mul_left _ h_step_23192)

private lemma aux_le_lem_3240 (aux_sym_5944 : auxDef_12938)
    (h_step_38974 : auxDef_6322 auxDef_349) (h_step_22293 : finsetCardDef_45) {A B : ℤ}
    (hd : aux_sym_2112 A B ≠ 0) {H : ℕ} (aux_sym_5952 : logDef_64 A B ≤ H) {P : auxDef_2138 A B}
    (hP : IsOfFinAddOrder P) : addOrderOf P ≤ auxDef_1353 (auxDef_349 * H) := by
  set s : Finset (auxDef_2138 A B) := (Finset.range (addOrderOf P)).image (fun k => k • P)
    with h_step_18713
  have hcard : s.card = addOrderOf P := by
    rw [h_step_18713, Finset.card_image_of_injOn, Finset.card_range]
    intro k hk k' hk' h_step_3248
    exact nsmul_injOn_Iio_addOrderOf (by simpa using hk) (by simpa using hk') h_step_3248
  have h_step_13691 : ∀ Q ∈ s, Q.naiveHeight ≤ ((auxDef_349 * H : ℕ) : ℝ) := by
    intro Q hQ
    rw [h_step_18713, Finset.mem_image] at hQ
    obtain ⟨k, -, rfl⟩ := hQ
    have h0 : filterDef_7 (k • P) = 0 := (aux_sym_5944 A B hd (k • P)).2 hP.nsmul
    have hc := h_step_38974 A B hd (k • P)
    rw [h0, zero_sub, abs_neg] at hc
    have h_step_21241 : (auxDef_349 : ℝ) = 8 := by norm_num [auxDef_349]
    rw [h_step_21241] at hc
    rw [Nat.cast_mul, h_step_21241]
    have := le_abs_self (k • P).naiveHeight
    nlinarith
  rw [← hcard]
  exact h_step_22293 A B hd _ s h_step_13691

public theorem aux_lem_21606 : auxDef_11761 := by
  intro K aux_sym_5944 h_step_38974 h_step_20398 h_step_14704 aux_sym_9303 hL2 h_step_44589 h_step_22293 A B hd hr P hP
  rw [auxDef_7240]
  by_cases aux_sym_5952 : logDef_64 A B ≤ (aux_sym_7948 K : ℝ)
  · exact (aux_le_lem_3240 aux_sym_5944 h_step_38974 h_step_22293 hd aux_sym_5952 hP).trans (le_max_right _ _)
  · exact (aux_le_lem_6339 aux_sym_5944 h_step_20398 h_step_14704 aux_sym_9303 hL2 h_step_44589 hd hr (not_le.mp aux_sym_5952) hP).trans
      (le_max_left _ _)

end AuxNs3019
