module
public import Proofs.Polynomial.PolyPowerSeriesCoeff2

@[expose] public section

namespace AuxNs3019

open Polynomial

private theorem coeff_sum_eq_of_poly_lem_19 (Q : ℤ[X]) {S : Finset ℕ} (h : Q.support ⊆ S) :
    coeffSumDef_12 Q = ∑ i ∈ S, (Q.coeff i).natAbs :=
  Finset.sum_subset h fun i _ hi => by simp [Polynomial.notMem_support_iff.mp hi]

private theorem coeff_le_of_poly_lem_26 (Q : ℤ[X]) (i : ℕ) :
    (Q.coeff i).natAbs ≤ coeffSumDef_12 Q := by
  by_cases hi : i ∈ Q.support
  · exact Finset.single_le_sum (f := fun i => (Q.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hi
  · simp [Polynomial.notMem_support_iff.mp hi]

private theorem aux_le_lem_8735 (P Q : ℤ[X]) :
    coeffSumDef_12 (P + Q) ≤ coeffSumDef_12 P + coeffSumDef_12 Q := by
  classical
  rw [coeff_sum_eq_of_poly_lem_19 (P + Q) (Polynomial.support_add (p := P) (q := Q)),
    coeff_sum_eq_of_poly_lem_19 P Finset.subset_union_left,
    coeff_sum_eq_of_poly_lem_19 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _

private theorem aux_eq_lem_10424 (P : ℤ[X]) : coeffSumDef_12 (-P) = coeffSumDef_12 P := by
  simp [coeffSumDef_12]

private theorem sum_le_of_finset_lem_21 {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) :
    coeffSumDef_12 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSumDef_12 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffSumDef_12]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (aux_le_lem_8735 _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_le_of_poly_lem_41 (n : ℕ) (a : ℤ) (Q : ℤ[X]) (k : ℕ) :
    (monomial n a * Q).coeff k = if n ≤ k then a * Q.coeff (k - n) else 0 := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem subset_of_poly_lem_2 (n : ℕ) (a : ℤ) (Q : ℤ[X]) :
    (monomial n a * Q).support ⊆ Q.support.image (· + n) := by
  intro k hk
  rw [Polynomial.mem_support_iff, coeff_le_of_poly_lem_41] at hk
  split_ifs at hk with h
  · refine Finset.mem_image.mpr ⟨k - n, ?_, by omega⟩
    rw [Polynomial.mem_support_iff]
    exact right_ne_zero_of_mul hk
  · exact absurd rfl hk

private theorem eq_of_poly_lem_99 (n : ℕ) (a : ℤ) (Q : ℤ[X]) :
    coeffSumDef_12 (monomial n a * Q) = a.natAbs * coeffSumDef_12 Q := by
  rw [coeff_sum_eq_of_poly_lem_19 _ (subset_of_poly_lem_2 n a Q),
    Finset.sum_image (fun x _ y _ h => by simpa using h), coeffSumDef_12, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_le_of_poly_lem_41]
  simp [Int.natAbs_mul]

private theorem aux_le_lem_3909 (P Q : ℤ[X]) :
    coeffSumDef_12 (P * Q) ≤ coeffSumDef_12 P * coeffSumDef_12 Q := by
  conv_lhs => rw [P.as_sum_support, Finset.sum_mul]
  refine (sum_le_of_finset_lem_21 _ _).trans ?_
  rw [coeffSumDef_12, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (eq_of_poly_lem_99 _ _ _).le

private def AuxNs1679 (H : ℕ) (e : ℤ) (B : ℚ) (P : ℚ[X]) : Prop :=
  ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ e) • P ∧ (coeffSumDef_12 Q : ℚ) ≤ B

private theorem AuxNs1679.aux_lem_560 {H : ℕ} {e : ℤ} {B B' : ℚ} {P : ℚ[X]}
    (h : AuxNs1679 H e B P) (hB : B ≤ B') : AuxNs1679 H e B' P := by
  obtain ⟨Q, hQ, hb⟩ := h
  exact ⟨Q, hQ, hb.trans hB⟩

private theorem AuxNs1679.add {H : ℕ} {e : ℤ} {B B' : ℚ} {P P' : ℚ[X]}
    (h : AuxNs1679 H e B P) (h' : AuxNs1679 H e B' P') : AuxNs1679 H e (B + B') (P + P') := by
  obtain ⟨Q, hQ, hb⟩ := h
  obtain ⟨Q', hQ', hb'⟩ := h'
  refine ⟨Q + Q', by rw [Polynomial.map_add, hQ, hQ', smul_add], ?_⟩
  calc (coeffSumDef_12 (Q + Q') : ℚ) ≤ (coeffSumDef_12 Q + coeffSumDef_12 Q' : ℕ) := by
        exact_mod_cast aux_le_lem_8735 Q Q'
    _ ≤ B + B' := by push_cast; linarith

private theorem AuxNs1679.aux_sym_39 {H : ℕ} {e : ℤ} {ι : Type} (s : Finset ι) (B : ι → ℚ)
    (f : ι → ℚ[X]) (h : ∀ i ∈ s, AuxNs1679 H e (B i) (f i)) :
    AuxNs1679 H e (∑ i ∈ s, B i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp [coeffSumDef_12]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem AuxNs1679.aux_lem_188 {H : ℕ} {e : ℤ} {B : ℚ} {P : ℚ[X]} (c : ℤ)
    (h : AuxNs1679 H e B P) : AuxNs1679 H e (c.natAbs * B) (C (c : ℚ) * P) := by
  obtain ⟨Q, hQ, hb⟩ := h
  refine ⟨C c * Q, ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, Polynomial.map_C, mul_smul_comm]
    rfl
  · rw [← monomial_zero_left, eq_of_poly_lem_99]
    push_cast
    exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem AuxNs1679.shift {H : ℕ} (hH : 1 ≤ H) {e : ℤ} {B : ℚ} {P : ℚ[X]} (d : ℕ)
    (h : AuxNs1679 H e B P) : AuxNs1679 H (e + d) ((H : ℚ) ^ d * B) P := by
  obtain ⟨Q, hQ, hb⟩ := h
  have h_step_8519 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨C ((H : ℤ) ^ d) * Q, ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, Polynomial.map_C, zpow_add₀ h_step_8519, zpow_natCast, mul_comm,
      mul_smul]
    simp [Polynomial.smul_eq_C_mul, mul_comm, mul_left_comm]
    ring
  · rw [← monomial_zero_left, eq_of_poly_lem_99]
    push_cast
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem AuxNs1679.mul {H : ℕ} (hH : 1 ≤ H) {e f : ℤ} {B B' : ℚ} {P P' : ℚ[X]}
    (h : AuxNs1679 H e B P) (h' : AuxNs1679 H f B' P') :
    AuxNs1679 H (e + f) (B * B') (P * P') := by
  obtain ⟨Q, hQ, hb⟩ := h
  obtain ⟨Q', hQ', hb'⟩ := h'
  have h_step_8519 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨Q * Q', ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, hQ', smul_mul_smul_comm, zpow_add₀ h_step_8519]
  · calc (coeffSumDef_12 (Q * Q') : ℚ) ≤ (coeffSumDef_12 Q * coeffSumDef_12 Q' : ℕ) := by
          exact_mod_cast aux_le_lem_3909 Q Q'
      _ ≤ B * B' := by
          push_cast
          exact mul_le_mul hb hb' (by positivity) ((Nat.cast_nonneg _).trans hb)


private theorem poly_lem_147 (H : ℕ) : AuxNs1679 H 0 1 (1 : ℚ[X]) :=
  by
  refine ⟨1, by simp, ?_⟩
  rw [coeff_sum_eq_of_poly_lem_19 1 (S := {0}) fun i hi => Finset.mem_singleton.mpr
    (by simpa [Polynomial.mem_support_iff, Polynomial.coeff_one, eq_comm] using hi)]
  simp

private theorem AuxNs1679.of_poly_lem_9 {H : ℕ} (hH : 1 ≤ H) {e : ℤ} {B : ℚ} {P : ℚ[X]} (m : ℕ)
    (h : AuxNs1679 H e B (C ((H : ℚ) ^ m) * P)) : AuxNs1679 H (e + m) B P := by
  obtain ⟨Q, hQ, hb⟩ := h
  have h_step_8519 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨Q, ?_, hb⟩
  rw [hQ, zpow_add₀ h_step_8519, zpow_natCast, mul_smul, Polynomial.smul_eq_C_mul ((H : ℚ) ^ m)]

theorem aux_lem_28984 : polyPowerSeriesCoeffDef_2 := by
  intro H hH
  have h_step_6656 : 1 ≤ H := by omega
  have h_step_8519 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have h_step_16007 : (2 : ℚ) ≤ H := by exact_mod_cast hH
  have h_step_41758 : (0 : ℚ) < H := by linarith
  have hz : ∀ a b : ℤ, (H : ℚ) ^ (a + b) = (H : ℚ) ^ a * (H : ℚ) ^ b := fun a b => zpow_add₀ h_step_8519 a b
  have hzpos : ∀ a : ℤ, 0 < (H : ℚ) ^ a := fun a => zpow_pos h_step_41758 a
  have hsq : ∀ e : ℤ, (H : ℚ) ^ (2 * (e + 1)) = (H : ℚ) ^ (2 * e) * ((H : ℚ) * H) := by
    intro e
    rw [mul_add, hz, mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, sq]
  have hmono : ∀ (e e' : ℤ) (P : ℚ[X]), e ≤ e' → polyDef_191 H e P → polyDef_191 H e' P := by
    intro e e' P hee h
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hee)
    have aux_sym_7719 : e' = e + d := by omega
    subst aux_sym_7719
    refine (AuxNs1679.shift h_step_6656 d h).aux_lem_560 ?_
    rw [mul_add, hz, show 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (hzpos _).le
  refine ⟨hmono, fun e => ⟨0, by simp, by simpa [coeffSumDef_12] using (hzpos _).le⟩,
    ⟨Polynomial.X, by simp, by simp [coeffSumDef_12]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro c hc
    have h := (((poly_lem_147 H).aux_lem_188 c).shift h_step_6656 1)
    simp only [mul_one, Nat.cast_one, zero_add] at h
    refine h.aux_lem_560 ?_
    have hc' : (c.natAbs : ℚ) ≤ H := by exact_mod_cast hc
    rw [pow_one, show (2 * (1 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    nlinarith
  ·
    intro e f P Q hP hQ
    refine (AuxNs1679.mul h_step_6656 hP hQ).aux_lem_560 ?_
    rw [mul_add, hz]
  ·
    intro e P Q hP hQ
    refine ((AuxNs1679.add hP hQ).shift h_step_6656 1).aux_lem_560 ?_
    rw [hsq, pow_one]
    have h2 : 0 ≤ ((H : ℚ) - 2) * H * (H : ℚ) ^ (2 * e) :=
      mul_nonneg (mul_nonneg (by linarith) h_step_41758.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e P ⟨Q, hQ, hb⟩
    exact ⟨-Q, by rw [Polynomial.map_neg, hQ, smul_neg], by rw [aux_eq_lem_10424]; exact hb⟩
  ·
    intro e c P hc hP
    refine ((AuxNs1679.aux_lem_188 c hP).shift h_step_6656 1).aux_lem_560 ?_
    have hc' : (c.natAbs : ℚ) ≤ H := by exact_mod_cast hc
    rw [hsq, pow_one]
    have h2 : 0 ≤ ((H : ℚ) - c.natAbs) * H * (H : ℚ) ^ (2 * e) :=
      mul_nonneg (mul_nonneg (by linarith) h_step_41758.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e m L P h_step_14704 h_step_30822 hP
    obtain ⟨k, hk⟩ := h_step_30822
    have h := AuxNs1679.aux_lem_188 k hP
    have aux_sym_8159 : C (k : ℚ) * (C (L : ℚ) * P) = C ((H : ℚ) ^ m) * P := by
      rw [← mul_assoc, ← C_mul]
      congr 2
      exact_mod_cast (by rw [hk]; ring : (k * L : ℤ) = (H : ℤ) ^ m)
    rw [aux_sym_8159] at h
    refine (h.of_poly_lem_9 h_step_6656 m).aux_lem_560 ?_
    have aux_sym_9143 : k.natAbs ≤ H ^ m := by
      have h1 : ((H : ℤ) ^ m).natAbs = L.natAbs * k.natAbs := by rw [hk, Int.natAbs_mul]
      rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
      have : 1 ≤ L.natAbs := Int.natAbs_pos.mpr h_step_14704
      rw [h1]
      exact Nat.le_mul_of_pos_left _ this
    have hkm' : (k.natAbs : ℚ) ≤ (H : ℚ) ^ m := by exact_mod_cast aux_sym_9143
    rw [mul_add, hz, show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have : (H : ℚ) ^ m ≤ (H : ℚ) ^ (2 * m) := pow_le_pow_right₀ (by linarith) (by omega)
    have hp := hzpos (2 * e)
    nlinarith
  ·
    intro e P ⟨Q, hQ, hb⟩
    have hdvd : (Polynomial.X : ℤ[X]) ^ 3 ∣ Q := by
      refine Polynomial.X_pow_dvd_iff.mpr fun d hd => ?_
      have h := congrArg (fun R => Polynomial.coeff R d) hQ
      simpa [coeff_X_pow_mul', show ¬ 3 ≤ d by omega] using h
    obtain ⟨Q', rfl⟩ := hdvd
    refine ⟨Q', ?_, ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 3 (Polynomial.X_ne_zero : (Polynomial.X : ℚ[X]) ≠ 0))
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at hQ
      rw [hQ, mul_smul_comm]
    · rw [Polynomial.X_pow_eq_monomial, eq_of_poly_lem_99] at hb
      simpa using hb
  ·
    intro A B w w' v M hM hA hB aux_sym_6589 k hk
    rw [PowerSeries.coeff_mul]
    have h_step_12338 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        AuxNs1679 H (v k) ((H : ℚ) ^ (2 * v k))
        (PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B) := by
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h := AuxNs1679.mul h_step_6656 (hA p.1 (by omega)) (hB p.2 (by omega))
      rw [← hz, ← mul_add] at h
      exact hmono _ _ _ (by rw [← hp]; exact aux_sym_6589 p.1 p.2 (by omega)) h
    have hs := (AuxNs1679.aux_sym_39 _ _ _ h_step_12338).shift h_step_6656 1
    refine hs.aux_lem_560 ?_
    rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, hsq, pow_one]
    have aux_sym_6640 : ((k + 1 : ℕ) : ℚ) ≤ H := by exact_mod_cast (by omega : k + 1 ≤ H)
    have h2 : 0 ≤ ((H : ℚ) - ((k + 1 : ℕ) : ℚ)) * H * (H : ℚ) ^ (2 * v k) :=
      mul_nonneg (mul_nonneg (by linarith) h_step_41758.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e E P ⟨Q, hQ, hb⟩ heE
    refine ⟨C ((H : ℤ) ^ (E - e)) * Q, ?_, fun i => ?_⟩
    · rw [Polynomial.map_mul, hQ, Polynomial.map_C, zpow_natCast, mul_smul_comm, map_pow,
        map_natCast, ← Polynomial.smul_eq_C_mul, smul_smul, ← pow_add, Nat.add_sub_cancel' heE]
    · have hb' : coeffSumDef_12 Q ≤ H ^ (2 * e) := by
        have : (H : ℚ) ^ (2 * (e : ℤ)) = ((H ^ (2 * e) : ℕ) : ℚ) := by
          rw [show 2 * (e : ℤ) = ((2 * e : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          push_cast
          ring
        rw [this] at hb
        exact_mod_cast hb
      calc (Polynomial.coeff (C ((H : ℤ) ^ (E - e)) * Q) i).natAbs
          ≤ coeffSumDef_12 (C ((H : ℤ) ^ (E - e)) * Q) := coeff_le_of_poly_lem_26 _ _
        _ = H ^ (E - e) * coeffSumDef_12 Q := by
          rw [← monomial_zero_left, eq_of_poly_lem_99, Int.natAbs_pow, Int.natAbs_natCast]
        _ ≤ H ^ (E - e) * H ^ (2 * e) := Nat.mul_le_mul_left _ hb'
        _ = H ^ (E + e) := by rw [← pow_add]; congr 1; omega

end AuxNs3019
