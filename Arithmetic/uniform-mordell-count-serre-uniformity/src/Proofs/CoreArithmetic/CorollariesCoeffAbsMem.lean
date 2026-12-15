module
public import Proofs.CoreArithmetic.CorollariesDeriv94

@[expose] public section

namespace Corollaries

open Polynomial

private theorem coeff_abs_mem_of_supp_lem (Q : ℤ[X]) {S : Finset ℕ} (h : Q.support ⊆ S) :
    mvpolyPolySuppDef_70 Q = ∑ i ∈ S, (Q.coeff i).natAbs :=
  Finset.sum_subset h fun i _ hi => by simp [Polynomial.notMem_support_iff.mp hi]

private theorem coeff_le_lem_122 (Q : ℤ[X]) (i : ℕ) :
    (Q.coeff i).natAbs ≤ mvpolyPolySuppDef_70 Q := by
  by_cases hi : i ∈ Q.support
  · exact Finset.single_le_sum (f := fun i => (Q.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hi
  · simp [Polynomial.notMem_support_iff.mp hi]

private theorem artin_galois_le_of_mvpoly_poly_lem_70 (P Q : ℤ[X]) :
    mvpolyPolySuppDef_70 (P + Q) ≤ mvpolyPolySuppDef_70 P + mvpolyPolySuppDef_70 Q := by
  classical
  rw [coeff_abs_mem_of_supp_lem (P + Q) (Polynomial.support_add (p := P) (q := Q)),
    coeff_abs_mem_of_supp_lem P Finset.subset_union_left,
    coeff_abs_mem_of_supp_lem Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _

private theorem supp_eq_of_mvpoly_poly_lem_4 (P : ℤ[X]) : mvpolyPolySuppDef_70 (-P) = mvpolyPolySuppDef_70 P := by
  simp [mvpolyPolySuppDef_70]

private theorem sum_le_of_mvpoly_poly_lem_16 {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) :
    mvpolyPolySuppDef_70 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_70 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_70]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (artin_galois_le_of_mvpoly_poly_lem_70 _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_le_lem_164 (n : ℕ) (a : ℤ) (Q : ℤ[X]) (k : ℕ) :
    (monomial n a * Q).coeff k = if n ≤ k then a * Q.coeff (k - n) else 0 := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem supp_subset_lem_30 (n : ℕ) (a : ℤ) (Q : ℤ[X]) :
    (monomial n a * Q).support ⊆ Q.support.image (· + n) := by
  intro k hk
  rw [Polynomial.mem_support_iff, coeff_le_lem_164] at hk
  split_ifs at hk with h
  · refine Finset.mem_image.mpr ⟨k - n, ?_, by omega⟩
    rw [Polynomial.mem_support_iff]
    exact right_ne_zero_of_mul hk
  · exact absurd rfl hk

private theorem core_arithmetic_eq_lem_9470 (n : ℕ) (a : ℤ) (Q : ℤ[X]) :
    mvpolyPolySuppDef_70 (monomial n a * Q) = a.natAbs * mvpolyPolySuppDef_70 Q := by
  rw [coeff_abs_mem_of_supp_lem _ (supp_subset_lem_30 n a Q),
    Finset.sum_image (fun x _ y _ h => by simpa using h), mvpolyPolySuppDef_70, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_le_lem_164]
  simp [Int.natAbs_mul]

private theorem artin_galois_le_of_mvpoly_poly_lem_16 (P Q : ℤ[X]) :
    mvpolyPolySuppDef_70 (P * Q) ≤ mvpolyPolySuppDef_70 P * mvpolyPolySuppDef_70 Q := by
  conv_lhs => rw [P.as_sum_support, Finset.sum_mul]
  refine (sum_le_of_mvpoly_poly_lem_16 _ _).trans ?_
  rw [mvpolyPolySuppDef_70, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (core_arithmetic_eq_lem_9470 _ _ _).le

private def CoreArithmeticNs914 (H : ℕ) (e : ℤ) (B : ℚ) (P : ℚ[X]) : Prop :=
  ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ e) • P ∧ (mvpolyPolySuppDef_70 Q : ℚ) ≤ B

private theorem CoreArithmeticNs914.tensor_liouville_eq_lem_20 {H : ℕ} {e : ℤ} {B B' : ℚ} {P : ℚ[X]}
    (h : CoreArithmeticNs914 H e B P) (hB : B ≤ B') : CoreArithmeticNs914 H e B' P := by
  obtain ⟨Q, hQ, hb⟩ := h
  exact ⟨Q, hQ, hb.trans hB⟩

private theorem CoreArithmeticNs914.add {H : ℕ} {e : ℤ} {B B' : ℚ} {P P' : ℚ[X]}
    (h : CoreArithmeticNs914 H e B P) (h' : CoreArithmeticNs914 H e B' P') : CoreArithmeticNs914 H e (B + B') (P + P') := by
  obtain ⟨Q, hQ, hb⟩ := h
  obtain ⟨Q', hQ', hb'⟩ := h'
  refine ⟨Q + Q', by rw [Polynomial.map_add, hQ, hQ', smul_add], ?_⟩
  calc (mvpolyPolySuppDef_70 (Q + Q') : ℚ) ≤ (mvpolyPolySuppDef_70 Q + mvpolyPolySuppDef_70 Q' : ℕ) := by
        exact_mod_cast artin_galois_le_of_mvpoly_poly_lem_70 Q Q'
    _ ≤ B + B' := by push_cast; linarith

private theorem CoreArithmeticNs914.core_arithmetic_prop_lem_8 {H : ℕ} {e : ℤ} {ι : Type} (s : Finset ι) (B : ι → ℚ)
    (f : ι → ℚ[X]) (h : ∀ i ∈ s, CoreArithmeticNs914 H e (B i) (f i)) :
    CoreArithmeticNs914 H e (∑ i ∈ s, B i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp [mvpolyPolySuppDef_70]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem CoreArithmeticNs914.sum_mem_lem_8 {H : ℕ} {e : ℤ} {B : ℚ} {P : ℚ[X]} (c : ℤ)
    (h : CoreArithmeticNs914 H e B P) : CoreArithmeticNs914 H e (c.natAbs * B) (C (c : ℚ) * P) := by
  obtain ⟨Q, hQ, hb⟩ := h
  refine ⟨C c * Q, ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, Polynomial.map_C, mul_smul_comm]
    rfl
  · rw [← monomial_zero_left, core_arithmetic_eq_lem_9470]
    push_cast
    exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem CoreArithmeticNs914.shift {H : ℕ} (hH : 1 ≤ H) {e : ℤ} {B : ℚ} {P : ℚ[X]} (d : ℕ)
    (h : CoreArithmeticNs914 H e B P) : CoreArithmeticNs914 H (e + d) ((H : ℚ) ^ d * B) P := by
  obtain ⟨Q, hQ, hb⟩ := h
  have h_ne_zero_hyp_280 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨C ((H : ℤ) ^ d) * Q, ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, Polynomial.map_C, zpow_add₀ h_ne_zero_hyp_280, zpow_natCast, mul_comm,
      mul_smul]
    simp [Polynomial.smul_eq_C_mul, mul_comm, mul_left_comm, mul_assoc]
    ring
  · rw [← monomial_zero_left, core_arithmetic_eq_lem_9470]
    push_cast
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem CoreArithmeticNs914.mul {H : ℕ} (hH : 1 ≤ H) {e f : ℤ} {B B' : ℚ} {P P' : ℚ[X]}
    (h : CoreArithmeticNs914 H e B P) (h' : CoreArithmeticNs914 H f B' P') :
    CoreArithmeticNs914 H (e + f) (B * B') (P * P') := by
  obtain ⟨Q, hQ, hb⟩ := h
  obtain ⟨Q', hQ', hb'⟩ := h'
  have h_ne_zero_hyp_280 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨Q * Q', ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, hQ', smul_mul_smul_comm, zpow_add₀ h_ne_zero_hyp_280]
  · calc (mvpolyPolySuppDef_70 (Q * Q') : ℚ) ≤ (mvpolyPolySuppDef_70 Q * mvpolyPolySuppDef_70 Q' : ℕ) := by
          exact_mod_cast artin_galois_le_of_mvpoly_poly_lem_16 Q Q'
      _ ≤ B * B' := by
          push_cast
          exact mul_le_mul hb hb' (by positivity) ((Nat.cast_nonneg _).trans hb)


private theorem core_arithmetic_eq_lem_22212 (H : ℕ) : CoreArithmeticNs914 H 0 1 (1 : ℚ[X]) :=
  by
  refine ⟨1, by simp, ?_⟩
  rw [coeff_abs_mem_of_supp_lem 1 (S := {0}) fun i hi => Finset.mem_singleton.mpr
    (by simpa [Polynomial.mem_support_iff, Polynomial.coeff_one, eq_comm] using hi)]
  simp

private theorem CoreArithmeticNs914.core_arithmetic_prop_lem_68 {H : ℕ} (hH : 1 ≤ H) {e : ℤ} {B : ℚ} {P : ℚ[X]} (m : ℕ)
    (h : CoreArithmeticNs914 H e B (C ((H : ℚ) ^ m) * P)) : CoreArithmeticNs914 H (e + m) B P := by
  obtain ⟨Q, hQ, hb⟩ := h
  have h_ne_zero_hyp_280 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨Q, ?_, hb⟩
  rw [hQ, zpow_add₀ h_ne_zero_hyp_280, zpow_natCast, mul_smul, Polynomial.smul_eq_C_mul ((H : ℚ) ^ m)]

theorem core_arithmetic_le_lem_5922 : IsPolyLePred6 := by
  intro H hH
  have h_le_hyp_1782 : 1 ≤ H := by omega
  have h_ne_zero_hyp_280 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have h_le_hyp_4384 : (2 : ℚ) ≤ H := by exact_mod_cast hH
  have h_norm_lt_hyp_74 : (0 : ℚ) < H := by linarith
  have hz : ∀ a b : ℤ, (H : ℚ) ^ (a + b) = (H : ℚ) ^ a * (H : ℚ) ^ b := fun a b => zpow_add₀ h_ne_zero_hyp_280 a b
  have hzpos : ∀ a : ℤ, 0 < (H : ℚ) ^ a := fun a => zpow_pos h_norm_lt_hyp_74 a
  have hsq : ∀ e : ℤ, (H : ℚ) ^ (2 * (e + 1)) = (H : ℚ) ^ (2 * e) * ((H : ℚ) * H) := by
    intro e
    rw [mul_add, hz, mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, sq]
  have hmono : ∀ (e e' : ℤ) (P : ℚ[X]), e ≤ e' → IsPolyPolyExistsPred2 H e P → IsPolyPolyExistsPred2 H e' P := by
    intro e e' P hee h
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hee)
    have matrix_linear_eq_zero_lem_1192 : e' = e + d := by omega
    subst matrix_linear_eq_zero_lem_1192
    refine (CoreArithmeticNs914.shift h_le_hyp_1782 d h).tensor_liouville_eq_lem_20 ?_
    rw [mul_add, hz, show 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (hzpos _).le
  refine ⟨hmono, fun e => ⟨0, by simp, by simpa [mvpolyPolySuppDef_70] using (hzpos _).le⟩,
    ⟨Polynomial.X, by simp, by simp [mvpolyPolySuppDef_70]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro c hc
    have h := (((core_arithmetic_eq_lem_22212 H).sum_mem_lem_8 c).shift h_le_hyp_1782 1)
    simp only [mul_one, Nat.cast_one, zero_add] at h
    refine h.tensor_liouville_eq_lem_20 ?_
    have hc' : (c.natAbs : ℚ) ≤ H := by exact_mod_cast hc
    rw [pow_one, show (2 * (1 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    nlinarith
  ·
    intro e f P Q hP hQ
    refine (CoreArithmeticNs914.mul h_le_hyp_1782 hP hQ).tensor_liouville_eq_lem_20 ?_
    rw [mul_add, hz]
  ·
    intro e P Q hP hQ
    refine ((CoreArithmeticNs914.add hP hQ).shift h_le_hyp_1782 1).tensor_liouville_eq_lem_20 ?_
    rw [hsq, pow_one]
    have h2 : 0 ≤ ((H : ℚ) - 2) * H * (H : ℚ) ^ (2 * e) :=
      mul_nonneg (mul_nonneg (by linarith) h_norm_lt_hyp_74.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e P ⟨Q, hQ, hb⟩
    exact ⟨-Q, by rw [Polynomial.map_neg, hQ, smul_neg], by rw [supp_eq_of_mvpoly_poly_lem_4]; exact hb⟩
  ·
    intro e c P hc hP
    refine ((CoreArithmeticNs914.sum_mem_lem_8 c hP).shift h_le_hyp_1782 1).tensor_liouville_eq_lem_20 ?_
    have hc' : (c.natAbs : ℚ) ≤ H := by exact_mod_cast hc
    rw [hsq, pow_one]
    have h2 : 0 ≤ ((H : ℚ) - c.natAbs) * H * (H : ℚ) ^ (2 * e) :=
      mul_nonneg (mul_nonneg (by linarith) h_norm_lt_hyp_74.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e m L P h_le_hyp_4022 h_eq_hyp_5348 hP
    obtain ⟨k, hk⟩ := h_eq_hyp_5348
    have h := CoreArithmeticNs914.sum_mem_lem_8 k hP
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : C (k : ℚ) * (C (L : ℚ) * P) = C ((H : ℚ) ^ m) * P := by
      rw [← mul_assoc, ← C_mul]
      congr 2
      exact_mod_cast (by rw [hk]; ring : (k * L : ℤ) = (H : ℤ) ^ m)
    rw [matrix_linear_eq_of_mvpoly_poly_lem_444] at h
    refine (h.core_arithmetic_prop_lem_68 h_le_hyp_1782 m).tensor_liouville_eq_lem_20 ?_
    have artin_galois_eq_lem_8704 : k.natAbs ≤ H ^ m := by
      have h1 : ((H : ℤ) ^ m).natAbs = L.natAbs * k.natAbs := by rw [hk, Int.natAbs_mul]
      rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
      have : 1 ≤ L.natAbs := Int.natAbs_pos.mpr h_le_hyp_4022
      rw [h1]
      exact Nat.le_mul_of_pos_left _ this
    have hkm' : (k.natAbs : ℚ) ≤ (H : ℚ) ^ m := by exact_mod_cast artin_galois_eq_lem_8704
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
    · rw [Polynomial.X_pow_eq_monomial, core_arithmetic_eq_lem_9470] at hb
      simpa using hb
  ·
    intro A B w w' v M hM hA hB core_arithmetic_eq_lem_15176 k hk
    rw [PowerSeries.coeff_mul]
    have h_abs_hyp_36 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        CoreArithmeticNs914 H (v k) ((H : ℚ) ^ (2 * v k))
        (PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B) := by
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h := CoreArithmeticNs914.mul h_le_hyp_1782 (hA p.1 (by omega)) (hB p.2 (by omega))
      rw [← hz, ← mul_add] at h
      exact hmono _ _ _ (by rw [← hp]; exact core_arithmetic_eq_lem_15176 p.1 p.2 (by omega)) h
    have hs := (CoreArithmeticNs914.core_arithmetic_prop_lem_8 _ _ _ h_abs_hyp_36).shift h_le_hyp_1782 1
    refine hs.tensor_liouville_eq_lem_20 ?_
    rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, hsq, pow_one]
    have schemes_curves_mem_lem_272 : ((k + 1 : ℕ) : ℚ) ≤ H := by exact_mod_cast (by omega : k + 1 ≤ H)
    have h2 : 0 ≤ ((H : ℚ) - ((k + 1 : ℕ) : ℚ)) * H * (H : ℚ) ^ (2 * v k) :=
      mul_nonneg (mul_nonneg (by linarith) h_norm_lt_hyp_74.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e E P ⟨Q, hQ, hb⟩ heE
    refine ⟨C ((H : ℤ) ^ (E - e)) * Q, ?_, fun i => ?_⟩
    · rw [Polynomial.map_mul, hQ, Polynomial.map_C, zpow_natCast, mul_smul_comm, map_pow,
        map_natCast, ← Polynomial.smul_eq_C_mul, smul_smul, ← pow_add, Nat.add_sub_cancel' heE]
    · have hb' : mvpolyPolySuppDef_70 Q ≤ H ^ (2 * e) := by
        have : (H : ℚ) ^ (2 * (e : ℤ)) = ((H ^ (2 * e) : ℕ) : ℚ) := by
          rw [show 2 * (e : ℤ) = ((2 * e : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          push_cast
          ring
        rw [this] at hb
        exact_mod_cast hb
      calc (Polynomial.coeff (C ((H : ℤ) ^ (E - e)) * Q) i).natAbs
          ≤ mvpolyPolySuppDef_70 (C ((H : ℤ) ^ (E - e)) * Q) := coeff_le_lem_122 _ _
        _ = H ^ (E - e) * mvpolyPolySuppDef_70 Q := by
          rw [← monomial_zero_left, core_arithmetic_eq_lem_9470, Int.natAbs_pow, Int.natAbs_natCast]
        _ ≤ H ^ (E - e) * H ^ (2 * e) := Nat.mul_le_mul_left _ hb'
        _ = H ^ (E + e) := by rw [← pow_add]; congr 1; omega

end Corollaries
