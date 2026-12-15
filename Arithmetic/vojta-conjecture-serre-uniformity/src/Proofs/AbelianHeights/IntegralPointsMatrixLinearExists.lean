import Proofs.PolynomialRings.IntegralPointsArtinGaloisStruct12
import Proofs.WittSubspace.FFinrankLe244
import Proofs.WittSubspace.FAuxFinPlaceIdeal
import Proofs.WittSubspace.FDiscrAbsLe
import Proofs.PolynomialRings.PolynomialRingsNs2298PolynomialRingsEq

noncomputable section
namespace Arithmetic2.IntegralPoints
open NumberField Module IsDedekindDomain

namespace CoreArithmeticNs2822
variable {F : Type} [Field F] [NumberField F]

def IsMatrixLinearExistsPred462 (v : HeightOneSpectrum (𝓞 F)) (t : F) : ℕ := (WithZero.log (v.valuation F t)).toNat

theorem val_le_of_prime_spectrum_lem_2 (v : HeightOneSpectrum (𝓞 F)) (t : F) :
    v.valuation F t ≤ WithZero.exp ((IsMatrixLinearExistsPred462 v t : ℕ) : ℤ) :=
  WithZero.le_exp_of_log_le (Int.self_le_toNat _)

theorem ideal_mem_of_prime_spectrum_val_lem_2 {v : HeightOneSpectrum (𝓞 F)} {t : F} (ht : t ≠ 0) {y : 𝓞 F}
    (hy : v.valuation F (t * y) ≤ 1) : y ∈ v.asIdeal ^ IsMatrixLinearExistsPred462 v t := by
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
  have h0 : v.valuation F t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  have matrix_linear_eq_lem_5150 : v.valuation F t = WithZero.exp (WithZero.log (v.valuation F t)) := (WithZero.exp_log h0).symm
  rw [map_mul, matrix_linear_eq_lem_5150] at hy
  unfold IsMatrixLinearExistsPred462
  generalize WithZero.log (v.valuation F t) = k at hy
  rcases le_or_gt k 0 with core_arithmetic_exists_lem_758 | core_arithmetic_exists_lem_758
  · rw [Int.toNat_of_nonpos core_arithmetic_exists_lem_758]
    simpa using HeightOneSpectrum.valuation_le_one (K := F) v y
  · rw [Int.toNat_of_nonneg core_arithmetic_exists_lem_758.le]
    calc v.valuation F (y : F) = WithZero.exp (-k) * (WithZero.exp k * v.valuation F (y : F)) := by
          rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
      _ ≤ WithZero.exp (-k) * 1 := mul_le_mul' le_rfl hy
      _ = _ := mul_one _

theorem abelian_heights_eq_of_prime_spectrum_ideal_lem_4 {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} (hm : 1 ≤ m)
    (hS : ∀ v ∉ S, v.valuation F t ≤ 1) {y : 𝓞 F}
    (hy : y ∈ ∏ v ∈ S, v.asIdeal ^ ((IsMatrixLinearExistsPred462 v t + m - 1) / m)) :
    ∃ x : 𝓞 F, (x : F) = t * (y : F) ^ m := by
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F (t * (y : F) ^ m)
    fun v => by
      rw [map_mul, map_pow]
      by_cases core_arithmetic_eq_lem_15176 : v ∈ S
      · have hle : (∏ v ∈ S, v.asIdeal ^ ((IsMatrixLinearExistsPred462 v t + m - 1) / m)) ≤
            v.asIdeal ^ ((IsMatrixLinearExistsPred462 v t + m - 1) / m) :=
          Ideal.prod_le_inf.trans (Finset.inf_le (f := fun v => v.asIdeal ^ ((IsMatrixLinearExistsPred462 v t + m - 1) / m)) core_arithmetic_eq_lem_15176)
        have hyv : y ∈ v.asIdeal ^ ((IsMatrixLinearExistsPred462 v t + m - 1) / m) := hle hy
        have zmodDef_48 := (HeightOneSpectrum.intValuation_le_pow_iff_mem v y _).2 hyv
        rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)] at zmodDef_48
        have hq := Nat.div_add_mod (IsMatrixLinearExistsPred462 v t + m - 1) m
        have hr := Nat.mod_lt (IsMatrixLinearExistsPred462 v t + m - 1) (by omega : 0 < m)
        have hle : (IsMatrixLinearExistsPred462 v t : ℤ) ≤ (m : ℤ) * (((IsMatrixLinearExistsPred462 v t + m - 1) / m : ℕ) : ℤ) := by
          have : IsMatrixLinearExistsPred462 v t ≤ m * ((IsMatrixLinearExistsPred462 v t + m - 1) / m) := by omega
          exact_mod_cast this
        calc v.valuation F t * v.valuation F (y : F) ^ m
            ≤ WithZero.exp ((IsMatrixLinearExistsPred462 v t : ℕ) : ℤ) *
                WithZero.exp (-(((IsMatrixLinearExistsPred462 v t + m - 1) / m : ℕ) : ℤ)) ^ m :=
              mul_le_mul' (val_le_of_prime_spectrum_lem_2 v t) (pow_le_pow_left' zmodDef_48 m)
          _ = WithZero.exp ((IsMatrixLinearExistsPred462 v t : ℤ) - m * (((IsMatrixLinearExistsPred462 v t + m - 1) / m : ℕ) : ℤ)) := by
              rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]; congr 1; ring
          _ ≤ 1 := by rw [WithZero.exp_le_one_iff]; linarith
      · calc v.valuation F t * v.valuation F (y : F) ^ m ≤ 1 * 1 ^ m :=
              mul_le_mul' (hS v core_arithmetic_eq_lem_15176) (pow_le_pow_left' (HeightOneSpectrum.valuation_le_one (K := F) v y) m)
          _ = 1 := by rw [one_pow, one_mul]
  exact ⟨x, hx⟩

theorem inf_place_ideal_norm_le_of_prime_spectrum_lem (S : Finset (HeightOneSpectrum (𝓞 F))) {t : F} (ht : t ≠ 0) :
    ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ IsMatrixLinearExistsPred462 v t : ℕ) : ℝ) ≤
      Real.exp (finrank ℚ F * AbcStatement.ht t - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t))) := by
  obtain ⟨a', c', h_step_hyp_58960, log_height_le_lem_26⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero h_step_hyp_58960
  have h_step_hyp_42360 : (a' : F) / (c' : F) = t := log_height_le_lem_26
  have h_ne_zero_hyp_82 : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have core_arithmetic_prop_lem_2528 : (a' : F) = t * c' := by rw [← h_step_hyp_42360]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (Ideal.dvd_iff_le).2 hle
  have h_ideal_hyp_86 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_ideal_ne_zero_hyp : J ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at matrix_eq_zero_lem_168; exact h_ideal_hyp_86 matrix_eq_zero_lem_168
  have h_finrank_ne_zero_hyp_2 : Ideal.span {a', c'} ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at matrix_eq_zero_lem_168; exact h_ideal_hyp_86 matrix_eq_zero_lem_168
  have key : (S.inf fun v => v.asIdeal ^ IsMatrixLinearExistsPred462 v t) = ∏ v ∈ S, v.asIdeal ^ IsMatrixLinearExistsPred462 v t :=
    HeightOneSpectrum.inf_pow_eq_prod S (fun v => IsMatrixLinearExistsPred462 v t) (fun v => v) (fun _ _ _ _ h => h)
  have h_le_hyp_12792 : J ≤ ∏ v ∈ S, v.asIdeal ^ IsMatrixLinearExistsPred462 v t := by
    rw [← key]
    refine Finset.le_inf fun v _ y hy => ideal_mem_of_prime_spectrum_val_lem_2 ht ?_
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [matrix_eq_zero_lem_168]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast congrArg (fun r : 𝓞 F => (r : F)) hz
    have hzt : t * (y : F) = z := by
      apply mul_right_cancel₀ h_ne_zero_hyp_82; rw [hz', core_arithmetic_prop_lem_2528]; ring
    rw [hzt]; exact HeightOneSpectrum.valuation_le_one (K := F) v z
  have h_ideal_norm_ideal_ne_zero_hyp_2 : Ideal.absNorm J ≠ 0 := fun h => h_ideal_ne_zero_hyp (Ideal.absNorm_eq_zero_iff.1 h)
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le h_le_hyp_12792
  rw [map_prod] at hdvd
  simp only [map_pow] at hdvd
  have hle' : ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ IsMatrixLinearExistsPred462 v t : ℕ) : ℝ) ≤ Ideal.absNorm J := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h_ideal_norm_ideal_ne_zero_hyp_2) hdvd
  refine hle'.trans (le_of_eq ?_)
  have h_ideal_norm_ideal_lt_hyp_10 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h_ideal_norm_ideal_ne_zero_hyp_2
  have h_ideal_norm_ideal_lt_hyp_18 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => h_finrank_ne_zero_hyp_2 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hnorm : Arithmetic2.F.logNorm c' =
      Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [matrix_eq_zero_lem_168, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold Arithmetic2.F.logNorm
    rw [← Real.log_mul h_ideal_norm_ideal_lt_hyp_18.ne' h_ideal_norm_ideal_lt_hyp_10.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  have val_fld_1424 := Arithmetic2.F.finrank_lt_lem_66 F a' c' hc0
  rw [h_step_hyp_42360, hnorm] at val_fld_1424
  rw [← Real.exp_log h_ideal_norm_ideal_lt_hyp_10]; congr 1; linarith

theorem ideal_norm_ideal_le_of_prime_spectrum_lem_58 (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F) (m : ℕ) :
    Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ ((IsMatrixLinearExistsPred462 v t + m - 1) / m)) ^ m ≤
      (∏ v ∈ S, Ideal.absNorm v.asIdeal ^ IsMatrixLinearExistsPred462 v t) * (∏ v ∈ S, Ideal.absNorm v.asIdeal) ^ m := by
  rw [map_prod, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun v _ => ?_
  have hN : 0 < Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  rw [map_pow, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hN (by have := Nat.div_mul_le_self (IsMatrixLinearExistsPred462 v t + m - 1) m; omega)

theorem inf_place_log_prop_of_finrank_sum_lem {y : 𝓞 F} (hy : y ≠ 0) :
    Arithmetic2.F.logNorm y = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) := by
  have polynomial_rings_eq_lem_5492 : (y : F) ≠ 0 := by exact_mod_cast hy
  unfold Arithmetic2.F.logNorm
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  have h3 : |((Algebra.norm ℤ y : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (y : F) ^ w.mult := by
    rw [h1, ← h2]; push_cast; rfl
  rw [h3, Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.2 polynomial_rings_eq_lem_5492) _).ne')]
  exact Finset.sum_congr rfl fun w _ => Real.log_pow _ _

theorem abelian_heights_le_lem_6 {d m : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    2 * m * d ≤ (10 * m * d) ^ 3 ∧ 2 * m * ((d + 2) ^ 2 + 2 * d + 4) ≤ (10 * m * d) ^ 3 ∧
      2 * m * ((d + 2) ^ 2 + 1) ≤ (10 * m * d) ^ 3 := by
  have prop_fld_212 : m ≤ m ^ 3 := by simpa using pow_le_pow_right₀ hm (show 1 ≤ 3 by norm_num)
  have h_poly_hyp_102 : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ hd (by norm_num)
  have h_finrank_le_hyp_74 : m * d ^ 2 ≤ m ^ 3 * d ^ 3 := mul_le_mul prop_fld_212 h_poly_hyp_102 (by positivity) (by positivity)
  have h1 : (d + 2) ^ 2 + 2 * d + 4 ≤ 15 * d ^ 2 := by nlinarith
  have h2 : 2 * m * ((d + 2) ^ 2 + 2 * d + 4) ≤ 30 * (m * d ^ 2) := by nlinarith
  have h3 : (10 * m * d) ^ 3 = 1000 * (m ^ 3 * d ^ 3) := by ring
  have h4 : d ≤ d ^ 2 := by simpa using pow_le_pow_right₀ hd (show 1 ≤ 2 by norm_num)
  refine ⟨?_, by nlinarith, by nlinarith⟩
  nlinarith


theorem mvpoly_poly_ne_zero_lem_8 {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} {Y : ℝ} (matrix_linear_exists_lem_1318 : t ≠ 0)
    (hm : 1 ≤ m) (hS : ∀ v ∉ S, v.valuation F t ≤ 1)
    (hY : 1 + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ Y) :
    ∃ x u : 𝓞 F, u ≠ 0 ∧ (x : F) = t * (u : F) ^ m ∧
      ∀ w : InfinitePlace F, w ((u : F) ^ m) ≤ Real.exp (AbcStatement.ht t + 2 * m * Y - Real.log (max 1 (w t))) := by
  have h_le_hyp_13298 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_lt_hyp_344 : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := h_lt_hyp_344.ne'
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h_le_hyp_11494 : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  obtain ⟨σ, h_step_hyp_62168⟩ : ∃ σ, ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) = σ := ⟨_, rfl⟩
  rw [h_step_hyp_62168] at h_le_hyp_11494 hY
  have h_le_hyp_15032 : Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F = 1 + Real.log |(discr F : ℝ)| := rfl
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = (finrank ℚ F : ℝ) * a := fun a => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hfin := inf_place_ideal_norm_le_of_prime_spectrum_lem S matrix_linear_exists_lem_1318
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hfin
  obtain ⟨L, hL⟩ : ∃ L, AbcStatement.ht t + 2 * m * Y = L := ⟨_, rfl⟩
  have h_step_hyp_38658 : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v h0 =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  obtain ⟨b, h_step_hyp_54758⟩ : ∃ b : Ideal (𝓞 F), ∏ v ∈ S, v.asIdeal ^ ((IsMatrixLinearExistsPred462 v t + m - 1) / m) = b := ⟨_, rfl⟩
  have artin_galois_exists_lem_376 := ideal_norm_ideal_le_of_prime_spectrum_lem_58 S t m
  rw [h_step_hyp_54758] at artin_galois_exists_lem_376
  have h_ideal_norm_ideal_ne_zero_hyp : Ideal.absNorm b ≠ 0 := by
    rw [← h_step_hyp_54758, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_pow]; exact pow_ne_zero _ (h_step_hyp_38658 v)
  have hb : b ≠ ⊥ := fun h0 => h_ideal_norm_ideal_ne_zero_hyp (Ideal.absNorm_eq_zero_iff.2 h0)
  have hQ : ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) = Real.exp σ := by
    rw [← h_step_hyp_62168, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun v _ =>
      (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (h_step_hyp_38658 v))).symm
  have h_ideal_norm_ideal_le_hyp_16 : (Ideal.absNorm b : ℝ) ^ m ≤ Real.exp ((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ + m * σ) := by
    have h1 : ((Ideal.absNorm b ^ m : ℕ) : ℝ) ≤
        ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ IsMatrixLinearExistsPred462 v t : ℕ) : ℝ) *
          ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ m := by
      exact_mod_cast artin_galois_exists_lem_376
    rw [Nat.cast_pow, hQ, ← Real.exp_nat_mul] at h1
    calc (Ideal.absNorm b : ℝ) ^ m ≤ _ := h1
      _ ≤ Real.exp ((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ) * Real.exp (m * σ) := by gcongr
      _ = _ := by rw [← Real.exp_add]
  have h_le_hyp_10760 : (Ideal.absNorm b : ℝ) ≤ Real.exp (((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ) / m + σ) := by
    have e1 : Real.exp (((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ) / m + σ) ^ m =
        Real.exp ((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ + m * σ) := by
      rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [e1]; exact h_ideal_norm_ideal_le_hyp_16
  obtain ⟨T, hT⟩ : ∃ T : InfinitePlace F → ℝ,
      T = fun w => Real.exp (-Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + (L - Real.log (max 1 (w t))) / m) := ⟨_, rfl⟩
  have h_diff_on_diff_eventually_hyp : (Ideal.absNorm b : ℝ) ≤ ∏ w, T w ^ w.mult := by
    have e2 : ∏ w, T w ^ w.mult =
        Real.exp (-((finrank ℚ F : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) + ((finrank ℚ F : ℝ) * L - Λ) / m) := by
      rw [hT]
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      have : ∀ w : InfinitePlace F, (w.mult : ℝ) * (-Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + (L - Real.log (max 1 (w t))) / m) =
          (w.mult : ℝ) * (-Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + L / m) - (w.mult : ℝ) * Real.log (max 1 (w t)) / m :=
        fun w => by ring
      rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_sub_distrib, polynomial_rings_eq_of_mvpoly_poly_lem_560, ← Finset.sum_div, hΛ]
      ring
    rw [e2]
    refine h_le_hyp_10760.trans (Real.exp_le_exp.2 ?_)
    have matrix_linear_eq_lem_9940 : ((finrank ℚ F : ℝ) * L - Λ) / m - ((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ) / m =
        2 * (finrank ℚ F : ℝ) * Y := by
      rw [← hL]; field_simp; ring
    have linear_recurrence_eq_lem_486 : σ ≤ (finrank ℚ F : ℝ) * σ := le_mul_of_one_le_left h_le_hyp_11494 h_le_hyp_13298
    have linear_recurrence_eq_lem_500 : (finrank ℚ F : ℝ) * (Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + σ) ≤ (finrank ℚ F : ℝ) * Y :=
      mul_le_mul_of_nonneg_left (by rw [h_le_hyp_15032]; linarith) (by linarith)
    have linear_recurrence_eq_lem_320 : 0 ≤ (finrank ℚ F : ℝ) * Y := mul_nonneg (by linarith) (by linarith [Real.log_nonneg hD])
    linarith
  obtain ⟨u, combinatoricsGraphDef_132, hu0, huw⟩ :=
    Arithmetic2.F.finrank_le_lem_244 F b hb T (fun w => by rw [hT]; exact Real.exp_pos _) h_diff_on_diff_eventually_hyp
  rw [← h_step_hyp_54758] at combinatoricsGraphDef_132
  obtain ⟨x, hx⟩ := abelian_heights_eq_of_prime_spectrum_ideal_lem_4 hm hS combinatoricsGraphDef_132
  refine ⟨x, u, hu0, hx, fun w => ?_⟩
  have hw := huw w
  rw [hT] at hw
  simp only at hw
  rw [← Real.exp_add, add_neg_cancel_left] at hw
  rw [map_pow, hL]
  calc w (u : F) ^ m ≤ Real.exp ((L - Real.log (max 1 (w t))) / m) ^ m :=
        pow_le_pow_left₀ (w.1.nonneg _) hw m
    _ = Real.exp (L - Real.log (max 1 (w t))) := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]

theorem norm_le_lem_912 {t : F} {m : ℕ} {L : ℝ} (polynomial_rings_eq_lem_2624 : ∀ w : InfinitePlace F, 1 / 2 ≤ w t) (matrix_linear_exists_lem_1318 : t ≠ 0)
    {x u : 𝓞 F} (hu0 : u ≠ 0) (hx : (x : F) = t * (u : F) ^ m)
    (h_step_hyp_53236 : ∀ w : InfinitePlace F, w ((u : F) ^ m) ≤ Real.exp (L - Real.log (max 1 (w t)))) :
    Real.log (Ideal.absNorm (Ideal.span {x, u ^ m}) : ℝ) ≤ finrank ℚ F * (L - AbcStatement.ht t) ∧
      (finrank ℚ F : ℝ) * AbcStatement.ht t - finrank ℚ F ≤ Arithmetic2.F.logNorm x := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = (finrank ℚ F : ℝ) * a := fun a => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hxF : (x : F) ≠ 0 := by rw [hx]; exact mul_ne_zero matrix_linear_exists_lem_1318 (pow_ne_zero _ huF)
  have hx0 : x ≠ 0 := fun h0 => hxF (by rw [h0]; rfl)
  have hum : ((u ^ m : 𝓞 F) : F) = (u : F) ^ m := by push_cast; rfl
  have h_ne_zero_hyp_372 : u ^ m ≠ 0 := pow_ne_zero _ hu0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  have hfr := Arithmetic2.F.finrank_lt_lem_66 F x (u ^ m) h_ne_zero_hyp_372
  have hxt : (x : F) / ((u ^ m : 𝓞 F) : F) = t := by rw [hum, hx]; field_simp
  rw [hxt, hΛ] at hfr
  have h_step_hyp_33592 : Arithmetic2.F.logNorm (u ^ m) ≤ (finrank ℚ F : ℝ) * L - Λ := by
    rw [inf_place_log_prop_of_finrank_sum_lem h_ne_zero_hyp_372, ← hΛ, ← polynomial_rings_eq_of_mvpoly_poly_lem_560 L, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hum, Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 (pow_ne_zero _ huF))]
    exact h_step_hyp_53236 w
  have h_ne_zero_hyp_1368 : Ideal.span {x, u ^ m} ≠ ⊥ := by
    intro h0
    have : x ∈ Ideal.span {x, u ^ m} := Ideal.subset_span (by simp)
    rw [h0, Ideal.mem_bot] at this; exact hx0 this
  have h_log_le_hyp_150 : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {x, u ^ m}) : ℝ) := Real.log_natCast_nonneg _
  have h_step_hyp_31956 : Arithmetic2.F.logNorm x =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w t) + Arithmetic2.F.logNorm (u ^ m) := by
    rw [inf_place_log_prop_of_finrank_sum_lem hx0, inf_place_log_prop_of_finrank_sum_lem h_ne_zero_hyp_372, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hx, hum, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 matrix_linear_exists_lem_1318).ne'
      (InfinitePlace.pos_iff.2 (pow_ne_zero _ huF)).ne', mul_add]
  have hs : ∑ w : InfinitePlace F, (w.mult : ℝ) * (-1) ≤ ∑ w : InfinitePlace F,
      ((w.mult : ℝ) * Real.log (w t) - (w.mult : ℝ) * Real.log (max 1 (w t))) := by
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rcases le_total 1 (w t) with h1 | h1
    · rw [max_eq_right h1]; linarith
    · rw [max_eq_left h1, Real.log_one, sub_zero]
      have h4 := Real.log_le_log (by norm_num) (polynomial_rings_eq_lem_2624 w)
      have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have h3 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, Finset.sum_sub_distrib, hΛ] at hs
  constructor
  · rw [mul_sub]; linarith
  · linarith

end CoreArithmeticNs2822

open CoreArithmeticNs2822 in
theorem finrank_lt_lem_80 : CoreArithmeticNs2822 := by
  intro d m F _ _ S t Y hd hm polynomial_rings_eq_lem_2624 hS hY
  subst hd
  have h_le_hyp_13298 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_lt_hyp_344 : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := h_lt_hyp_344.ne'
  have h_le_hyp_9150 : ∀ w : InfinitePlace F, 1 / 2 ≤ w t := fun w => by
    have := polynomial_rings_eq_lem_2624 w.embedding; rwa [w.norm_embedding_eq] at this
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    intro h0
    have := h_le_hyp_9150 (inferInstance : Nonempty (InfinitePlace F)).some
    rw [h0, map_zero] at this; norm_num at this
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have h_le_hyp_11494 : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  have h_le_hyp_11368 : 1 + Real.log |(discr F : ℝ)| ≤ Y := by linarith
  have h_step_hyp_33500 : 0 ≤ Y := by linarith
  have hh : 0 ≤ AbcStatement.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  obtain ⟨x, u, hu0, hx, h_step_hyp_53236⟩ := mvpoly_poly_ne_zero_lem_8 matrix_linear_exists_lem_1318 hm hS hY
  obtain ⟨h_le_hyp_9962, h_step_hyp_51396⟩ := norm_le_lem_912 h_le_hyp_9150 matrix_linear_exists_lem_1318 hu0 hx h_step_hyp_53236
  obtain ⟨L, hL⟩ : ∃ L, AbcStatement.ht t + 2 * m * Y = L := ⟨_, rfl⟩
  rw [hL] at h_step_hyp_53236 h_le_hyp_9962
  have h_le_hyp_4022 : 0 ≤ L := by rw [← hL]; positivity
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hxF : (x : F) ≠ 0 := by rw [hx]; exact mul_ne_zero matrix_linear_exists_lem_1318 (pow_ne_zero _ huF)
  have hx0 : x ≠ 0 := fun h0 => hxF (by rw [h0]; rfl)
  have hwx : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L := fun w => by
    have hwt : w t ≤ Real.exp (Real.log (max 1 (w t))) := by
      rw [Real.exp_log (by positivity)]; exact le_max_right _ _
    rw [hx, map_mul]
    calc w t * w ((u : F) ^ m) ≤ Real.exp (Real.log (max 1 (w t))) * Real.exp (L - Real.log (max 1 (w t))) :=
          mul_le_mul hwt (h_step_hyp_53236 w) (w.1.nonneg _) (Real.exp_pos _).le
      _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
  have h_step_hyp_59758 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x ≤ L := Arithmetic2.F.witt_subspace_le_of_inf_place_exp_lem_2 x L h_le_hyp_4022 hwx
  have hwu : ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (L / m) := fun w => by
    have h1 : w (u : F) ^ m ≤ Real.exp (L / m) ^ m := by
      rw [← map_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
      refine (h_step_hyp_53236 w).trans (Real.exp_le_exp.2 ?_)
      linarith [Real.log_nonneg (le_max_left 1 (w t))]
    exact (pow_le_pow_iff_left₀ (w.1.nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 h1
  have h_step_hyp_22282 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 u ≤ L / m := Arithmetic2.F.witt_subspace_le_of_inf_place_exp_lem_2 u _ (div_nonneg h_le_hyp_4022 h_lt_hyp_344.le) hwu
  have h_le_hyp_9920 : (m : ℝ) * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 u ≤ L := by
    have := mul_le_mul_of_nonneg_left h_step_hyp_22282 h_lt_hyp_344.le
    rwa [mul_div_cancel₀ _ hm0] at this
  obtain ⟨PolynomialRingsNs498, h_ne_zero_hyp_1368⟩ : ∃ PolynomialRingsNs498 : Ideal (𝓞 F), Ideal.span {x, u ^ m} = PolynomialRingsNs498 := ⟨_, rfl⟩
  rw [h_ne_zero_hyp_1368] at h_le_hyp_9962
  have h_ne_hyp_342 : PolynomialRingsNs498 ≠ ⊥ := by
    intro h0
    have : x ∈ PolynomialRingsNs498 := h_ne_zero_hyp_1368 ▸ Ideal.subset_span (by simp)
    rw [h0, Ideal.mem_bot] at this; exact hx0 this
  have h_ideal_norm_ideal_ne_zero_hyp_4 : Ideal.absNorm PolynomialRingsNs498 ≠ 0 := fun h0 => h_ne_hyp_342 (Ideal.absNorm_eq_zero_iff.1 h0)
  have h_ideal_norm_ideal_lt_hyp_6 : (0 : ℝ) < Ideal.absNorm PolynomialRingsNs498 := by exact_mod_cast Nat.pos_of_ne_zero h_ideal_norm_ideal_ne_zero_hyp_4
  have h_log_hyp_552 : Real.log (Ideal.absNorm PolynomialRingsNs498 : ℝ) ≤ 2 * m * (finrank ℚ F : ℝ) * Y := by
    have e : (finrank ℚ F : ℝ) * (L - AbcStatement.ht t) = 2 * m * (finrank ℚ F : ℝ) * Y := by rw [← hL]; ring
    linarith
  have h_ideal_norm_ideal_eq_hyp : (((Ideal.absNorm PolynomialRingsNs498 : ℕ) : 𝓞 F) : F) = ((Ideal.absNorm PolynomialRingsNs498 : ℤ) : F) := by push_cast; rfl
  have h_step_hyp_47828 : house ((((Ideal.absNorm PolynomialRingsNs498 : ℕ) : 𝓞 F)) : F) = Ideal.absNorm PolynomialRingsNs498 := by
    rw [h_ideal_norm_ideal_eq_hyp, house_intCast]; simp
  have hmem : ((Ideal.absNorm PolynomialRingsNs498 : ℕ) : 𝓞 F) ∈ Ideal.span {u, x} := by
    have h1 : PolynomialRingsNs498 ≤ Ideal.span {u, x} := by
      rw [← h_ne_zero_hyp_1368, Ideal.span_le]
      intro z hz
      rcases hz with rfl | hz
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hz; rw [hz]
        exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) m (by omega)
    exact h1 (Ideal.absNorm_mem PolynomialRingsNs498)
  have h_witt_hyp_30 : Y ≤ m * Y := le_mul_of_one_le_left h_step_hyp_33500 hm1
  have h_mem_hyp_2592 : 1 + Real.log |(discr F : ℝ)| ≤ 2 * m * Y := by linarith
  have hxh : house (x : F) ≤ Real.exp (AbcStatement.ht t + 2 * m * Y) :=
    (Arithmetic2.D.PolynomialRingsNs2298.finrank_exp_le_lem_14 x).trans (Real.exp_le_exp.2 (by linarith))
  have h_step_hyp_22656 : house (u : F) ≤ Real.exp (AbcStatement.ht t + 2 * (2 * m * Y)) := by
    refine (Arithmetic2.D.PolynomialRingsNs2298.finrank_exp_le_lem_14 u).trans (Real.exp_le_exp.2 ?_)
    have matrix_linear_eq_lem_662 : L / m = AbcStatement.ht t / m + 2 * Y := by rw [← hL]; field_simp
    have matrix_linear_eq_lem_8308 : AbcStatement.ht t / m ≤ AbcStatement.ht t := div_le_self hh hm1
    linarith
  have h_le_hyp_5840 : house (((Ideal.absNorm PolynomialRingsNs498 : ℕ) : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * (2 * m * Y)) := by
    rw [h_step_hyp_47828, ← Real.exp_log h_ideal_norm_ideal_lt_hyp_6]
    refine Real.exp_le_exp.2 ?_
    have e : (finrank ℚ F : ℝ) * (2 * m * Y) = 2 * m * (finrank ℚ F : ℝ) * Y := by ring
    linarith
  have h_abs_lt_hyp_38 : (0 : ℝ) < |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
    abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.2 hx0)
  have h_abs_le_hyp_118 : Real.exp (finrank ℚ F * AbcStatement.ht t - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log h_abs_lt_hyp_38]; exact Real.exp_le_exp.2 (by unfold Arithmetic2.F.logNorm at h_step_hyp_51396; linarith)
  have combinatorics_graph_ne_zero_lem_98 : Arithmetic2.F.logNorm x ≤ Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) := by
    unfold Arithmetic2.F.logNorm Arithmetic2.artinGaloisDef; exact Real.log_le_log h_abs_lt_hyp_38 (le_max_right _ _)
  obtain ⟨u₁, tensorLiouvilleDef_56, hrel, hu₂, hu₁⟩ :=
    Arithmetic2.D.PolynomialRingsNs2298.finrank_exp_le_of_ideal_discr_lem x u _ hx0 hh h_mem_hyp_2592 hxh h_step_hyp_22656 h_le_hyp_5840 h_abs_le_hyp_118 hmem
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := abelian_heights_le_lem_6 h_le_hyp_13298 hm1
  have h_le_hyp_6712 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((Ideal.absNorm PolynomialRingsNs498 : ℕ) : 𝓞 F) = Real.log (Ideal.absNorm PolynomialRingsNs498 : ℝ) := by
    unfold Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2
    rw [h_step_hyp_47828, max_eq_right (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h_ideal_norm_ideal_ne_zero_hyp_4)]
  have hb1 : 2 * m * Y ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have : 2 * (m : ℝ) ≤ 2 * m * finrank ℚ F := le_mul_of_one_le_right (by positivity) h_le_hyp_13298
    exact mul_le_mul_of_nonneg_right (this.trans c1) h_step_hyp_33500
  have hb2 : (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * (2 * m * Y) ≤
      (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_right c2 h_step_hyp_33500; linarith
  have h_mem_hyp_4052 : (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * (2 * m * Y) ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_12938 h_step_hyp_33500; linarith
  have h_step_hyp_38566 : 2 * m * (finrank ℚ F : ℝ) * Y ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y :=
    mul_le_mul_of_nonneg_right c1 h_step_hyp_33500
  have core_arithmetic_eq_lem_1694 : 0 ≤ (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * (2 * m * Y) := by positivity
  have prop_fld_1940 : 0 ≤ (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * (2 * m * Y) := by positivity
  refine ⟨x, u, u₁, tensorLiouvilleDef_56, ((Ideal.absNorm PolynomialRingsNs498 : ℕ) : 𝓞 F), hx, hx0, hu0, ?_, hrel.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun r : 𝓞 F => (r : F)) h0
    simp only [h_ideal_norm_ideal_eq_hyp, map_zero] at this
    exact h_ideal_norm_ideal_ne_zero_hyp_4 (by exact_mod_cast this)
  · linarith
  · linarith
  · have := Arithmetic2.D.PolynomialRingsNs2298.log_exp_le_lem_52 u₁ (by linarith) hu₁; linarith
  · have := Arithmetic2.D.PolynomialRingsNs2298.log_exp_le_lem_52 tensorLiouvilleDef_56 (by linarith) hu₂; linarith
  · rw [h_le_hyp_6712]; linarith
  · linarith

end Arithmetic2.IntegralPoints
