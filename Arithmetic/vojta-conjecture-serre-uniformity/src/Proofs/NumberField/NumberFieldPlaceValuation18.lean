import Proofs.WittVector.WittNumberFieldMvpoly43
import Proofs.Measure.MeasureNumberFieldPlace5
import Proofs.NumberField.NumberFieldPlaceFinrankLe33
import Proofs.NumberField.NumberFieldPlaceFinrankLe27
import Proofs.NumberField.NumberFieldMvpolyPolyEq15

noncomputable section
namespace aux_sym_5167.AuxNs4750
open NumberField Module IsDedekindDomain

namespace AuxNs4832
variable {F : Type} [Field F] [NumberField F]

def auxDef_10480 (v : HeightOneSpectrum (𝓞 F)) (t : F) : ℕ := (WithZero.log (v.valuation F t)).toNat

theorem exp_le_lem_32 (v : HeightOneSpectrum (𝓞 F)) (t : F) :
    v.valuation F t ≤ WithZero.exp ((auxDef_10480 v t : ℕ) : ℤ) :=
  WithZero.le_exp_of_log_le (Int.self_le_toNat _)

theorem aux_mem_lem_1094 {v : HeightOneSpectrum (𝓞 F)} {t : F} (ht : t ≠ 0) {y : 𝓞 F}
    (hy : v.valuation F (t * y) ≤ 1) : y ∈ v.asIdeal ^ auxDef_10480 v t := by
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
  have h0 : v.valuation F t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  have aux_sym_4200 : v.valuation F t = WithZero.exp (WithZero.log (v.valuation F t)) := (WithZero.exp_log h0).symm
  rw [map_mul, aux_sym_4200] at hy
  unfold auxDef_10480
  generalize WithZero.log (v.valuation F t) = k at hy
  rcases le_or_gt k 0 with aux_sym_6142 | aux_sym_6142
  · rw [Int.toNat_of_nonpos aux_sym_6142]
    simpa using HeightOneSpectrum.valuation_le_one (K := F) v y
  · rw [Int.toNat_of_nonneg aux_sym_6142.le]
    calc v.valuation F (y : F) = WithZero.exp (-k) * (WithZero.exp k * v.valuation F (y : F)) := by
          rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
      _ ≤ WithZero.exp (-k) * 1 := mul_le_mul' le_rfl hy
      _ = _ := mul_one _

theorem eq_of_finset_prod_lem {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} (hm : 1 ≤ m)
    (hS : ∀ v ∉ S, v.valuation F t ≤ 1) {y : 𝓞 F}
    (hy : y ∈ ∏ v ∈ S, v.asIdeal ^ ((auxDef_10480 v t + m - 1) / m)) :
    ∃ x : 𝓞 F, (x : F) = t * (y : F) ^ m := by
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F (t * (y : F) ^ m)
    fun v => by
      rw [map_mul, map_pow]
      by_cases aux_sym_6589 : v ∈ S
      · have hle : (∏ v ∈ S, v.asIdeal ^ ((auxDef_10480 v t + m - 1) / m)) ≤
            v.asIdeal ^ ((auxDef_10480 v t + m - 1) / m) :=
          Ideal.prod_le_inf.trans (Finset.inf_le (f := fun v => v.asIdeal ^ ((auxDef_10480 v t + m - 1) / m)) aux_sym_6589)
        have hyv : y ∈ v.asIdeal ^ ((auxDef_10480 v t + m - 1) / m) := hle hy
        have aux_sym_1515 := (HeightOneSpectrum.intValuation_le_pow_iff_mem v y _).2 hyv
        rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)] at aux_sym_1515
        have hq := Nat.div_add_mod (auxDef_10480 v t + m - 1) m
        have hr := Nat.mod_lt (auxDef_10480 v t + m - 1) (by omega : 0 < m)
        have hle : (auxDef_10480 v t : ℤ) ≤ (m : ℤ) * (((auxDef_10480 v t + m - 1) / m : ℕ) : ℤ) := by
          have : auxDef_10480 v t ≤ m * ((auxDef_10480 v t + m - 1) / m) := by omega
          exact_mod_cast this
        calc v.valuation F t * v.valuation F (y : F) ^ m
            ≤ WithZero.exp ((auxDef_10480 v t : ℕ) : ℤ) *
                WithZero.exp (-(((auxDef_10480 v t + m - 1) / m : ℕ) : ℤ)) ^ m :=
              mul_le_mul' (exp_le_lem_32 v t) (pow_le_pow_left' aux_sym_1515 m)
          _ = WithZero.exp ((auxDef_10480 v t : ℤ) - m * (((auxDef_10480 v t + m - 1) / m : ℕ) : ℤ)) := by
              rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]; congr 1; ring
          _ ≤ 1 := by rw [WithZero.exp_le_one_iff]; linarith
      · calc v.valuation F t * v.valuation F (y : F) ^ m ≤ 1 * 1 ^ m :=
              mul_le_mul' (hS v aux_sym_6589) (pow_le_pow_left' (HeightOneSpectrum.valuation_le_one (K := F) v y) m)
          _ = 1 := by rw [one_pow, one_mul]
  exact ⟨x, hx⟩

theorem place_finrank_le_of_finset_lem (S : Finset (HeightOneSpectrum (𝓞 F))) {t : F} (ht : t ≠ 0) :
    ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ auxDef_10480 v t : ℕ) : ℝ) ≤
      Real.exp (finrank ℚ F * aux_sym_4157.ht t - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t))) := by
  obtain ⟨a', c', h_step_52186, aux_sym_2075⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero h_step_52186
  have h_step_37375 : (a' : F) / (c' : F) = t := aux_sym_2075
  have h_step_2319 : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have aux_sym_7163 : (a' : F) = t * c' := by rw [← h_step_37375]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, aux_sym_5952⟩ := (Ideal.dvd_iff_le).2 hle
  have h_step_34026 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_step_9750 : J ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at aux_sym_5952; exact h_step_34026 aux_sym_5952
  have h_step_31870 : Ideal.span {a', c'} ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at aux_sym_5952; exact h_step_34026 aux_sym_5952
  have key : (S.inf fun v => v.asIdeal ^ auxDef_10480 v t) = ∏ v ∈ S, v.asIdeal ^ auxDef_10480 v t :=
    HeightOneSpectrum.inf_pow_eq_prod S (fun v => auxDef_10480 v t) (fun v => v) (fun _ _ _ _ h => h)
  have h_step_45966 : J ≤ ∏ v ∈ S, v.asIdeal ^ auxDef_10480 v t := by
    rw [← key]
    refine Finset.le_inf fun v _ y hy => aux_mem_lem_1094 ht ?_
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [aux_sym_5952]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast congrArg (fun r : 𝓞 F => (r : F)) hz
    have hzt : t * (y : F) = z := by
      apply mul_right_cancel₀ h_step_2319; rw [hz', aux_sym_7163]; ring
    rw [hzt]; exact HeightOneSpectrum.valuation_le_one (K := F) v z
  have h_step_11473 : Ideal.absNorm J ≠ 0 := fun h => h_step_9750 (Ideal.absNorm_eq_zero_iff.1 h)
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le h_step_45966
  rw [map_prod] at hdvd
  simp only [map_pow] at hdvd
  have hle' : ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ auxDef_10480 v t : ℕ) : ℝ) ≤ Ideal.absNorm J := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h_step_11473) hdvd
  refine hle'.trans (le_of_eq ?_)
  have h_step_30056 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h_step_11473
  have h_step_42000 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => h_step_31870 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hnorm : aux_sym_5167.F.aux_sym_4393 c' =
      Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [aux_sym_5952, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold aux_sym_5167.F.aux_sym_4393
    rw [← Real.log_mul h_step_42000.ne' h_step_30056.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  have aux_sym_2568 := aux_sym_5167.F.aux_lem_19110 F a' c' hc0
  rw [h_step_37375, hnorm] at aux_sym_2568
  rw [← Real.exp_log h_step_30056]; congr 1; linarith

theorem ideal_prod_le_of_finset_lem_2 (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F) (m : ℕ) :
    Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ ((auxDef_10480 v t + m - 1) / m)) ^ m ≤
      (∏ v ∈ S, Ideal.absNorm v.asIdeal ^ auxDef_10480 v t) * (∏ v ∈ S, Ideal.absNorm v.asIdeal) ^ m := by
  rw [map_prod, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun v _ => ?_
  have hN : 0 < Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  rw [map_pow, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hN (by have := Nat.div_mul_le_self (auxDef_10480 v t + m - 1) m; omega)

theorem place_log_eq_lem_2 {y : 𝓞 F} (hy : y ≠ 0) :
    aux_sym_5167.F.aux_sym_4393 y = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) := by
  have aux_sym_8175 : (y : F) ≠ 0 := by exact_mod_cast hy
  unfold aux_sym_5167.F.aux_sym_4393
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  have h3 : |((Algebra.norm ℤ y : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (y : F) ^ w.mult := by
    rw [h1, ← h2]; push_cast; rfl
  rw [h3, Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.2 aux_sym_8175) _).ne')]
  exact Finset.sum_congr rfl fun w _ => Real.log_pow _ _

theorem aux_le_lem_15 {d m : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    2 * m * d ≤ (10 * m * d) ^ 3 ∧ 2 * m * ((d + 2) ^ 2 + 2 * d + 4) ≤ (10 * m * d) ^ 3 ∧
      2 * m * ((d + 2) ^ 2 + 1) ≤ (10 * m * d) ^ 3 := by
  have aux_sym_1236 : m ≤ m ^ 3 := by simpa using pow_le_pow_right₀ hm (show 1 ≤ 3 by norm_num)
  have h_step_56180 : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ hd (by norm_num)
  have h_step_23904 : m * d ^ 2 ≤ m ^ 3 * d ^ 3 := mul_le_mul aux_sym_1236 h_step_56180 (by positivity) (by positivity)
  have h1 : (d + 2) ^ 2 + 2 * d + 4 ≤ 15 * d ^ 2 := by nlinarith
  have h2 : 2 * m * ((d + 2) ^ 2 + 2 * d + 4) ≤ 30 * (m * d ^ 2) := by nlinarith
  have h3 : (10 * m * d) ^ 3 = 1000 * (m ^ 3 * d ^ 3) := by ring
  have h4 : d ≤ d ^ 2 := by simpa using pow_le_pow_right₀ hd (show 1 ≤ 2 by norm_num)
  refine ⟨?_, by nlinarith, by nlinarith⟩
  nlinarith


theorem aux_lem_593 {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} {Y : ℝ} (aux_sym_9449 : t ≠ 0)
    (hm : 1 ≤ m) (hS : ∀ v ∉ S, v.valuation F t ≤ 1)
    (hY : 1 + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ Y) :
    ∃ x u : 𝓞 F, u ≠ 0 ∧ (x : F) = t * (u : F) ^ m ∧
      ∀ w : InfinitePlace F, w ((u : F) ^ m) ≤ Real.exp (aux_sym_4157.ht t + 2 * m * Y - Real.log (max 1 (w t))) := by
  have h_step_47959 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_8699 : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := h_step_8699.ne'
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h_step_41279 : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  obtain ⟨σ, h_step_55035⟩ : ∃ σ, ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) = σ := ⟨_, rfl⟩
  rw [h_step_55035] at h_step_41279 hY
  have h_step_54600 : aux_sym_5167.aux_sym_349.aux_sym_7133 F = 1 + Real.log |(discr F : ℝ)| := rfl
  have aux_sym_4595 : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = (finrank ℚ F : ℝ) * a := fun a => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hfin := place_finrank_le_of_finset_lem S aux_sym_9449
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hfin
  obtain ⟨L, hL⟩ : ∃ L, aux_sym_4157.ht t + 2 * m * Y = L := ⟨_, rfl⟩
  have h_step_34140 : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v h0 =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  obtain ⟨b, h_step_48490⟩ : ∃ b : Ideal (𝓞 F), ∏ v ∈ S, v.asIdeal ^ ((auxDef_10480 v t + m - 1) / m) = b := ⟨_, rfl⟩
  have aux_sym_4348 := ideal_prod_le_of_finset_lem_2 S t m
  rw [h_step_48490] at aux_sym_4348
  have h_step_10436 : Ideal.absNorm b ≠ 0 := by
    rw [← h_step_48490, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_pow]; exact pow_ne_zero _ (h_step_34140 v)
  have hb : b ≠ ⊥ := fun h0 => h_step_10436 (Ideal.absNorm_eq_zero_iff.2 h0)
  have hQ : ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) = Real.exp σ := by
    rw [← h_step_55035, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun v _ =>
      (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (h_step_34140 v))).symm
  have h_step_40955 : (Ideal.absNorm b : ℝ) ^ m ≤ Real.exp ((finrank ℚ F : ℝ) * aux_sym_4157.ht t - Λ + m * σ) := by
    have h1 : ((Ideal.absNorm b ^ m : ℕ) : ℝ) ≤
        ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ auxDef_10480 v t : ℕ) : ℝ) *
          ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ m := by
      exact_mod_cast aux_sym_4348
    rw [Nat.cast_pow, hQ, ← Real.exp_nat_mul] at h1
    calc (Ideal.absNorm b : ℝ) ^ m ≤ _ := h1
      _ ≤ Real.exp ((finrank ℚ F : ℝ) * aux_sym_4157.ht t - Λ) * Real.exp (m * σ) := by gcongr
      _ = _ := by rw [← Real.exp_add]
  have h_step_38455 : (Ideal.absNorm b : ℝ) ≤ Real.exp (((finrank ℚ F : ℝ) * aux_sym_4157.ht t - Λ) / m + σ) := by
    have e1 : Real.exp (((finrank ℚ F : ℝ) * aux_sym_4157.ht t - Λ) / m + σ) ^ m =
        Real.exp ((finrank ℚ F : ℝ) * aux_sym_4157.ht t - Λ + m * σ) := by
      rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [e1]; exact h_step_40955
  obtain ⟨T, hT⟩ : ∃ T : InfinitePlace F → ℝ,
      T = fun w => Real.exp (-aux_sym_5167.aux_sym_349.aux_sym_7133 F + (L - Real.log (max 1 (w t))) / m) := ⟨_, rfl⟩
  have h_step_28198 : (Ideal.absNorm b : ℝ) ≤ ∏ w, T w ^ w.mult := by
    have e2 : ∏ w, T w ^ w.mult =
        Real.exp (-((finrank ℚ F : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F) + ((finrank ℚ F : ℝ) * L - Λ) / m) := by
      rw [hT]
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      have : ∀ w : InfinitePlace F, (w.mult : ℝ) * (-aux_sym_5167.aux_sym_349.aux_sym_7133 F + (L - Real.log (max 1 (w t))) / m) =
          (w.mult : ℝ) * (-aux_sym_5167.aux_sym_349.aux_sym_7133 F + L / m) - (w.mult : ℝ) * Real.log (max 1 (w t)) / m :=
        fun w => by ring
      rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_sub_distrib, aux_sym_4595, ← Finset.sum_div, hΛ]
      ring
    rw [e2]
    refine h_step_38455.trans (Real.exp_le_exp.2 ?_)
    have aux_sym_7858 : ((finrank ℚ F : ℝ) * L - Λ) / m - ((finrank ℚ F : ℝ) * aux_sym_4157.ht t - Λ) / m =
        2 * (finrank ℚ F : ℝ) * Y := by
      rw [← hL]; field_simp; ring
    have aux_sym_5336 : σ ≤ (finrank ℚ F : ℝ) * σ := le_mul_of_one_le_left h_step_41279 h_step_47959
    have aux_sym_5555 : (finrank ℚ F : ℝ) * (aux_sym_5167.aux_sym_349.aux_sym_7133 F + σ) ≤ (finrank ℚ F : ℝ) * Y :=
      mul_le_mul_of_nonneg_left (by rw [h_step_54600]; linarith) (by linarith)
    have aux_sym_3657 : 0 ≤ (finrank ℚ F : ℝ) * Y := mul_nonneg (by linarith) (by linarith [Real.log_nonneg hD])
    linarith
  obtain ⟨u, aux_sym_1520, hu0, huw⟩ :=
    aux_sym_5167.F.aux_lem_23573 F b hb T (fun w => by rw [hT]; exact Real.exp_pos _) h_step_28198
  rw [← h_step_48490] at aux_sym_1520
  obtain ⟨x, hx⟩ := eq_of_finset_prod_lem hm hS aux_sym_1520
  refine ⟨x, u, hu0, hx, fun w => ?_⟩
  have hw := huw w
  rw [hT] at hw
  simp only at hw
  rw [← Real.exp_add, add_neg_cancel_left] at hw
  rw [map_pow, hL]
  calc w (u : F) ^ m ≤ Real.exp ((L - Real.log (max 1 (w t))) / m) ^ m :=
        pow_le_pow_left₀ (w.1.nonneg _) hw m
    _ = Real.exp (L - Real.log (max 1 (w t))) := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]

theorem aux_le_lem_7895 {t : F} {m : ℕ} {L : ℝ} (aux_sym_4050 : ∀ w : InfinitePlace F, 1 / 2 ≤ w t) (aux_sym_9449 : t ≠ 0)
    {x u : 𝓞 F} (hu0 : u ≠ 0) (hx : (x : F) = t * (u : F) ^ m)
    (h_step_47125 : ∀ w : InfinitePlace F, w ((u : F) ^ m) ≤ Real.exp (L - Real.log (max 1 (w t)))) :
    Real.log (Ideal.absNorm (Ideal.span {x, u ^ m}) : ℝ) ≤ finrank ℚ F * (L - aux_sym_4157.ht t) ∧
      (finrank ℚ F : ℝ) * aux_sym_4157.ht t - finrank ℚ F ≤ aux_sym_5167.F.aux_sym_4393 x := by
  have aux_sym_4595 : ∀ a : ℝ, ∑ w : InfinitePlace F, (w.mult : ℝ) * a = (finrank ℚ F : ℝ) * a := fun a => by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hxF : (x : F) ≠ 0 := by rw [hx]; exact mul_ne_zero aux_sym_9449 (pow_ne_zero _ huF)
  have hx0 : x ≠ 0 := fun h0 => hxF (by rw [h0]; rfl)
  have hum : ((u ^ m : 𝓞 F) : F) = (u : F) ^ m := by push_cast; rfl
  have h_step_11056 : u ^ m ≠ 0 := pow_ne_zero _ hu0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  have hfr := aux_sym_5167.F.aux_lem_19110 F x (u ^ m) h_step_11056
  have hxt : (x : F) / ((u ^ m : 𝓞 F) : F) = t := by rw [hum, hx]; field_simp
  rw [hxt, hΛ] at hfr
  have h_step_29578 : aux_sym_5167.F.aux_sym_4393 (u ^ m) ≤ (finrank ℚ F : ℝ) * L - Λ := by
    rw [place_log_eq_lem_2 h_step_11056, ← hΛ, ← aux_sym_4595 L, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hum, Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 (pow_ne_zero _ huF))]
    exact h_step_47125 w
  have h_step_37854 : Ideal.span {x, u ^ m} ≠ ⊥ := by
    intro h0
    have : x ∈ Ideal.span {x, u ^ m} := Ideal.subset_span (by simp)
    rw [h0, Ideal.mem_bot] at this; exact hx0 this
  have h_step_7517 : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {x, u ^ m}) : ℝ) := Real.log_natCast_nonneg _
  have h_step_28176 : aux_sym_5167.F.aux_sym_4393 x =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w t) + aux_sym_5167.F.aux_sym_4393 (u ^ m) := by
    rw [place_log_eq_lem_2 hx0, place_log_eq_lem_2 h_step_11056, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hx, hum, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 aux_sym_9449).ne'
      (InfinitePlace.pos_iff.2 (pow_ne_zero _ huF)).ne', mul_add]
  have hs : ∑ w : InfinitePlace F, (w.mult : ℝ) * (-1) ≤ ∑ w : InfinitePlace F,
      ((w.mult : ℝ) * Real.log (w t) - (w.mult : ℝ) * Real.log (max 1 (w t))) := by
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rcases le_total 1 (w t) with h1 | h1
    · rw [max_eq_right h1]; linarith
    · rw [max_eq_left h1, Real.log_one, sub_zero]
      have h4 := Real.log_le_log (by norm_num) (aux_sym_4050 w)
      have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have h3 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
  rw [aux_sym_4595, Finset.sum_sub_distrib, hΛ] at hs
  constructor
  · rw [mul_sub]; linarith
  · linarith

end AuxNs4832

open AuxNs4832 in
theorem aux_lem_22464 : AuxNs4832 := by
  intro d m F _ _ S t Y hd hm aux_sym_4050 hS hY
  subst hd
  have h_step_47959 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_8699 : (0 : ℝ) < m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := h_step_8699.ne'
  have h_step_32630 : ∀ w : InfinitePlace F, 1 / 2 ≤ w t := fun w => by
    have := aux_sym_4050 w.embedding; rwa [w.norm_embedding_eq] at this
  have aux_sym_9449 : t ≠ 0 := by
    intro h0
    have := h_step_32630 (inferInstance : Nonempty (InfinitePlace F)).some
    rw [h0, map_zero] at this; norm_num at this
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have h_step_41279 : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  have h_step_40752 : 1 + Real.log |(discr F : ℝ)| ≤ Y := by linarith
  have h_step_29497 : 0 ≤ Y := by linarith
  have hh : 0 ≤ aux_sym_4157.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  obtain ⟨x, u, hu0, hx, h_step_47125⟩ := aux_lem_593 aux_sym_9449 hm hS hY
  obtain ⟨h_step_35506, h_step_45524⟩ := aux_le_lem_7895 h_step_32630 aux_sym_9449 hu0 hx h_step_47125
  obtain ⟨L, hL⟩ : ∃ L, aux_sym_4157.ht t + 2 * m * Y = L := ⟨_, rfl⟩
  rw [hL] at h_step_47125 h_step_35506
  have h_step_14704 : 0 ≤ L := by rw [← hL]; positivity
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hxF : (x : F) ≠ 0 := by rw [hx]; exact mul_ne_zero aux_sym_9449 (pow_ne_zero _ huF)
  have hx0 : x ≠ 0 := fun h0 => hxF (by rw [h0]; rfl)
  have hwx : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L := fun w => by
    have hwt : w t ≤ Real.exp (Real.log (max 1 (w t))) := by
      rw [Real.exp_log (by positivity)]; exact le_max_right _ _
    rw [hx, map_mul]
    calc w t * w ((u : F) ^ m) ≤ Real.exp (Real.log (max 1 (w t))) * Real.exp (L - Real.log (max 1 (w t))) :=
          mul_le_mul hwt (h_step_47125 w) (w.1.nonneg _) (Real.exp_pos _).le
      _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
  have h_step_52878 : aux_sym_5167.aux_sym_349.aux_sym_2211 x ≤ L := aux_sym_5167.F.le_of_place_exp_lem_2 x L h_step_14704 hwx
  have hwu : ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (L / m) := fun w => by
    have h1 : w (u : F) ^ m ≤ Real.exp (L / m) ^ m := by
      rw [← map_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
      refine (h_step_47125 w).trans (Real.exp_le_exp.2 ?_)
      linarith [Real.log_nonneg (le_max_left 1 (w t))]
    exact (pow_le_pow_iff_left₀ (w.1.nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 h1
  have h_step_19705 : aux_sym_5167.aux_sym_349.aux_sym_2211 u ≤ L / m := aux_sym_5167.F.le_of_place_exp_lem_2 u _ (div_nonneg h_step_14704 h_step_8699.le) hwu
  have h_step_35395 : (m : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_2211 u ≤ L := by
    have := mul_le_mul_of_nonneg_left h_step_19705 h_step_8699.le
    rwa [mul_div_cancel₀ _ hm0] at this
  obtain ⟨aux_sym_2105, h_step_37854⟩ : ∃ aux_sym_2105 : Ideal (𝓞 F), Ideal.span {x, u ^ m} = aux_sym_2105 := ⟨_, rfl⟩
  rw [h_step_37854] at h_step_35506
  have h_step_41049 : aux_sym_2105 ≠ ⊥ := by
    intro h0
    have : x ∈ aux_sym_2105 := h_step_37854 ▸ Ideal.subset_span (by simp)
    rw [h0, Ideal.mem_bot] at this; exact hx0 this
  have h_step_19160 : Ideal.absNorm aux_sym_2105 ≠ 0 := fun h0 => h_step_41049 (Ideal.absNorm_eq_zero_iff.1 h0)
  have h_step_22648 : (0 : ℝ) < Ideal.absNorm aux_sym_2105 := by exact_mod_cast Nat.pos_of_ne_zero h_step_19160
  have h_step_53104 : Real.log (Ideal.absNorm aux_sym_2105 : ℝ) ≤ 2 * m * (finrank ℚ F : ℝ) * Y := by
    have e : (finrank ℚ F : ℝ) * (L - aux_sym_4157.ht t) = 2 * m * (finrank ℚ F : ℝ) * Y := by rw [← hL]; ring
    linarith
  have h_step_12847 : (((Ideal.absNorm aux_sym_2105 : ℕ) : 𝓞 F) : F) = ((Ideal.absNorm aux_sym_2105 : ℤ) : F) := by push_cast; rfl
  have h_step_42311 : house ((((Ideal.absNorm aux_sym_2105 : ℕ) : 𝓞 F)) : F) = Ideal.absNorm aux_sym_2105 := by
    rw [h_step_12847, house_intCast]; simp
  have hmem : ((Ideal.absNorm aux_sym_2105 : ℕ) : 𝓞 F) ∈ Ideal.span {u, x} := by
    have h1 : aux_sym_2105 ≤ Ideal.span {u, x} := by
      rw [← h_step_37854, Ideal.span_le]
      intro z hz
      rcases hz with rfl | hz
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hz; rw [hz]
        exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) m (by omega)
    exact h1 (Ideal.absNorm_mem aux_sym_2105)
  have h_step_50965 : Y ≤ m * Y := le_mul_of_one_le_left h_step_29497 hm1
  have h_step_33477 : 1 + Real.log |(discr F : ℝ)| ≤ 2 * m * Y := by linarith
  have hxh : house (x : F) ≤ Real.exp (aux_sym_4157.ht t + 2 * m * Y) :=
    (aux_sym_5167.D.AuxNs6790.exp_le_lem_274 x).trans (Real.exp_le_exp.2 (by linarith))
  have h_step_20032 : house (u : F) ≤ Real.exp (aux_sym_4157.ht t + 2 * (2 * m * Y)) := by
    refine (aux_sym_5167.D.AuxNs6790.exp_le_lem_274 u).trans (Real.exp_le_exp.2 ?_)
    have aux_sym_755 : L / m = aux_sym_4157.ht t / m + 2 * Y := by rw [← hL]; field_simp
    have aux_sym_6595 : aux_sym_4157.ht t / m ≤ aux_sym_4157.ht t := div_le_self hh hm1
    linarith
  have h_step_20972 : house (((Ideal.absNorm aux_sym_2105 : ℕ) : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * (2 * m * Y)) := by
    rw [h_step_42311, ← Real.exp_log h_step_22648]
    refine Real.exp_le_exp.2 ?_
    have e : (finrank ℚ F : ℝ) * (2 * m * Y) = 2 * m * (finrank ℚ F : ℝ) * Y := by ring
    linarith
  have h_step_53842 : (0 : ℝ) < |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
    abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.2 hx0)
  have h_step_21100 : Real.exp (finrank ℚ F * aux_sym_4157.ht t - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log h_step_53842]; exact Real.exp_le_exp.2 (by unfold aux_sym_5167.F.aux_sym_4393 at h_step_45524; linarith)
  have aux_sym_2101 : aux_sym_5167.F.aux_sym_4393 x ≤ aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) := by
    unfold aux_sym_5167.F.aux_sym_4393 aux_sym_5167.aux_sym_17; exact Real.log_le_log h_step_53842 (le_max_right _ _)
  obtain ⟨u₁, aux_sym_2424, hrel, hu₂, hu₁⟩ :=
    aux_sym_5167.D.AuxNs6790.finrank_exp_le_of_ideal_lem x u _ hx0 hh h_step_33477 hxh h_step_20032 h_step_20972 h_step_21100 hmem
  obtain ⟨c1, c2, aux_sym_10146⟩ := aux_le_lem_15 h_step_47959 hm1
  have h_step_24082 : aux_sym_5167.aux_sym_349.aux_sym_2211 ((Ideal.absNorm aux_sym_2105 : ℕ) : 𝓞 F) = Real.log (Ideal.absNorm aux_sym_2105 : ℝ) := by
    unfold aux_sym_5167.aux_sym_349.aux_sym_2211
    rw [h_step_42311, max_eq_right (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h_step_19160)]
  have hb1 : 2 * m * Y ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have : 2 * (m : ℝ) ≤ 2 * m * finrank ℚ F := le_mul_of_one_le_right (by positivity) h_step_47959
    exact mul_le_mul_of_nonneg_right (this.trans c1) h_step_29497
  have hb2 : (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * (2 * m * Y) ≤
      (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_right c2 h_step_29497; linarith
  have h_step_52102 : (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * (2 * m * Y) ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y := by
    have := mul_le_mul_of_nonneg_right aux_sym_10146 h_step_29497; linarith
  have h_step_34045 : 2 * m * (finrank ℚ F : ℝ) * Y ≤ (10 * m * (finrank ℚ F : ℝ)) ^ 3 * Y :=
    mul_le_mul_of_nonneg_right c1 h_step_29497
  have aux_sym_969 : 0 ≤ (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * (2 * m * Y) := by positivity
  have aux_sym_9068 : 0 ≤ (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * (2 * m * Y) := by positivity
  refine ⟨x, u, u₁, aux_sym_2424, ((Ideal.absNorm aux_sym_2105 : ℕ) : 𝓞 F), hx, hx0, hu0, ?_, hrel.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun r : 𝓞 F => (r : F)) h0
    simp only [h_step_12847, map_zero] at this
    exact h_step_19160 (by exact_mod_cast this)
  · linarith
  · linarith
  · have := aux_sym_5167.D.AuxNs6790.aux_le_lem_2355 u₁ (by linarith) hu₁; linarith
  · have := aux_sym_5167.D.AuxNs6790.aux_le_lem_2355 aux_sym_2424 (by linarith) hu₂; linarith
  · rw [h_step_24082]; linarith
  · linarith

end aux_sym_5167.AuxNs4750
