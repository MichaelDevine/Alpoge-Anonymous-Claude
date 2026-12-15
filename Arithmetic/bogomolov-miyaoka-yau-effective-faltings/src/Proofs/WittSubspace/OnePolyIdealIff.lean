import Proofs.WittSubspace.OneWittSubspaceNs76
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLe
import Proofs.CoreArithmetic.Data2LogAbsEq
import Proofs.CoreArithmetic.AllDegreesFormLogLe1510

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.One
open NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

namespace WittSubspaceNs1198

variable {F : Type} [Field F] [NumberField F]

theorem poly_ideal_iff_lem (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (k : ℕ) :
    z ∈ v.asIdeal ^ k ↔ k ≤ nat_deg_exists_lem v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, nat_deg_exists_lem]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity

theorem artin_galois_ne_zero_lem_4 (v : HeightOneSpectrum (𝓞 F)) {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) :
    nat_deg_exists_lem v (x * z) = nat_deg_exists_lem v x + nat_deg_exists_lem v z := by
  have hxz : x * z ≠ 0 := mul_ne_zero hx hz
  apply le_antisymm
  · by_contra h
    push_neg at h
    have h1 : x * z ∈ v.asIdeal ^ (nat_deg_exists_lem v x + nat_deg_exists_lem v z + 1) := (poly_ideal_iff_lem v hxz _).2 h
    have hx1 : x ∉ v.asIdeal ^ (nat_deg_exists_lem v x + 1) := fun hm => by
      have := (poly_ideal_iff_lem v hx _).1 hm; omega
    have matrix_linear_eq_lem_13028 : z ∉ v.asIdeal ^ (nat_deg_exists_lem v z + 1) := fun hm => by
      have := (poly_ideal_iff_lem v hz _).1 hm; omega
    have hp := HeightOneSpectrum.prime v
    rw [← Ideal.dvd_span_singleton, ← Ideal.span_singleton_mul_span_singleton] at h1
    have hxs : ¬ v.asIdeal ^ (nat_deg_exists_lem v x + 1) ∣ Ideal.span {x} := fun hd => hx1 (Ideal.dvd_span_singleton.1 hd)
    have hzs : ¬ v.asIdeal ^ (nat_deg_exists_lem v z + 1) ∣ Ideal.span {z} := fun hd => matrix_linear_eq_lem_13028 (Ideal.dvd_span_singleton.1 hd)
    have hxd : v.asIdeal ^ nat_deg_exists_lem v x ∣ Ideal.span {x} := Ideal.dvd_span_singleton.2 ((poly_ideal_iff_lem v hx _).2 le_rfl)
    have h_diff_hyp_86 : v.asIdeal ^ nat_deg_exists_lem v z ∣ Ideal.span {z} := Ideal.dvd_span_singleton.2 ((poly_ideal_iff_lem v hz _).2 le_rfl)
    obtain ⟨A, hA⟩ := hxd
    obtain ⟨B, hB⟩ := h_diff_hyp_86
    rw [hA, hB, show nat_deg_exists_lem v x + nat_deg_exists_lem v z + 1 = nat_deg_exists_lem v x + nat_deg_exists_lem v z + 1 from rfl] at h1
    have hA' : ¬ v.asIdeal ∣ A := fun hd => hxs (by rw [hA, pow_succ]; exact mul_dvd_mul_left _ hd)
    have hB' : ¬ v.asIdeal ∣ B := fun hd => hzs (by rw [hB, pow_succ]; exact mul_dvd_mul_left _ hd)
    have h2 : v.asIdeal ^ (nat_deg_exists_lem v x + nat_deg_exists_lem v z) * v.asIdeal ∣ v.asIdeal ^ (nat_deg_exists_lem v x + nat_deg_exists_lem v z) * (A * B) := by
      rw [← pow_succ]; convert h1 using 1; ring
    have coeff_ne_zero_of_val_lem : v.asIdeal ^ (nat_deg_exists_lem v x + nat_deg_exists_lem v z) ≠ 0 := pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact v.ne_bot)
    have h3 := (mul_dvd_mul_iff_left coeff_ne_zero_of_val_lem).1 h2
    rcases hp.dvd_or_dvd h3 with h4 | h4
    · exact hA' h4
    · exact hB' h4
  · rw [← poly_ideal_iff_lem v hxz, pow_add]
    exact Ideal.mul_mem_mul ((poly_ideal_iff_lem v hx _).2 le_rfl) ((poly_ideal_iff_lem v hz _).2 le_rfl)

theorem artin_galois_eq_lem_18 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (k : ℕ) : nat_deg_exists_lem v (x ^ k) = k * nat_deg_exists_lem v x := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    apply Nat.eq_zero_of_le_zero
    by_contra h
    have := (poly_ideal_iff_lem v one_ne_zero 1).2 (by omega)
    rw [pow_one] at this
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  | succ k ih => rw [pow_succ, artin_galois_ne_zero_lem_4 v (pow_ne_zero _ hx) hx, ih]; ring

theorem artin_galois_exists_of_deg_lem (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    ∃ c : 𝓞 F, c ∈ v.asIdeal ^ k ∧ c ∉ v.asIdeal ^ (k + 1) :=
  SetLike.exists_of_lt (Ideal.pow_right_strictAnti v.asIdeal v.ne_bot v.isPrime.ne_top (Nat.lt_succ_self k))

theorem witt_subspace_eq_of_prime_spectrum_ideal_lem_6 (v : HeightOneSpectrum (𝓞 F)) {z c : 𝓞 F} {k : ℕ} (hz : z ≠ 0) (hc : c ∈ v.asIdeal ^ k)
    (hc' : c ∉ v.asIdeal ^ (k + 1)) (h : z - c ∈ v.asIdeal ^ (k + 1)) : nat_deg_exists_lem v z = k := by
  have hle : v.asIdeal ^ (k + 1) ≤ v.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
  have h1 : z ∈ v.asIdeal ^ k := by
    have := Ideal.add_mem _ (hle h) hc
    rwa [sub_add_cancel] at this
  have h2 : z ∉ v.asIdeal ^ (k + 1) := fun hm => hc' (by
    have := Ideal.sub_mem _ hm h
    rwa [sub_sub_cancel] at this)
  have a1 := (poly_ideal_iff_lem v hz _).1 h1
  have a2 : ¬ k + 1 ≤ nat_deg_exists_lem v z := fun hh => h2 ((poly_ideal_iff_lem v hz _).2 hh)
  omega

theorem ideal_dvd_of_prime_spectrum_lem_2 (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) :
    v.asIdeal ^ nat_deg_exists_lem v z ∣ Ideal.span {z} :=
  Ideal.dvd_span_singleton.2 ((poly_ideal_iff_lem v hz _).2 le_rfl)

theorem ideal_coprime_prop_of_fin_place_lem {v w : HeightOneSpectrum (𝓞 F)} (h : v ≠ w) (a b : ℕ) :
    IsCoprime (v.asIdeal ^ a) (w.asIdeal ^ b) := by
  apply IsCoprime.pow
  rw [Ideal.isCoprime_iff_sup_eq]
  exact Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => h (HeightOneSpectrum.ext e)

theorem ideal_prod_mem_of_prime_spectrum_lem_4 (S : Finset (HeightOneSpectrum (𝓞 F))) (k : HeightOneSpectrum (𝓞 F) → ℕ) (J : Ideal (𝓞 F))
    (h : ∀ v ∈ S, v.asIdeal ^ k v ∣ J) : ∏ v ∈ S, v.asIdeal ^ k v ∣ J :=
  Finset.prod_dvd_of_coprime (fun v _ w _ hvw => ideal_coprime_prop_of_fin_place_lem hvw _ _) h

theorem ideal_ne_lem_18 {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) (h : ∀ v, nat_deg_exists_lem v x ≤ nat_deg_exists_lem v z) : x ∣ z := by
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hs
  by_cases hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) =>
      v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {x})).Finite
  · rw [finprod_eq_prod _ hfin] at hfac
    rw [← hfac]
    exact ideal_prod_mem_of_prime_spectrum_lem_4 _ (fun v => nat_deg_exists_lem v x) _ fun v _ => Ideal.dvd_span_singleton.2 ((poly_ideal_iff_lem v hz _).2 (h v))
  · rw [finprod_of_infinite_mulSupport hfin] at hfac
    rw [← hfac]
    exact one_dvd _

theorem prime_spectrum_ideal_norm_ne_zero_of_inf_place_lem (w : InfinitePlace F) (x : F) : 0 ≤ w x := w.1.nonneg x

theorem ideal_norm_ideal_le_of_prime_spectrum_lem_34 (S : Finset (HeightOneSpectrum (𝓞 F))) {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ v ∈ S, (nat_deg_exists_lem v z : ℝ) * mass_2 v ≤ Real.log (Ideal.absNorm (Ideal.span {z})) := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_step_hyp_42908 := ideal_prod_mem_of_prime_spectrum_lem_4 S (fun v => nat_deg_exists_lem v z) _ fun v _ => ideal_dvd_of_prime_spectrum_lem_2 v hz
  have hpos : 0 < Ideal.absNorm (Ideal.span {z}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hN := Nat.le_of_dvd hpos (map_dvd Ideal.absNorm h_step_hyp_42908)
  rw [map_prod] at hN
  simp only [map_pow] at hN
  have core_arithmetic_eq_lem_15176 : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v => by
    exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  calc ∑ v ∈ S, (nat_deg_exists_lem v z : ℝ) * mass_2 v = Real.log (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ nat_deg_exists_lem v z) := by
        rw [Real.log_prod (fun v _ => (pow_pos (core_arithmetic_eq_lem_15176 v) _).ne')]
        exact Finset.sum_congr rfl fun v _ => by rw [Real.log_pow, mass_2]
    _ ≤ _ := Real.log_le_log (Finset.prod_pos fun v _ => pow_pos (core_arithmetic_eq_lem_15176 v) _) (by exact_mod_cast hN)

theorem ideal_norm_ideal_le_of_fin_place_lem_44 {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {z})) ≤ finrank ℚ F * logHeightFinrankDef_2 z := by
  obtain ⟨-, h1, -, -, h2⟩ := PolynomialRingsNs232.Data2.finrank_lt_lem_14 F z z hz hz
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, h2]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

theorem witt_subspace_eq_zero_lem_246 : logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by simp [logHeightFinrankDef_2, NumberField.house]

theorem abs_le_lem_486 (x : 𝓞 F) (k : ℕ) : logHeightFinrankDef_2 (x ^ k) ≤ k * logHeightFinrankDef_2 x := by
  induction k with
  | zero => simp [witt_subspace_eq_zero_lem_246]
  | succ k ih =>
    rw [pow_succ]
    have := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.core_arithmetic_eq_lem_19088 F (x ^ k) x).1
    push_cast
    linarith

theorem inf_place_le_lem_24 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x w.embedding

theorem witt_subspace_le_of_inf_place_lem_12 (x : F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [NumberField.canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem log_le_of_inf_place_lem_30 {z : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (z : F) ≤ B) :
    logHeightFinrankDef_2 z ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le hB (witt_subspace_le_of_inf_place_lem_12 _ B (by linarith) h))

theorem log_le_of_inf_place_lem (w : InfinitePlace F) (z : 𝓞 F) : Real.posLog (w (z : F)) ≤ logHeightFinrankDef_2 z := by
  rw [Real.posLog_eq_log_max_one (prime_spectrum_ideal_norm_ne_zero_of_inf_place_lem w _)]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (inf_place_le_lem_24 w _))

theorem abs_le_lem_602 (x : ℝ) (k : ℕ) : Real.posLog (x ^ k) ≤ k * Real.posLog x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have := Real.posLog_mul (x := x ^ k) (y := x)
    push_cast
    linarith

theorem inf_place_log_prop_of_abs_lem {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem log_height_sum_le_of_fin_place_lem_2 (z : 𝓞 F) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F)) ≤ finrank ℚ F * logHeightFinrankDef_2 z := by
  calc _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * logHeightFinrankDef_2 z :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (log_le_of_inf_place_lem w z) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast InfinitePlace.sum_mult_eq

theorem inf_place_finrank_le_of_sum_lem {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F))⁻¹ ≤ finrank ℚ F * logHeightFinrankDef_2 z := by
  have h1 : ∀ w : InfinitePlace F, Real.posLog (w (z : F))⁻¹ = Real.posLog (w (z : F)) - Real.log (w (z : F)) :=
    fun w => by have := Real.posLog_sub_posLog_inv (x := w (z : F)); linarith
  simp only [h1, mul_sub, Finset.sum_sub_distrib]
  have h2 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
    rw [← inf_place_log_prop_of_abs_lem hz]
    obtain ⟨h0, -, -, -, h3⟩ := PolynomialRingsNs232.Data2.finrank_lt_lem_14 F z z hz hz
    rw [h3]
    exact mul_nonneg (Nat.cast_nonneg _) h0
  linarith [log_height_sum_le_of_fin_place_lem_2 z]

end WittSubspaceNs1198

open WittSubspaceNs1198 in
theorem polynomial_rings_eq_lem_4570 : WittSubspaceNs1198 := by
  intro hP F _ _ x Δ θ a b r f S y hb hf hS
  have he1 : 1 ≤ f.e := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · exact Nat.le_add_left 1 _
  have hw : f.mvpolyPolyIdealDef = ![4, 8 * f.e + 9, 12 * f.e + 8] := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · rfl
  set l : 𝓞 F := poly_eq_lem_2 f.1 a b with hl
  have h_ne_zero_hyp_608 : l ≠ 0 := hb.eq.2 f.1
  obtain ⟨-, -, h_le_hyp_10234, hθ⟩ := hb.mem
  have h_le_hyp_7220 : logHeightFinrankDef_2 l ≤ θ := hb.le.2 f.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set L := Real.log (3 * finrankExpDef_4 F) with h_log_abs_hyp_20
  have hμ : 1 ≤ 3 * finrankExpDef_4 F := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have h2 : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp (log_le_lem_1510 F)
    unfold finrankExpDef_4
    nlinarith
  have hL : 0 ≤ L := Real.log_nonneg hμ
  have hP0 : 0 ≤ logHeightFinrankDef_2 Δ := log_height_ne_zero_lem_4 Δ
  have h_ne_zero_hyp_2022 : 0 ≤ θ := by linarith
  have h_sum_hyp_258 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ mass_2 v := fun v => Real.log_natCast_nonneg _
  have h_sum_mem_hyp_100 : ∑ v ∈ S, (y v : ℝ) * mass_2 v ≤ finrank ℚ F * θ := by
    calc ∑ v ∈ S, (y v : ℝ) * mass_2 v ≤ ∑ v ∈ S, (nat_deg_exists_lem v l : ℝ) * mass_2 v := by
          refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => mul_le_mul_of_nonneg_right ?_ (h_sum_hyp_258 v)
          have h1 := (hS v core_arithmetic_eq_lem_15176).2.2
          have h2 : y v ≤ f.e * y v := Nat.le_mul_of_pos_left _ he1
          exact_mod_cast h2.trans h1
      _ ≤ Real.log (Ideal.absNorm (Ideal.span {l})) := ideal_norm_ideal_le_of_prime_spectrum_lem_34 S h_ne_zero_hyp_608
      _ ≤ finrank ℚ F * logHeightFinrankDef_2 l := ideal_norm_ideal_le_of_fin_place_lem_44 h_ne_zero_hyp_608
      _ ≤ finrank ℚ F * θ := mul_le_mul_of_nonneg_left h_le_hyp_7220 hd.le
  choose c hc using fun (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) => artin_galois_exists_of_deg_lem v k
  have h_ideal_hyp_68 : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨Y, h_mem_hyp_2608, h_mem_hyp_274, h_step_hyp_48268, h_step_hyp_5208⟩ := hP F S (fun v => c v (y v)) (fun v => y v + 1) (Ideal.span {Δ}) 0
      (2 * θ + logHeightFinrankDef_2 Δ) h_ideal_hyp_68 (by
        have h1 : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * mass_2 v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * mass_2 v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_
          have : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v core_arithmetic_eq_lem_15176).1
          push_cast
          nlinarith [h_sum_hyp_258 v]
        have h2 := ideal_norm_ideal_le_of_fin_place_lem_44 h_le_hyp_10234
        simp only [map_zero, Real.posLog_zero, mul_zero, Finset.sum_const_zero, add_zero]
        nlinarith)
  have h_mem_hyp_1488 : ∀ v ∈ S, nat_deg_exists_lem v Y = y v := fun v core_arithmetic_eq_lem_15176 =>
    witt_subspace_eq_of_prime_spectrum_ideal_lem_6 v h_mem_hyp_2608 (hc v (y v)).1 (hc v (y v)).2 (h_mem_hyp_274 v core_arithmetic_eq_lem_15176)
  have h_step_hyp_41574 : logHeightFinrankDef_2 Y ≤ L + (2 * θ + logHeightFinrankDef_2 Δ) := by
    have hB : 1 ≤ 3 * finrankExpDef_4 F * Real.exp (2 * θ + logHeightFinrankDef_2 Δ) := by
      have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * θ + logHeightFinrankDef_2 Δ)
      nlinarith
    have := log_le_of_inf_place_lem_30 hB fun w => by
      have h := h_step_hyp_5208 w
      simp only [map_zero, max_eq_left (zero_le_one' ℝ), mul_one] at h
      exact h
    rwa [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at this
  have h_dvd_hyp_92 : Δ ∣ Y := ideal_ne_lem_18 h_le_hyp_10234 h_mem_hyp_2608 fun v => by
    by_cases core_arithmetic_eq_lem_15176 : v ∈ S
    · rw [h_mem_hyp_1488 v core_arithmetic_eq_lem_15176]; exact (hS v core_arithmetic_eq_lem_15176).2.1
    · exact (poly_ideal_iff_lem v h_mem_hyp_2608 _).1 (h_step_hyp_48268 v core_arithmetic_eq_lem_15176 _ (ideal_dvd_of_prime_spectrum_lem_2 v h_le_hyp_10234))
  have h_ne_zero_hyp_1548 : Y ^ f.e ≠ 0 := pow_ne_zero _ h_mem_hyp_2608
  have h_ne_zero_hyp_1884 : Δ * Y ^ f.e ≠ 0 := mul_ne_zero h_le_hyp_10234 h_ne_zero_hyp_1548
  have h_step_hyp_59144 : (Y : F) ≠ 0 := by exact_mod_cast h_mem_hyp_2608
  set η : F := (l : F) / (Y : F) ^ f.e with hη
  set ν : ℝ := 3 * θ + logHeightFinrankDef_2 Δ + 2 * f.e * logHeightFinrankDef_2 Y with hν
  have h_submodule_hyp_10 : Ideal.span {Δ * Y ^ f.e} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_sum_hyp_152 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w η) ≤
      finrank ℚ F * logHeightFinrankDef_2 l + f.e * (finrank ℚ F * logHeightFinrankDef_2 Y) := by
    have h1 : ∀ w : InfinitePlace F,
        Real.posLog (w η) ≤ Real.posLog (w (l : F)) + f.e * Real.posLog (w (Y : F))⁻¹ := fun w => by
      rw [hη, map_div₀, map_pow, div_eq_mul_inv, ← inv_pow]
      have := abs_le_lem_602 (w (Y : F))⁻¹ f.e
      have := Real.posLog_mul (x := w (l : F)) (y := (w (Y : F))⁻¹ ^ f.e)
      linarith
    have hi : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
    calc _ ≤ ∑ w : InfinitePlace F, ((w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ((w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹)) := Finset.sum_le_sum fun w _ => by
            have := mul_le_mul_of_nonneg_left (h1 w) (Nat.cast_nonneg (α := ℝ) w.mult)
            linarith
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹ := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
            have := log_height_sum_le_of_fin_place_lem_2 l
            have := mul_le_mul_of_nonneg_left (inf_place_finrank_le_of_sum_lem h_mem_hyp_2608) hi
            linarith
  obtain ⟨n, core_arithmetic_le_lem_1142, hnS, h_step_hyp_47692, h_eq_hyp_8556⟩ := hP F S (fun v => c v (nat_deg_exists_lem v Δ)) (fun v => nat_deg_exists_lem v Δ + 1)
      (Ideal.span {Δ * Y ^ f.e}) η ν h_submodule_hyp_10 (by
        have h1 : ∑ v ∈ S, ((nat_deg_exists_lem v Δ + 1 : ℕ) : ℝ) * mass_2 v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * mass_2 v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_
          have h1 : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v core_arithmetic_eq_lem_15176).1
          have h2 : (nat_deg_exists_lem v Δ : ℝ) ≤ y v := by exact_mod_cast (hS v core_arithmetic_eq_lem_15176).2.1
          push_cast
          nlinarith [h_sum_hyp_258 v]
        have h2 := ideal_norm_ideal_le_of_fin_place_lem_44 h_ne_zero_hyp_1884
        have h3 : logHeightFinrankDef_2 (Δ * Y ^ f.e) ≤ logHeightFinrankDef_2 Δ + f.e * logHeightFinrankDef_2 Y := by
          have := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.core_arithmetic_eq_lem_19088 F Δ (Y ^ f.e)).1
          have := abs_le_lem_486 Y f.e
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hd.le
        have h5 := mul_le_mul_of_nonneg_left h_le_hyp_7220 hd.le
        rw [hν]
        nlinarith)
  have h_mem_hyp_3764 : ∀ v ∈ S, nat_deg_exists_lem v n = nat_deg_exists_lem v Δ := fun v core_arithmetic_eq_lem_15176 =>
    witt_subspace_eq_of_prime_spectrum_ideal_lem_6 v core_arithmetic_le_lem_1142 (hc v (nat_deg_exists_lem v Δ)).1 (hc v (nat_deg_exists_lem v Δ)).2 (hnS v core_arithmetic_eq_lem_15176)
  have h_le_hyp_1438 : ∀ v ∉ S, nat_deg_exists_lem v Δ + f.e * nat_deg_exists_lem v Y ≤ nat_deg_exists_lem v n := fun v core_arithmetic_eq_lem_15176 => by
    have := (poly_ideal_iff_lem v core_arithmetic_le_lem_1142 _).1 (h_step_hyp_47692 v core_arithmetic_eq_lem_15176 _ (ideal_dvd_of_prime_spectrum_lem_2 v h_ne_zero_hyp_1884))
    rwa [artin_galois_ne_zero_lem_4 v h_le_hyp_10234 h_ne_zero_hyp_1548, artin_galois_eq_lem_18 v h_mem_hyp_2608] at this
  have log_height_le_lem_26 : Y ^ f.e ∣ n * l := ideal_ne_lem_18 h_ne_zero_hyp_1548 (mul_ne_zero core_arithmetic_le_lem_1142 h_ne_zero_hyp_608) fun v => by
    rw [artin_galois_eq_lem_18 v h_mem_hyp_2608, artin_galois_ne_zero_lem_4 v core_arithmetic_le_lem_1142 h_ne_zero_hyp_608]
    by_cases core_arithmetic_eq_lem_15176 : v ∈ S
    · rw [h_mem_hyp_1488 v core_arithmetic_eq_lem_15176]
      have := (hS v core_arithmetic_eq_lem_15176).2.2
      generalize f.e * y v = P at *
      omega
    · have := h_le_hyp_1438 v core_arithmetic_eq_lem_15176
      generalize f.e * nat_deg_exists_lem v Y = P at *
      omega
  obtain ⟨E, hE⟩ := log_height_le_lem_26
  have h_step_hyp_4904 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero core_arithmetic_le_lem_1142 h_ne_zero_hyp_608 hE
  have h_step_hyp_42890 : ∀ v, nat_deg_exists_lem v n + nat_deg_exists_lem v l = f.e * nat_deg_exists_lem v Y + nat_deg_exists_lem v E := fun v => by
    have := congrArg (nat_deg_exists_lem v) hE
    rwa [artin_galois_ne_zero_lem_4 v core_arithmetic_le_lem_1142 h_ne_zero_hyp_608, artin_galois_ne_zero_lem_4 v h_ne_zero_hyp_1548 h_step_hyp_4904, artin_galois_eq_lem_18 v h_mem_hyp_2608] at this
  have h_tot_deg_le_hyp_76 : Δ ∣ E := ideal_ne_lem_18 h_le_hyp_10234 h_step_hyp_4904 fun v => by
    have h1 := h_step_hyp_42890 v
    by_cases core_arithmetic_eq_lem_15176 : v ∈ S
    · rw [h_mem_hyp_3764 v core_arithmetic_eq_lem_15176, h_mem_hyp_1488 v core_arithmetic_eq_lem_15176] at h1
      have := (hS v core_arithmetic_eq_lem_15176).2.2
      generalize f.e * y v = P at *
      omega
    · have := h_le_hyp_1438 v core_arithmetic_eq_lem_15176
      generalize f.e * nat_deg_exists_lem v Y = P at *
      omega
  have h_le_hyp_13626 : Δ ∣ n := ideal_ne_lem_18 h_le_hyp_10234 core_arithmetic_le_lem_1142 fun v => by
    by_cases core_arithmetic_eq_lem_15176 : v ∈ S
    · rw [h_mem_hyp_3764 v core_arithmetic_eq_lem_15176]
    · have := h_le_hyp_1438 v core_arithmetic_eq_lem_15176
      omega
  have hB : 1 ≤ 3 * finrankExpDef_4 F * Real.exp ν := by
    have : 0 ≤ ν := by
      rw [hν]
      have := log_height_ne_zero_lem_4 Y
      positivity
    have := Real.one_le_exp this
    nlinarith
  have h_log_le_hyp_1030 : Real.log (3 * finrankExpDef_4 F * Real.exp ν) = L + ν := by
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hnle : logHeightFinrankDef_2 n ≤ L + ν := by
    rw [← h_log_le_hyp_1030]
    exact log_le_of_inf_place_lem_30 hB fun w =>
      le_trans (le_mul_of_one_le_right (prime_spectrum_ideal_norm_ne_zero_of_inf_place_lem w _) (le_max_left _ _)) (h_eq_hyp_8556 w)
  have hEF : (E : F) = (n : F) * η := by
    have h : ((n * l : 𝓞 F) : F) = ((Y ^ f.e * E : 𝓞 F) : F) := by rw [hE]
    push_cast at h
    rw [hη, mul_div_assoc', eq_div_iff (pow_ne_zero _ h_step_hyp_59144), h]
    ring
  have h_le_hyp_8260 : logHeightFinrankDef_2 E ≤ L + ν := by
    rw [← h_log_le_hyp_1030]
    refine log_le_of_inf_place_lem_30 hB fun w => le_trans ?_ (h_eq_hyp_8556 w)
    rw [hEF, map_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (prime_spectrum_ideal_norm_ne_zero_of_inf_place_lem w _)
  have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
  have mvpoly_poly_tot_deg_le_lem_206 : (f.e : ℝ) * logHeightFinrankDef_2 Y ≤ f.e * (L + 2 * θ + logHeightFinrankDef_2 Δ) := mul_le_mul_of_nonneg_left (by linarith) matrix_linear_eq_zero_lem_1390
  have h_le_hyp_13092 : (f.e : ℝ) * (L + logHeightFinrankDef_2 Δ) ≤ f.e * (θ / 32) := mul_le_mul_of_nonneg_left (by linarith) matrix_linear_eq_zero_lem_1390
  have h_le_hyp_9608 : 0 ≤ (f.e : ℝ) * θ := mul_nonneg matrix_linear_eq_zero_lem_1390 h_ne_zero_hyp_2022
  have hν' : L + ν ≤ (8 * f.e + 9) * θ := by rw [hν]; nlinarith
  refine ⟨![Y, E, n], ?_, fun v core_arithmetic_eq_lem_15176 => ⟨h_mem_hyp_1488 v core_arithmetic_eq_lem_15176, h_mem_hyp_3764 v core_arithmetic_eq_lem_15176⟩⟩
  unfold ArtinGaloisNs2626
  refine ⟨fun k => ?_, ?_⟩
  · rw [hw]
    fin_cases k
    · show Y ≠ 0 ∧ Δ ∣ Y ∧ logHeightFinrankDef_2 Y ≤ ((4 : ℕ) : ℝ) * θ
      refine ⟨h_mem_hyp_2608, h_dvd_hyp_92, ?_⟩
      push_cast
      linarith
    · show E ≠ 0 ∧ Δ ∣ E ∧ logHeightFinrankDef_2 E ≤ ((8 * f.e + 9 : ℕ) : ℝ) * θ
      refine ⟨h_step_hyp_4904, h_tot_deg_le_hyp_76, ?_⟩
      push_cast
      linarith
    · show n ≠ 0 ∧ Δ ∣ n ∧ logHeightFinrankDef_2 n ≤ ((12 * f.e + 8 : ℕ) : ℝ) * θ
      refine ⟨core_arithmetic_le_lem_1142, h_le_hyp_13626, ?_⟩
      push_cast
      nlinarith
  · show n * poly_eq_lem_2 f.1 a b = Y ^ f.e * E
    exact hE

end Arithmetic2.Flat.One
