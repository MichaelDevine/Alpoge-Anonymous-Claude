import Proofs.WittSubspace.OneWittSubspaceNs76
import Proofs.WittSubspace.CoreArithmeticNs6FinPlaceLog
import Proofs.WittSubspace.FAuxFinPlaceIdeal

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.One
open NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain
open Arithmetic2.Flat.CoreArithmeticNs6.WittSubspaceNs128 (fin_place_log_le_lem witt_subspace_le_of_prime_spectrum_lem_2 artin_galois_eq_lem_102 ideal_norm_ideal_mem_of_prime_spectrum_lem_12 log_abs_mem_of_prime_spectrum_ideal_lem inf_place_log_prop_of_abs_lem
  inf_place_le_lem_24 inf_place_le_lem inf_place_sum_le_lem)

namespace WittSubspaceNs128
variable {F : Type} [Field F] [NumberField F]

def IsWittSubspaceLePred156 (o : Fin 3 → ℕ) : Fin 3 :=
  if o 1 ≤ o 0 then (if o 2 ≤ o 0 then 0 else 2) else (if o 2 ≤ o 1 then 1 else 2)

def IsWittSubspaceLePred162 (V : Fin 3 → ℝ) : Fin 3 :=
  if V 0 ≤ V 1 then (if V 0 ≤ V 2 then 0 else 2) else (if V 1 ≤ V 2 then 1 else 2)

theorem witt_subspace_lt_lem_112 (o : Fin 3 → ℕ) : o (IsWittSubspaceLePred156 o) = max (o 0) (max (o 1) (o 2)) := by
  unfold IsWittSubspaceLePred156
  split_ifs <;> omega

theorem complex_analytic_eq_zero_of_diff_lem {R : Type} [CommRing R] (a b : R) : poly_eq_lem_2 0 a b = b := by simp [poly_eq_lem_2, matrix_linear_exists_of_poly_lem]

theorem witt_subspace_eq_lem_3088 {R : Type} [CommRing R] (a b : R) : poly_eq_lem_2 1 a b = b - a := by simp [poly_eq_lem_2, matrix_linear_exists_of_poly_lem]

theorem zmod_eq_lem_1008 {R : Type} [CommRing R] (a b : R) : poly_eq_lem_2 2 a b = b + a := by simp [poly_eq_lem_2, matrix_linear_exists_of_poly_lem]

theorem artin_galois_ne_zero_lem_4 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    nat_deg_exists_lem v (x * y) = nat_deg_exists_lem v x + nat_deg_exists_lem v y := by
  unfold nat_deg_exists_lem
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  rw [Ideal.span_singleton_mul_span_singleton]
  exact FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top)
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy)

theorem inf_place_eq_lem : ((2 : 𝓞 F) : F) = 2 := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat]

theorem inf_place_log_exp_le_lem (w : InfinitePlace F) : w (2 : F) = 2 := by
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

theorem log_le_of_exp_lem_14 {P A B θ : ℝ} (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (h1 : P ≤ 2 * Real.exp θ)
    (h2 : P * P ≤ 8 * (A * B)) : 3 * Real.log P ≤ Real.log A + Real.log B + θ + 4 := by
  have e1 : Real.log (2 * Real.exp θ) = Real.log 2 + θ := by
    rw [Real.log_mul two_ne_zero (Real.exp_pos θ).ne', Real.log_exp]
  have e2 : Real.log (8 * (A * B)) = 3 * Real.log 2 + (Real.log A + Real.log B) := by
    rw [Real.log_mul (by norm_num) (mul_pos hA hB).ne', Real.log_mul hA.ne' hB.ne',
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have matrix_linear_eq_lem_9940 : Real.log (P * P) = 2 * Real.log P := by rw [Real.log_mul hP.ne' hP.ne']; ring
  have l1 := Real.log_le_log hP h1
  have sqrtNormIntegralDef := Real.log_le_log (mul_pos hP hP) h2
  have h := Real.log_two_lt_d9
  rw [e1] at l1
  rw [e2, matrix_linear_eq_lem_9940] at sqrtNormIntegralDef
  linarith

theorem sqrt_norm_sum_le_lem {P A B : ℝ} (hP : 0 ≤ P) (hA : P ≤ 3 * A) (hB : P ≤ 2 * B) : P * P ≤ 8 * (A * B) := by
  have h_ne_zero_hyp_1368 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have h := mul_le_mul hA hB hP (by linarith)
  have e : 3 * A * (2 * B) = 6 * (A * B) := by ring
  nlinarith [mul_nonneg h_ne_zero_hyp_1368 hB0]

theorem witt_subspace_prop_of_prime_lem_6 (V : Fin 3 → ℝ) (θ : ℝ) (hV : ∀ i, 0 < V i) (h0 : 2 * V 0 ≤ V 1 + V 2)
    (h1 : V 1 ≤ 2 * V 0 + V 2) (h2 : V 2 ≤ 2 * V 0 + V 1) (hθ : ∀ i, V i ≤ Real.exp θ) :
    3 * Real.log (max (V 1) (2 * V 0)) ≤
      Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (IsWittSubspaceLePred162 V))) + 4 ∧
    Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (IsWittSubspaceLePred162 V))) ≤ 3 * θ := by
  have hl : ∀ i, Real.log (V i) ≤ θ := fun i => (Real.log_le_iff_le_exp (hV i)).2 (hθ i)
  have hP : 0 < max (V 1) (2 * V 0) := lt_max_of_lt_left (hV 1)
  have e0 := hθ 0
  have e1 := hθ 1
  have hE := Real.exp_pos θ
  have hPe : max (V 1) (2 * V 0) ≤ 2 * Real.exp θ := max_le (by linarith) (by linarith)
  have convexMeasureDef_642 := hl 0
  have l1 := hl 1
  have sqrtNormIntegralDef := hl 2
  have p0 := hV 0
  have p1 := hV 1
  have p2 := hV 2
  unfold IsWittSubspaceLePred162
  split_ifs with c1 c2 matrix_linear_eq_lem_12938 <;> (try push_neg at *) <;>
    first
    | (have k := log_le_of_exp_lem_14 hP p2 p1 hPe (sqrt_norm_sum_le_lem hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := log_le_of_exp_lem_14 hP p0 p1 hPe (sqrt_norm_sum_le_lem hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := log_le_of_exp_lem_14 hP p2 p0 hPe (sqrt_norm_sum_le_lem hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)

end WittSubspaceNs128

open WittSubspaceNs128 in
theorem witt_subspace_eq_lem_2176 : WittSubspaceNs128 := by
  classical
  intro F _ _ x Δ θ a b hB
  obtain ⟨hx2, hl⟩ := hB.eq
  have hb : b ≠ 0 := by simpa [complex_analytic_eq_zero_of_diff_lem] using hl 0
  have hp : b - a ≠ 0 := by simpa [witt_subspace_eq_lem_3088] using hl 1
  have hc : b + a ≠ 0 := by simpa [zmod_eq_lem_1008] using hl 2
  have h2 : (2 : 𝓞 F) ≠ 0 := two_ne_zero
  have hq : (2 * b : 𝓞 F) ≠ 0 := mul_ne_zero h2 hb
  have h_eq_hyp_6618 : ((2 * b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hq
  have hx : x = ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
    rw [eq_div_iff h_eq_hyp_6618, ← hx2]
    push_cast [inf_place_eq_lem]
    ring
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have hz : 2 * b * (b - a) * (b + a) ≠ 0 := mul_ne_zero (mul_ne_zero hq hp) hc
  have hI : Ideal.span {2 * b * (b - a) * (b + a)} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨T, matrix_linear_mem_lem_1450⟩ : ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ v, v ∈ T ↔ 2 * b * (b - a) * (b + a) ∈ v.asIdeal :=
    ⟨(Ideal.finite_factors hI).toFinset, fun v => by
      rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
  have h_step_hyp_36198 : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∈ v.asIdeal → v ∈ T := fun v h =>
    (matrix_linear_mem_lem_1450 v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h)))
  have h_step_hyp_18184 : ∀ v : HeightOneSpectrum (𝓞 F), 2 * b ∈ v.asIdeal → v ∈ T := fun v h =>
    (matrix_linear_mem_lem_1450 v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have h_step_hyp_35922 : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ T := fun v h =>
    h_step_hyp_18184 v (Ideal.mul_mem_left _ _ h)
  have h_step_hyp_34704 : ∀ v : HeightOneSpectrum (𝓞 F), b - a ∈ v.asIdeal → v ∈ T := fun v h =>
    (matrix_linear_mem_lem_1450 v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have h_step_hyp_22288 : ∀ v : HeightOneSpectrum (𝓞 F), b + a ∈ v.asIdeal → v ∈ T := fun v h =>
    (matrix_linear_mem_lem_1450 v).2 (Ideal.mul_mem_left _ _ h)
  have MatrixLinearNs1980 : ∀ z : 𝓞 F, z ≠ 0 → (∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ T) →
      ∑ v ∈ T, (nat_deg_exists_lem v z : ℝ) * mass_2 v = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) :=
    fun z hz h_eq_hyp_6356 => (log_abs_mem_of_prime_spectrum_ideal_lem hz T h_eq_hyp_6356).trans (inf_place_log_prop_of_abs_lem hz)
  have h_eq_hyp_9764 := MatrixLinearNs1980 b hb h_step_hyp_35922
  have h_eq_hyp_3610 := MatrixLinearNs1980 (b - a) hp h_step_hyp_34704
  have h_eq_hyp_1556 := MatrixLinearNs1980 (b + a) hc h_step_hyp_22288
  have h_sum_mem_hyp_146 : ∑ v ∈ T, (nat_deg_exists_lem v (2 : 𝓞 F) : ℝ) * mass_2 v = d * Real.log 2 := by
    rw [MatrixLinearNs1980 2 h2 h_step_hyp_36198, ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [inf_place_eq_lem, inf_place_log_exp_le_lem]
  have hwq : ∀ w : InfinitePlace F, w ((2 * b : 𝓞 F) : F) = 2 * w ((b : 𝓞 F) : F) := fun w => by
    rw [show ((2 * b : 𝓞 F) : F) = 2 * ((b : 𝓞 F) : F) by push_cast [inf_place_eq_lem]; ring, map_mul, inf_place_log_exp_le_lem]
  have hpos : ∀ (w : InfinitePlace F) (z : 𝓞 F), z ≠ 0 → 0 < w (z : F) := fun w z hz =>
    w.pos_iff.mpr (by exact_mod_cast hz)
  have HH : d * AbcStatement.ht (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) +
      Real.log (Ideal.absNorm (Ideal.span {b - a, 2 * b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F))) := by
    have h_step_hyp_23480 := Arithmetic2.F.finrank_lt_lem_66 F (b - a) (2 * b) hq
    unfold Arithmetic2.F.logNorm at h_step_hyp_23480
    rw [inf_place_log_prop_of_abs_lem hq] at h_step_hyp_23480
    rw [h_step_hyp_23480, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : max 1 (w (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F))) =
        max (w ((b - a : 𝓞 F) : F)) (w ((2 * b : 𝓞 F) : F)) / w ((2 * b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpos w _ hq).le, div_self (hpos w _ hq).ne', max_comm]
    rw [← mul_add, e, Real.log_div (lt_max_of_lt_right (hpos w _ hq)).ne' (hpos w _ hq).ne', hwq]
    ring
  have h_mem_hyp_2074 : Ideal.span {b - a, 2 * b} ≠ ⊥ := by
    intro h
    have hm : 2 * b ∈ Ideal.span {b - a, 2 * b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hq hm
  have ConvexMeasureNs2026 := ideal_norm_ideal_mem_of_prime_spectrum_lem_12 h_mem_hyp_2074 T
    (fun v core_arithmetic_eq_lem_15176 => h_step_hyp_18184 v ((Ideal.dvd_iff_le.mp core_arithmetic_eq_lem_15176) (Ideal.subset_span (by simp))))
  have h_step_hyp_6248 : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {b - a, 2 * b}) = min (nat_deg_exists_lem v (b - a)) (nat_deg_exists_lem v (2 * b)) := by
    intro v
    have h1 : Ideal.span {b - a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h3 : Ideal.span {2 * b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h3]
    rfl
  simp only [h_step_hyp_6248] at ConvexMeasureNs2026
  have hvx : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = v.intValuation (b - a) / v.intValuation (2 * b) ∧
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) =
        v.intValuation (b + a) / v.intValuation (2 * b) := by
    intro v
    have e : ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1 = ((-(b + a) : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
      rw [div_sub_one h_eq_hyp_6618]
      congr 1
      push_cast [inf_place_eq_lem]
      ring
    rw [e, map_div₀, map_div₀]
    refine ⟨?_, ?_⟩ <;>
      simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
  have h_step_hyp_44056 : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ T := by
    intro v core_arithmetic_eq_lem_15176
    by_contra h_step_hyp_43026
    have h := mt (matrix_linear_mem_lem_1450 v).2 h_step_hyp_43026
    have h3 : b + a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h1 : b - a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h0 : 2 * b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h0 h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    rw [e1, e2, h0, h1, h3, div_one] at core_arithmetic_eq_lem_15176
    simp at core_arithmetic_eq_lem_15176
  have hunit : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = 1 →
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) = 1 →
      nat_deg_exists_lem v (b - a) = nat_deg_exists_lem v (2 * b) ∧ nat_deg_exists_lem v (b + a) = nat_deg_exists_lem v (2 * b) := by
    intro v h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    have hqv : v.intValuation (2 * b) ≠ 0 := v.intValuation_ne_zero _ hq
    rw [e1, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hp,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h1
    rw [e2, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hc,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h3
    unfold nat_deg_exists_lem
    omega
  have h_step_hyp_30152 : ∀ v : HeightOneSpectrum (𝓞 F),
      nat_deg_exists_lem v (poly_eq_lem_2 (IsWittSubspaceLePred156 fun i => nat_deg_exists_lem v (poly_eq_lem_2 i a b)) a b) = max (nat_deg_exists_lem v b) (max (nat_deg_exists_lem v (b - a)) (nat_deg_exists_lem v (b + a))) ∧
      nat_deg_exists_lem v (2 * b) = nat_deg_exists_lem v 2 + nat_deg_exists_lem v b ∧
      min (nat_deg_exists_lem v (b - a)) (nat_deg_exists_lem v (b + a)) ≤ nat_deg_exists_lem v (2 * b) ∧
      min (nat_deg_exists_lem v (2 * b)) (nat_deg_exists_lem v (b - a)) ≤ nat_deg_exists_lem v (b + a) ∧
      min (nat_deg_exists_lem v (2 * b)) (nat_deg_exists_lem v (b + a)) ≤ nat_deg_exists_lem v (b - a) := by
    intro v
    refine ⟨?_, artin_galois_ne_zero_lem_4 v h2 hb, ?_, ?_, ?_⟩
    · have h := witt_subspace_lt_lem_112 (fun i => nat_deg_exists_lem v (poly_eq_lem_2 i a b))
      simp only [complex_analytic_eq_zero_of_diff_lem, witt_subspace_eq_lem_3088, zmod_eq_lem_1008] at h
      exact h
    · have h := witt_subspace_le_of_prime_spectrum_lem_2 v hp hc (by rw [show b - a + (b + a) = 2 * b by ring]; exact hq)
      rwa [show b - a + (b + a) = 2 * b by ring] at h
    · have h := witt_subspace_le_of_prime_spectrum_lem_2 v hq (neg_ne_zero.mpr hp) (by rw [show 2 * b + -(b - a) = b + a by ring]; exact hc)
      rwa [artin_galois_eq_lem_102, show 2 * b + -(b - a) = b + a by ring] at h
    · have h := witt_subspace_le_of_prime_spectrum_lem_2 v hq (neg_ne_zero.mpr hc) (by rw [show 2 * b + -(b + a) = b - a by ring]; exact hp)
      rwa [artin_galois_eq_lem_102, show 2 * b + -(b + a) = b - a by ring] at h
  set S := T.filter (fun v => v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
    v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) with h_step_hyp_43226
  refine ⟨S, fun v => IsWittSubspaceLePred156 fun i => nat_deg_exists_lem v (poly_eq_lem_2 i a b),
    fun w => IsWittSubspaceLePred162 fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F), ?_⟩
  dsimp only
  have hprime : ∀ v ∈ T,
      (nat_deg_exists_lem v b : ℝ) * mass_2 v + (nat_deg_exists_lem v (b - a) : ℝ) * mass_2 v + (nat_deg_exists_lem v (b + a) : ℝ) * mass_2 v ≤
        (if v ∈ S then (nat_deg_exists_lem v (poly_eq_lem_2 (IsWittSubspaceLePred156 fun i => nat_deg_exists_lem v (poly_eq_lem_2 i a b)) a b) : ℝ) * mass_2 v else 0) +
        3 * (((min (nat_deg_exists_lem v (b - a)) (nat_deg_exists_lem v (2 * b)) : ℕ) : ℝ) * mass_2 v) + (nat_deg_exists_lem v (2 : 𝓞 F) : ℝ) * mass_2 v ∧
      (if v ∈ S then (nat_deg_exists_lem v (poly_eq_lem_2 (IsWittSubspaceLePred156 fun i => nat_deg_exists_lem v (poly_eq_lem_2 i a b)) a b) : ℝ) * mass_2 v else 0) ≤
        (nat_deg_exists_lem v b : ℝ) * mass_2 v + (nat_deg_exists_lem v (b - a) : ℝ) * mass_2 v + (nat_deg_exists_lem v (b + a) : ℝ) * mass_2 v := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨hM, hu, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := h_step_hyp_30152 v
    have hm := fin_place_log_le_lem v
    by_cases h_mem_hyp_2832 : v ∈ S
    · rw [if_pos h_mem_hyp_2832]
      have n1 : nat_deg_exists_lem v b + nat_deg_exists_lem v (b - a) + nat_deg_exists_lem v (b + a) ≤
          nat_deg_exists_lem v (poly_eq_lem_2 (IsWittSubspaceLePred156 fun i => nat_deg_exists_lem v (poly_eq_lem_2 i a b)) a b) +
            3 * min (nat_deg_exists_lem v (b - a)) (nat_deg_exists_lem v (2 * b)) + nat_deg_exists_lem v (2 : 𝓞 F) := by
        rw [hM]; omega
      have polynomial_rings_not_lem_24 : nat_deg_exists_lem v (poly_eq_lem_2 (IsWittSubspaceLePred156 fun i => nat_deg_exists_lem v (poly_eq_lem_2 i a b)) a b) ≤
          nat_deg_exists_lem v b + nat_deg_exists_lem v (b - a) + nat_deg_exists_lem v (b + a) := by
        rw [hM]; omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      have r2 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 polynomial_rings_not_lem_24) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1 r2
      constructor <;> linarith
    · rw [if_neg h_mem_hyp_2832]
      rw [h_step_hyp_43226, Finset.mem_filter, not_and, not_or, not_not, not_not] at h_mem_hyp_2832
      obtain ⟨e1, e2⟩ := h_mem_hyp_2832 core_arithmetic_eq_lem_15176
      obtain ⟨f1, f2⟩ := hunit v e1 e2
      have n1 : nat_deg_exists_lem v b + nat_deg_exists_lem v (b - a) + nat_deg_exists_lem v (b + a) ≤
          3 * min (nat_deg_exists_lem v (b - a)) (nat_deg_exists_lem v (2 * b)) + nat_deg_exists_lem v (2 : 𝓞 F) := by
        omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1
      have witt_subspace_eq_lem_336 : (0 : ℝ) ≤ (nat_deg_exists_lem v b : ℝ) * mass_2 v := mul_nonneg (Nat.cast_nonneg _) hm
      have core_arithmetic_exists_lem_182 : (0 : ℝ) ≤ (nat_deg_exists_lem v (b - a) : ℝ) * mass_2 v := mul_nonneg (Nat.cast_nonneg _) hm
      have matrix_linear_ne_zero_lem_334 : (0 : ℝ) ≤ (nat_deg_exists_lem v (b + a) : ℝ) * mass_2 v := mul_nonneg (Nat.cast_nonneg _) hm
      constructor <;> linarith
  have h_log_sum_mem_hyp_26 : ∑ v ∈ T, (if v ∈ S then (nat_deg_exists_lem v (poly_eq_lem_2 (IsWittSubspaceLePred156 fun i => nat_deg_exists_lem v (poly_eq_lem_2 i a b)) a b) : ℝ) * mass_2 v
      else 0) = ∑ v ∈ S, (nat_deg_exists_lem v (poly_eq_lem_2 (IsWittSubspaceLePred156 fun i => nat_deg_exists_lem v (poly_eq_lem_2 i a b)) a b) : ℝ) * mass_2 v := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp (h_step_hyp_43226 ▸ h)).1, h⟩⟩
  have K1 := Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => (hprime v core_arithmetic_eq_lem_15176).1
  have K2 := Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => (hprime v core_arithmetic_eq_lem_15176).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at K1 K2
  rw [h_log_sum_mem_hyp_26] at K1 K2
  have h_step_hyp_14294 : ∀ w : InfinitePlace F,
      3 * ((w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F)))) ≤
        (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((poly_eq_lem_2 (IsWittSubspaceLePred162 fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) +
        4 * (w.mult : ℝ) ∧
      (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((poly_eq_lem_2 (IsWittSubspaceLePred162 fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) ≤
        3 * θ * (w.mult : ℝ) := by
    intro w
    have t0 : w ((2 * b : 𝓞 F) : F) ≤ w ((b - a : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((2 * b : 𝓞 F) : F) = ((b - a : 𝓞 F) : F) + ((b + a : 𝓞 F) : F) by push_cast [inf_place_eq_lem]; ring]
      exact inf_place_le_lem w _ _
    have t1 : w ((b - a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((b - a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b + a : 𝓞 F) : F) by push_cast [inf_place_eq_lem]; ring]
      exact inf_place_sum_le_lem w _ _
    have t2 : w ((b + a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b - a : 𝓞 F) : F) := by
      rw [show ((b + a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b - a : 𝓞 F) : F) by push_cast [inf_place_eq_lem]; ring]
      exact inf_place_sum_le_lem w _ _
    rw [hwq] at t0 t1 t2
    have hV : ∀ i, 0 < (fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F)) i := fun i => hpos w _ (hl i)
    have hθ : ∀ i, (fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F)) i ≤ Real.exp θ := fun i =>
      ((inf_place_le_lem_24 w _).trans (le_max_right 1 _)).trans
        ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).1 (hB.le.2 i))
    have s0 : 2 * (fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F)) 0 ≤
        (fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F)) 1 + (fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F)) 2 := by
      simp only [complex_analytic_eq_zero_of_diff_lem, witt_subspace_eq_lem_3088, zmod_eq_lem_1008]; exact t0
    have s1 : (fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F)) 1 ≤
        2 * (fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F)) 0 + (fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F)) 2 := by
      simp only [complex_analytic_eq_zero_of_diff_lem, witt_subspace_eq_lem_3088, zmod_eq_lem_1008]; exact t1
    have s2 : (fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F)) 2 ≤
        2 * (fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F)) 0 + (fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F)) 1 := by
      simp only [complex_analytic_eq_zero_of_diff_lem, witt_subspace_eq_lem_3088, zmod_eq_lem_1008]; exact t2
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := witt_subspace_prop_of_prime_lem_6 (fun i => w ((poly_eq_lem_2 i a b : 𝓞 F) : F)) θ hV s0 s1 s2 hθ
    simp only [complex_analytic_eq_zero_of_diff_lem, witt_subspace_eq_lem_3088, zmod_eq_lem_1008] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    have m1 := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 (hmn w)
    have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_500 (hmn w)
    constructor <;> linarith
  have L1 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (h_step_hyp_14294 w).1
  have L2 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (h_step_hyp_14294 w).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at L1 L2
  rw [hsum] at L1 L2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Real.log_two_lt_d9
    have h_lt_hyp_842 : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
    have h' : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left (by linarith) h_lt_hyp_842.le
    linarith
  · linarith
  · have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}.Finite :=
      T.finite_toSet.subset fun v core_arithmetic_eq_lem_15176 => h_step_hyp_44056 v core_arithmetic_eq_lem_15176
    have h_step_hyp_15220 : d * AbcStatement.logarithmicRadical (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      have core_arithmetic_exists_lem_828 : d ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
      unfold AbcStatement.logarithmicRadical
      rw [← hd, mul_comm, div_mul_cancel₀ _ core_arithmetic_exists_lem_828]
      rfl
    rw [h_step_hyp_15220, finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v core_arithmetic_eq_lem_15176 => ?_) (fun v _ _ => fin_place_log_le_lem v)
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp (h_step_hyp_43226 ▸ core_arithmetic_eq_lem_15176)).2
  · have hΔ : Δ ≠ 0 := hB.mem.2.2.1
    have h_ideal_hyp_18 : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨U, memU⟩ : ∃ U : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, v ∈ U ↔ Δ ∈ v.asIdeal :=
      ⟨(Ideal.finite_factors h_ideal_hyp_18).toFinset, fun v => by
        rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
    calc ∑ v ∈ S, (nat_deg_exists_lem v Δ : ℝ) * mass_2 v ≤ ∑ v ∈ S ∪ U, (nat_deg_exists_lem v Δ : ℝ) * mass_2 v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (fin_place_log_le_lem v))
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (Δ : F)) :=
          (log_abs_mem_of_prime_spectrum_ideal_lem hΔ _ (fun v h => Finset.mem_union_right _ ((memU v).2 h))).trans (inf_place_log_prop_of_abs_lem hΔ)
      _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * logHeightFinrankDef_2 Δ :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (hpos w Δ hΔ) ((inf_place_le_lem_24 w _).trans (le_max_right 1 _))) (hmn w)
      _ = d * logHeightFinrankDef_2 Δ := by rw [← Finset.sum_mul, hsum]

end Arithmetic2.Flat.One
