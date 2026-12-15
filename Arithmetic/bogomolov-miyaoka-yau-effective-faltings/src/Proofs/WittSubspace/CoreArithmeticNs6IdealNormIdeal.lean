import Proofs.WittSubspace.CoreArithmeticNs6DefsIdealPrimeSpectrum
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLe

open scoped BigOperators
open Classical
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
open MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

namespace WittSubspaceNs382
variable {F : Type} [Field F] [NumberField F]

section ConvexMeasureNs1966
variable {r : ℕ}

theorem ideal_norm_ideal_ne_zero_lem_12 (h2 : SchemesCurvesNs710) (hloc : AbelianHeightsNs228) {x : 𝓞 F} (hx : x ∈ idealDef_192 F) : SumStruct134 2 x := by
  refine h2 _ x (hloc F x fun v e he _ => ?_)
  have core_arithmetic_eq_lem_15176 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  refine ⟨0, Ideal.absNorm v.asIdeal ^ (e - 1), ?_, Nat.pos_of_ne_zero (pow_ne_zero _ core_arithmetic_eq_lem_15176), ?_⟩
  · push_cast; exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
  · rw [zero_pow (pow_ne_zero _ core_arithmetic_eq_lem_15176), sub_zero]; exact Ideal.le_of_dvd he hx

theorem witt_subspace_eq_zero_lem_246 : logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by
  simp [logHeightFinrankDef_2, house_eq_sup']

theorem combinatorics_graph_le_lem_412 (x y : 𝓞 F) : logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := (PolynomialRingsNs232.core_arithmetic_eq_lem_19088 F x y).1

theorem log_height_eq_lem_48 (x : 𝓞 F) (n : ℕ) : logHeightFinrankDef_2 (x ^ n) ≤ n * logHeightFinrankDef_2 x := by
  induction n with
  | zero => simp [witt_subspace_eq_zero_lem_246]
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [combinatorics_graph_le_lem_412 (x ^ n) x]

theorem sum_prod_eq_lem_104 (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) : logHeightFinrankDef_2 (∏ i ∈ s, g i) ≤ ∑ i ∈ s, logHeightFinrankDef_2 (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [witt_subspace_eq_zero_lem_246]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    linarith [combinatorics_graph_le_lem_412 (g i) (∏ i ∈ s, g i)]

theorem artin_galois_ne_zero_lem_4 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    nat_deg_exists_lem v (x * y) = nat_deg_exists_lem v x + nat_deg_exists_lem v y := by
  unfold nat_deg_exists_lem
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy

theorem artin_galois_eq_zero_lem_10 (v : HeightOneSpectrum (𝓞 F)) : nat_deg_exists_lem v (1 : 𝓞 F) = 0 := by
  unfold nat_deg_exists_lem; rw [Ideal.span_singleton_one]
  have h_eq_hyp_2426 : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit h_eq_hyp_2426 (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))

theorem artin_galois_eq_lem_18 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : nat_deg_exists_lem v (x ^ n) = n * nat_deg_exists_lem v x := by
  induction n with
  | zero => simp [artin_galois_eq_zero_lem_10]
  | succ n ih => rw [pow_succ, artin_galois_ne_zero_lem_4 v (pow_ne_zero _ hx) hx, ih]; ring

theorem sum_prod_mem_lem_162 (v : HeightOneSpectrum (𝓞 F)) (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) (hg : ∀ i, g i ≠ 0) :
    nat_deg_exists_lem v (∏ i ∈ s, g i) = ∑ i ∈ s, nat_deg_exists_lem v (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [artin_galois_eq_zero_lem_10]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, artin_galois_ne_zero_lem_4 v (hg i) (Finset.prod_ne_zero_iff.2 fun j _ => hg j), ih]

theorem inf_place_ideal_ne_zero_of_prime_spectrum_lem (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ nat_deg_exists_lem v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

theorem matrix_linear_ne_zero_lem (f : WittSubspaceNs76 r) : f.e ≠ 0 := by
  rcases f with f | f <;> simp [WittSubspaceNs76.e]

def combinatorics_graph_eq_lem_462 (f : WittSubspaceNs76 r) : CoreArithmeticNs2806 r → CoreArithmeticNs2806 r := Sum.map id fun x => (f, x.2)

theorem witt_subspace_eq_lem_2994 (f : WittSubspaceNs76 r) (i : Fin 5) : rename (combinatorics_graph_eq_lem_462 f) (f.coreArithmeticDef_646 i) = f.coreArithmeticDef_646 i := by
  simp [WittSubspaceNs76.coreArithmeticDef_646, combinatorics_graph_eq_lem_462]

theorem witt_subspace_lt_lem_148 (f : WittSubspaceNs76 r) : rename (combinatorics_graph_eq_lem_462 f) f.computable_eq_lem_10 = f.computable_eq_lem_10 := by
  unfold WittSubspaceNs76.computable_eq_lem_10; generalize f.matrixDef_10 = j; fin_cases j <;> simp [combinatorics_graph_eq_lem_462]

theorem witt_subspace_lt_lem_152 (f : WittSubspaceNs76 r) : rename (combinatorics_graph_eq_lem_462 f) f.snd = f.snd := by
  unfold WittSubspaceNs76.snd; generalize f.matrixDef_10 = j; fin_cases j <;> simp [combinatorics_graph_eq_lem_462]

theorem witt_subspace_lt_lem_48 (f : WittSubspaceNs76 r) : rename (combinatorics_graph_eq_lem_462 f) f.tensor_liouville_prop_lem_2 = f.tensor_liouville_prop_lem_2 := by
  unfold WittSubspaceNs76.tensor_liouville_prop_lem_2; split_ifs <;> simp [witt_subspace_eq_lem_2994]

theorem witt_subspace_lt_lem_10 (f : WittSubspaceNs76 r) : rename (combinatorics_graph_eq_lem_462 f) f.top = f.top := by
  unfold WittSubspaceNs76.top; split_ifs <;> simp [witt_subspace_eq_lem_2994, witt_subspace_lt_lem_148, witt_subspace_lt_lem_152]

theorem witt_subspace_eq_lem_2150 (f : WittSubspaceNs76 r) : rename (combinatorics_graph_eq_lem_462 f) f.mvpolyPolyAbsDef_2 = f.mvpolyPolyAbsDef_2 := by
  simp [WittSubspaceNs76.mvpolyPolyAbsDef_2, witt_subspace_eq_lem_2994, witt_subspace_lt_lem_10, witt_subspace_lt_lem_48, witt_subspace_lt_lem_152]

theorem witt_subspace_lt_lem_64 (f : WittSubspaceNs76 r) (s : Fin 6) : rename (combinatorics_graph_eq_lem_462 f) (f.sum_eq_lem_32 s) = f.sum_eq_lem_32 s := by
  fin_cases s <;> simp [WittSubspaceNs76.sum_eq_lem_32, witt_subspace_eq_lem_2994, witt_subspace_lt_lem_10, witt_subspace_lt_lem_148, witt_subspace_lt_lem_152]

theorem witt_subspace_le_lem_34 (f : WittSubspaceNs76 r) : rename (combinatorics_graph_eq_lem_462 f) f.lead = f.lead := by
  simp [WittSubspaceNs76.lead, witt_subspace_eq_lem_2994, witt_subspace_lt_lem_10, witt_subspace_lt_lem_48]


theorem witt_subspace_le_lem_4 (r : ℕ) (hr : 1 ≤ r) : 0 < power_2 r := by unfold power_2; omega

theorem combinatorics_graph_le_lem_38 (r : ℕ) (hr : 1 ≤ r) : 50 * power_2 r * wittSubspaceDef_864 r ≤ wittSubspaceDef_764 r := by
  unfold wittSubspaceDef_764
  have h1 : 50 ≤ power_2 r * wittSubspaceDef_864 r := by
    unfold power_2 wittSubspaceDef_864; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 50 * power_2 r * wittSubspaceDef_864 r = 50 * (power_2 r * wittSubspaceDef_864 r) := by ring
    _ ≤ (power_2 r * wittSubspaceDef_864 r + 1) ^ 2 := by nlinarith
    _ ≤ (power_2 r * wittSubspaceDef_864 r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem abelian_heights_le_lem_1142 (r : ℕ) (hr : 1 ≤ r) : power_2 r * wittSubspaceDef_864 r + 1 ≤ wittSubspaceDef_764 r := by
  unfold wittSubspaceDef_764; exact Nat.le_self_pow (by norm_num) _

theorem combinatorics_graph_exists_lem_6 (r : ℕ) (hr : 1 ≤ r) : 250000 * r + 1 ≤ wittSubspaceDef_764 r := by
  have := abelian_heights_le_lem_1142 r hr
  have h_dvd_hyp_98 : 8 ≤ wittSubspaceDef_864 r := by unfold wittSubspaceDef_864; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  unfold power_2 at this; nlinarith

theorem submodule_le_of_witt_mvpoly_lem (r : ℕ) (hr : 1 ≤ r) : 3 * power_2 r * wittSubspaceDef_864 r + 12 ≤ wittSubspaceDef_764 r := by
  unfold wittSubspaceDef_764
  have h1 : 50 ≤ power_2 r * wittSubspaceDef_864 r := by
    unfold power_2 wittSubspaceDef_864; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 3 * power_2 r * wittSubspaceDef_864 r + 12 = 3 * (power_2 r * wittSubspaceDef_864 r) + 12 := by ring
    _ ≤ (power_2 r * wittSubspaceDef_864 r + 1) ^ 2 := by nlinarith
    _ ≤ (power_2 r * wittSubspaceDef_864 r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem tot_deg_le_lem_36 (r : ℕ) (hr : 1 ≤ r) (f : WittSubspaceNs76 r) : f.e < wittSubspaceDef_764 r := by
  have hD : r ^ 2 ≤ power_2 r * wittSubspaceDef_864 r := by
    unfold power_2 wittSubspaceDef_864; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  have := abelian_heights_le_lem_1142 r hr
  have he : f.e ≤ r ^ 2 := by
    rcases f with ⟨_, _, i, _⟩ | j
    · simp only [WittSubspaceNs76.e, Sum.elim_inl]; exact i.isLt
    · simp only [WittSubspaceNs76.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)
  omega
end ConvexMeasureNs1966

def top (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : Fin 3 :=
  (Finset.univ.exists_max_image (fun i => nat_deg_exists_lem v (![a, b, a + b] i)) Finset.univ_nonempty).choose

theorem convex_measure_le_lem_34 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (i : Fin 3) :
    nat_deg_exists_lem v (![a, b, a + b] i) ≤ nat_deg_exists_lem v (![a, b, a + b] (top a b v)) :=
  (Finset.univ.exists_max_image (fun i => nat_deg_exists_lem v (![a, b, a + b] i)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

def low (a b : 𝓞 F) (v : InfinitePlace F) : Fin 3 :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose

theorem abs_le_lem_1646 (a b : 𝓞 F) (v : InfinitePlace F) (i : Fin 3) :
    v ((![a, b, a + b] (low a b v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F) :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

def matrixLinearDef_792 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  nat_deg_exists_lem v (![a, b, a + b] (top a b v)) - nat_deg_exists_lem v (![b, a, a] (top a b v))

theorem submodule_val_le_lem (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (j : Fin 3) :
    ∃ i, ![b, a, a] j = ![a, b, a + b] i := by
  fin_cases j
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩

theorem witt_subspace_eq_of_prime_spectrum_lem_6 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    nat_deg_exists_lem v (![a, b, a + b] (top a b v)) = nat_deg_exists_lem v (![b, a, a] (top a b v)) + matrixLinearDef_792 a b v := by
  obtain ⟨i, hi⟩ := submodule_val_le_lem a b v (top a b v)
  have := convex_measure_le_lem_34 a b v i
  rw [← hi] at this
  unfold matrixLinearDef_792
  omega

def IsDisjointAbsPrimeEventuallyPred (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (Ideal.finite_factors (I := Ideal.span {a * b * (a + b)}) (by simpa using h)).toFinset

theorem coprime_disjoint_iff_of_prime_lem (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ IsDisjointAbsPrimeEventuallyPred a b h ↔ a * b * (a + b) ∈ v.asIdeal := by
  simp [IsDisjointAbsPrimeEventuallyPred, Ideal.dvd_span_singleton]


theorem witt_subspace_le_lem_630 (r d ht θ logarithmicRadical discrFinrankLogDef_6 IsMatrixLinearExistsPred296 ComplexAnalyticNs198 SL h_sum_mem_hyp_12 h_step_hyp_6904 h_step_hyp_48274 P : ℝ) (hr : 10 ≤ r) (hd : 0 < d) (hθ : θ ≤ 500 * ht)
    (h_eq_hyp_7622 : 40 * r ^ 2 ≤ ht) (hineq : logarithmicRadical + (1 + 2 / r) * discrFinrankLogDef_6 ≤ (1 / 2 - 4 / r) * ht) (hSM : 0 ≤ IsMatrixLinearExistsPred296) (hP : 0 ≤ P)
    (hL : r * SL ≤ r * h_step_hyp_6904 + (r + 2) * h_step_hyp_48274 + IsMatrixLinearExistsPred296) (artin_galois_exists_of_submodule_matrix_lem : h_step_hyp_6904 ≤ d * logarithmicRadical) (hδ : h_step_hyp_48274 ≤ d * discrFinrankLogDef_6)
    (hX : d * (θ - ht - 4) ≤ ComplexAnalyticNs198) (hM : d * (3 * ht - 8) ≤ IsMatrixLinearExistsPred296 + P) (hN : h_sum_mem_hyp_12 + P ≤ d * (3 * θ)) :
    d * ((250000 * r + 1 + 4) * θ) ≤ 100000 * r * IsMatrixLinearExistsPred296 + (250000 * r - 1 / 2) * ComplexAnalyticNs198 - (100000 * r + 3) * SL -
      6 * h_sum_mem_hyp_12 + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d := by
  have hr0 : 0 < r := by linarith
  have h_log_height_hyp_76 : r * logarithmicRadical + (r + 2) * discrFinrankLogDef_6 ≤ (r / 2 - 4) * ht := by
    have := mul_le_mul_of_nonneg_left hineq hr0.le
    have e1 : r * (logarithmicRadical + (1 + 2 / r) * discrFinrankLogDef_6) = r * logarithmicRadical + (r + 2) * discrFinrankLogDef_6 := by field_simp; try ring
    have e2 : r * ((1 / 2 - 4 / r) * ht) = (r / 2 - 4) * ht := by field_simp; try ring
    linarith
  have hL2 : r * SL ≤ d * ((r / 2 - 4) * ht) + IsMatrixLinearExistsPred296 := by
    have h1 : r * h_step_hyp_6904 ≤ r * (d * logarithmicRadical) := mul_le_mul_of_nonneg_left artin_galois_exists_of_submodule_matrix_lem hr0.le
    have h2 : (r + 2) * h_step_hyp_48274 ≤ (r + 2) * (d * discrFinrankLogDef_6) := mul_le_mul_of_nonneg_left hδ (by linarith)
    have h3 : d * (r * logarithmicRadical + (r + 2) * discrFinrankLogDef_6) ≤ d * ((r / 2 - 4) * ht) := mul_le_mul_of_nonneg_left h_log_height_hyp_76 hd.le
    ring_nf at h1 h2 h3 hL ⊢
    linarith
  have h_le_hyp_11342 : 0 ≤ ht := by nlinarith [sq_nonneg r]
  suffices h : r * (d * ((250000 * r + 1 + 4) * θ)) ≤ r * (100000 * r * IsMatrixLinearExistsPred296 + (250000 * r - 1 / 2) * ComplexAnalyticNs198 -
      (100000 * r + 3) * SL - 6 * h_sum_mem_hyp_12 + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d) from
    le_of_mul_le_mul_left h hr0
  have c0 : 0 ≤ 100000 * r ^ 2 - 100003 * r := by nlinarith
  have linear_recurrence_eq_lem_486 : (100000 * r ^ 2 - 100003 * r) * (d * (3 * ht - 8)) ≤ (100000 * r ^ 2 - 100003 * r) * (IsMatrixLinearExistsPred296 + P) :=
    mul_le_mul_of_nonneg_left hM c0
  have linear_recurrence_eq_lem_500 : r * (250000 * r - 1 / 2) * (d * (θ - ht - 4)) ≤ r * (250000 * r - 1 / 2) * ComplexAnalyticNs198 :=
    mul_le_mul_of_nonneg_left hX (by nlinarith)
  have linear_recurrence_eq_lem_320 : (100000 * r + 3) * (r * SL) ≤ (100000 * r + 3) * (d * ((r / 2 - 4) * ht) + IsMatrixLinearExistsPred296) :=
    mul_le_mul_of_nonneg_left hL2 (by linarith)
  have linear_recurrence_eq_lem_844 : 6 * r * (h_sum_mem_hyp_12 + P) ≤ 6 * r * (d * (3 * θ)) := mul_le_mul_of_nonneg_left hN (by linarith)
  have linear_recurrence_eq_lem_372 : 0 ≤ (3 * r - 3) * IsMatrixLinearExistsPred296 := mul_nonneg (by linarith) hSM
  have core_arithmetic_le_of_matrix_zmod_lem : 0 ≤ 6 * r * P := by positivity
  have core_arithmetic_eq_lem_21820 : d * ((47 / 2) * r * θ) ≤ d * ((47 / 2) * r * (500 * ht)) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have core_arithmetic_eq_lem_17608 : d * (88240 * r * (40 * r ^ 2)) ≤ d * (88240 * r * ht) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have core_arithmetic_eq_lem_2572 : d * (1800020 * r ^ 2) ≤ d * (2929600 * r ^ 3) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have core_arithmetic_eq_lem_3886 : 0 ≤ d * (800026 * r + 12 * ht) := by positivity
  ring_nf at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 core_arithmetic_le_of_matrix_zmod_lem core_arithmetic_eq_lem_21820 core_arithmetic_eq_lem_17608 core_arithmetic_eq_lem_2572 core_arithmetic_eq_lem_3886 ⊢
  linarith

end WittSubspaceNs382
end Arithmetic2.Flat.CoreArithmeticNs6
