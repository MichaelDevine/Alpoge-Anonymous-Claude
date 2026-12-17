import Mathlib
import Proofs.NumberField.NumberFieldDerivationMvpoly12
import Proofs.Derivation.DerivationMvpolyPowerSeriesEq2
import Proofs.Derivation.DerivationMvpolyPowerSeriesEqZero
import Proofs.Derivation.DerivationPolyPowerSeriesEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.M.AuxNs5747

open MvPolynomial aux_sym_8266 aux_sym_8266.M aux_sym_8266.M.DerivationMvpolyNs13

noncomputable section

section Val
variable {K : Type} [Field K] (nu : AddValuation K (WithTop ℤ))

def aux_sym_10637 (k : ℤ) (x : K) : Prop := ((k : ℤ) : WithTop ℤ) ≤ nu x

theorem aux_sym_9741 (k : ℤ) : aux_sym_10637 nu k 0 := by simp [aux_sym_10637]

theorem aux_lem_26278 {k : ℤ} {x y : K} (hx : aux_sym_10637 nu k x) (hy : aux_sym_10637 nu k y) : aux_sym_10637 nu k (x + y) :=
  nu.map_le_add hx hy

theorem aux_sym_7075 {k : ℤ} {x : K} (hx : aux_sym_10637 nu k x) : aux_sym_10637 nu k (-x) := by
  unfold aux_sym_10637; rwa [nu.map_neg]

theorem aux_sym_3675 {k : ℤ} {x y : K} (hx : aux_sym_10637 nu k x) (hy : aux_sym_10637 nu k y) : aux_sym_10637 nu k (x - y) := by
  rw [sub_eq_add_neg]; exact aux_lem_26278 nu hx (aux_sym_7075 nu hy)

theorem aux_sym_1014 {a b : ℤ} {x y : K} (hx : aux_sym_10637 nu a x) (hy : aux_sym_10637 nu b y) : aux_sym_10637 nu (a + b) (x * y) := by
  unfold aux_sym_10637 at *; rw [nu.map_mul, WithTop.coe_add]; exact add_le_add hx hy

theorem aux_lem_27824 {a b : ℤ} {x : K} (hab : a ≤ b) (hx : aux_sym_10637 nu b x) : aux_sym_10637 nu a x :=
  le_trans (by exact_mod_cast hab) hx

theorem sum_mem_of_finset_lem_38 {ι : Type} (s : Finset ι) (f : ι → K) (k : ℤ) (h : ∀ i ∈ s, aux_sym_10637 nu k (f i)) :
    aux_sym_10637 nu k (∑ i ∈ s, f i) :=
  AddValuation.map_le_sum nu h

theorem aux_lem_27939 {a : ℤ} {x : K} (hx : aux_sym_10637 nu a x) (n : ℕ) : aux_sym_10637 nu (n * a) (x ^ n) := by
  induction n with
  | zero => simp [aux_sym_10637]
  | succ n ih =>
    rw [pow_succ]
    have := aux_sym_1014 nu ih hx
    convert this using 2; push_cast; ring

theorem aux_sym_6020 : aux_sym_10637 nu 0 (1 : K) := by simp [aux_sym_10637]

theorem aux_lem_383 {k : ℤ} {x y : K} (h : x = y) (hy : aux_sym_10637 nu k y) : aux_sym_10637 nu k x := h ▸ hy

end Val

section aux_sym_9184
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem alg_hom_lem_12 (c : ℚ) : aux_sym_10637 nu 0 (algebraMap ℚ K c) := by
  by_cases hc : c = 0
  · simp [hc, aux_sym_10637]
  · unfold aux_sym_10637; rw [hQ c hc]; simp

theorem aeval_lem_66 {y : Fin 5 → K} (hy : ∀ i, aux_sym_10637 nu 0 (y i)) (p : auxDef_8039 ℚ) : aux_sym_10637 nu 0 (aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact alg_hom_lem_12 nu hQ a
  | add p q hp hq => rw [map_add]; exact aux_lem_26278 nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using aux_sym_1014 nu hp (hy n)

omit hQ in
def ev (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (auxDef_8039 ℚ)) : K :=
  ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * t ^ j

theorem of_power_series_lem_4 {y : Fin 5 → K} (hy : ∀ i, aux_sym_10637 nu 0 (y i)) {t : K} (ht : aux_sym_10637 nu 0 t) (μ : ℕ)
    (u : PowerSeries (auxDef_8039 ℚ)) : aux_sym_10637 nu 0 (ev y t μ u) := by
  refine sum_mem_of_finset_lem_38 nu _ _ 0 fun j _ => ?_
  simpa using aux_sym_1014 nu (aeval_lem_66 nu hQ hy _) (by simpa using aux_lem_27939 nu ht j)

omit hQ in
theorem aux_sym_3258 (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (auxDef_8039 ℚ)) :
    ev y t μ (u + v) = ev y t μ u + ev y t μ v := by
  simp [ev, add_mul, Finset.sum_add_distrib]

omit hQ in
theorem aux_lem_20678 (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (auxDef_8039 ℚ)) :
    ev y t μ (u - v) = ev y t μ u - ev y t μ v := by
  simp [ev, sub_mul, Finset.sum_sub_distrib]

omit hQ in
theorem aux_lem_6943 (y : Fin 5 → K) (t : K) (μ : ℕ) (b : auxDef_8039 ℚ) :
    ev y t μ (PowerSeries.C b) = aeval y b := by
  unfold ev
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [PowerSeries.coeff_C, hj]
  · simp

omit hQ in
theorem power_series_aeval_eq_lem (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (auxDef_8039 ℚ)) (b : auxDef_8039 ℚ) :
    ev y t μ (u * PowerSeries.C b) = ev y t μ u * aeval y b := by
  simp only [ev, PowerSeries.coeff_mul_C, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

omit hQ in
theorem power_series_aeval_eq_lem_2 (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (auxDef_8039 ℚ)) :
    ev y t μ u = (PowerSeries.trunc (μ + 1) u).eval₂ (aeval y).toRingHom t := by
  rw [Polynomial.eval₂_eq_sum_range' _ (PowerSeries.natDegree_trunc_lt u μ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.1 hj)]
  rfl

theorem aeval_eval_of_poly_lem {y : Fin 5 → K} (hy : ∀ i, aux_sym_10637 nu 0 (y i)) {t : K} (ht : aux_sym_10637 nu 0 t)
    (r : Polynomial (auxDef_8039 ℚ)) : aux_sym_10637 nu 0 (r.eval₂ (aeval y).toRingHom t) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine sum_mem_of_finset_lem_38 nu _ _ 0 fun j _ => ?_
  simpa using aux_sym_1014 nu (aeval_lem_66 nu hQ hy (r.coeff j)) (by simpa using aux_lem_27939 nu ht j)

theorem aux_sym_3137 {y : Fin 5 → K} (hy : ∀ i, aux_sym_10637 nu 0 (y i)) {t : K} (ht : aux_sym_10637 nu 1 t) (μ : ℕ)
    (u v : PowerSeries (auxDef_8039 ℚ)) :
    aux_sym_10637 nu (μ + 1) (ev y t μ (u * v) - ev y t μ u * ev y t μ v) := by
  have aux_sym_9449 : aux_sym_10637 nu 0 t := aux_lem_27824 nu (by norm_num) ht
  set p := PowerSeries.trunc (μ + 1) u * PowerSeries.trunc (μ + 1) v
  have h1 : ev y t μ (u * v) = (PowerSeries.trunc (μ + 1) (p : PowerSeries (auxDef_8039 ℚ))).eval₂
      (aeval y).toRingHom t := by
    rw [power_series_aeval_eq_lem_2, ← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul]
  have h2 : ev y t μ u * ev y t μ v = p.eval₂ (aeval y).toRingHom t := by
    rw [power_series_aeval_eq_lem_2, power_series_aeval_eq_lem_2, Polynomial.eval₂_mul]
  have hdvd : (Polynomial.X ^ (μ + 1) : Polynomial (auxDef_8039 ℚ)) ∣
      PowerSeries.trunc (μ + 1) (p : PowerSeries (auxDef_8039 ℚ)) - p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  rw [h1, h2, ← Polynomial.eval₂_sub, hr, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have := aux_sym_1014 nu (aux_lem_27939 nu ht (μ + 1)) (aeval_eval_of_poly_lem nu hQ hy aux_sym_9449 r)
  refine aux_lem_27824 nu (le_of_eq ?_) this
  push_cast; ring

end aux_sym_9184

section AuxNs4335

theorem power_series_ring_hom_eq_lem_5 : ∃ Φ : auxDef_8039 ℚ →+* PowerSeries (auxDef_8039 ℚ), ∀ b, Φ b = powerSeriesDef_30 b := by
  obtain ⟨⟨Φ, hΦ⟩, _⟩ := aux_sym_8266.G.aux_lem_24701 (auxDef_8039 ℚ) (auxDef_8039 ℚ) ((D ℚ).restrictScalars ℤ) (RingHom.id _)
  exact ⟨Φ, fun b => (hΦ b).trans rfl⟩

theorem aux_eq_lem_4480 (b c : auxDef_8039 ℚ) : powerSeriesDef_30 (b + c) = powerSeriesDef_30 b + powerSeriesDef_30 c := by
  obtain ⟨Φ, hΦ⟩ := power_series_ring_hom_eq_lem_5; rw [← hΦ, ← hΦ, ← hΦ, map_add]

theorem aux_eq_lem_3847 (b c : auxDef_8039 ℚ) : powerSeriesDef_30 (b * c) = powerSeriesDef_30 b * powerSeriesDef_30 c := by
  obtain ⟨Φ, hΦ⟩ := power_series_ring_hom_eq_lem_5; rw [← hΦ, ← hΦ, ← hΦ, map_mul]

theorem power_series_eq_lem_5 (a : ℚ) : powerSeriesDef_30 (C a) = PowerSeries.C (C a) := by
  ext j
  cases j with
  | zero => simp [powerSeriesDef_30]
  | succ j =>
    have h0 : D ℚ (C a : auxDef_8039 ℚ) = 0 := by
      rw [show (C a : auxDef_8039 ℚ) = algebraMap ℚ (auxDef_8039 ℚ) a from rfl, Derivation.map_algebraMap]
    simp only [powerSeriesDef_30, PowerSeries.coeff_mk, Function.iterate_succ_apply, h0,
      Function.iterate_fixed (map_zero (D ℚ)), smul_zero, PowerSeries.coeff_C]
    simp

theorem aux_eq_lem_4422 (j : ℕ) : ∃ c : auxDef_8039 ℚ, (D ℚ)^[j] (aux_sym_6612 ℚ) = c * aux_sym_6612 ℚ := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (-2 * aux_sym_2453 ℚ * (2 * aux_sym_6285 ℚ - 1)) + D ℚ c, ?_⟩
    rw [Function.iterate_succ_apply', hc, Derivation.leibniz, aux_lem_16502 ℚ, smul_eq_mul, smul_eq_mul]
    ring

end AuxNs4335

section AuxNs1940
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem aeval_lem_33 {y q : Fin 5 → K} (hy : ∀ i, aux_sym_10637 nu 0 (y i)) (hq : ∀ i, aux_sym_10637 nu 0 (q i)) {t : K}
    (ht : aux_sym_10637 nu 1 t) (μ : ℕ) (hg : ∀ i, aux_sym_10637 nu (μ + 1) (ev y t μ (powerSeriesDef_30 (X i)) - q i)) (b : auxDef_8039 ℚ) :
    aux_sym_10637 nu (μ + 1) (ev y t μ (powerSeriesDef_30 b) - aeval q b) := by
  have aux_sym_9449 : aux_sym_10637 nu 0 t := aux_lem_27824 nu (by norm_num) ht
  induction b using MvPolynomial.induction_on with
  | C a => rw [power_series_eq_lem_5, aux_lem_6943, aeval_C, aeval_C, sub_self]; exact aux_sym_9741 nu _
  | add p r hp hr =>
    rw [aux_eq_lem_4480, aux_sym_3258, map_add, add_sub_add_comm]; exact aux_lem_26278 nu hp hr
  | mul_X p n hp =>
    rw [aux_eq_lem_3847, map_mul, aeval_X]
    have e : ev y t μ (powerSeriesDef_30 p * powerSeriesDef_30 (X n)) - aeval q p * q n =
        (ev y t μ (powerSeriesDef_30 p * powerSeriesDef_30 (X n)) - ev y t μ (powerSeriesDef_30 p) * ev y t μ (powerSeriesDef_30 (X n))) +
        ev y t μ (powerSeriesDef_30 p) * (ev y t μ (powerSeriesDef_30 (X n)) - q n) + q n * (ev y t μ (powerSeriesDef_30 p) - aeval q p) := by
      ring
    rw [e]
    refine aux_lem_26278 nu (aux_lem_26278 nu (aux_sym_3137 nu hQ hy ht μ _ _) ?_) ?_
    · simpa using aux_sym_1014 nu (of_power_series_lem_4 nu hQ hy aux_sym_9449 μ (powerSeriesDef_30 p)) (hg n)
    · simpa using aux_sym_1014 nu (hq n) hp

omit hQ in
theorem aux_eq_lem_2723 (y : Fin 5 → K) (t : K) (μ : ℕ) (hμ : 1 ≤ μ) :
    ev y t μ (powerSeriesDef_30 (X 0)) = y 0 + t := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 1 := ⟨μ - 1, by omega⟩
  have hD : D ℚ (X 0 : auxDef_8039 ℚ) = 1 := aux_eq_lem_6763 ℚ
  have h2 : ∀ j, (D ℚ)^[j + 2] (X 0 : auxDef_8039 ℚ) = 0 := by
    intro j
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hD, (D ℚ).map_one_eq_zero,
      Function.iterate_fixed (map_zero (D ℚ))]
  unfold ev
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [powerSeriesDef_30, PowerSeries.coeff_mk, h2, smul_zero, map_zero, zero_mul, Finset.sum_const_zero]
  simp [hD]; ring

theorem aeval_of_finset_lem {y q : Fin 5 → K} (hy : ∀ i, aux_sym_10637 nu 0 (y i)) (hq : ∀ i, aux_sym_10637 nu 0 (q i)) {t : K}
    (ht : aux_sym_10637 nu 1 t) (μ : ℕ) (hμ : 1 ≤ μ) (aux_sym_2439 : q 0 = y 0 + t)
    (h_step_52497 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), aux_sym_10637 nu (μ + 1) (ev y t μ (powerSeriesDef_30 (X i)) - q i))
    (b : auxDef_8039 ℚ) : aux_sym_10637 nu (μ + 1) (ev y t μ (powerSeriesDef_30 b) - aeval q b) := by
  have aux_sym_9449 : aux_sym_10637 nu 0 t := aux_lem_27824 nu (by norm_num) ht
  set e1 := ev y t μ (powerSeriesDef_30 (X 1)) with he1
  have hr0 : ∀ z : Fin 5 → K, aeval z (aux_sym_6612 ℚ) = 2 * z 0 * (z 0 - 1) * z 1 - 1 := by
    intro z; simp [aux_sym_6612, aux_sym_6285, aux_sym_2453]
  have h_step_12049 : ev y t μ (powerSeriesDef_30 (aux_sym_6612 ℚ)) = 0 := by
    unfold ev
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨c, hc⟩ := aux_eq_lem_4422 j
    simp [powerSeriesDef_30, PowerSeries.coeff_mk, hc, map_smul, map_mul, hr0, h_step_52497]
  have step : ∀ q' : Fin 5 → K, (∀ i, aux_sym_10637 nu 0 (q' i)) → q' 0 = q 0 →
      (∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), q' i = q i) →
      aux_sym_10637 nu (μ + 1) (e1 - q' 1) → ∀ b : auxDef_8039 ℚ, aux_sym_10637 nu (μ + 1) (ev y t μ (powerSeriesDef_30 b) - aeval q' b) := by
    intro q' hq' h0 h_step_38762 h1
    refine aeval_lem_33 nu hQ hy hq' ht μ fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [aux_eq_lem_2723 y t μ hμ, h0, aux_sym_2439, sub_self]; exact aux_sym_9741 nu _
    · exact h1
    · show aux_sym_10637 nu _ (ev y t μ (powerSeriesDef_30 (X 2)) - q' 2)
      have := hg 2 (by simp); rwa [h_step_38762 2 (by simp)]
    · show aux_sym_10637 nu _ (ev y t μ (powerSeriesDef_30 (X 3)) - q' 3)
      have := hg 3 (by simp); rwa [h_step_38762 3 (by simp)]
    · show aux_sym_10637 nu _ (ev y t μ (powerSeriesDef_30 (X 4)) - q' 4)
      have := hg 4 (by simp); rwa [h_step_38762 4 (by simp)]
  have h_step_31760 := step (Function.update q 1 e1)
    (fun i => by
      by_cases h : i = 1
      · subst h; simpa using of_power_series_lem_4 nu hQ hy aux_sym_9449 μ (powerSeriesDef_30 (X 1))
      · simpa [h] using hq i)
    (by simp) (fun i hi => by fin_cases hi <;> simp) (by simp; exact aux_sym_9741 nu _) (aux_sym_6612 ℚ)
  rw [h_step_12049, zero_sub, hr0] at h_step_31760
  simp only [Function.update_self, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true,
    Function.update_of_ne] at h_step_31760
  have h1 : aux_sym_10637 nu (μ + 1) (e1 - q 1) := by
    have := aux_sym_7075 nu (aux_sym_1014 nu (hq 1) h_step_31760)
    rw [zero_add] at this
    refine aux_lem_383 nu ?_ this
    linear_combination (-e1) * hrq
  exact step q hq rfl (fun _ _ => rfl) h1 b

end AuxNs1940

section aux_sym_1806
variable {K : Type} [Field K] [CharZero K]

theorem aeval_eq_lem_37 (y : Fin 5 → K) (i : Fin 5) :
    aeval y (D ℤ (X i)) = aeval y (D ℚ (X i)) := by
  fin_cases i <;> simp [aux_eq_lem_12906]

theorem aeval_eq_lem_96 (y : Fin 5 → K) (m : Fin 3) (i : Fin 5) :
    aeval y (V ℤ m (X i)) = aeval y (V ℚ m (X i)) := by
  fin_cases m <;> fin_cases i <;> simp [V, aux_sym_5869, aux_sym_10169, aux_sym_5288]

theorem aeval_sum_eq_of_derivation_lem_4 (d : Derivation ℚ K K) (y : Fin 5 → K) (h_step_52497 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : aux_decl_582 d y n) (i : Fin 5) :
    d (y i) = d (y 0) * aeval y (D ℚ (X i)) + ∑ m : Fin 3, n m * aeval y (V ℚ m (X i)) := by
  have h2 : d (2 : K) = 0 := by have := d.map_natCast 2; simpa using this
  fin_cases i
  · simp [aux_eq_lem_12906, V, aux_sym_5869, aux_sym_10169, aux_sym_5288, Fin.sum_univ_three]
  · have h := congrArg d h_step_52497
    simp only [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub, h2, smul_eq_mul] at h
    simp [aux_eq_lem_12906, V, aux_sym_5869, aux_sym_10169, aux_sym_5288, Fin.sum_univ_three]
    linear_combination y 1 * h - d (y 1) * h_step_52497
  · have := hn 0
    simp only [auxDef_9338, aeval_eq_lem_37, aeval_eq_lem_96] at this
    simpa using this
  · have := hn 1
    simp only [auxDef_9338, aeval_eq_lem_37, aeval_eq_lem_96] at this
    simpa using this
  · have := hn 2
    simp only [auxDef_9338, aeval_eq_lem_37, aeval_eq_lem_96] at this
    simpa using this

theorem aeval_lem_44 (d : Derivation ℚ K K) (y : Fin 5 → K) (h_step_52497 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : aux_decl_582 d y n) (b : auxDef_8039 ℚ) :
    d (aeval y b) = d (y 0) * aeval y (D ℚ b) + ∑ m : Fin 3, n m * aeval y (V ℚ m b) := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have hc : (C a : auxDef_8039 ℚ) = algebraMap ℚ (auxDef_8039 ℚ) a := rfl
    rw [aeval_C, Derivation.map_algebraMap, hc]
    simp [Derivation.map_algebraMap]
  | add p r hp hr =>
    simp only [map_add, hp, hr, mul_add, Finset.sum_add_distrib]; ring
  | mul_X p i hp =>
    have hg := aeval_sum_eq_of_derivation_lem_4 d y h_step_52497 n hn i
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp, hg,
      Fin.sum_univ_three] at *
    ring

theorem power_series_coeff_eq_of_derivation_lem_2 (d : Derivation ℚ K K) (y : Fin 5 → K) (h_step_52497 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : aux_decl_582 d y n) (t : K) (μ : ℕ) (u : PowerSeries (auxDef_8039 ℚ)) :
    d (ev y t μ u) = d (y 0) * ev y t μ (derivationPowerSeriesCoeffDef (D ℚ) u) +
      ∑ m : Fin 3, n m * ev y t μ (derivationPowerSeriesCoeffDef (V ℚ m) u) +
      d t * (ev y t μ (PowerSeries.derivative (R := auxDef_8039 ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ) := by
  have hA : ∀ j, d (aeval y (PowerSeries.coeff j u) * t ^ j) =
      (d (y 0) * aeval y (PowerSeries.coeff j (derivationPowerSeriesCoeffDef (D ℚ) u)) +
        ∑ m : Fin 3, n m * aeval y (PowerSeries.coeff j (derivationPowerSeriesCoeffDef (V ℚ m) u))) * t ^ j +
      d t * (aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1))) := by
    intro j
    rw [Derivation.leibniz, Derivation.leibniz_pow, aeval_lem_44 d y h_step_52497 n hn]
    simp only [derivationPowerSeriesCoeffDef, PowerSeries.coeff_mk, smul_eq_mul, nsmul_eq_mul]
    ring
  have hB : ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1)) =
      ev y t μ (PowerSeries.derivative (R := auxDef_8039 ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ := by
    unfold ev
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [PowerSeries.coeff_derivative, map_mul, map_add, map_natCast, map_one, Nat.cast_zero,
      zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hs : ∑ x ∈ Finset.range μ, aeval y (PowerSeries.coeff (x + 1) u) * (((x : K) + 1) * t ^ x) =
        ∑ x ∈ Finset.range μ, aeval y (PowerSeries.coeff (x + 1) u) * ((x : K) + 1) * t ^ x :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]; ring
  unfold ev
  rw [map_sum, Finset.sum_congr rfl fun j _ => hA j, Finset.sum_add_distrib, ← Finset.mul_sum, hB]
  simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  rfl

end aux_sym_1806

section Core
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

omit hQ in
theorem aux_lem_26996 (y : Fin 5 → K) (t : K) (μ : ℕ) (f : Fin 3 → PowerSeries (auxDef_8039 ℚ)) :
    ev y t μ (∑ m, f m) = ∑ m, ev y t μ (f m) := by
  simp only [Fin.sum_univ_three, aux_sym_3258]

omit hQ in
def AuxNs51 (y : Fin 5 → K) (t : K) (μ : ℕ) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun m k => ev y t μ (AuxNs5395 m k)

theorem aux_lem_12882 (n : ℕ) : aux_sym_10637 nu 0 (n : K) := by
  have := alg_hom_lem_12 nu hQ n; simpa using this

theorem aux_lem_6452 {y : Fin 5 → K} (hy : ∀ i, aux_sym_10637 nu 0 (y i)) {t : K} (ht : aux_sym_10637 nu 0 t) (μ : ℕ)
    (m k : Fin 3) : aux_sym_10637 nu 0 (AuxNs51 y t μ m k) := of_power_series_lem_4 nu hQ hy ht μ _

theorem matrix_aeval_of_derivation_lem {y q : Fin 5 → K} (hy : ∀ i, aux_sym_10637 nu 0 (y i)) (hq : ∀ i, aux_sym_10637 nu 0 (q i))
    (ht : aux_sym_10637 nu 1 (q 0 - y 0)) (h_step_52497 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      aux_sym_10637 nu (μ + 1) (ev y (q 0 - y 0) μ (powerSeriesDef_30 (X i)) - q i))
    (d : Derivation ℚ K K) (e N : ℤ) (he : 0 ≤ e) (hN : 0 ≤ N)
    (hd : ∀ (k : ℤ) (f : K), aux_sym_10637 nu k f → aux_sym_10637 nu (k - e) (d f))
    (n n' : Fin 3 → K) (hn : aux_decl_582 d y n) (hn' : aux_decl_582 d q n') (hnb : ∀ k, aux_sym_10637 nu (-N) (n k))
    (r : Fin 3) :
    aux_sym_10637 nu (μ - e - N) (∑ m, ((AuxNs51 y (q 0 - y 0) μ).mulVec n m - n' m) *
      aeval q (V ℚ m (X (auxDef_9338 r)))) := by
  set t := q 0 - y 0 with h_step_40009
  have aux_sym_9449 : aux_sym_10637 nu 0 t := aux_lem_27824 nu (by norm_num) ht
  have aux_sym_2439 : q 0 = y 0 + t := by rw [h_step_40009]; ring
  set b : auxDef_8039 ℚ := X (auxDef_9338 r)
  have hcong := aeval_of_finset_lem nu hQ hy hq ht μ hμ aux_sym_2439 h_step_52497 hrq hg
  have aux_sym_8729 := hd _ _ (hcong b)
  have h_step_49406 : ∀ f, aux_sym_10637 nu 0 f → aux_sym_10637 nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have aux_sym_5471 := aux_sym_1014 nu (h_step_49406 _ (hq 0)) (hcong (D ℚ b))
  have aux_sym_5185 : ∀ k, aux_sym_10637 nu (-N + (μ + 1)) (n k * (ev y t μ (∑ m, AuxNs5395 m k * powerSeriesDef_30 (V ℚ m b)) -
      ∑ m, AuxNs51 y t μ m k * aeval q (V ℚ m b))) := by
    intro k
    refine aux_sym_1014 nu (hnb k) ?_
    rw [aux_lem_26996, ← Finset.sum_sub_distrib]
    refine sum_mem_of_finset_lem_38 nu _ _ _ fun m _ => ?_
    have e : ev y t μ (AuxNs5395 m k * powerSeriesDef_30 (V ℚ m b)) - AuxNs51 y t μ m k * aeval q (V ℚ m b) =
        (ev y t μ (AuxNs5395 m k * powerSeriesDef_30 (V ℚ m b)) - ev y t μ (AuxNs5395 m k) * ev y t μ (powerSeriesDef_30 (V ℚ m b))) +
        AuxNs51 y t μ m k * (ev y t μ (powerSeriesDef_30 (V ℚ m b)) - aeval q (V ℚ m b)) := by
      simp only [AuxNs51, Matrix.of_apply]; ring
    rw [e]
    exact aux_lem_26278 nu (aux_sym_3137 nu hQ hy ht μ _ _) (by simpa using aux_sym_1014 nu (aux_lem_6452 nu hQ hy aux_sym_9449 μ m k) (hcong _))
  have h_step_5761 : aux_sym_10637 nu 0 ((μ : K) + 1) := by
    have := aux_lem_12882 nu hQ (μ + 1); push_cast at this; exact this
  have aux_sym_9015 : aux_sym_10637 nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (powerSeriesDef_30 b)) * t ^ μ)) :=
    aux_sym_1014 nu (h_step_49406 _ aux_sym_9449) (aux_sym_1014 nu (aux_sym_1014 nu h_step_5761 (aeval_lem_66 nu hQ hy _)) (aux_lem_27939 nu ht μ))
  have aux_sym_4735 := power_series_coeff_eq_of_derivation_lem_2 d y h_step_52497 n hn t μ (powerSeriesDef_30 b)
  have aux_sym_2947 := aeval_lem_44 d q hrq n' hn' b
  obtain ⟨h_step_2337, h_step_35621⟩ := aux_lem_13511 b
  rw [h_step_2337, h_step_35621] at aux_sym_4735
  have h_step_13140 : ∀ k, derivationPowerSeriesCoeffDef (V ℚ k) (powerSeriesDef_30 b) = ∑ m, AuxNs5395 m k * powerSeriesDef_30 (V ℚ m b) := fun k => aux_lem_15328 k b
  simp only [h_step_13140] at aux_sym_4735
  have hdt : d t = d (q 0) - d (y 0) := by rw [h_step_40009, map_sub]
  have key : (∑ m, ((AuxNs51 y t μ).mulVec n m - n' m) * aeval q (V ℚ m b)) =
      d (ev y t μ (powerSeriesDef_30 b) - aeval q b) - d (q 0) * (ev y t μ (powerSeriesDef_30 (D ℚ b)) - aeval q (D ℚ b)) -
        ∑ k, n k * (ev y t μ (∑ m, AuxNs5395 m k * powerSeriesDef_30 (V ℚ m b)) - ∑ m, AuxNs51 y t μ m k * aeval q (V ℚ m b)) +
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (powerSeriesDef_30 b)) * t ^ μ) := by
    rw [map_sub, aux_sym_4735, aux_sym_2947]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdt]
    ring
  rw [key]
  refine aux_lem_26278 nu (aux_sym_3675 nu (aux_sym_3675 nu (aux_lem_27824 nu (by omega) aux_sym_8729) (aux_lem_27824 nu (by omega) aux_sym_5471))
    (sum_mem_of_finset_lem_38 nu _ _ _ fun k _ => aux_lem_27824 nu (by omega) (aux_sym_5185 k))) (aux_lem_27824 nu (by push_cast; omega) aux_sym_9015)

theorem aeval_eq_lem_27 {y : Fin 5 → K} (h_step_52497 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (i j : Fin 3) :
    aeval y (aux_sym_2822 ℚ i j) = aux_sym_10372 (y 0) i j := by
  have h0 : 2 * y 0 * (y 0 - 1) ≠ 0 := by intro h; rw [h, zero_mul] at h_step_52497; exact zero_ne_one h_step_52497
  have ha : aux_sym_8266.a (y 0) = y 1 := by
    rw [aux_sym_8266.a, eq_comm, eq_div_iff h0]; linear_combination h_step_52497
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination h_step_52497 / 2
  fin_cases i <;> fin_cases j <;> simp [aux_sym_2822, aux_sym_10372, matrixDef_123, aux_sym_2453, aux_sym_2906, aux_sym_6285, ha, hc]

omit hQ in
theorem aux_eq_zero_lem_932 (j : Fin 3) (m k : Fin 3) : derivationPowerSeriesCoeffDef (V ℚ j) (AuxNs5395 m k) = 0 := by
  ext i
  simp [derivationPowerSeriesCoeffDef, AuxNs5395, Derivation.map_smul, aux_eq_zero_lem_638]

theorem of_derivation_finset_lem_4 {y q : Fin 5 → K} (hy : ∀ i, aux_sym_10637 nu 0 (y i)) (hq : ∀ i, aux_sym_10637 nu 0 (q i))
    (ht : aux_sym_10637 nu 1 (q 0 - y 0)) (h_step_52497 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      aux_sym_10637 nu (μ + 1) (ev y (q 0 - y 0) μ (powerSeriesDef_30 (X i)) - q i))
    (d : Derivation ℚ K K) (e : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), aux_sym_10637 nu k f → aux_sym_10637 nu (k - e) (d f))
    (n : Fin 3 → K) (hn : aux_decl_582 d y n) (m k : Fin 3) :
    aux_sym_10637 nu (μ - e) (d (AuxNs51 y (q 0 - y 0) μ m k) -
      (d (q 0) • (aux_sym_10372 (q 0) * AuxNs51 y (q 0 - y 0) μ) - d (y 0) • (AuxNs51 y (q 0 - y 0) μ * aux_sym_10372 (y 0))) m k) := by
  set t := q 0 - y 0 with h_step_40009
  have aux_sym_9449 : aux_sym_10637 nu 0 t := aux_lem_27824 nu (by norm_num) ht
  have aux_sym_2439 : q 0 = y 0 + t := by rw [h_step_40009]; ring
  have hcong := aeval_of_finset_lem nu hQ hy hq ht μ hμ aux_sym_2439 h_step_52497 hrq hg
  have h_step_49406 : ∀ f, aux_sym_10637 nu 0 f → aux_sym_10637 nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have hE := power_series_coeff_eq_of_derivation_lem_2 d y h_step_52497 n hn t μ (AuxNs5395 m k)
  have h1f := congrFun (congrFun aux_lem_27390 m) k
  have h_step_44127 := congrFun (congrFun aux_lem_18277 m) k
  simp only [Matrix.map_apply, Matrix.add_apply] at h1f h_step_44127
  have h_step_8737 : derivationPowerSeriesCoeffDef (D ℚ) (AuxNs5395 m k) = PowerSeries.derivative (R := auxDef_8039 ℚ) (AuxNs5395 m k) -
      (AuxNs5395 * (aux_sym_2822 ℚ).map PowerSeries.C) m k := by rw [h1f]; ring
  simp only [aux_eq_zero_lem_932] at hE
  have h_step_12049 : ev y t μ 0 = 0 := by simp [ev]
  rw [h_step_8737, h_step_44127] at hE
  simp only [h_step_12049, mul_zero, Finset.sum_const_zero, add_zero] at hE
  have hA : ev y t μ ((AuxNs5395 * (aux_sym_2822 ℚ).map PowerSeries.C) m k) = (AuxNs51 y t μ * aux_sym_10372 (y 0)) m k := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, aux_sym_3258, Matrix.map_apply, power_series_aeval_eq_lem, AuxNs51,
      Matrix.of_apply, aeval_eq_lem_27 nu hQ h_step_52497]
  have hB : aux_sym_10637 nu (μ + 1) (ev y t μ (((aux_sym_2822 ℚ).map powerSeriesDef_30 * AuxNs5395) m k) - (aux_sym_10372 (q 0) * AuxNs51 y t μ) m k) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, aux_sym_3258, Matrix.map_apply]
    have hr : ∀ r : Fin 3, aux_sym_10637 nu (μ + 1) (ev y t μ (powerSeriesDef_30 (aux_sym_2822 ℚ m r) * AuxNs5395 r k) -
        aux_sym_10372 (q 0) m r * AuxNs51 y t μ r k) := by
      intro r
      have e : ev y t μ (powerSeriesDef_30 (aux_sym_2822 ℚ m r) * AuxNs5395 r k) - aux_sym_10372 (q 0) m r * AuxNs51 y t μ r k =
          (ev y t μ (powerSeriesDef_30 (aux_sym_2822 ℚ m r) * AuxNs5395 r k) - ev y t μ (powerSeriesDef_30 (aux_sym_2822 ℚ m r)) * ev y t μ (AuxNs5395 r k)) +
          AuxNs51 y t μ r k * (ev y t μ (powerSeriesDef_30 (aux_sym_2822 ℚ m r)) - aeval q (aux_sym_2822 ℚ m r)) := by
        rw [aeval_eq_lem_27 nu hQ hrq]; simp only [AuxNs51, Matrix.of_apply]; ring
      rw [e]
      exact aux_lem_26278 nu (aux_sym_3137 nu hQ hy ht μ _ _)
        (by simpa using aux_sym_1014 nu (aux_lem_6452 nu hQ hy aux_sym_9449 μ r k) (hcong _))
    have e2 : ev y t μ (powerSeriesDef_30 (aux_sym_2822 ℚ m 0) * AuxNs5395 0 k) + ev y t μ (powerSeriesDef_30 (aux_sym_2822 ℚ m 1) * AuxNs5395 1 k) +
        ev y t μ (powerSeriesDef_30 (aux_sym_2822 ℚ m 2) * AuxNs5395 2 k) -
        (aux_sym_10372 (q 0) m 0 * AuxNs51 y t μ 0 k + aux_sym_10372 (q 0) m 1 * AuxNs51 y t μ 1 k + aux_sym_10372 (q 0) m 2 * AuxNs51 y t μ 2 k) =
        (ev y t μ (powerSeriesDef_30 (aux_sym_2822 ℚ m 0) * AuxNs5395 0 k) - aux_sym_10372 (q 0) m 0 * AuxNs51 y t μ 0 k) +
        (ev y t μ (powerSeriesDef_30 (aux_sym_2822 ℚ m 1) * AuxNs5395 1 k) - aux_sym_10372 (q 0) m 1 * AuxNs51 y t μ 1 k) +
        (ev y t μ (powerSeriesDef_30 (aux_sym_2822 ℚ m 2) * AuxNs5395 2 k) - aux_sym_10372 (q 0) m 2 * AuxNs51 y t μ 2 k) := by ring
    rw [e2]
    exact aux_lem_26278 nu (aux_lem_26278 nu (hr 0) (hr 1)) (hr 2)
  have h_step_5761 : aux_sym_10637 nu 0 ((μ : K) + 1) := by
    have := aux_lem_12882 nu hQ (μ + 1); push_cast at this; exact this
  have aux_sym_9015 : aux_sym_10637 nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (AuxNs5395 m k)) * t ^ μ)) :=
    aux_sym_1014 nu (h_step_49406 _ aux_sym_9449) (aux_sym_1014 nu (aux_sym_1014 nu h_step_5761 (aeval_lem_66 nu hQ hy _)) (aux_lem_27939 nu ht μ))
  have aux_sym_5471 := aux_sym_1014 nu (h_step_49406 _ (hq 0)) hB
  have hdt : d t = d (q 0) - d (y 0) := by rw [h_step_40009, map_sub]
  have key : d (AuxNs51 y t μ m k) - (d (q 0) • (aux_sym_10372 (q 0) * AuxNs51 y t μ) - d (y 0) • (AuxNs51 y t μ * aux_sym_10372 (y 0))) m k =
      d (q 0) * (ev y t μ (((aux_sym_2822 ℚ).map powerSeriesDef_30 * AuxNs5395) m k) - (aux_sym_10372 (q 0) * AuxNs51 y t μ) m k) -
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (AuxNs5395 m k)) * t ^ μ) := by
    have hP : AuxNs51 y t μ m k = ev y t μ (AuxNs5395 m k) := rfl
    rw [hP, hE, aux_lem_20678, hA, ← h_step_44127, hdt]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [key]
  exact aux_sym_3675 nu (aux_lem_27824 nu (by omega) aux_sym_5471) (aux_lem_27824 nu (by push_cast; omega) aux_sym_9015)

omit hQ in
theorem power_series_finset_eq_lem_2 {y : Fin 5 → K} (t : K) (μ : ℕ) (hμ : 2 ≤ μ) :
    ∃ s, AuxNs51 y t μ 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) ∧
      s = ∑ j ∈ Finset.range (μ - 2), aeval y (PowerSeries.coeff (j + 3) (AuxNs5395 0 2)) * t ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 2 := ⟨μ - 2, by omega⟩
  obtain ⟨h0, h1, h2⟩ := aux_lem_17743
  refine ⟨∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (AuxNs5395 0 2)) * t ^ j, ?_, by simp⟩
  simp only [AuxNs51, Matrix.of_apply, ev]
  rw [show m + 2 + 1 = m + 3 by ring, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', h0, h1, h2]
  have hs : ∑ i ∈ Finset.range m, aeval y (PowerSeries.coeff (i + 1 + 1 + 1) (AuxNs5395 0 2)) * t ^ (i + 1 + 1 + 1) =
      t ^ 2 * (t * ∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (AuxNs5395 0 2)) * t ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  simp [aux_sym_2453]
  ring

end Core

section auxDef_6854
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem aux_lem_18349 {k L : ℤ} {a x : K} (h : aux_sym_10637 nu k (a * x)) (ha : nu a ≤ (L : WithTop ℤ)) :
    aux_sym_10637 nu (k - L) x := by
  unfold aux_sym_10637 at *
  rw [nu.map_mul] at h
  cases hx : nu x with
  | top => exact le_top
  | coe b =>
    cases hA : nu a with
    | top => rw [hA] at ha; exact absurd ha (by simp)
    | coe c =>
      rw [hx, hA] at h; rw [hA] at ha
      have h1 : k ≤ c + b := by exact_mod_cast h
      have h2 : c ≤ L := by exact_mod_cast ha
      exact_mod_cast (show k - L ≤ b by omega)

omit [CharZero K] in
def subringDef_41 : Subring K where
  carrier := {x | aux_sym_10637 nu 0 x}
  mul_mem' := fun {a b} ha hb => by simpa using aux_sym_1014 nu ha hb
  one_mem' := aux_sym_6020 nu
  add_mem' := fun ha hb => aux_lem_26278 nu ha hb
  zero_mem' := aux_sym_9741 nu 0
  neg_mem' := fun ha => aux_sym_7075 nu ha

omit [CharZero K] in
theorem matrix_det_lem_37 (M : Matrix (Fin 3) (Fin 3) K) (hM : ∀ i j, aux_sym_10637 nu 0 (M i j)) :
    aux_sym_10637 nu 0 M.det ∧ ∀ i j, aux_sym_10637 nu 0 (M.adjugate i j) := by
  let M' : Matrix (Fin 3) (Fin 3) (subringDef_41 nu) := fun i j => ⟨M i j, hM i j⟩
  have hM' : (subringDef_41 nu).subtype.mapMatrix M' = M := by ext i j; rfl
  refine ⟨?_, fun i j => ?_⟩
  · rw [← hM', ← RingHom.map_det]; exact (M'.det).2
  · rw [← hM', ← RingHom.map_adjugate]; exact (M'.adjugate i j).2

omit [CharZero K] in
theorem matrix_det_lem_42 (π : K) (hπ : nu π = 1) (A : ℕ) (M : Matrix (Fin 3) (Fin 3) K)
    (hM : ∀ i j, aux_sym_10637 nu (-A) (M i j)) :
    aux_sym_10637 nu (-(3 * A)) M.det ∧ ∀ i j, aux_sym_10637 nu (-(2 * A)) (M.adjugate i j) := by
  have hp : ∀ k : ℕ, nu (π ^ k) = (k : ℤ) := by
    intro k; rw [nu.map_pow, hπ]; simp
  have hM' : ∀ i j, aux_sym_10637 nu 0 ((π ^ A • M) i j) := by
    intro i j
    have := aux_sym_1014 nu (show aux_sym_10637 nu A (π ^ A) by unfold aux_sym_10637; rw [hp]) (hM i j)
    simpa [Matrix.smul_apply, smul_eq_mul] using this
  obtain ⟨h1, h2⟩ := matrix_det_lem_37 nu _ hM'
  rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul] at h1
  refine ⟨?_, fun i j => ?_⟩
  · have := aux_lem_18349 nu h1 (le_of_eq (hp _)); simpa [mul_comm] using this
  · have h := h2 i j
    rw [Matrix.adjugate_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, ← pow_mul] at h
    have := aux_lem_18349 nu h (le_of_eq (hp _)); simpa [mul_comm] using this

include hQ in
theorem aux_lem_19520 {y : Fin 5 → K} (h_step_52497 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hy1 : aux_sym_10637 nu 0 (y 1))
    (i j : Fin 3) : aux_sym_10637 nu 0 (aux_sym_10372 (y 0) i j) := by
  rw [← aeval_eq_lem_27 nu hQ h_step_52497]
  have h2 : aux_sym_10637 nu 0 (2 : K) := by simpa using aux_lem_12882 nu hQ 2
  have hh : aux_sym_10637 nu 0 (1 / 2 : K) := by simpa using alg_hom_lem_12 nu hQ (1 / 2)
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination h_step_52497 / 2
  have hh' : aux_sym_10637 nu 0 (2⁻¹ : K) := by simpa using hh
  fin_cases i <;> fin_cases j <;> simp [aux_sym_2822, matrixDef_123, aux_sym_2453, aux_sym_2906, aux_sym_6285, hc] <;> (first | exact aux_sym_9741 nu 0 | exact hy1 | exact aux_sym_7075 nu hh' | exact aux_sym_7075 nu (aux_sym_6020 nu) | simpa using aux_sym_1014 nu h2 hy1)

include hQ in
theorem matrix_of_derivation_lem_2 {aux_sym_10288 : Type} [Field aux_sym_10288] [Algebra aux_sym_10288 K] (aux_sym_4684 : Derivation aux_sym_10288 K K)
    {y q : Fin 5 → K} (h_step_52497 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hy1 : aux_sym_10637 nu 0 (y 1)) (aux_sym_1386 : aux_sym_10637 nu 0 (q 1)) (hy0 : aux_sym_10637 nu 0 (y 0)) (aux_sym_2439 : aux_sym_10637 nu 0 (q 0))
    (P : Matrix (Fin 3) (Fin 3) K) (hP0 : ∀ i j, aux_sym_10637 nu 0 (P i j)) (e A aux_sym_5781 μ' : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), aux_sym_10637 nu k f → aux_sym_10637 nu (k - e) (aux_sym_4684 f))
    (hP : ∀ m k, aux_sym_10637 nu μ' (aux_sym_4684 (P m k) - (aux_sym_4684 (q 0) • (aux_sym_10372 (q 0) * P) - aux_sym_4684 (y 0) • (P * aux_sym_10372 (y 0))) m k))
    (m m' : Fin 3 → K) (hm : ∀ i, aux_sym_10637 nu (-A) (m i)) (hmm : ∀ i, aux_sym_10637 nu aux_sym_5781 (m' i - (P.mulVec m) i))
    (hK : aux_sym_5781 ≤ μ' - A) :
    (∀ i, aux_sym_10637 nu (aux_sym_5781 - e) (aux_sym_1652 aux_sym_4684 (q 0) m' i - (P.mulVec (aux_sym_1652 aux_sym_4684 (y 0) m)) i)) ∧
      (∀ i, aux_sym_10637 nu (-(A + e)) (aux_sym_1652 aux_sym_4684 (y 0) m i)) := by
  have h_step_49406 : ∀ f, aux_sym_10637 nu 0 f → aux_sym_10637 nu (-e) (aux_sym_4684 f) := fun f hf => by simpa using hd 0 f hf
  have hB := aux_lem_19520 nu hQ h_step_52497 hy1
  have hB' := aux_lem_19520 nu hQ hrq aux_sym_1386
  constructor
  · intro i
    have key : aux_sym_1652 aux_sym_4684 (q 0) m' i - (P.mulVec (aux_sym_1652 aux_sym_4684 (y 0) m)) i =
        aux_sym_4684 (m' i - (P.mulVec m) i) - aux_sym_4684 (q 0) * ∑ r, aux_sym_10372 (q 0) i r * (m' r - (P.mulVec m) r) +
        ∑ r, (aux_sym_4684 (P i r) - (aux_sym_4684 (q 0) • (aux_sym_10372 (q 0) * P) - aux_sym_4684 (y 0) • (P * aux_sym_10372 (y 0))) i r) * m r := by
      simp only [aux_sym_1652, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub, Derivation.leibniz]
      ring
    rw [key]
    refine aux_lem_26278 nu (aux_sym_3675 nu (hd _ _ (hmm i)) ?_) (sum_mem_of_finset_lem_38 nu _ _ _ fun r _ => ?_)
    · have := aux_sym_1014 nu (h_step_49406 _ aux_sym_2439) (sum_mem_of_finset_lem_38 nu Finset.univ _ (0 + aux_sym_5781) fun r _ => aux_sym_1014 nu (hB' i r) (hmm r))
      exact aux_lem_27824 nu (by omega) this
    · exact aux_lem_27824 nu (by omega) (aux_sym_1014 nu (hP i r) (hm r))
  · intro i
    simp only [aux_sym_1652]
    refine aux_sym_3675 nu (aux_lem_27824 nu (by omega) (hd (-A) _ (hm i))) ?_
    have := aux_sym_1014 nu (h_step_49406 _ hy0) (sum_mem_of_finset_lem_38 nu Finset.univ _ (0 + -A) fun r _ => aux_sym_1014 nu (hB i r) (hm r))
    exact aux_lem_27824 nu (show -(A + e) ≤ -e + (0 + -A) by omega)
      (aux_lem_383 nu (by simp [Matrix.mulVec, dotProduct]) this)

end auxDef_6854

section Final
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem aux_le_lem_2746 {k : ℤ} {T : ℕ} {t w : K} (h : aux_sym_10637 nu k (t ^ 2 * w)) (ht : nu t ≤ (T : WithTop ℤ))
    (hw : ¬ aux_sym_10637 nu 1 w) : k ≤ 2 * T := by
  unfold aux_sym_10637 at *
  rw [nu.map_mul, nu.map_pow] at h
  cases hwv : nu w with
  | top => exact absurd (hwv ▸ le_top) hw
  | coe c =>
    cases htv : nu t with
    | top => rw [htv] at ht; exact absurd ht (by simp)
    | coe τ =>
      rw [hwv, htv] at h; rw [htv] at ht; rw [hwv] at hw
      have h1 : k ≤ 2 * τ + c := by
        rw [← WithTop.coe_nsmul, ← WithTop.coe_add] at h
        have h' : k ≤ 2 • τ + c := by exact_mod_cast h
        simpa using h'
      have h2 : τ ≤ T := by exact_mod_cast ht
      have h3 : c < 1 := by
        by_contra hc; push_neg at hc; exact hw (by exact_mod_cast hc)
      omega

include hQ in
theorem aux_lem_6149 {aux_sym_10288 : Type} [Field aux_sym_10288] [Algebra aux_sym_10288 K] (aux_sym_4684 : Derivation aux_sym_10288 K K) (π : K)
    (hπ : nu π = 1) {y q : Fin 5 → K} (hy : ∀ i, aux_sym_10637 nu 0 (y i)) (hq : ∀ i, aux_sym_10637 nu 0 (q i))
    (ht : aux_sym_10637 nu 1 (q 0 - y 0)) (h_step_52497 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 2 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      aux_sym_10637 nu (μ + 1) (ev y (q 0 - y 0) μ (powerSeriesDef_30 (X i)) - q i))
    (d dl : Derivation ℚ K K) (hdl : ⇑dl = ⇑aux_sym_4684) (e N L T h_step_45661 h_step_35235 : ℕ)
    (hd : ∀ (k : ℤ) (f : K), aux_sym_10637 nu k f → aux_sym_10637 nu (k - e) (d f))
    (h_step_29124 : ∀ (k : ℤ) (f : K), aux_sym_10637 nu k f → aux_sym_10637 nu (k - e) (dl f))
    (n n' aux_sym_1545 : Fin 3 → K) (hn : aux_decl_582 d y n) (hn' : aux_decl_582 d q n') (hnl : aux_decl_582 dl y aux_sym_1545)
    (hnb : ∀ k, aux_sym_10637 nu (-N) (n k)) (hL : nu (aeval q (AuxNs261 ℚ)) ≤ (L : WithTop ℤ))
    (hT : nu (q 0 - y 0) ≤ (T : WithTop ℤ))
    (h_step_5008 : (aux_sym_3295 aux_sym_4684 (y 0) n).det ≠ 0) (h_step_51243 : nu (aux_sym_3295 aux_sym_4684 (y 0) n).det ≤ (h_step_45661 : WithTop ℤ))
    (h_step_45035 : ∀ r, ((aux_sym_3295 aux_sym_4684 (y 0) n).det • aux_sym_1652 aux_sym_4684 (q 0) (aux_sym_1652 aux_sym_4684 (q 0) (aux_sym_1652 aux_sym_4684 (q 0) n')) -
        (aux_sym_3295 aux_sym_4684 (q 0) n').mulVec ((aux_sym_3295 aux_sym_4684 (y 0) n).adjugate.mulVec
          (aux_sym_1652 aux_sym_4684 (y 0) (aux_sym_1652 aux_sym_4684 (y 0) (aux_sym_1652 aux_sym_4684 (y 0) n))))) r ≠ 0 →
        nu (((aux_sym_3295 aux_sym_4684 (y 0) n).det • aux_sym_1652 aux_sym_4684 (q 0) (aux_sym_1652 aux_sym_4684 (q 0) (aux_sym_1652 aux_sym_4684 (q 0) n')) -
        (aux_sym_3295 aux_sym_4684 (q 0) n').mulVec ((aux_sym_3295 aux_sym_4684 (y 0) n).adjugate.mulVec
          (aux_sym_1652 aux_sym_4684 (y 0) (aux_sym_1652 aux_sym_4684 (y 0) (aux_sym_1652 aux_sym_4684 (y 0) n))))) r) ≤ (h_step_35235 : WithTop ℤ))
    (hM2 : ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map aux_sym_4684 = aux_sym_4684 (q 0) • (aux_sym_10372 (q 0) * Ψ) - aux_sym_4684 (y 0) • (Ψ * aux_sym_10372 (y 0)) → Ψ 0 2 = 0)
    (h_step_34892 : 2 * T + h_step_45661 + h_step_35235 + 20 * e + 10 * N + L < μ) : False := by
  set t := q 0 - y 0 with h_step_40009
  have aux_sym_9449 : aux_sym_10637 nu 0 t := aux_lem_27824 nu (by norm_num) ht
  set P := AuxNs51 y t μ with h_step_45036
  have hP0 : ∀ i j, aux_sym_10637 nu 0 (P i j) := aux_lem_6452 nu hQ hy aux_sym_9449 μ
  set W : Matrix (Fin 3) (Fin 3) K := Matrix.of fun m r => aeval q (V ℚ m (X (auxDef_9338 r))) with h_step_33335
  have h_step_30850 : ∀ i j, aux_sym_10637 nu 0 (W i j) := fun i j => aeval_lem_66 nu hQ hq _
  have h_step_26508 : W.det = 24 * aeval q (AuxNs261 ℚ) := by
    have h_step_52881 : W = (aeval q).toRingHom.mapMatrix (matrixDef_156 ℚ) := by ext i j; rfl
    rw [h_step_52881, ← RingHom.map_det, aux_lem_16234 ℚ]; simp
  have h_step_8035 : nu W.det ≤ (L : WithTop ℤ) := by
    rw [h_step_26508, nu.map_mul]
    have h_step_43846 : nu (24 : K) = 0 := by
      have := hQ 24 (by norm_num); simpa using this
    rw [h_step_43846, zero_add]; exact hL
  have h1 := matrix_aeval_of_derivation_lem nu hQ hy hq ht h_step_52497 hrq μ (by omega) hg d e N (by omega) (by omega) hd n n' hn hn' hnb
  have hK0 : ∀ i, aux_sym_10637 nu ((μ : ℤ) - e - N - L) (n' i - (P.mulVec n) i) := by
    intro i
    set v : Fin 3 → K := fun m => (P.mulVec n) m - n' m
    have aux_sym_6589 : (W.det • v) i = ∑ r, (∑ m, v m * W m r) * W.adjugate r i := by
      have := congrFun (show (Matrix.vecMul (Matrix.vecMul v W) W.adjugate) = W.det • v by
        rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]) i
      rw [← this]; simp [Matrix.vecMul, dotProduct]
    have hs : aux_sym_10637 nu ((μ : ℤ) - e - N) ((W.det • v) i) := by
      rw [aux_sym_6589]
      exact sum_mem_of_finset_lem_38 nu _ _ _ fun r _ =>
        aux_lem_27824 nu (by omega) (aux_sym_1014 nu (h1 r) ((matrix_det_lem_37 nu W h_step_30850).2 r i))
    rw [Pi.smul_apply, smul_eq_mul] at hs
    have := aux_sym_7075 nu (aux_lem_18349 nu hs h_step_8035)
    simp only [v, neg_sub] at this
    exact this
  have hP : ∀ m k, aux_sym_10637 nu ((μ : ℤ) - e)
      (aux_sym_4684 (P m k) - (aux_sym_4684 (q 0) • (aux_sym_10372 (q 0) * P) - aux_sym_4684 (y 0) • (P * aux_sym_10372 (y 0))) m k) := by
    intro m k
    have := of_derivation_finset_lem_4 nu hQ hy hq ht h_step_52497 hrq μ (by omega) hg dl e (by omega) h_step_29124 aux_sym_1545 hnl m k
    rw [hdl] at this; exact this
  have h_step_34358 : ∀ (k : ℤ) (f : K), aux_sym_10637 nu k f → aux_sym_10637 nu (k - e) (aux_sym_4684 f) := by rw [← hdl]; exact h_step_29124
  have hy1 := hy 1; have aux_sym_1386 := hq 1; have hy0 := hy 0; have aux_sym_2439 := hq 0
  obtain ⟨c1, aux_sym_8407⟩ := matrix_of_derivation_lem_2 nu hQ aux_sym_4684 h_step_52497 hrq hy1 aux_sym_1386 hy0 aux_sym_2439 P hP0 e N _ _ (by omega) h_step_34358 hP n n'
    hnb hK0 (by omega)
  obtain ⟨c2, aux_sym_6691⟩ := matrix_of_derivation_lem_2 nu hQ aux_sym_4684 h_step_52497 hrq hy1 aux_sym_1386 hy0 aux_sym_2439 P hP0 e (N + e) _ _ (by omega) h_step_34358 hP
    _ _ aux_sym_8407 c1 (by omega)
  obtain ⟨aux_sym_10146, aux_sym_5404⟩ := matrix_of_derivation_lem_2 nu hQ aux_sym_4684 h_step_52497 hrq hy1 aux_sym_1386 hy0 aux_sym_2439 P hP0 e (N + e + e) _ _ (by omega)
    h_step_34358 hP _ _ aux_sym_6691 c2 (by omega)
  set AuxStruct196 := aux_sym_3295 aux_sym_4684 (y 0) n
  set h_step_35413 := aux_sym_3295 aux_sym_4684 (q 0) n'
  set v := aux_sym_1652 aux_sym_4684 (y 0) (aux_sym_1652 aux_sym_4684 (y 0) (aux_sym_1652 aux_sym_4684 (y 0) n))
  set v' := aux_sym_1652 aux_sym_4684 (q 0) (aux_sym_1652 aux_sym_4684 (q 0) (aux_sym_1652 aux_sym_4684 (q 0) n'))
  set E := h_step_35413 - P * AuxStruct196 with hE
  have hPN : ∀ i j, (P * AuxStruct196) i j = (P.mulVec (![n, aux_sym_1652 aux_sym_4684 (y 0) n, aux_sym_1652 aux_sym_4684 (y 0) (aux_sym_1652 aux_sym_4684 (y 0) n)] j)) i := by
    intro i j; simp [AuxStruct196, aux_sym_3295, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  set A2 : ℕ := N + 2 * e
  have h_step_11633 : ∀ i j, aux_sym_10637 nu (-(A2 : ℕ)) (AuxStruct196 i j) := by
    intro i j
    fin_cases j
    · simpa [AuxStruct196, aux_sym_3295] using aux_lem_27824 nu (by push_cast; omega) (hnb i)
    · simpa [AuxStruct196, aux_sym_3295] using aux_lem_27824 nu (by push_cast; omega) (aux_sym_8407 i)
    · simpa [AuxStruct196, aux_sym_3295] using aux_lem_27824 nu (by push_cast; omega) (aux_sym_6691 i)
  have h_step_8498 : ∀ i j, aux_sym_10637 nu ((μ : ℤ) - e - N - L - 2 * e) (E i j) := by
    intro i j
    simp only [hE, Matrix.sub_apply, hPN]
    fin_cases j
    · simpa [h_step_35413, aux_sym_3295] using aux_lem_27824 nu (by omega) (hK0 i)
    · simpa [h_step_35413, aux_sym_3295] using aux_lem_27824 nu (by omega) (c1 i)
    · simpa [h_step_35413, aux_sym_3295] using aux_lem_27824 nu (by omega) (c2 i)
  obtain ⟨h_step_8530, h_step_3704⟩ := matrix_det_lem_42 nu π hπ A2 AuxStruct196 h_step_11633
  have h_step_43217 : AuxStruct196.det • v' - h_step_35413.mulVec (AuxStruct196.adjugate.mulVec v) =
      AuxStruct196.det • (v' - P.mulVec v) - E.mulVec (AuxStruct196.adjugate.mulVec v) := by
    have hN' : h_step_35413 = E + P * AuxStruct196 := by rw [hE]; abel
    rw [hN', Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec v AuxStruct196, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, smul_sub]
    abel
  have h_step_55875 : AuxStruct196.det • v' = h_step_35413.mulVec (AuxStruct196.adjugate.mulVec v) := by
    rw [← sub_eq_zero]
    funext r
    by_contra aux_sym_8036
    have h_step_23409 : aux_sym_10637 nu ((μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e)
        ((AuxStruct196.det • v' - h_step_35413.mulVec (AuxStruct196.adjugate.mulVec v)) r) := by
      rw [h_step_43217, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine aux_sym_3675 nu ?_ ?_
      · exact aux_lem_27824 nu (by push_cast; omega) (aux_sym_1014 nu h_step_8530 (aux_sym_10146 r))
      · simp only [Matrix.mulVec, dotProduct]
        refine sum_mem_of_finset_lem_38 nu _ _ _ fun j _ => ?_
        refine aux_lem_27824 nu (by push_cast; omega) (aux_sym_1014 nu (h_step_8498 r j) (sum_mem_of_finset_lem_38 nu _ _ (-(2 * A2 : ℤ) +
          -((N + e + e + e : ℕ) : ℤ)) fun s _ => aux_sym_1014 nu (h_step_3704 j s) (aux_sym_5404 s)))
    have hle := h_step_45035 r aux_sym_8036
    have := le_trans h_step_23409 hle
    have : (μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e ≤ h_step_35235 := by
      exact_mod_cast this
    push_cast [A2] at this
    omega
  have h_step_11169 := aux_lem_17102 aux_sym_10288 K aux_sym_4684 (y 0) (q 0) n n' h_step_5008 h_step_55875
  have hz := hM2 _ h_step_11169
  have hU : IsUnit AuxStruct196.det := isUnit_iff_ne_zero.mpr h_step_5008
  have hPs : h_step_35413 * AuxStruct196⁻¹ = E * AuxStruct196⁻¹ + P := by
    rw [hE, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]; abel
  rw [hPs, Matrix.add_apply] at hz
  have h_step_10804 : AuxStruct196.det * (E * AuxStruct196⁻¹) 0 2 = (E * AuxStruct196.adjugate) 0 2 := by
    rw [Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      Ring.inverse_eq_inv', mul_inv_cancel₀ h_step_5008, one_mul]
  have hdP : aux_sym_10637 nu ((μ : ℤ) - e - N - L - 2 * e + -(2 * A2 : ℤ)) (AuxStruct196.det * P 0 2) := by
    have e1 : AuxStruct196.det * P 0 2 = -(E * AuxStruct196.adjugate) 0 2 := by
      rw [← h_step_10804]; linear_combination AuxStruct196.det * hz
    rw [e1]
    refine aux_sym_7075 nu ?_
    simp only [Matrix.mul_apply]
    exact sum_mem_of_finset_lem_38 nu _ _ _ fun r _ => by
      exact_mod_cast aux_sym_1014 nu (h_step_8498 0 r) (h_step_3704 r 2)
  have h_step_5903 := aux_lem_18349 nu hdP h_step_51243
  obtain ⟨s, hs, h_step_2211⟩ := power_series_finset_eq_lem_2 (y := y) t μ hμ
  have hs0 : aux_sym_10637 nu 0 s := by
    rw [h_step_2211]; exact sum_mem_of_finset_lem_38 nu _ _ _ fun j _ => by
      simpa using aux_sym_1014 nu (aeval_lem_66 nu hQ hy _) (by simpa using aux_lem_27939 nu aux_sym_9449 j)
  have hw : ¬ aux_sym_10637 nu 1 (y 1 ^ 2 + t * s) := by
    intro h
    have h2 : aux_sym_10637 nu 1 (y 1 ^ 2) := by
      have := aux_sym_3675 nu h (show aux_sym_10637 nu 1 (t * s) by simpa using aux_sym_1014 nu ht hs0)
      simpa using this
    have hc : aux_sym_10637 nu 0 (2 * y 0 * (y 0 - 1)) := by
      have h2' : aux_sym_10637 nu 0 (2 : K) := by simpa using aux_lem_12882 nu hQ 2
      simpa using aux_sym_1014 nu (aux_sym_1014 nu h2' hy0) (aux_sym_3675 nu hy0 (aux_sym_6020 nu))
    have := aux_sym_1014 nu h2 (aux_lem_27939 nu hc 2)
    have h1 : y 1 ^ 2 * (2 * y 0 * (y 0 - 1)) ^ 2 = 1 := by linear_combination (1 + 2 * y 0 * (y 0 - 1) * y 1) * h_step_52497
    rw [h1] at this
    unfold aux_sym_10637 at this; rw [nu.map_one] at this
    have h_step_42554 : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := this
    exact absurd (WithTop.coe_le_coe.mp h_step_42554) (by norm_num)
  have hs' : P 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) := hs
  rw [hs'] at h_step_5903
  have := aux_le_lem_2746 nu h_step_5903 hT hw
  push_cast [A2] at this
  omega

end Final

end

end aux_sym_8266.M.AuxNs5747
