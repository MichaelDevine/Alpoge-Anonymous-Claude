import Mathlib
import Proofs.PolynomialRings.MPolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs1122MatrixLinearEq
import Proofs.PolynomialRings.MatrixLinearValNsGPolynomialRingsEq
import Proofs.CombinatoricsGraph.AbelianHeightsNs202CombinatoricsGraphEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.M.MatrixLinearValNs

open MvPolynomial AbelianHeightsNs446 AbelianHeightsNs446.M AbelianHeightsNs446.M.MatrixLinearNs1122

noncomputable section

section Val
variable {K : Type} [Field K] (nu : AddValuation K (WithTop ℤ))

def ArtinGaloisNs3068 (k : ℤ) (x : K) : Prop := ((k : ℤ) : WithTop ℤ) ≤ nu x

theorem matrix_linear_eq_lem_12404 (k : ℤ) : ArtinGaloisNs3068 nu k 0 := by simp [ArtinGaloisNs3068]

theorem matrix_linear_eq_lem_11100 {k : ℤ} {x y : K} (hx : ArtinGaloisNs3068 nu k x) (hy : ArtinGaloisNs3068 nu k y) : ArtinGaloisNs3068 nu k (x + y) :=
  nu.map_le_add hx hy

theorem matrix_linear_eq_lem_9004 {k : ℤ} {x : K} (hx : ArtinGaloisNs3068 nu k x) : ArtinGaloisNs3068 nu k (-x) := by
  unfold ArtinGaloisNs3068; rwa [nu.map_neg]

theorem matrix_linear_eq_lem_4472 {k : ℤ} {x y : K} (hx : ArtinGaloisNs3068 nu k x) (hy : ArtinGaloisNs3068 nu k y) : ArtinGaloisNs3068 nu k (x - y) := by
  rw [sub_eq_add_neg]; exact matrix_linear_eq_lem_11100 nu hx (matrix_linear_eq_lem_9004 nu hy)

theorem matrix_linear_le_lem_176 {a b : ℤ} {x y : K} (hx : ArtinGaloisNs3068 nu a x) (hy : ArtinGaloisNs3068 nu b y) : ArtinGaloisNs3068 nu (a + b) (x * y) := by
  unfold ArtinGaloisNs3068 at *; rw [nu.map_mul, WithTop.coe_add]; exact add_le_add hx hy

theorem sum_mem_lem_1812 {a b : ℤ} {x : K} (hab : a ≤ b) (hx : ArtinGaloisNs3068 nu b x) : ArtinGaloisNs3068 nu a x :=
  le_trans (by exact_mod_cast hab) hx

theorem sum_mem_lem_1008 {ι : Type} (s : Finset ι) (f : ι → K) (k : ℤ) (h : ∀ i ∈ s, ArtinGaloisNs3068 nu k (f i)) :
    ArtinGaloisNs3068 nu k (∑ i ∈ s, f i) :=
  AddValuation.map_le_sum nu h

theorem abs_eq_lem_1306 {a : ℤ} {x : K} (hx : ArtinGaloisNs3068 nu a x) (n : ℕ) : ArtinGaloisNs3068 nu (n * a) (x ^ n) := by
  induction n with
  | zero => simp [ArtinGaloisNs3068]
  | succ n ih =>
    rw [pow_succ]
    have := matrix_linear_le_lem_176 nu ih hx
    convert this using 2; push_cast; ring

theorem matrix_linear_eq_lem_7612 : ArtinGaloisNs3068 nu 0 (1 : K) := by simp [ArtinGaloisNs3068]

theorem matrix_linear_ne_zero_lem_12 {k : ℤ} {x y : K} (h : x = y) (hy : ArtinGaloisNs3068 nu k y) : ArtinGaloisNs3068 nu k x := h ▸ hy

end Val

section PolynomialRingsNs1928
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem matrix_linear_eq_zero_lem_38 (c : ℚ) : ArtinGaloisNs3068 nu 0 (algebraMap ℚ K c) := by
  by_cases hc : c = 0
  · simp [hc, ArtinGaloisNs3068]
  · unfold ArtinGaloisNs3068; rw [hQ c hc]; simp

theorem mvpoly_poly_abs_eq_lem_64 {y : Fin 5 → K} (hy : ∀ i, ArtinGaloisNs3068 nu 0 (y i)) (p : LinearRecurrenceStruct16 ℚ) : ArtinGaloisNs3068 nu 0 (aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact matrix_linear_eq_zero_lem_38 nu hQ a
  | add p q hp hq => rw [map_add]; exact matrix_linear_eq_lem_11100 nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using matrix_linear_le_lem_176 nu hp (hy n)

omit hQ in
def ev (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (LinearRecurrenceStruct16 ℚ)) : K :=
  ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * t ^ j

theorem matrix_linear_prop_lem_576 {y : Fin 5 → K} (hy : ∀ i, ArtinGaloisNs3068 nu 0 (y i)) {t : K} (ht : ArtinGaloisNs3068 nu 0 t) (μ : ℕ)
    (u : PowerSeries (LinearRecurrenceStruct16 ℚ)) : ArtinGaloisNs3068 nu 0 (ev y t μ u) := by
  refine sum_mem_lem_1008 nu _ _ 0 fun j _ => ?_
  simpa using matrix_linear_le_lem_176 nu (mvpoly_poly_abs_eq_lem_64 nu hQ hy _) (by simpa using abs_eq_lem_1306 nu ht j)

omit hQ in
theorem matrix_linear_eq_lem_3936 (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (LinearRecurrenceStruct16 ℚ)) :
    ev y t μ (u + v) = ev y t μ u + ev y t μ v := by
  simp [ev, add_mul, Finset.sum_add_distrib]

omit hQ in
theorem core_arithmetic_eq_lem_15990 (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (LinearRecurrenceStruct16 ℚ)) :
    ev y t μ (u - v) = ev y t μ u - ev y t μ v := by
  simp [ev, sub_mul, Finset.sum_sub_distrib]

omit hQ in
theorem matrix_linear_eq_lem_2896 (y : Fin 5 → K) (t : K) (μ : ℕ) (b : LinearRecurrenceStruct16 ℚ) :
    ev y t μ (PowerSeries.C b) = aeval y b := by
  unfold ev
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [PowerSeries.coeff_C, hj]
  · simp

omit hQ in
theorem matrix_linear_eq_lem_2050 (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (LinearRecurrenceStruct16 ℚ)) (b : LinearRecurrenceStruct16 ℚ) :
    ev y t μ (u * PowerSeries.C b) = ev y t μ u * aeval y b := by
  simp only [ev, PowerSeries.coeff_mul_C, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

omit hQ in
theorem matrix_linear_eq_lem_12190 (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (LinearRecurrenceStruct16 ℚ)) :
    ev y t μ u = (PowerSeries.trunc (μ + 1) u).eval₂ (aeval y).toRingHom t := by
  rw [Polynomial.eval₂_eq_sum_range' _ (PowerSeries.natDegree_trunc_lt u μ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.1 hj)]
  rfl

theorem matrix_linear_prop_of_poly_lem {y : Fin 5 → K} (hy : ∀ i, ArtinGaloisNs3068 nu 0 (y i)) {t : K} (ht : ArtinGaloisNs3068 nu 0 t)
    (r : Polynomial (LinearRecurrenceStruct16 ℚ)) : ArtinGaloisNs3068 nu 0 (r.eval₂ (aeval y).toRingHom t) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine sum_mem_lem_1008 nu _ _ 0 fun j _ => ?_
  simpa using matrix_linear_le_lem_176 nu (mvpoly_poly_abs_eq_lem_64 nu hQ hy (r.coeff j)) (by simpa using abs_eq_lem_1306 nu ht j)

theorem matrix_linear_prop_lem_644 {y : Fin 5 → K} (hy : ∀ i, ArtinGaloisNs3068 nu 0 (y i)) {t : K} (ht : ArtinGaloisNs3068 nu 1 t) (μ : ℕ)
    (u v : PowerSeries (LinearRecurrenceStruct16 ℚ)) :
    ArtinGaloisNs3068 nu (μ + 1) (ev y t μ (u * v) - ev y t μ u * ev y t μ v) := by
  have matrix_linear_exists_lem_1318 : ArtinGaloisNs3068 nu 0 t := sum_mem_lem_1812 nu (by norm_num) ht
  set p := PowerSeries.trunc (μ + 1) u * PowerSeries.trunc (μ + 1) v
  have h1 : ev y t μ (u * v) = (PowerSeries.trunc (μ + 1) (p : PowerSeries (LinearRecurrenceStruct16 ℚ))).eval₂
      (aeval y).toRingHom t := by
    rw [matrix_linear_eq_lem_12190, ← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul]
  have h2 : ev y t μ u * ev y t μ v = p.eval₂ (aeval y).toRingHom t := by
    rw [matrix_linear_eq_lem_12190, matrix_linear_eq_lem_12190, Polynomial.eval₂_mul]
  have hdvd : (Polynomial.X ^ (μ + 1) : Polynomial (LinearRecurrenceStruct16 ℚ)) ∣
      PowerSeries.trunc (μ + 1) (p : PowerSeries (LinearRecurrenceStruct16 ℚ)) - p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  rw [h1, h2, ← Polynomial.eval₂_sub, hr, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have := matrix_linear_le_lem_176 nu (abs_eq_lem_1306 nu ht (μ + 1)) (matrix_linear_prop_of_poly_lem nu hQ hy matrix_linear_exists_lem_1318 r)
  refine sum_mem_lem_1812 nu (le_of_eq ?_) this
  push_cast; ring

end PolynomialRingsNs1928

section CoreArithmeticHomNs2

theorem matrix_linear_eq_lem_12436 : ∃ Φ : LinearRecurrenceStruct16 ℚ →+* PowerSeries (LinearRecurrenceStruct16 ℚ), ∀ b, Φ b = matrixAbsDef_14 b := by
  obtain ⟨⟨Φ, hΦ⟩, _⟩ := AbelianHeightsNs446.G.deriv_coeff_eq_lem_54 (LinearRecurrenceStruct16 ℚ) (LinearRecurrenceStruct16 ℚ) ((D ℚ).restrictScalars ℤ) (RingHom.id _)
  exact ⟨Φ, fun b => (hΦ b).trans rfl⟩

theorem matrix_linear_eq_lem_3718 (b c : LinearRecurrenceStruct16 ℚ) : matrixAbsDef_14 (b + c) = matrixAbsDef_14 b + matrixAbsDef_14 c := by
  obtain ⟨Φ, hΦ⟩ := matrix_linear_eq_lem_12436; rw [← hΦ, ← hΦ, ← hΦ, map_add]

theorem matrix_linear_eq_lem_3134 (b c : LinearRecurrenceStruct16 ℚ) : matrixAbsDef_14 (b * c) = matrixAbsDef_14 b * matrixAbsDef_14 c := by
  obtain ⟨Φ, hΦ⟩ := matrix_linear_eq_lem_12436; rw [← hΦ, ← hΦ, ← hΦ, map_mul]

theorem abs_eq_zero_lem_72 (a : ℚ) : matrixAbsDef_14 (C a) = PowerSeries.C (C a) := by
  ext j
  cases j with
  | zero => simp [matrixAbsDef_14]
  | succ j =>
    have h0 : D ℚ (C a : LinearRecurrenceStruct16 ℚ) = 0 := by
      rw [show (C a : LinearRecurrenceStruct16 ℚ) = algebraMap ℚ (LinearRecurrenceStruct16 ℚ) a from rfl, Derivation.map_algebraMap]
    simp only [matrixAbsDef_14, PowerSeries.coeff_mk, Function.iterate_succ_apply, h0,
      Function.iterate_fixed (map_zero (D ℚ)), smul_zero, PowerSeries.coeff_C]
    simp

theorem abs_eq_lem_428 (j : ℕ) : ∃ c : LinearRecurrenceStruct16 ℚ, (D ℚ)^[j] (abelianHeightsDef_526 ℚ) = c * abelianHeightsDef_526 ℚ := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (-2 * abelianHeightsDef_204 ℚ * (2 * abelianHeightsDef_498 ℚ - 1)) + D ℚ c, ?_⟩
    rw [Function.iterate_succ_apply', hc, Derivation.leibniz, matrix_linear_eq_lem_7064 ℚ, smul_eq_mul, smul_eq_mul]
    ring

end CoreArithmeticHomNs2

section TensorLiouvilleNs68
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem matrix_linear_prop_lem_992 {y q : Fin 5 → K} (hy : ∀ i, ArtinGaloisNs3068 nu 0 (y i)) (hq : ∀ i, ArtinGaloisNs3068 nu 0 (q i)) {t : K}
    (ht : ArtinGaloisNs3068 nu 1 t) (μ : ℕ) (hg : ∀ i, ArtinGaloisNs3068 nu (μ + 1) (ev y t μ (matrixAbsDef_14 (X i)) - q i)) (b : LinearRecurrenceStruct16 ℚ) :
    ArtinGaloisNs3068 nu (μ + 1) (ev y t μ (matrixAbsDef_14 b) - aeval q b) := by
  have matrix_linear_exists_lem_1318 : ArtinGaloisNs3068 nu 0 t := sum_mem_lem_1812 nu (by norm_num) ht
  induction b using MvPolynomial.induction_on with
  | C a => rw [abs_eq_zero_lem_72, matrix_linear_eq_lem_2896, aeval_C, aeval_C, sub_self]; exact matrix_linear_eq_lem_12404 nu _
  | add p r hp hr =>
    rw [matrix_linear_eq_lem_3718, matrix_linear_eq_lem_3936, map_add, add_sub_add_comm]; exact matrix_linear_eq_lem_11100 nu hp hr
  | mul_X p n hp =>
    rw [matrix_linear_eq_lem_3134, map_mul, aeval_X]
    have e : ev y t μ (matrixAbsDef_14 p * matrixAbsDef_14 (X n)) - aeval q p * q n =
        (ev y t μ (matrixAbsDef_14 p * matrixAbsDef_14 (X n)) - ev y t μ (matrixAbsDef_14 p) * ev y t μ (matrixAbsDef_14 (X n))) +
        ev y t μ (matrixAbsDef_14 p) * (ev y t μ (matrixAbsDef_14 (X n)) - q n) + q n * (ev y t μ (matrixAbsDef_14 p) - aeval q p) := by
      ring
    rw [e]
    refine matrix_linear_eq_lem_11100 nu (matrix_linear_eq_lem_11100 nu (matrix_linear_prop_lem_644 nu hQ hy ht μ _ _) ?_) ?_
    · simpa using matrix_linear_le_lem_176 nu (matrix_linear_prop_lem_576 nu hQ hy matrix_linear_exists_lem_1318 μ (matrixAbsDef_14 p)) (hg n)
    · simpa using matrix_linear_le_lem_176 nu (hq n) hp

omit hQ in
theorem matrix_linear_eq_lem_2188 (y : Fin 5 → K) (t : K) (μ : ℕ) (hμ : 1 ≤ μ) :
    ev y t μ (matrixAbsDef_14 (X 0)) = y 0 + t := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 1 := ⟨μ - 1, by omega⟩
  have hD : D ℚ (X 0 : LinearRecurrenceStruct16 ℚ) = 1 := deriv_eq_lem_392 ℚ
  have h2 : ∀ j, (D ℚ)^[j + 2] (X 0 : LinearRecurrenceStruct16 ℚ) = 0 := by
    intro j
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hD, (D ℚ).map_one_eq_zero,
      Function.iterate_fixed (map_zero (D ℚ))]
  unfold ev
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [matrixAbsDef_14, PowerSeries.coeff_mk, h2, smul_zero, map_zero, zero_mul, Finset.sum_const_zero]
  simp [hD]; ring

theorem matrix_linear_prop_lem_50 {y q : Fin 5 → K} (hy : ∀ i, ArtinGaloisNs3068 nu 0 (y i)) (hq : ∀ i, ArtinGaloisNs3068 nu 0 (q i)) {t : K}
    (ht : ArtinGaloisNs3068 nu 1 t) (μ : ℕ) (hμ : 1 ≤ μ) (polynomial_rings_eq_lem_1442 : q 0 = y 0 + t)
    (h_step_hyp_59334 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ArtinGaloisNs3068 nu (μ + 1) (ev y t μ (matrixAbsDef_14 (X i)) - q i))
    (b : LinearRecurrenceStruct16 ℚ) : ArtinGaloisNs3068 nu (μ + 1) (ev y t μ (matrixAbsDef_14 b) - aeval q b) := by
  have matrix_linear_exists_lem_1318 : ArtinGaloisNs3068 nu 0 t := sum_mem_lem_1812 nu (by norm_num) ht
  set e1 := ev y t μ (matrixAbsDef_14 (X 1)) with he1
  have hr0 : ∀ z : Fin 5 → K, aeval z (abelianHeightsDef_526 ℚ) = 2 * z 0 * (z 0 - 1) * z 1 - 1 := by
    intro z; simp [abelianHeightsDef_526, abelianHeightsDef_498, abelianHeightsDef_204]
  have h_step_hyp_13654 : ev y t μ (matrixAbsDef_14 (abelianHeightsDef_526 ℚ)) = 0 := by
    unfold ev
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨c, hc⟩ := abs_eq_lem_428 j
    simp [matrixAbsDef_14, PowerSeries.coeff_mk, hc, map_smul, map_mul, hr0, h_step_hyp_59334]
  have step : ∀ q' : Fin 5 → K, (∀ i, ArtinGaloisNs3068 nu 0 (q' i)) → q' 0 = q 0 →
      (∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), q' i = q i) →
      ArtinGaloisNs3068 nu (μ + 1) (e1 - q' 1) → ∀ b : LinearRecurrenceStruct16 ℚ, ArtinGaloisNs3068 nu (μ + 1) (ev y t μ (matrixAbsDef_14 b) - aeval q' b) := by
    intro q' hq' h0 h_step_hyp_43874 h1
    refine matrix_linear_prop_lem_992 nu hQ hy hq' ht μ fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [matrix_linear_eq_lem_2188 y t μ hμ, h0, polynomial_rings_eq_lem_1442, sub_self]; exact matrix_linear_eq_lem_12404 nu _
    · exact h1
    · show ArtinGaloisNs3068 nu _ (ev y t μ (matrixAbsDef_14 (X 2)) - q' 2)
      have := hg 2 (by simp); rwa [h_step_hyp_43874 2 (by simp)]
    · show ArtinGaloisNs3068 nu _ (ev y t μ (matrixAbsDef_14 (X 3)) - q' 3)
      have := hg 3 (by simp); rwa [h_step_hyp_43874 3 (by simp)]
    · show ArtinGaloisNs3068 nu _ (ev y t μ (matrixAbsDef_14 (X 4)) - q' 4)
      have := hg 4 (by simp); rwa [h_step_hyp_43874 4 (by simp)]
  have h_eq_hyp_5526 := step (Function.update q 1 e1)
    (fun i => by
      by_cases h : i = 1
      · subst h; simpa using matrix_linear_prop_lem_576 nu hQ hy matrix_linear_exists_lem_1318 μ (matrixAbsDef_14 (X 1))
      · simpa [h] using hq i)
    (by simp) (fun i hi => by fin_cases hi <;> simp) (by simp; exact matrix_linear_eq_lem_12404 nu _) (abelianHeightsDef_526 ℚ)
  rw [h_step_hyp_13654, zero_sub, hr0] at h_eq_hyp_5526
  simp only [Function.update_self, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true,
    Function.update_of_ne] at h_eq_hyp_5526
  have h1 : ArtinGaloisNs3068 nu (μ + 1) (e1 - q 1) := by
    have := matrix_linear_eq_lem_9004 nu (matrix_linear_le_lem_176 nu (hq 1) h_eq_hyp_5526)
    rw [zero_add] at this
    refine matrix_linear_ne_zero_lem_12 nu ?_ this
    linear_combination (-e1) * hrq
  exact step q hq rfl (fun _ _ => rfl) h1 b

end TensorLiouvilleNs68

section PolynomialRingsNs448
variable {K : Type} [Field K] [CharZero K]

theorem matrix_linear_eq_lem_3194 (y : Fin 5 → K) (i : Fin 5) :
    aeval y (D ℤ (X i)) = aeval y (D ℚ (X i)) := by
  fin_cases i <;> simp [matrix_linear_eq_lem_10974]

theorem matrix_linear_eq_lem_8124 (y : Fin 5 → K) (m : Fin 3) (i : Fin 5) :
    aeval y (V ℤ m (X i)) = aeval y (V ℚ m (X i)) := by
  fin_cases m <;> fin_cases i <;> simp [V, matrix_linear_eq_lem_7378, deriv_lt_lem_14, deriv_lt_lem_8]

theorem matrix_linear_prop_of_sum_lem_70 (d : Derivation ℚ K K) (y : Fin 5 → K) (h_step_hyp_59334 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : IsSumEqPred14 d y n) (i : Fin 5) :
    d (y i) = d (y 0) * aeval y (D ℚ (X i)) + ∑ m : Fin 3, n m * aeval y (V ℚ m (X i)) := by
  have h2 : d (2 : K) = 0 := by have := d.map_natCast 2; simpa using this
  fin_cases i
  · simp [matrix_linear_eq_lem_10974, V, matrix_linear_eq_lem_7378, deriv_lt_lem_14, deriv_lt_lem_8, Fin.sum_univ_three]
  · have h := congrArg d h_step_hyp_59334
    simp only [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub, h2, smul_eq_mul] at h
    simp [matrix_linear_eq_lem_10974, V, matrix_linear_eq_lem_7378, deriv_lt_lem_14, deriv_lt_lem_8, Fin.sum_univ_three]
    linear_combination y 1 * h - d (y 1) * h_step_hyp_59334
  · have := hn 0
    simp only [matrixDef_650, matrix_linear_eq_lem_3194, matrix_linear_eq_lem_8124] at this
    simpa using this
  · have := hn 1
    simp only [matrixDef_650, matrix_linear_eq_lem_3194, matrix_linear_eq_lem_8124] at this
    simpa using this
  · have := hn 2
    simp only [matrixDef_650, matrix_linear_eq_lem_3194, matrix_linear_eq_lem_8124] at this
    simpa using this

theorem deriv_eq_lem_508 (d : Derivation ℚ K K) (y : Fin 5 → K) (h_step_hyp_59334 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : IsSumEqPred14 d y n) (b : LinearRecurrenceStruct16 ℚ) :
    d (aeval y b) = d (y 0) * aeval y (D ℚ b) + ∑ m : Fin 3, n m * aeval y (V ℚ m b) := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have hc : (C a : LinearRecurrenceStruct16 ℚ) = algebraMap ℚ (LinearRecurrenceStruct16 ℚ) a := rfl
    rw [aeval_C, Derivation.map_algebraMap, hc]
    simp [Derivation.map_algebraMap]
  | add p r hp hr =>
    simp only [map_add, hp, hr, mul_add, Finset.sum_add_distrib]; ring
  | mul_X p i hp =>
    have hg := matrix_linear_prop_of_sum_lem_70 d y h_step_hyp_59334 n hn i
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp, hg,
      Fin.sum_univ_three] at *
    ring

theorem deriv_prop_of_sum_lem (d : Derivation ℚ K K) (y : Fin 5 → K) (h_step_hyp_59334 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : IsSumEqPred14 d y n) (t : K) (μ : ℕ) (u : PowerSeries (LinearRecurrenceStruct16 ℚ)) :
    d (ev y t μ u) = d (y 0) * ev y t μ (coeffDef_10 (D ℚ) u) +
      ∑ m : Fin 3, n m * ev y t μ (coeffDef_10 (V ℚ m) u) +
      d t * (ev y t μ (PowerSeries.derivative (R := LinearRecurrenceStruct16 ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ) := by
  have hA : ∀ j, d (aeval y (PowerSeries.coeff j u) * t ^ j) =
      (d (y 0) * aeval y (PowerSeries.coeff j (coeffDef_10 (D ℚ) u)) +
        ∑ m : Fin 3, n m * aeval y (PowerSeries.coeff j (coeffDef_10 (V ℚ m) u))) * t ^ j +
      d t * (aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1))) := by
    intro j
    rw [Derivation.leibniz, Derivation.leibniz_pow, deriv_eq_lem_508 d y h_step_hyp_59334 n hn]
    simp only [coeffDef_10, PowerSeries.coeff_mk, smul_eq_mul, nsmul_eq_mul]
    ring
  have hB : ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1)) =
      ev y t μ (PowerSeries.derivative (R := LinearRecurrenceStruct16 ℚ) u) -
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

end PolynomialRingsNs448

section Core
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

omit hQ in
theorem sum_eq_lem_2100 (y : Fin 5 → K) (t : K) (μ : ℕ) (f : Fin 3 → PowerSeries (LinearRecurrenceStruct16 ℚ)) :
    ev y t μ (∑ m, f m) = ∑ m, ev y t μ (f m) := by
  simp only [Fin.sum_univ_three, matrix_linear_eq_lem_3936]

omit hQ in
def MatrixLinearNs16 (y : Fin 5 → K) (t : K) (μ : ℕ) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun m k => ev y t μ (ArtinGaloisNs2456 m k)

theorem matrix_linear_eq_lem_5412 (n : ℕ) : ArtinGaloisNs3068 nu 0 (n : K) := by
  have := matrix_linear_eq_zero_lem_38 nu hQ n; simpa using this

theorem matrix_linear_prop_lem_464 {y : Fin 5 → K} (hy : ∀ i, ArtinGaloisNs3068 nu 0 (y i)) {t : K} (ht : ArtinGaloisNs3068 nu 0 t) (μ : ℕ)
    (m k : Fin 3) : ArtinGaloisNs3068 nu 0 (MatrixLinearNs16 y t μ m k) := matrix_linear_prop_lem_576 nu hQ hy ht μ _

theorem matrix_linear_prop_lem_2322 {y q : Fin 5 → K} (hy : ∀ i, ArtinGaloisNs3068 nu 0 (y i)) (hq : ∀ i, ArtinGaloisNs3068 nu 0 (q i))
    (ht : ArtinGaloisNs3068 nu 1 (q 0 - y 0)) (h_step_hyp_59334 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      ArtinGaloisNs3068 nu (μ + 1) (ev y (q 0 - y 0) μ (matrixAbsDef_14 (X i)) - q i))
    (d : Derivation ℚ K K) (e N : ℤ) (he : 0 ≤ e) (hN : 0 ≤ N)
    (hd : ∀ (k : ℤ) (f : K), ArtinGaloisNs3068 nu k f → ArtinGaloisNs3068 nu (k - e) (d f))
    (n n' : Fin 3 → K) (hn : IsSumEqPred14 d y n) (hn' : IsSumEqPred14 d q n') (hnb : ∀ k, ArtinGaloisNs3068 nu (-N) (n k))
    (r : Fin 3) :
    ArtinGaloisNs3068 nu (μ - e - N) (∑ m, ((MatrixLinearNs16 y (q 0 - y 0) μ).mulVec n m - n' m) *
      aeval q (V ℚ m (X (matrixDef_650 r)))) := by
  set t := q 0 - y 0 with h_step_hyp_45322
  have matrix_linear_exists_lem_1318 : ArtinGaloisNs3068 nu 0 t := sum_mem_lem_1812 nu (by norm_num) ht
  have polynomial_rings_eq_lem_1442 : q 0 = y 0 + t := by rw [h_step_hyp_45322]; ring
  set b : LinearRecurrenceStruct16 ℚ := X (matrixDef_650 r)
  have hcong := matrix_linear_prop_lem_50 nu hQ hy hq ht μ hμ polynomial_rings_eq_lem_1442 h_step_hyp_59334 hrq hg
  have PolynomialRingsNs1846 := hd _ _ (hcong b)
  have h_diff_hyp_96 : ∀ f, ArtinGaloisNs3068 nu 0 f → ArtinGaloisNs3068 nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have PolynomialRingsNs1210 := matrix_linear_le_lem_176 nu (h_diff_hyp_96 _ (hq 0)) (hcong (D ℚ b))
  have PolynomialRingsNs1130 : ∀ k, ArtinGaloisNs3068 nu (-N + (μ + 1)) (n k * (ev y t μ (∑ m, ArtinGaloisNs2456 m k * matrixAbsDef_14 (V ℚ m b)) -
      ∑ m, MatrixLinearNs16 y t μ m k * aeval q (V ℚ m b))) := by
    intro k
    refine matrix_linear_le_lem_176 nu (hnb k) ?_
    rw [sum_eq_lem_2100, ← Finset.sum_sub_distrib]
    refine sum_mem_lem_1008 nu _ _ _ fun m _ => ?_
    have e : ev y t μ (ArtinGaloisNs2456 m k * matrixAbsDef_14 (V ℚ m b)) - MatrixLinearNs16 y t μ m k * aeval q (V ℚ m b) =
        (ev y t μ (ArtinGaloisNs2456 m k * matrixAbsDef_14 (V ℚ m b)) - ev y t μ (ArtinGaloisNs2456 m k) * ev y t μ (matrixAbsDef_14 (V ℚ m b))) +
        MatrixLinearNs16 y t μ m k * (ev y t μ (matrixAbsDef_14 (V ℚ m b)) - aeval q (V ℚ m b)) := by
      simp only [MatrixLinearNs16, Matrix.of_apply]; ring
    rw [e]
    exact matrix_linear_eq_lem_11100 nu (matrix_linear_prop_lem_644 nu hQ hy ht μ _ _) (by simpa using matrix_linear_le_lem_176 nu (matrix_linear_prop_lem_464 nu hQ hy matrix_linear_exists_lem_1318 μ m k) (hcong _))
  have h_step_hyp_6602 : ArtinGaloisNs3068 nu 0 ((μ : K) + 1) := by
    have := matrix_linear_eq_lem_5412 nu hQ (μ + 1); push_cast at this; exact this
  have PolynomialRingsNs1896 : ArtinGaloisNs3068 nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (matrixAbsDef_14 b)) * t ^ μ)) :=
    matrix_linear_le_lem_176 nu (h_diff_hyp_96 _ matrix_linear_exists_lem_1318) (matrix_linear_le_lem_176 nu (matrix_linear_le_lem_176 nu h_step_hyp_6602 (mvpoly_poly_abs_eq_lem_64 nu hQ hy _)) (abs_eq_lem_1306 nu ht μ))
  have val_fld_2826 := deriv_prop_of_sum_lem d y h_step_hyp_59334 n hn t μ (matrixAbsDef_14 b)
  have val_fld_1674 := deriv_eq_lem_508 d q hrq n' hn' b
  obtain ⟨h_step_hyp_2706, h_step_hyp_40356⟩ := deriv_coeff_eq_lem_24 b
  rw [h_step_hyp_2706, h_step_hyp_40356] at val_fld_2826
  have h_step_hyp_14892 : ∀ k, coeffDef_10 (V ℚ k) (matrixAbsDef_14 b) = ∑ m, ArtinGaloisNs2456 m k * matrixAbsDef_14 (V ℚ m b) := fun k => matrix_coeff_eq_lem_12 k b
  simp only [h_step_hyp_14892] at val_fld_2826
  have hdt : d t = d (q 0) - d (y 0) := by rw [h_step_hyp_45322, map_sub]
  have key : (∑ m, ((MatrixLinearNs16 y t μ).mulVec n m - n' m) * aeval q (V ℚ m b)) =
      d (ev y t μ (matrixAbsDef_14 b) - aeval q b) - d (q 0) * (ev y t μ (matrixAbsDef_14 (D ℚ b)) - aeval q (D ℚ b)) -
        ∑ k, n k * (ev y t μ (∑ m, ArtinGaloisNs2456 m k * matrixAbsDef_14 (V ℚ m b)) - ∑ m, MatrixLinearNs16 y t μ m k * aeval q (V ℚ m b)) +
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (matrixAbsDef_14 b)) * t ^ μ) := by
    rw [map_sub, val_fld_2826, val_fld_1674]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdt]
    ring
  rw [key]
  refine matrix_linear_eq_lem_11100 nu (matrix_linear_eq_lem_4472 nu (matrix_linear_eq_lem_4472 nu (sum_mem_lem_1812 nu (by omega) PolynomialRingsNs1846) (sum_mem_lem_1812 nu (by omega) PolynomialRingsNs1210))
    (sum_mem_lem_1008 nu _ _ _ fun k _ => sum_mem_lem_1812 nu (by omega) (PolynomialRingsNs1130 k))) (sum_mem_lem_1812 nu (by push_cast; omega) PolynomialRingsNs1896)

theorem matrix_linear_eq_lem_2758 {y : Fin 5 → K} (h_step_hyp_59334 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (i j : Fin 3) :
    aeval y (matrixDef_280 ℚ i j) = matrixDef_876 (y 0) i j := by
  have h0 : 2 * y 0 * (y 0 - 1) ≠ 0 := by intro h; rw [h, zero_mul] at h_step_hyp_59334; exact zero_ne_one h_step_hyp_59334
  have ha : AbelianHeightsNs446.a (y 0) = y 1 := by
    rw [AbelianHeightsNs446.a, eq_comm, eq_div_iff h0]; linear_combination h_step_hyp_59334
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination h_step_hyp_59334 / 2
  fin_cases i <;> fin_cases j <;> simp [matrixDef_280, matrixDef_876, matrixDef_336, abelianHeightsDef_204, abelianHeightsDef_244, abelianHeightsDef_498, ha, hc]

omit hQ in
theorem matrix_linear_eq_zero_lem_710 (j : Fin 3) (m k : Fin 3) : coeffDef_10 (V ℚ j) (ArtinGaloisNs2456 m k) = 0 := by
  ext i
  simp [coeffDef_10, ArtinGaloisNs2456, Derivation.map_smul, matrix_abs_eq_zero_lem_2]

theorem matrix_linear_prop_lem_1272 {y q : Fin 5 → K} (hy : ∀ i, ArtinGaloisNs3068 nu 0 (y i)) (hq : ∀ i, ArtinGaloisNs3068 nu 0 (q i))
    (ht : ArtinGaloisNs3068 nu 1 (q 0 - y 0)) (h_step_hyp_59334 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      ArtinGaloisNs3068 nu (μ + 1) (ev y (q 0 - y 0) μ (matrixAbsDef_14 (X i)) - q i))
    (d : Derivation ℚ K K) (e : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), ArtinGaloisNs3068 nu k f → ArtinGaloisNs3068 nu (k - e) (d f))
    (n : Fin 3 → K) (hn : IsSumEqPred14 d y n) (m k : Fin 3) :
    ArtinGaloisNs3068 nu (μ - e) (d (MatrixLinearNs16 y (q 0 - y 0) μ m k) -
      (d (q 0) • (matrixDef_876 (q 0) * MatrixLinearNs16 y (q 0 - y 0) μ) - d (y 0) • (MatrixLinearNs16 y (q 0 - y 0) μ * matrixDef_876 (y 0))) m k) := by
  set t := q 0 - y 0 with h_step_hyp_45322
  have matrix_linear_exists_lem_1318 : ArtinGaloisNs3068 nu 0 t := sum_mem_lem_1812 nu (by norm_num) ht
  have polynomial_rings_eq_lem_1442 : q 0 = y 0 + t := by rw [h_step_hyp_45322]; ring
  have hcong := matrix_linear_prop_lem_50 nu hQ hy hq ht μ hμ polynomial_rings_eq_lem_1442 h_step_hyp_59334 hrq hg
  have h_diff_hyp_96 : ∀ f, ArtinGaloisNs3068 nu 0 f → ArtinGaloisNs3068 nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have hE := deriv_prop_of_sum_lem d y h_step_hyp_59334 n hn t μ (ArtinGaloisNs2456 m k)
  have h1f := congrFun (congrFun matrix_deriv_coeff_eq_lem_6 m) k
  have h_eq_hyp_7698 := congrFun (congrFun matrix_deriv_coeff_eq_lem_2 m) k
  simp only [Matrix.map_apply, Matrix.add_apply] at h1f h_eq_hyp_7698
  have h_step_hyp_9924 : coeffDef_10 (D ℚ) (ArtinGaloisNs2456 m k) = PowerSeries.derivative (R := LinearRecurrenceStruct16 ℚ) (ArtinGaloisNs2456 m k) -
      (ArtinGaloisNs2456 * (matrixDef_280 ℚ).map PowerSeries.C) m k := by rw [h1f]; ring
  simp only [matrix_linear_eq_zero_lem_710] at hE
  have h_step_hyp_13654 : ev y t μ 0 = 0 := by simp [ev]
  rw [h_step_hyp_9924, h_eq_hyp_7698] at hE
  simp only [h_step_hyp_13654, mul_zero, Finset.sum_const_zero, add_zero] at hE
  have hA : ev y t μ ((ArtinGaloisNs2456 * (matrixDef_280 ℚ).map PowerSeries.C) m k) = (MatrixLinearNs16 y t μ * matrixDef_876 (y 0)) m k := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, matrix_linear_eq_lem_3936, Matrix.map_apply, matrix_linear_eq_lem_2050, MatrixLinearNs16,
      Matrix.of_apply, matrix_linear_eq_lem_2758 nu hQ h_step_hyp_59334]
  have hB : ArtinGaloisNs3068 nu (μ + 1) (ev y t μ (((matrixDef_280 ℚ).map matrixAbsDef_14 * ArtinGaloisNs2456) m k) - (matrixDef_876 (q 0) * MatrixLinearNs16 y t μ) m k) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, matrix_linear_eq_lem_3936, Matrix.map_apply]
    have hr : ∀ r : Fin 3, ArtinGaloisNs3068 nu (μ + 1) (ev y t μ (matrixAbsDef_14 (matrixDef_280 ℚ m r) * ArtinGaloisNs2456 r k) -
        matrixDef_876 (q 0) m r * MatrixLinearNs16 y t μ r k) := by
      intro r
      have e : ev y t μ (matrixAbsDef_14 (matrixDef_280 ℚ m r) * ArtinGaloisNs2456 r k) - matrixDef_876 (q 0) m r * MatrixLinearNs16 y t μ r k =
          (ev y t μ (matrixAbsDef_14 (matrixDef_280 ℚ m r) * ArtinGaloisNs2456 r k) - ev y t μ (matrixAbsDef_14 (matrixDef_280 ℚ m r)) * ev y t μ (ArtinGaloisNs2456 r k)) +
          MatrixLinearNs16 y t μ r k * (ev y t μ (matrixAbsDef_14 (matrixDef_280 ℚ m r)) - aeval q (matrixDef_280 ℚ m r)) := by
        rw [matrix_linear_eq_lem_2758 nu hQ hrq]; simp only [MatrixLinearNs16, Matrix.of_apply]; ring
      rw [e]
      exact matrix_linear_eq_lem_11100 nu (matrix_linear_prop_lem_644 nu hQ hy ht μ _ _)
        (by simpa using matrix_linear_le_lem_176 nu (matrix_linear_prop_lem_464 nu hQ hy matrix_linear_exists_lem_1318 μ r k) (hcong _))
    have e2 : ev y t μ (matrixAbsDef_14 (matrixDef_280 ℚ m 0) * ArtinGaloisNs2456 0 k) + ev y t μ (matrixAbsDef_14 (matrixDef_280 ℚ m 1) * ArtinGaloisNs2456 1 k) +
        ev y t μ (matrixAbsDef_14 (matrixDef_280 ℚ m 2) * ArtinGaloisNs2456 2 k) -
        (matrixDef_876 (q 0) m 0 * MatrixLinearNs16 y t μ 0 k + matrixDef_876 (q 0) m 1 * MatrixLinearNs16 y t μ 1 k + matrixDef_876 (q 0) m 2 * MatrixLinearNs16 y t μ 2 k) =
        (ev y t μ (matrixAbsDef_14 (matrixDef_280 ℚ m 0) * ArtinGaloisNs2456 0 k) - matrixDef_876 (q 0) m 0 * MatrixLinearNs16 y t μ 0 k) +
        (ev y t μ (matrixAbsDef_14 (matrixDef_280 ℚ m 1) * ArtinGaloisNs2456 1 k) - matrixDef_876 (q 0) m 1 * MatrixLinearNs16 y t μ 1 k) +
        (ev y t μ (matrixAbsDef_14 (matrixDef_280 ℚ m 2) * ArtinGaloisNs2456 2 k) - matrixDef_876 (q 0) m 2 * MatrixLinearNs16 y t μ 2 k) := by ring
    rw [e2]
    exact matrix_linear_eq_lem_11100 nu (matrix_linear_eq_lem_11100 nu (hr 0) (hr 1)) (hr 2)
  have h_step_hyp_6602 : ArtinGaloisNs3068 nu 0 ((μ : K) + 1) := by
    have := matrix_linear_eq_lem_5412 nu hQ (μ + 1); push_cast at this; exact this
  have PolynomialRingsNs1896 : ArtinGaloisNs3068 nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (ArtinGaloisNs2456 m k)) * t ^ μ)) :=
    matrix_linear_le_lem_176 nu (h_diff_hyp_96 _ matrix_linear_exists_lem_1318) (matrix_linear_le_lem_176 nu (matrix_linear_le_lem_176 nu h_step_hyp_6602 (mvpoly_poly_abs_eq_lem_64 nu hQ hy _)) (abs_eq_lem_1306 nu ht μ))
  have PolynomialRingsNs1210 := matrix_linear_le_lem_176 nu (h_diff_hyp_96 _ (hq 0)) hB
  have hdt : d t = d (q 0) - d (y 0) := by rw [h_step_hyp_45322, map_sub]
  have key : d (MatrixLinearNs16 y t μ m k) - (d (q 0) • (matrixDef_876 (q 0) * MatrixLinearNs16 y t μ) - d (y 0) • (MatrixLinearNs16 y t μ * matrixDef_876 (y 0))) m k =
      d (q 0) * (ev y t μ (((matrixDef_280 ℚ).map matrixAbsDef_14 * ArtinGaloisNs2456) m k) - (matrixDef_876 (q 0) * MatrixLinearNs16 y t μ) m k) -
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (ArtinGaloisNs2456 m k)) * t ^ μ) := by
    have hP : MatrixLinearNs16 y t μ m k = ev y t μ (ArtinGaloisNs2456 m k) := rfl
    rw [hP, hE, core_arithmetic_eq_lem_15990, hA, ← h_eq_hyp_7698, hdt]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [key]
  exact matrix_linear_eq_lem_4472 nu (sum_mem_lem_1812 nu (by omega) PolynomialRingsNs1210) (sum_mem_lem_1812 nu (by push_cast; omega) PolynomialRingsNs1896)

omit hQ in
theorem coeff_sum_exists_lem_8 {y : Fin 5 → K} (t : K) (μ : ℕ) (hμ : 2 ≤ μ) :
    ∃ s, MatrixLinearNs16 y t μ 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) ∧
      s = ∑ j ∈ Finset.range (μ - 2), aeval y (PowerSeries.coeff (j + 3) (ArtinGaloisNs2456 0 2)) * t ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 2 := ⟨μ - 2, by omega⟩
  obtain ⟨h0, h1, h2⟩ := mvpoly_poly_matrix_eq_lem_44
  refine ⟨∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (ArtinGaloisNs2456 0 2)) * t ^ j, ?_, by simp⟩
  simp only [MatrixLinearNs16, Matrix.of_apply, ev]
  rw [show m + 2 + 1 = m + 3 by ring, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', h0, h1, h2]
  have hs : ∑ i ∈ Finset.range m, aeval y (PowerSeries.coeff (i + 1 + 1 + 1) (ArtinGaloisNs2456 0 2)) * t ^ (i + 1 + 1 + 1) =
      t ^ 2 * (t * ∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (ArtinGaloisNs2456 0 2)) * t ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  simp [abelianHeightsDef_204]
  ring

end Core

section IsMatrixLinearLePred88
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem matrix_linear_prop_lem_1342 {k L : ℤ} {a x : K} (h : ArtinGaloisNs3068 nu k (a * x)) (ha : nu a ≤ (L : WithTop ℤ)) :
    ArtinGaloisNs3068 nu (k - L) x := by
  unfold ArtinGaloisNs3068 at *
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
def matrixLinearDef_1568 : Subring K where
  carrier := {x | ArtinGaloisNs3068 nu 0 x}
  mul_mem' := fun {a b} ha hb => by simpa using matrix_linear_le_lem_176 nu ha hb
  one_mem' := matrix_linear_eq_lem_7612 nu
  add_mem' := fun ha hb => matrix_linear_eq_lem_11100 nu ha hb
  zero_mem' := matrix_linear_eq_lem_12404 nu 0
  neg_mem' := fun ha => matrix_linear_eq_lem_9004 nu ha

omit [CharZero K] in
theorem det_prop_of_matrix_lem_42 (M : Matrix (Fin 3) (Fin 3) K) (hM : ∀ i j, ArtinGaloisNs3068 nu 0 (M i j)) :
    ArtinGaloisNs3068 nu 0 M.det ∧ ∀ i j, ArtinGaloisNs3068 nu 0 (M.adjugate i j) := by
  let M' : Matrix (Fin 3) (Fin 3) (matrixLinearDef_1568 nu) := fun i j => ⟨M i j, hM i j⟩
  have hM' : (matrixLinearDef_1568 nu).subtype.mapMatrix M' = M := by ext i j; rfl
  refine ⟨?_, fun i j => ?_⟩
  · rw [← hM', ← RingHom.map_det]; exact (M'.det).2
  · rw [← hM', ← RingHom.map_adjugate]; exact (M'.adjugate i j).2

omit [CharZero K] in
theorem det_prop_of_matrix_lem_52 (π : K) (hπ : nu π = 1) (A : ℕ) (M : Matrix (Fin 3) (Fin 3) K)
    (hM : ∀ i j, ArtinGaloisNs3068 nu (-A) (M i j)) :
    ArtinGaloisNs3068 nu (-(3 * A)) M.det ∧ ∀ i j, ArtinGaloisNs3068 nu (-(2 * A)) (M.adjugate i j) := by
  have hp : ∀ k : ℕ, nu (π ^ k) = (k : ℤ) := by
    intro k; rw [nu.map_pow, hπ]; simp
  have hM' : ∀ i j, ArtinGaloisNs3068 nu 0 ((π ^ A • M) i j) := by
    intro i j
    have := matrix_linear_le_lem_176 nu (show ArtinGaloisNs3068 nu A (π ^ A) by unfold ArtinGaloisNs3068; rw [hp]) (hM i j)
    simpa [Matrix.smul_apply, smul_eq_mul] using this
  obtain ⟨h1, h2⟩ := det_prop_of_matrix_lem_42 nu _ hM'
  rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul] at h1
  refine ⟨?_, fun i j => ?_⟩
  · have := matrix_linear_prop_lem_1342 nu h1 (le_of_eq (hp _)); simpa [mul_comm] using this
  · have h := h2 i j
    rw [Matrix.adjugate_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, ← pow_mul] at h
    have := matrix_linear_prop_lem_1342 nu h (le_of_eq (hp _)); simpa [mul_comm] using this

include hQ in
theorem matrix_linear_prop_lem_1430 {y : Fin 5 → K} (h_step_hyp_59334 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hy1 : ArtinGaloisNs3068 nu 0 (y 1))
    (i j : Fin 3) : ArtinGaloisNs3068 nu 0 (matrixDef_876 (y 0) i j) := by
  rw [← matrix_linear_eq_lem_2758 nu hQ h_step_hyp_59334]
  have h2 : ArtinGaloisNs3068 nu 0 (2 : K) := by simpa using matrix_linear_eq_lem_5412 nu hQ 2
  have hh : ArtinGaloisNs3068 nu 0 (1 / 2 : K) := by simpa using matrix_linear_eq_zero_lem_38 nu hQ (1 / 2)
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination h_step_hyp_59334 / 2
  have hh' : ArtinGaloisNs3068 nu 0 (2⁻¹ : K) := by simpa using hh
  fin_cases i <;> fin_cases j <;> simp [matrixDef_280, matrixDef_336, abelianHeightsDef_204, abelianHeightsDef_244, abelianHeightsDef_498, hc] <;> (first | exact matrix_linear_eq_lem_12404 nu 0 | exact hy1 | exact matrix_linear_eq_lem_9004 nu hh' | exact matrix_linear_eq_lem_9004 nu (matrix_linear_eq_lem_7612 nu) | simpa using matrix_linear_le_lem_176 nu h2 hy1)

include hQ in
theorem matrix_linear_prop_of_matrix_lem_120 {ackermannBound : Type} [Field ackermannBound] [Algebra ackermannBound K] (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K)
    {y q : Fin 5 → K} (h_step_hyp_59334 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hy1 : ArtinGaloisNs3068 nu 0 (y 1)) (polynomial_rings_eq_lem_774 : ArtinGaloisNs3068 nu 0 (q 1)) (hy0 : ArtinGaloisNs3068 nu 0 (y 0)) (polynomial_rings_eq_lem_1442 : ArtinGaloisNs3068 nu 0 (q 0))
    (P : Matrix (Fin 3) (Fin 3) K) (hP0 : ∀ i j, ArtinGaloisNs3068 nu 0 (P i j)) (e A absSumDef_12 μ' : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), ArtinGaloisNs3068 nu k f → ArtinGaloisNs3068 nu (k - e) (mvpoly_poly_det_exists_lem_2 f))
    (hP : ∀ m k, ArtinGaloisNs3068 nu μ' (mvpoly_poly_det_exists_lem_2 (P m k) - (mvpoly_poly_det_exists_lem_2 (q 0) • (matrixDef_876 (q 0) * P) - mvpoly_poly_det_exists_lem_2 (y 0) • (P * matrixDef_876 (y 0))) m k))
    (m m' : Fin 3 → K) (hm : ∀ i, ArtinGaloisNs3068 nu (-A) (m i)) (hmm : ∀ i, ArtinGaloisNs3068 nu absSumDef_12 (m' i - (P.mulVec m) i))
    (hK : absSumDef_12 ≤ μ' - A) :
    (∀ i, ArtinGaloisNs3068 nu (absSumDef_12 - e) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (q 0) m' i - (P.mulVec (matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) m)) i)) ∧
      (∀ i, ArtinGaloisNs3068 nu (-(A + e)) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) m i)) := by
  have h_diff_hyp_96 : ∀ f, ArtinGaloisNs3068 nu 0 f → ArtinGaloisNs3068 nu (-e) (mvpoly_poly_det_exists_lem_2 f) := fun f hf => by simpa using hd 0 f hf
  have hB := matrix_linear_prop_lem_1430 nu hQ h_step_hyp_59334 hy1
  have hB' := matrix_linear_prop_lem_1430 nu hQ hrq polynomial_rings_eq_lem_774
  constructor
  · intro i
    have key : matrixDef_160 mvpoly_poly_det_exists_lem_2 (q 0) m' i - (P.mulVec (matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) m)) i =
        mvpoly_poly_det_exists_lem_2 (m' i - (P.mulVec m) i) - mvpoly_poly_det_exists_lem_2 (q 0) * ∑ r, matrixDef_876 (q 0) i r * (m' r - (P.mulVec m) r) +
        ∑ r, (mvpoly_poly_det_exists_lem_2 (P i r) - (mvpoly_poly_det_exists_lem_2 (q 0) • (matrixDef_876 (q 0) * P) - mvpoly_poly_det_exists_lem_2 (y 0) • (P * matrixDef_876 (y 0))) i r) * m r := by
      simp only [matrixDef_160, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub, Derivation.leibniz]
      ring
    rw [key]
    refine matrix_linear_eq_lem_11100 nu (matrix_linear_eq_lem_4472 nu (hd _ _ (hmm i)) ?_) (sum_mem_lem_1008 nu _ _ _ fun r _ => ?_)
    · have := matrix_linear_le_lem_176 nu (h_diff_hyp_96 _ polynomial_rings_eq_lem_1442) (sum_mem_lem_1008 nu Finset.univ _ (0 + absSumDef_12) fun r _ => matrix_linear_le_lem_176 nu (hB' i r) (hmm r))
      exact sum_mem_lem_1812 nu (by omega) this
    · exact sum_mem_lem_1812 nu (by omega) (matrix_linear_le_lem_176 nu (hP i r) (hm r))
  · intro i
    simp only [matrixDef_160]
    refine matrix_linear_eq_lem_4472 nu (sum_mem_lem_1812 nu (by omega) (hd (-A) _ (hm i))) ?_
    have := matrix_linear_le_lem_176 nu (h_diff_hyp_96 _ hy0) (sum_mem_lem_1008 nu Finset.univ _ (0 + -A) fun r _ => matrix_linear_le_lem_176 nu (hB i r) (hm r))
    exact sum_mem_lem_1812 nu (show -(A + e) ≤ -e + (0 + -A) by omega)
      (matrix_linear_ne_zero_lem_12 nu (by simp [Matrix.mulVec, dotProduct]) this)

end IsMatrixLinearLePred88

section Final
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem matrix_linear_le_lem_654 {k : ℤ} {T : ℕ} {t w : K} (h : ArtinGaloisNs3068 nu k (t ^ 2 * w)) (ht : nu t ≤ (T : WithTop ℤ))
    (hw : ¬ ArtinGaloisNs3068 nu 1 w) : k ≤ 2 * T := by
  unfold ArtinGaloisNs3068 at *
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
theorem matrix_linear_prop_lem_442 {ackermannBound : Type} [Field ackermannBound] [Algebra ackermannBound K] (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (π : K)
    (hπ : nu π = 1) {y q : Fin 5 → K} (hy : ∀ i, ArtinGaloisNs3068 nu 0 (y i)) (hq : ∀ i, ArtinGaloisNs3068 nu 0 (q i))
    (ht : ArtinGaloisNs3068 nu 1 (q 0 - y 0)) (h_step_hyp_59334 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 2 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      ArtinGaloisNs3068 nu (μ + 1) (ev y (q 0 - y 0) μ (matrixAbsDef_14 (X i)) - q i))
    (d dl : Derivation ℚ K K) (hdl : ⇑dl = ⇑mvpoly_poly_det_exists_lem_2) (e N L T h_step_hyp_51564 h_step_hyp_39914 : ℕ)
    (hd : ∀ (k : ℤ) (f : K), ArtinGaloisNs3068 nu k f → ArtinGaloisNs3068 nu (k - e) (d f))
    (h_step_hyp_33048 : ∀ (k : ℤ) (f : K), ArtinGaloisNs3068 nu k f → ArtinGaloisNs3068 nu (k - e) (dl f))
    (n n' matrixLinearDef_216 : Fin 3 → K) (hn : IsSumEqPred14 d y n) (hn' : IsSumEqPred14 d q n') (hnl : IsSumEqPred14 dl y matrixLinearDef_216)
    (hnb : ∀ k, ArtinGaloisNs3068 nu (-N) (n k)) (hL : nu (aeval q (MatrixLinearNs90 ℚ)) ≤ (L : WithTop ℤ))
    (hT : nu (q 0 - y 0) ≤ (T : WithTop ℤ))
    (h_matrix_det_eq_zero_hyp : (matrixDef_324 mvpoly_poly_det_exists_lem_2 (y 0) n).det ≠ 0) (h_step_hyp_57910 : nu (matrixDef_324 mvpoly_poly_det_exists_lem_2 (y 0) n).det ≤ (h_step_hyp_51564 : WithTop ℤ))
    (h_step_hyp_50860 : ∀ r, ((matrixDef_324 mvpoly_poly_det_exists_lem_2 (y 0) n).det • matrixDef_160 mvpoly_poly_det_exists_lem_2 (q 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (q 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (q 0) n')) -
        (matrixDef_324 mvpoly_poly_det_exists_lem_2 (q 0) n').mulVec ((matrixDef_324 mvpoly_poly_det_exists_lem_2 (y 0) n).adjugate.mulVec
          (matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) n))))) r ≠ 0 →
        nu (((matrixDef_324 mvpoly_poly_det_exists_lem_2 (y 0) n).det • matrixDef_160 mvpoly_poly_det_exists_lem_2 (q 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (q 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (q 0) n')) -
        (matrixDef_324 mvpoly_poly_det_exists_lem_2 (q 0) n').mulVec ((matrixDef_324 mvpoly_poly_det_exists_lem_2 (y 0) n).adjugate.mulVec
          (matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) n))))) r) ≤ (h_step_hyp_39914 : WithTop ℤ))
    (hM2 : ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map mvpoly_poly_det_exists_lem_2 = mvpoly_poly_det_exists_lem_2 (q 0) • (matrixDef_876 (q 0) * Ψ) - mvpoly_poly_det_exists_lem_2 (y 0) • (Ψ * matrixDef_876 (y 0)) → Ψ 0 2 = 0)
    (h_eq_hyp_6070 : 2 * T + h_step_hyp_51564 + h_step_hyp_39914 + 20 * e + 10 * N + L < μ) : False := by
  set t := q 0 - y 0 with h_step_hyp_45322
  have matrix_linear_exists_lem_1318 : ArtinGaloisNs3068 nu 0 t := sum_mem_lem_1812 nu (by norm_num) ht
  set P := MatrixLinearNs16 y t μ with h_step_hyp_50862
  have hP0 : ∀ i j, ArtinGaloisNs3068 nu 0 (P i j) := matrix_linear_prop_lem_464 nu hQ hy matrix_linear_exists_lem_1318 μ
  set W : Matrix (Fin 3) (Fin 3) K := Matrix.of fun m r => aeval q (V ℚ m (X (matrixDef_650 r))) with h_eq_hyp_5796
  have h_prod_ne_zero_hyp_6 : ∀ i j, ArtinGaloisNs3068 nu 0 (W i j) := fun i j => mvpoly_poly_abs_eq_lem_64 nu hQ hq _
  have h_det_hyp_52 : W.det = 24 * aeval q (MatrixLinearNs90 ℚ) := by
    have h_step_hyp_59764 : W = (aeval q).toRingHom.mapMatrix (matrixDef_416 ℚ) := by ext i j; rfl
    rw [h_step_hyp_59764, ← RingHom.map_det, matrix_det_eq_lem_156 ℚ]; simp
  have h_mem_hyp_660 : nu W.det ≤ (L : WithTop ℤ) := by
    rw [h_det_hyp_52, nu.map_mul]
    have h_le_hyp_12202 : nu (24 : K) = 0 := by
      have := hQ 24 (by norm_num); simpa using this
    rw [h_le_hyp_12202, zero_add]; exact hL
  have h1 := matrix_linear_prop_lem_2322 nu hQ hy hq ht h_step_hyp_59334 hrq μ (by omega) hg d e N (by omega) (by omega) hd n n' hn hn' hnb
  have hK0 : ∀ i, ArtinGaloisNs3068 nu ((μ : ℤ) - e - N - L) (n' i - (P.mulVec n) i) := by
    intro i
    set v : Fin 3 → K := fun m => (P.mulVec n) m - n' m
    have core_arithmetic_eq_lem_15176 : (W.det • v) i = ∑ r, (∑ m, v m * W m r) * W.adjugate r i := by
      have := congrFun (show (Matrix.vecMul (Matrix.vecMul v W) W.adjugate) = W.det • v by
        rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]) i
      rw [← this]; simp [Matrix.vecMul, dotProduct]
    have hs : ArtinGaloisNs3068 nu ((μ : ℤ) - e - N) ((W.det • v) i) := by
      rw [core_arithmetic_eq_lem_15176]
      exact sum_mem_lem_1008 nu _ _ _ fun r _ =>
        sum_mem_lem_1812 nu (by omega) (matrix_linear_le_lem_176 nu (h1 r) ((det_prop_of_matrix_lem_42 nu W h_prod_ne_zero_hyp_6).2 r i))
    rw [Pi.smul_apply, smul_eq_mul] at hs
    have := matrix_linear_eq_lem_9004 nu (matrix_linear_prop_lem_1342 nu hs h_mem_hyp_660)
    simp only [v, neg_sub] at this
    exact this
  have hP : ∀ m k, ArtinGaloisNs3068 nu ((μ : ℤ) - e)
      (mvpoly_poly_det_exists_lem_2 (P m k) - (mvpoly_poly_det_exists_lem_2 (q 0) • (matrixDef_876 (q 0) * P) - mvpoly_poly_det_exists_lem_2 (y 0) • (P * matrixDef_876 (y 0))) m k) := by
    intro m k
    have := matrix_linear_prop_lem_1272 nu hQ hy hq ht h_step_hyp_59334 hrq μ (by omega) hg dl e (by omega) h_step_hyp_33048 matrixLinearDef_216 hnl m k
    rw [hdl] at this; exact this
  have h_step_hyp_38896 : ∀ (k : ℤ) (f : K), ArtinGaloisNs3068 nu k f → ArtinGaloisNs3068 nu (k - e) (mvpoly_poly_det_exists_lem_2 f) := by rw [← hdl]; exact h_step_hyp_33048
  have hy1 := hy 1; have polynomial_rings_eq_lem_774 := hq 1; have hy0 := hy 0; have polynomial_rings_eq_lem_1442 := hq 0
  obtain ⟨c1, mvpoly_poly_eq_lem_1986⟩ := matrix_linear_prop_of_matrix_lem_120 nu hQ mvpoly_poly_det_exists_lem_2 h_step_hyp_59334 hrq hy1 polynomial_rings_eq_lem_774 hy0 polynomial_rings_eq_lem_1442 P hP0 e N _ _ (by omega) h_step_hyp_38896 hP n n'
    hnb hK0 (by omega)
  obtain ⟨c2, polynomial_rings_eq_lem_4406⟩ := matrix_linear_prop_of_matrix_lem_120 nu hQ mvpoly_poly_det_exists_lem_2 h_step_hyp_59334 hrq hy1 polynomial_rings_eq_lem_774 hy0 polynomial_rings_eq_lem_1442 P hP0 e (N + e) _ _ (by omega) h_step_hyp_38896 hP
    _ _ mvpoly_poly_eq_lem_1986 c1 (by omega)
  obtain ⟨matrix_linear_eq_lem_12938, polynomial_rings_eq_lem_3516⟩ := matrix_linear_prop_of_matrix_lem_120 nu hQ mvpoly_poly_det_exists_lem_2 h_step_hyp_59334 hrq hy1 polynomial_rings_eq_lem_774 hy0 polynomial_rings_eq_lem_1442 P hP0 e (N + e + e) _ _ (by omega)
    h_step_hyp_38896 hP _ _ polynomial_rings_eq_lem_4406 c2 (by omega)
  set MatrixLinearNs1586 := matrixDef_324 mvpoly_poly_det_exists_lem_2 (y 0) n
  set h_eq_hyp_6148 := matrixDef_324 mvpoly_poly_det_exists_lem_2 (q 0) n'
  set v := matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) n))
  set v' := matrixDef_160 mvpoly_poly_det_exists_lem_2 (q 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (q 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (q 0) n'))
  set E := h_eq_hyp_6148 - P * MatrixLinearNs1586 with hE
  have hPN : ∀ i j, (P * MatrixLinearNs1586) i j = (P.mulVec (![n, matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) n, matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) (matrixDef_160 mvpoly_poly_det_exists_lem_2 (y 0) n)] j)) i := by
    intro i j; simp [MatrixLinearNs1586, matrixDef_324, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  set A2 : ℕ := N + 2 * e
  have h_step_hyp_13190 : ∀ i j, ArtinGaloisNs3068 nu (-(A2 : ℕ)) (MatrixLinearNs1586 i j) := by
    intro i j
    fin_cases j
    · simpa [MatrixLinearNs1586, matrixDef_324] using sum_mem_lem_1812 nu (by push_cast; omega) (hnb i)
    · simpa [MatrixLinearNs1586, matrixDef_324] using sum_mem_lem_1812 nu (by push_cast; omega) (mvpoly_poly_eq_lem_1986 i)
    · simpa [MatrixLinearNs1586, matrixDef_324] using sum_mem_lem_1812 nu (by push_cast; omega) (polynomial_rings_eq_lem_4406 i)
  have h_step_hyp_9670 : ∀ i j, ArtinGaloisNs3068 nu ((μ : ℤ) - e - N - L - 2 * e) (E i j) := by
    intro i j
    simp only [hE, Matrix.sub_apply, hPN]
    fin_cases j
    · simpa [h_eq_hyp_6148, matrixDef_324] using sum_mem_lem_1812 nu (by omega) (hK0 i)
    · simpa [h_eq_hyp_6148, matrixDef_324] using sum_mem_lem_1812 nu (by omega) (c1 i)
    · simpa [h_eq_hyp_6148, matrixDef_324] using sum_mem_lem_1812 nu (by omega) (c2 i)
  obtain ⟨h_det_hyp_18, h_mem_hyp_326⟩ := det_prop_of_matrix_lem_52 nu π hπ A2 MatrixLinearNs1586 h_step_hyp_13190
  have h_det_hyp_76 : MatrixLinearNs1586.det • v' - h_eq_hyp_6148.mulVec (MatrixLinearNs1586.adjugate.mulVec v) =
      MatrixLinearNs1586.det • (v' - P.mulVec v) - E.mulVec (MatrixLinearNs1586.adjugate.mulVec v) := by
    have hN' : h_eq_hyp_6148 = E + P * MatrixLinearNs1586 := by rw [hE]; abel
    rw [hN', Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec v MatrixLinearNs1586, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, smul_sub]
    abel
  have h_det_hyp_92 : MatrixLinearNs1586.det • v' = h_eq_hyp_6148.mulVec (MatrixLinearNs1586.adjugate.mulVec v) := by
    rw [← sub_eq_zero]
    funext r
    by_contra coeff_ne_zero_of_val_lem
    have h_step_hyp_26470 : ArtinGaloisNs3068 nu ((μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e)
        ((MatrixLinearNs1586.det • v' - h_eq_hyp_6148.mulVec (MatrixLinearNs1586.adjugate.mulVec v)) r) := by
      rw [h_det_hyp_76, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine matrix_linear_eq_lem_4472 nu ?_ ?_
      · exact sum_mem_lem_1812 nu (by push_cast; omega) (matrix_linear_le_lem_176 nu h_det_hyp_18 (matrix_linear_eq_lem_12938 r))
      · simp only [Matrix.mulVec, dotProduct]
        refine sum_mem_lem_1008 nu _ _ _ fun j _ => ?_
        refine sum_mem_lem_1812 nu (by push_cast; omega) (matrix_linear_le_lem_176 nu (h_step_hyp_9670 r j) (sum_mem_lem_1008 nu _ _ (-(2 * A2 : ℤ) +
          -((N + e + e + e : ℕ) : ℤ)) fun s _ => matrix_linear_le_lem_176 nu (h_mem_hyp_326 j s) (polynomial_rings_eq_lem_3516 s)))
    have hle := h_step_hyp_50860 r coeff_ne_zero_of_val_lem
    have := le_trans h_step_hyp_26470 hle
    have : (μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e ≤ h_step_hyp_39914 := by
      exact_mod_cast this
    push_cast [A2] at this
    omega
  have h_eq_hyp_1984 := polynomial_rings_eq_lem_3782 ackermannBound K mvpoly_poly_det_exists_lem_2 (y 0) (q 0) n n' h_matrix_det_eq_zero_hyp h_det_hyp_92
  have hz := hM2 _ h_eq_hyp_1984
  have hU : IsUnit MatrixLinearNs1586.det := isUnit_iff_ne_zero.mpr h_matrix_det_eq_zero_hyp
  have hPs : h_eq_hyp_6148 * MatrixLinearNs1586⁻¹ = E * MatrixLinearNs1586⁻¹ + P := by
    rw [hE, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]; abel
  rw [hPs, Matrix.add_apply] at hz
  have h_det_hyp_20 : MatrixLinearNs1586.det * (E * MatrixLinearNs1586⁻¹) 0 2 = (E * MatrixLinearNs1586.adjugate) 0 2 := by
    rw [Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      Ring.inverse_eq_inv', mul_inv_cancel₀ h_matrix_det_eq_zero_hyp, one_mul]
  have hdP : ArtinGaloisNs3068 nu ((μ : ℤ) - e - N - L - 2 * e + -(2 * A2 : ℤ)) (MatrixLinearNs1586.det * P 0 2) := by
    have e1 : MatrixLinearNs1586.det * P 0 2 = -(E * MatrixLinearNs1586.adjugate) 0 2 := by
      rw [← h_det_hyp_20]; linear_combination MatrixLinearNs1586.det * hz
    rw [e1]
    refine matrix_linear_eq_lem_9004 nu ?_
    simp only [Matrix.mul_apply]
    exact sum_mem_lem_1008 nu _ _ _ fun r _ => by
      exact_mod_cast matrix_linear_le_lem_176 nu (h_step_hyp_9670 0 r) (h_mem_hyp_326 r 2)
  have h_eq_hyp_1004 := matrix_linear_prop_lem_1342 nu hdP h_step_hyp_57910
  obtain ⟨s, hs, h_step_hyp_2560⟩ := coeff_sum_exists_lem_8 (y := y) t μ hμ
  have hs0 : ArtinGaloisNs3068 nu 0 s := by
    rw [h_step_hyp_2560]; exact sum_mem_lem_1008 nu _ _ _ fun j _ => by
      simpa using matrix_linear_le_lem_176 nu (mvpoly_poly_abs_eq_lem_64 nu hQ hy _) (by simpa using abs_eq_lem_1306 nu matrix_linear_exists_lem_1318 j)
  have hw : ¬ ArtinGaloisNs3068 nu 1 (y 1 ^ 2 + t * s) := by
    intro h
    have h2 : ArtinGaloisNs3068 nu 1 (y 1 ^ 2) := by
      have := matrix_linear_eq_lem_4472 nu h (show ArtinGaloisNs3068 nu 1 (t * s) by simpa using matrix_linear_le_lem_176 nu ht hs0)
      simpa using this
    have hc : ArtinGaloisNs3068 nu 0 (2 * y 0 * (y 0 - 1)) := by
      have h2' : ArtinGaloisNs3068 nu 0 (2 : K) := by simpa using matrix_linear_eq_lem_5412 nu hQ 2
      simpa using matrix_linear_le_lem_176 nu (matrix_linear_le_lem_176 nu h2' hy0) (matrix_linear_eq_lem_4472 nu hy0 (matrix_linear_eq_lem_7612 nu))
    have := matrix_linear_le_lem_176 nu h2 (abs_eq_lem_1306 nu hc 2)
    have h1 : y 1 ^ 2 * (2 * y 0 * (y 0 - 1)) ^ 2 = 1 := by linear_combination (1 + 2 * y 0 * (y 0 - 1) * y 1) * h_step_hyp_59334
    rw [h1] at this
    unfold ArtinGaloisNs3068 at this; rw [nu.map_one] at this
    have h_step_hyp_48100 : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := this
    exact absurd (WithTop.coe_le_coe.mp h_step_hyp_48100) (by norm_num)
  have hs' : P 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) := hs
  rw [hs'] at h_eq_hyp_1004
  have := matrix_linear_le_lem_654 nu h_eq_hyp_1004 hT hw
  push_cast [A2] at this
  omega

end Final

end

end AbelianHeightsNs446.M.MatrixLinearValNs
