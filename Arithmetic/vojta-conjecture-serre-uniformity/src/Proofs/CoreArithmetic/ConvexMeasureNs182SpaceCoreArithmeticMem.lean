module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182
open CoreArithmeticNs3666 CoreArithmeticNs176

section Space
variable {X : Type} [MetricSpace X] [CoreArithmeticNs176 X]

theorem core_arithmetic_mem_of_closed_lem {D L : Set X} (hC : ConvexMeasureNs650 (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  obtain ⟨hp, angle⟩ := abelian_heights_mem_of_submodule_lem hC u
  set p := proj (closure D) u
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.1 hp
  choose y' hD hL' sum_ne_zero_of_abs_lem using fun n => h (y n) (hy n)
  have small : Tendsto (fun n => √(dist u (y n) ^ 2 - dist u p ^ 2)) atTop (𝓝 0) := by
    have := (((tendsto_const_nhds (x := u)).dist lim).pow 2).sub_const (dist u p ^ 2) |>.sqrt
    simpa using this
  refine hL.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) ?_ small))
    (.of_forall hL')
  intro n
  refine Real.le_sqrt_of_sq_le ?_
  have h₁ := angle _ (subset_closure (hD n))
  have h₂ := pow_le_pow_left₀ dist_nonneg (sum_ne_zero_of_abs_lem n) 2
  rw [dist_comm (y' n)]
  linarith
end Space

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem core_arithmetic_eq_lem_18992 {K : Set X} (h : ConvexMeasureNs650 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = norm_integral_eq_of_measurable_lem z ^ 2 - norm_integral_eq_of_measurable_lem (proj K z) ^ 2 := by
  rw [abs_le_lem_16, (core_arithmetic_le_lem_2206 h hs z).1]; ring

theorem core_arithmetic_mem_lem_1108 {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a l ih => exact hb _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem core_arithmetic_eq_lem_2768 {K : Set X} (h : CoreArithmeticNs488 K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hr := core_arithmetic_mem_lem_1108 h.zero h.box fun x (hx : x ∈ l) => hl x (by simp [hx])
    simp only [List.foldr_cons]
    rw [← h.convex_measure_eq_lem_18 hb ha hr, ← h.convex_measure_eq_lem_18 ha hb hr, convex_measure_eq_lem_5090 a b]
  | trans e₁ _ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

def CoreArithmeticNs1634 (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, ConvexMeasureNs650 K ∧ (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧
  (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p

variable {x : ℕ → X} {p : X} {r : ℝ}

theorem CoreArithmeticNs1634.integral_le_lem (h : CoreArithmeticNs1634 x p) (hr : ∀ i, norm_integral_eq_of_measurable_lem (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, e⟩ := h 0 i
  obtain ⟨y, hy⟩ := hK.ne
  exact e ▸ (convex_measure_le_lem_2912 hK (x i) (by simpa using hs 0 y hy)).trans (hr i)

theorem CoreArithmeticNs1634.integrable_integral_eq_of_tendsto_lem (h : CoreArithmeticNs1634 x p) (hr : ∀ i, norm_integral_eq_of_measurable_lem (x i) ≤ r) (n : ℕ) :
    dist (IsAbsPropPred60 x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine convex_measure_le_lem_2090 n (fun i _ => h.integral_le_lem hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hx, e⟩ := h i (i + 1)
  have := (abelian_heights_mem_of_submodule_lem hK (x (i + 1))).2 _ (convex_measure_mem_lem_100 hK.convex i fun j hj => hx j hj (by omega))
  rw [e] at this
  rw [dist_comm _ p, dist_comm p (x _), dist_comm _ (x _)]
  linarith

variable [Nonempty X]

private theorem convex_measure_le_of_zmod_lem (N : ℕ) : (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ)) ∧
    ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 :=
  ⟨fun _ _ => by positivity, by simp; field_simp⟩

private theorem CoreArithmeticNs1634.core_arithmetic_le_lem_3758 (h : CoreArithmeticNs1634 x p) (hr : ∀ i, norm_integral_eq_of_measurable_lem (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N) :
    tensorLiouvilleDef_126 (x i) (convexMeasureDef_750 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) ≤
      tensorLiouvilleDef_126 p (convexMeasureDef_750 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) + 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := convex_measure_le_of_zmod_lem N
  obtain ⟨K, hK, hs, hx, e⟩ := h N i
  have hp : p ∈ K := e ▸ abelian_heights_mem_of_submodule_lem_2 hK _
  set β := convexMeasureDef_750 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  set β' := convexMeasureDef_750 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (Function.update x i p)
  have mem : β' ∈ K := core_arithmetic_mem_lem_402 _ _ _ w₀ w₁ hK fun j hj => by
    by_cases hji : j = i
    · simpa [hji] using hp
    · simpa [hji] using hx j (by simpa [Nat.lt_succ_iff] using hj) hji
  have sum_ne_zero_of_abs_lem : dist β β' ≤ r / (N + 1) := by
    refine (sum_le_lem_1280 _ _ _ w₀ w₁ _).trans ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp; omega), Function.update_self, mul_comm,
      mul_one_div]
    gcongr
    exact h.integral_le_lem hr i
  have polynomial_rings_exists_of_coeff_lem_6 : norm_integral_eq_of_measurable_lem p ≤ r := by
    have h₁ := core_arithmetic_eq_lem_18992 hK hs (x i)
    rw [e] at h₁
    exact (le_of_sq_le_sq (by nlinarith [sq_nonneg (dist (x i) p)]) (convex_measure_eq_zero_lem_728 _)).trans (hr i)
  have r₀ : 0 ≤ r := (convex_measure_eq_zero_lem_728 _).trans polynomial_rings_exists_of_coeff_lem_6
  have h₁ := (core_arithmetic_le_lem_2206 hK hs (x i)).2 _ mem
  have h₂ := (convex_measure_le_lem_66 (x i) β β').trans (mul_le_mul (hr i) sum_ne_zero_of_abs_lem dist_nonneg r₀)
  have h₃ := (convex_measure_le_lem_66 p β' β).trans (mul_le_mul polynomial_rings_exists_of_coeff_lem_6 (dist_comm β β' ▸ sum_ne_zero_of_abs_lem) dist_nonneg r₀)
  rw [e] at h₁
  have : 2 * r ^ 2 / (N + 1) = r * (r / (N + 1)) + r * (r / (N + 1)) := by ring
  linarith

theorem CoreArithmeticNs1634.core_arithmetic_le_lem_254 (h : CoreArithmeticNs1634 x p) (hr : ∀ i, norm_integral_eq_of_measurable_lem (x i) ≤ r) (N : ℕ) :
    dist (convexMeasureDef_750 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤ 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := convex_measure_le_of_zmod_lem N
  obtain ⟨low, self⟩ := sum_le_lem_246 _ _ x w₀ w₁
  have const : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, w₁, one_mul]
  set β := convexMeasureDef_750 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have h₁ : norm_integral_eq_of_measurable_lem β ^ 2 ≤ tensorLiouvilleDef_126 p β + 2 * r ^ 2 / (N + 1) := by
    rw [← self, ← const (tensorLiouvilleDef_126 p β + _)]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (h.core_arithmetic_le_lem_3758 hr N (by simpa [Nat.lt_succ_iff] using hi)) (w₀ i hi)
  have h₂ : norm_integral_eq_of_measurable_lem p ^ 2 ≤ tensorLiouvilleDef_126 β p := by
    refine le_trans (le_of_eq ?_) (low p)
    rw [← const (norm_integral_eq_of_measurable_lem p ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨K, hK, hs, -, e⟩ := h N i
    rw [← e, (core_arithmetic_le_lem_2206 hK hs (x i)).1]
  rw [abs_le_lem_16, convex_measure_eq_lem_500 p β] at *
  linarith

theorem CoreArithmeticNs1634.tendsto_eq_lem_20 (h : CoreArithmeticNs1634 x p) (hr : ∀ i, norm_integral_eq_of_measurable_lem (x i) ≤ r) :
    Tendsto (fun N : ℕ => convexMeasureDef_750 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop (𝓝 p) := by
  have small : Tendsto (fun N : ℕ => √(2 * r ^ 2 / (N + 1))) atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
    simpa [div_eq_mul_inv] using this
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (h.core_arithmetic_le_lem_254 hr N)) small)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182
