module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2898Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs552

namespace CoreArithmeticNs1708

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ}
  {L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ} {Y₁ Y₂ : CoreArithmeticNs2422 m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
  {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ}

noncomputable def IsCoreArithmeticLePred472 (ε : ℝ) (m q ϱ : ℕ) : ℝ := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem core_arithmetic_le_lem_6084 (hε : 0 ≤ ε) (h_lt_hyp_82 : 1 ≤ ϱ) : 0 ≤ IsCoreArithmeticLePred472 ε m q ϱ := by
  have h1 : (0 : ℝ) ≤ ϱ - 1 := by rw [sub_nonneg]; exact_mod_cast h_lt_hyp_82
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) h1) (by positivity)) (by positivity)

def Below (ε : ℝ) (q : ℕ) (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) : Prop :=
  ∀ h k : ℕ, 0 < h → ∀ (p : CoreArithmeticNs2162 (2 * m * h) k) (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)),
    F.val (core_arithmetic_eq_lem_4396 (combinatoricsGraphDef_182 q (core_arithmetic_prop_of_matrix_lem L p.1.1)) id) ≤
      absDef_24 p / (2 * m * h : ℕ) * F.val (core_arithmetic_eq_lem_4396 T₁ id) + IsCombinatoricsGraphLePred24 ε q p * F.val (core_arithmetic_eq_lem_4396 T₂ id)

theorem sum_eq_lem_172 (hm : 0 < m) (hh : 0 < h) {ω : Fin j → CoreArithmeticNs2162 (2 * m * h) (k * ϱ)}
    (hω : ∑ i, absDef_24 (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (absDef_24 (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← Finset.sum_div, ← Nat.cast_sum, hω]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem sum_eq_lem_1114 (hh : 0 < h) {ω : Fin j → CoreArithmeticNs2162 (2 * m * h) (k * ϱ)}
    (hω : ∑ i, absDef_24 (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, IsCombinatoricsGraphLePred24 ε q (ω i) = IsCoreArithmeticLePred472 ε m q ϱ * (h * k * j : ℕ) := by
  simp only [IsCombinatoricsGraphLePred24, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Nat.cast_sum, hω, IsCoreArithmeticLePred472]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
    ring
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem combinatorics_graph_le_lem_848 (hL : MatrixLinearNs30 L e b) (h_sum_hyp_8 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N : ℕ}
    (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  subst hN
  have h2 : (ρ + 2) * M - ρ * M = 2 * M := by rw [add_mul, Nat.add_sub_cancel_left]
  have he : 0 ≤ e := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have hp : (3 ^ (ρ + 2) * e ^ ρ * b ^ 2) ^ M ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_left₀ (by positivity) h_sum_hyp_8 M
  rw [h2, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  rw [one_div_pow] at hp
  linarith [show (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M by ring]

theorem log_exp_prop_lem (hL : MatrixLinearNs30 L e b) (h_sum_hyp_8 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : Below ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε)
    (hm : 0 < m) (hh : 0 < h) (k : ℕ) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      IsCoreArithmeticLePred472 ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        TensorLiouvilleNs44 θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (Real.exp ((3 * (2 * m * h : ℕ) ^ 2 * Real.log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (Real.exp (r * (j + α + β))) (tensorPower j (combinatoricsGraphDef_182 q (polynomial_rings_exists_of_prime_lem (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (tensorKronecker (tensorPower α T₁) (tensorPower β T₂)) := by
  obtain ⟨r, hr⟩ := core_arithmetic_prop_lem_1282
    (fun p : CoreArithmeticNs2162 (2 * m * h) (k * (ρ + 2)) => combinatoricsGraphDef_182 q (core_arithmetic_prop_of_matrix_lem L p.1.1)) T₁ T₂ h₁ h₂ _ _
    (fun _ => by positivity) (combinatorics_graph_le_lem_1026 hε) (hB h _ hh)
  refine ⟨r, ?_⟩
  filter_upwards [hr] with j hj α β hα hβ θ
  set M := j * k * (2 * m * h) ^ 2
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by ring
  obtain ⟨θ₁, Z, IsConvexMeasureExistsPred82⟩ :=
    abs_sum_exists_lem_2 (m := m) (h := h) (k := k * (ρ + 2)) (j := j) (q := q) hL M (ρ * M) θ
  refine (core_arithmetic_prop_of_abs_sum_lem_2 (J := Real.exp j) _ _ (fun τ hτ => ?_) θ₁ Z
    fun z => (IsConvexMeasureExistsPred82 z).trans (combinatorics_graph_le_lem_848 hL h_sum_hyp_8 hN)).mono le_rfl
    ((mul_le_mul_of_nonneg_right (log_exp_le_lem_80 ..) (Real.exp_pos _).le).trans_eq ?_) le_rfl
  · obtain ⟨ω, h_eq_hyp_6882, h_step_hyp_19594⟩ := sum_eq_lem_314 hτ (by linarith)
    simpa only [h_eq_hyp_6882] using hj ω α β (by simpa only [sum_eq_lem_172 hm hh h_step_hyp_19594])
      (by simpa only [sum_eq_lem_1114 hh h_step_hyp_19594])
  · rw [← Real.exp_add]
    congr 1
    push_cast
    ring

theorem log_exp_le_lem_196 {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) :
    (2 : ℝ) / 2 ^ M ≤ Real.exp (-x) := by
  rw [div_le_iff₀ (by positivity), ← Real.exp_log (two_pos (α := ℝ)), ← Real.exp_nat_mul,
    ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_gt_d9])

theorem core_arithmetic_le_lem_6264 {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega : w > 0)
  have h3 : 2 * (n / w) ≤ w * (n / w) := Nat.mul_le_mul_right _ hw
  rw [Nat.mul_add, mul_one]
  generalize n / w = d at *
  generalize n % w = r at *
  generalize w * d = p at *
  omega

theorem core_arithmetic_prop_lem_74 [Nonempty Q] (hL : MatrixLinearNs30 L e b) (h_sum_hyp_8 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : Below ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε)
    (hm : 0 < m)    {β : ℕ} (hβ : IsCoreArithmeticLePred472 ε m q (ρ + 2) + 1 ≤ β) :
    CoreArithmeticNs2010 TensorLiouvilleNs156.tensorLiouvilleDef_2 (combinatorics_graph_lt_lem_2 m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q))
      (tensorKronecker (tensorPower (2 * m + 1) T₁) (tensorPower β T₂)) := by
  refine core_arithmetic_prop_of_exp_lem_2 (V := CoreArithmeticNs2422 m) ((h₁.1.tensorPower _).tensorKronecker (h₂.1.tensorPower _)) fun η hη C hC => ?_
  set h := ⌈2 * C⌉₊
  have h_card_hyp_78 : 2 * C ≤ h := Nat.le_ceil _
  have hh : 0 < h := Nat.ceil_pos.2 (by linarith)
  obtain ⟨k, core_arithmetic_eq_lem_1694, hk⟩ := log_le_lem_350 (3 * ((2 * m * h : ℕ) : ℝ) ^ 2) (ρ + 2) (half_pos hη)
  obtain ⟨r, hr⟩ := log_exp_prop_lem hL h_sum_hyp_8 hB h₁ h₂ hε hm hh k
  have hw : 2 ≤ h * k := le_mul_of_one_le_of_le hh core_arithmetic_eq_lem_1694
  have hR := core_arithmetic_le_lem_6084 (m := m) (q := q) hε (by omega : 1 ≤ ρ + 2)
  have hj : Tendsto (fun n => n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, eventually_ge_atTop (h * k + 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (2 * ((2 * m + IsCoreArithmeticLePred472 ε m q (ρ + 2)) * (h * k) + 1)),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos (pow_pos hη 2))).eventually_ge_atTop
      (|r| * (2 * m + 2 + β))] with n hn1 hn2 hn3 h_le_hyp_8176 θ
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := core_arithmetic_le_lem_6264 hw n
  set j := n / (h * k) + 1
  obtain ⟨s, hs⟩ := core_arithmetic_eq_lem_15562 (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) mvpoly_poly_eq_lem_1986
  have core_arithmetic_le_lem_1142 := le_of_add_le_right hn2
  have matrix_linear_eq_lem_14132 := le_of_add_le_left hn2
  have hm1 : 1 ≤ m := hm
  have combinatoricsGraphDef_290 : 1 ≤ h := hh
  rify at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 core_arithmetic_le_lem_1142 matrix_linear_eq_lem_14132 hm1 combinatoricsGraphDef_290
  have hhk : (0 : ℝ) ≤ h * k := by positivity
  have hkj : (k * j : ℝ) ≤ 2 * n := by
    linarith [mul_le_mul_of_nonneg_right combinatoricsGraphDef_290 (mul_nonneg k.cast_nonneg j.cast_nonneg)]
  refine ((core_arithmetic_prop_lem_1930 (hn1 (n * (2 * m + 1)) (n * β) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 m.cast_nonneg, mul_nonneg hR hhk]) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 hR, mul_le_mul_of_nonneg_left hβ n.cast_nonneg,
        mul_nonneg m.cast_nonneg hhk]) θ) (fun _ => s) hs).right
    ((((core_arithmetic_eq_lem_826 T₁ n _).1.tensorKronecker (core_arithmetic_eq_lem_826 T₂ n β).1).trans (core_arithmetic_prop_lem_794 _ _ n).2).core_arithmetic_exists_lem_390 le_rfl)).mono ?_
    (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hk j.cast_nonneg,
      mul_le_mul_of_nonneg_left hkj hη.le])) ?_
  · rw [neg_mul]
    refine log_exp_le_lem_196 (by nlinarith) ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 h.cast_nonneg,
      le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ h * (h * k * j))
        (one_le_pow₀ hm1 : (1 : ℝ) ≤ m ^ 2),
      mul_le_mul_of_nonneg_right h_card_hyp_78 n.cast_nonneg]
  · rw [mul_one, Real.exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (le_abs_self r)
        (by positivity : (0 : ℝ) ≤ j + n * (2 * m + 1) + n * β),
      mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) ≤ n) (abs_nonneg r),
      mul_le_mul_of_nonneg_right h_le_hyp_8176 n.cast_nonneg, mul_nonneg hη.le n.cast_nonneg,
      Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le n.cast_nonneg)]

end CoreArithmeticNs1708

end PlacedTensorLiouville
