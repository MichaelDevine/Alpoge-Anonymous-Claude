module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2898

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs552

namespace CoreArithmeticNs1708

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ} {L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ}
  {Y₁ Y₂ : CoreArithmeticNs2422 m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ}

noncomputable def IsCoreArithmeticLePred472 (ε : ℝ) (m q ϱ : ℕ) : ℝ := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem core_arithmetic_le_lem_6084 (hε : 0 ≤ ε) (h_lt_hyp_82 : 1 ≤ ϱ) : 0 ≤ IsCoreArithmeticLePred472 ε m q ϱ := by
  have : (0 : ℝ) ≤ ϱ - 1 := sub_nonneg.2 (by exact_mod_cast h_lt_hyp_82)
  unfold IsCoreArithmeticLePred472
  positivity

def Below (ε : ℝ) (q : ℕ) (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ) (T₂ : (∀ v, Y₂ v) → ℚ) : Prop :=
  ∀ h k : ℕ, 0 < h → ∀ (p : CoreArithmeticNs2162 (2 * m * h) k) (F : LogPlacedTensorCost (CoreArithmeticNs2422 m)),
    F.val (core_arithmetic_eq_lem_4396 (combinatoricsGraphDef_182 q (core_arithmetic_prop_of_matrix_lem L p.1.1)) id) ≤
      absDef_24 p / (2 * m * h : ℕ) * F.val (core_arithmetic_eq_lem_4396 T₁ id) + IsCombinatoricsGraphLePred24 ε q p * F.val (core_arithmetic_eq_lem_4396 T₂ id)

theorem sum_eq_lem_172 (hm : 0 < m) (hh : 0 < h) {ω : Fin j → CoreArithmeticNs2162 (2 * m * h) (k * ϱ)}
    (hω : ∑ i, absDef_24 (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (absDef_24 (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← sum_div, ← Nat.cast_sum, hω]
  push_cast
  field_simp

theorem sum_eq_lem_1114 (hh : 0 < h) {ω : Fin j → CoreArithmeticNs2162 (2 * m * h) (k * ϱ)}
    (hω : ∑ i, absDef_24 (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, IsCombinatoricsGraphLePred24 ε q (ω i) = IsCoreArithmeticLePred472 ε m q ϱ * (h * k * j : ℕ) := by
  simp only [IsCombinatoricsGraphLePred24, IsCoreArithmeticLePred472, sum_add_distrib, ← sum_div, ← sum_mul, sum_sub_distrib, ← Nat.cast_sum, hω, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem combinatorics_graph_le_lem_848 (hL : MatrixLinearNs30 L e b) (h_sum_hyp_8 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N : ℕ} (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  have he : 0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have h2 : N - ρ * M = 2 * M := by rw [hN, add_mul, Nat.add_sub_cancel_left]
  rw [h2, hN, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  have := pow_le_pow_left₀ (by positivity) h_sum_hyp_8 M
  rw [div_pow, one_pow] at this
  have h3 : (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M := by ring
  linarith

theorem log_exp_prop_lem (hL : MatrixLinearNs30 L e b) (h_sum_hyp_8 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) (hB : Below ε q L T₁ T₂)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε) (hm : 0 < m) (hh : 0 < h) (k : ℕ) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      IsCoreArithmeticLePred472 ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        TensorLiouvilleNs44 θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (Real.exp ((3 * (2 * m * h : ℕ) ^ 2 * Real.log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (Real.exp (r * (j + α + β))) (tensorPower j (combinatoricsGraphDef_182 q (polynomial_rings_exists_of_prime_lem (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (tensorKronecker (tensorPower α T₁) (tensorPower β T₂)) := by
  obtain ⟨r, hr⟩ := core_arithmetic_prop_lem_1282 (fun p : CoreArithmeticNs2162 (2 * m * h) (k * (ρ + 2)) => combinatoricsGraphDef_182 q (core_arithmetic_prop_of_matrix_lem L p.1.1)) T₁ T₂ h₁ h₂
    (fun p => absDef_24 p / (2 * m * h : ℕ)) (IsCombinatoricsGraphLePred24 ε q) (fun _ => by positivity) (combinatorics_graph_le_lem_1026 hε) (hB h _ hh)
  refine ⟨r, hr.mono fun j hj α β hα hβ θ => ?_⟩
  set M := j * k * (2 * m * h) ^ 2 with hM
  obtain ⟨θ₁, Z, IsConvexMeasureExistsPred82⟩ := abs_sum_exists_lem_2 (m := m) (h := h) (k := k * (ρ + 2)) (q := q) (j := j) hL M (ρ * M) θ
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by rw [hM]; ring
  refine (core_arithmetic_prop_of_abs_sum_lem_2 (J := Real.exp j) _ _ (fun τ hτ => ?_) θ₁ Z IsConvexMeasureExistsPred82).mono (combinatorics_graph_le_lem_848 hL h_sum_hyp_8 hN) ?_ le_rfl
  · obtain ⟨ω, h_step_hyp_60050, hω⟩ := sum_eq_lem_314 (M := M) hτ (by rw [hN]; exact le_of_eq (by ring))
    simpa only [h_step_hyp_60050] using hj ω α β (by rwa [sum_eq_lem_172 hm hh hω]) (by rwa [sum_eq_lem_1114 hh hω])
  · rw [add_mul, one_mul, Real.exp_add, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (log_exp_le_lem_80 ..) (Real.exp_pos _).le

theorem log_exp_le_lem_196 {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) : (2 : ℝ) / 2 ^ M ≤ Real.exp (-x) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow]
  nlinarith [Real.log_two_gt_d9]

theorem core_arithmetic_le_lem_6264 {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega : 0 < w)
  have h3 := Nat.mul_le_mul_right (n / w) hw
  rw [mul_add, mul_add]
  omega

theorem core_arithmetic_prop_lem_74 [Nonempty Q] (hL : MatrixLinearNs30 L e b) (h_sum_hyp_8 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : Below ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε) (hm : 0 < m)
    {β : ℕ} (hβ : IsCoreArithmeticLePred472 ε m q (ρ + 2) + 1 ≤ β) :
    CoreArithmeticNs2010 TensorLiouvilleNs156.tensorLiouvilleDef_2 (combinatorics_graph_lt_lem_2 m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q)) (tensorKronecker (tensorPower (2 * m + 1) T₁) (tensorPower β T₂)) := by
  refine core_arithmetic_prop_of_exp_lem_2 ((h₁.1.tensorPower _).tensorKronecker (h₂.1.tensorPower _)) fun η hη C hC => ?_
  obtain ⟨h, hh, h_card_hyp_78⟩ : ∃ h : ℕ, 0 < h ∧ 2 * C ≤ h := ⟨⌈2 * C⌉₊, Nat.ceil_pos.2 (by linarith), Nat.le_ceil _⟩
  obtain ⟨k, hk, hΛ⟩ := log_le_lem_350 (3 * (2 * m * h : ℕ) ^ 2) (ρ + 2) (half_pos hη)
  obtain ⟨r, hr⟩ := log_exp_prop_lem hL h_sum_hyp_8 hB h₁ h₂ hε hm hh k
  have hw : 2 ≤ h * k := hk.trans (Nat.le_mul_of_pos_left k hh)
  have hR : 0 ≤ IsCoreArithmeticLePred472 ε m q (ρ + 2) := core_arithmetic_le_lem_6084 hε (by omega)
  have hj : Tendsto (fun n : ℕ => n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, exp_le_lem_220 (|r| * (1 + (2 * m + 1) + β)) hη,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * ((2 * m + IsCoreArithmeticLePred472 ε m q (ρ + 2)) * (h * k : ℕ) + 1)),
    eventually_ge_atTop (h * k)] with n hn h_le_hyp_3772 h_eq_hyp_6426 matrix_linear_eq_lem_14132 θ
  obtain ⟨hn₁, hn₂, hn₃⟩ := core_arithmetic_le_lem_6264 hw n
  generalize n / (h * k) + 1 = j at hn hn₁ hn₂ hn₃
  have hn₂' : ((h * k * j : ℕ) : ℝ) ≤ n + (h * k : ℕ) := by exact_mod_cast hn₂
  have h_le_hyp_4150 : (2 * j : ℝ) ≤ n + 2 := by exact_mod_cast hn₃
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hw0 : (0 : ℝ) ≤ (h * k : ℕ) := Nat.cast_nonneg _
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨s, hs⟩ := core_arithmetic_eq_lem_15562 (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) hn₁
  have happ := hn (n * (2 * m + 1)) (n * β)
    (by rw [Nat.cast_mul n]; push_cast at *; nlinarith [mul_nonneg hR hw0])
    (by rw [Nat.cast_mul n]; nlinarith [mul_nonneg hm0 hw0, mul_le_mul_of_nonneg_left hn₂' hR]) θ
  have hres : CoreArithmeticNs1646 (tensorKronecker (tensorPower (n * (2 * m + 1)) T₁) (tensorPower (n * β) T₂)) (tensorPower n (tensorKronecker (tensorPower (2 * m + 1) T₁) (tensorPower β T₂))) :=
    ((core_arithmetic_eq_lem_826 T₁ n _).1.tensorKronecker (core_arithmetic_eq_lem_826 T₂ n β).1).trans (core_arithmetic_prop_lem_794 _ _ n).2
  refine ((core_arithmetic_prop_lem_1930 happ (fun _ => s) hs).right (hres.core_arithmetic_exists_lem_390 le_rfl)).mono ?_ ?_ ?_
  ·
    have hM : 4 * h * n ≤ j * k * (2 * m * h) ^ 2 :=
      calc 4 * h * n ≤ 4 * h * (h * k * j) * m ^ 2 :=
            (Nat.mul_le_mul_left _ hn₁).trans (Nat.le_mul_of_pos_right _ (by positivity))
        _ = _ := by ring
    have hM' : (4 * h * n : ℝ) ≤ (j * k * (2 * m * h) ^ 2 : ℕ) := by exact_mod_cast hM
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    rw [neg_mul]
    exact log_exp_le_lem_196 (one_le_mul_of_one_le_of_one_le hC hn1)
      (by linarith [mul_le_mul_of_nonneg_right h_card_hyp_78 core_arithmetic_le_lem_1142])
  ·
    have hkj : k * j ≤ 2 * n := by
      have := Nat.mul_le_mul_right j (Nat.le_mul_of_pos_left k hh)
      omega
    have hkj' : (k * j : ℝ) ≤ 2 * n := by exact_mod_cast hkj
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hΛ j.cast_nonneg).trans ?_)
    linarith [mul_le_mul_of_nonneg_left hkj' hη.le]
  ·
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
    rw [mul_one]
    refine Real.exp_le_exp.2 (((mul_le_mul_of_nonneg_right (le_abs_self r) (by positivity)).trans ?_).trans h_le_hyp_3772)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    push_cast
    linarith

end CoreArithmeticNs1708

end PlacedTensorLiouville
