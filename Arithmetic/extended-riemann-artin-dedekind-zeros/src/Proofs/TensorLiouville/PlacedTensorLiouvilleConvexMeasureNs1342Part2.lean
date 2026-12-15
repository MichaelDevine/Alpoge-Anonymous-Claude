module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

structure ConvexMeasureNs1342 where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  tendsto_eq_lem_376 : Tendsto u 𝒰 atTop

def IsExpLePred34 (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹

namespace ConvexMeasureNs328

theorem exp_lt_lem_26 (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by
  exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem log_exp_abs_le_lem_12 (u ϑ : ℝ) : 0 < IsExpLePred34 u ϑ := by
  unfold IsExpLePred34
  split_ifs
  exacts [exp_lt_lem_26 _, inv_pos.2 (exp_lt_lem_26 _)]

theorem log_exp_abs_le_lem_26 {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have hle : Real.exp x ≤ (⌈Real.exp x⌉ : ℝ) := Int.le_ceil _
  have lo := Real.log_le_log (Real.exp_pos x) hle
  have hi := Real.log_le_log ((Real.exp_pos x).trans_le hle) (y := 2 * Real.exp x)
    (by linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx])
  rw [Real.log_exp] at lo
  rw [Real.log_mul two_ne_zero (Real.exp_ne_zero x), Real.log_exp] at hi
  rw [abs_le]
  constructor <;> linarith [Real.log_pos one_lt_two]

theorem log_abs_le_lem_22 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) :
    |Real.log (IsExpLePred34 u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold IsExpLePred34
  split_ifs with h
  · rw [Rat.cast_intCast]
    exact log_exp_abs_le_lem_26 (mul_nonneg h hu)
  · rw [Rat.cast_inv, Rat.cast_intCast, Real.log_inv, ← abs_neg]
    convert log_exp_abs_le_lem_26 (x := -ϑ * u) (by nlinarith) using 2
    ring

variable {σ : ConvexMeasureNs1342}

theorem convex_measure_le_lem_2518 (σ : ConvexMeasureNs1342) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.tendsto_eq_lem_376.eventually_gt_atTop 0

theorem tensor_liouville_eventually_lem_6 (σ : ConvexMeasureNs1342) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.tendsto_eq_lem_376.eventually_ge_atTop (C / ε)).mono fun J matrix_eq_zero_lem_168 => by
    rw [div_le_iff₀ hε] at matrix_eq_zero_lem_168
    linarith

def TensorLiouvilleNs120 (σ : ConvexMeasureNs1342) (f g : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section TensorLiouvilleNs120
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem TensorLiouvilleNs120.polynomial_rings_eq_lem_18 {K : ℝ} (hK : 0 < K)
    (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    TensorLiouvilleNs120 σ f g := by
  intro ε hε
  filter_upwards [H (ε / K) (div_pos hε hK)] with J matrix_eq_zero_lem_168
  have e : K * (ε / K * σ.u J) = ε * σ.u J := by field_simp
  linarith

theorem TensorLiouvilleNs120.trans (h₁ : TensorLiouvilleNs120 σ f g) (h₂ : TensorLiouvilleNs120 σ g h) : TensorLiouvilleNs120 σ f h := by
  intro ε hε
  filter_upwards [h₁ (ε / 2) (half_pos hε), h₂ (ε / 2) (half_pos hε)] with J a b
  linarith

theorem TensorLiouvilleNs120.combinatorics_graph_le_lem_12 (H : TensorLiouvilleNs120 σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, convex_measure_le_lem_2518 σ] with J h hu
  rw [div_add' _ _ _ hu.ne']
  exact div_le_div_of_nonneg_right h hu.le

theorem TensorLiouvilleNs120.core_arithmetic_prop_of_tendsto_lem (H : TensorLiouvilleNs120 σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.combinatorics_graph_le_lem_12 hε)

theorem tendsto_eq_lem_368 (h₁ : TensorLiouvilleNs120 σ f g) (h₂ : TensorLiouvilleNs120 σ g h)
    (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (tendstoDef_26 σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendsto_eq_lem_214 σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.combinatorics_graph_le_lem_12 one_pos, h₂.combinatorics_graph_le_lem_12 one_pos,
    hf.eventually (eventually_gt_nhds (sub_one_lt a)),
    hh.eventually (eventually_lt_nhds (lt_add_one b))] with J x y z w
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem tendsto_eq_lem_518 (h₁ : TensorLiouvilleNs120 σ f g) (h₂ : TensorLiouvilleNs120 σ g f)
    (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendsto_eq_lem_368 h₁ h₂ hf hf
  rwa [le_antisymm (h₂.core_arithmetic_prop_of_tendsto_lem hg hf) (h₁.core_arithmetic_prop_of_tendsto_lem hf hg)] at hg

theorem tendsto_log_eq_lem_24 (σ : ConvexMeasureNs1342) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((convex_measure_le_lem_2518 σ).mono fun J matrix_eq_zero_lem_168 => by
    show a = a * σ.u J / σ.u J
    rw [mul_div_assoc, div_self matrix_eq_zero_lem_168.ne', mul_one])

theorem tendsto_log_eq_lem_10 (σ : ConvexMeasureNs1342) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (IsExpLePred34 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  have hb : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |Real.log (IsExpLePred34 (σ.u J) ϑ) - ϑ * σ.u J| ≤ Real.log 2 :=
    (convex_measure_le_lem_2518 σ).mono fun J matrix_eq_zero_lem_168 => log_abs_le_lem_22 matrix_eq_zero_lem_168.le ϑ
  refine tendsto_eq_lem_518 (f := fun J => ϑ * σ.u J) ?_ ?_ (tendsto_log_eq_lem_24 σ ϑ)
  all_goals
    intro ε hε
    filter_upwards [hb, tensor_liouville_eventually_lem_6 σ (Real.log 2) hε] with J h₁ h₂
    linarith [(abs_le.1 h₁).1, (abs_le.1 h₁).2]

end TensorLiouvilleNs120

def TensorLiouvilleNs118 (σ : ConvexMeasureNs1342) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section TensorLiouvilleNs118
variable {m m' : ℕ → ℕ}

theorem tensor_liouville_eq_lem_348 (σ : ConvexMeasureNs1342) (k : ℕ) : TensorLiouvilleNs118 σ fun _ => k :=
  ⟨(k : ℝ) ^ 3, (σ.tendsto_eq_lem_376.eventually_ge_atTop 1).mono fun _ matrix_eq_zero_lem_168 =>
    le_mul_of_one_le_right (by positivity) matrix_eq_zero_lem_168⟩

theorem TensorLiouvilleNs118.add (h : TensorLiouvilleNs118 σ m) (h' : TensorLiouvilleNs118 σ m') : TensorLiouvilleNs118 σ fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h₁ h₂
  have ha : (0 : ℝ) ≤ m J := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ m' J := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg ((m J : ℝ) - m' J))]

theorem TensorLiouvilleNs118.core_arithmetic_prop_lem_8 {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, TensorLiouvilleNs118 σ (m i)) :
    TensorLiouvilleNs118 σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tensor_liouville_eq_lem_348 σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem tendsto_log_le_lem_14 {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ m : ℕ, m * coreArithmeticDef_2634 m ≤ δ * (m : ℝ) ^ 3 + C := by
  set L := |Real.log (4 / δ)|
  set a := 4 * L / (3 * δ) with ha
  have hL : 0 ≤ L := abs_nonneg _
  have ha0 : 0 ≤ a := by positivity
  have h_le_hyp_5712 : L = 3 * δ * a / 4 := by rw [ha]; field_simp
  refine ⟨δ * a ^ 3 / 4, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, coreArithmeticDef_2634, zero_mul]
    positivity
  have hx : (0 : ℝ) < m := by exact_mod_cast hm
  have diff_on_diff_exists_lem_8 : Real.log (2 * m) ≤ δ * m / 2 + 3 * δ * a / 4 := by
    have h2 : (2 * m : ℝ) = (δ * m / 2) * (4 / δ) := by field_simp; ring
    rw [h2, Real.log_mul (by positivity) (by positivity), ← h_le_hyp_5712]
    linarith [Real.log_le_sub_one_of_pos (show 0 < δ * m / 2 by positivity),
      le_abs_self (Real.log (4 / δ))]
  have key : 0 ≤ δ / 2 * ((m : ℝ) - a) ^ 2 * (m + a / 2) := by positivity
  unfold coreArithmeticDef_2634
  nlinarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity : (0 : ℝ) ≤ m * m)]

theorem TensorLiouvilleNs118.tensor_liouville_eq_lem_370 (h : TensorLiouvilleNs118 σ m) : TensorLiouvilleNs120 σ (fun J => m J * coreArithmeticDef_2634 (m J)) fun _ => 0 := by
  obtain ⟨c, hc⟩ := h
  have hc' : (0 : ℝ) < max c 1 := one_pos.trans_le (le_max_right _ _)
  refine TensorLiouvilleNs120.polynomial_rings_eq_lem_18 (mul_pos two_pos hc') fun ε hε => ?_
  obtain ⟨C, hC⟩ := tendsto_log_le_lem_14 hε
  filter_upwards [hc, convex_measure_le_lem_2518 σ, tensor_liouville_eventually_lem_6 σ C (mul_pos hc' hε)] with J h₁ h₂ h₃
  linarith [hC (m J), mul_le_mul_of_nonneg_left h₁ hε.le,
    mul_le_mul_of_nonneg_right (le_max_left c 1) (mul_pos hε h₂).le]

private theorem log_abs_le_lem_118 (m : ℕ) : m * Real.log 2 ≤ coreArithmeticDef_2634 m ∧ coreArithmeticDef_2634 m ≤ m * coreArithmeticDef_2634 m := by
  unfold coreArithmeticDef_2634
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
  have := Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2 * m)
  exact ⟨mul_le_mul_of_nonneg_left this (by positivity),
    le_mul_of_one_le_left (mul_nonneg (by positivity) ((Real.log_pos one_lt_two).le.trans this)) hm⟩

theorem TensorLiouvilleNs118.log_le_lem_942 (h : TensorLiouvilleNs118 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), coreArithmeticDef_2634 (m J) ≤ ε * σ.u J := by
  filter_upwards [h.tensor_liouville_eq_lem_370 ε hε] with J h₁
  linarith [(log_abs_le_lem_118 (m J)).2]

theorem TensorLiouvilleNs118.exp_le_lem_420 (h : TensorLiouvilleNs118 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  have h2 := Real.log_pos one_lt_two
  filter_upwards [h.log_le_lem_942 (mul_pos hε h2)] with J matrix_eq_zero_lem_168
  have : (m J : ℝ) ≤ ε * σ.u J := by nlinarith [(log_abs_le_lem_118 (m J)).1]
  linarith [Real.add_one_le_exp (ε * σ.u J)]

end TensorLiouvilleNs118

def TensorLiouvilleNs188 (σ : ConvexMeasureNs1342) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
def TensorLiouvilleNs168 (σ : ConvexMeasureNs1342) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), IsAbsMatrixLePred (g J) (Real.exp ((a + ε) * σ.u J))

section TensorLiouvilleNs168
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}

theorem exp_eventually_lem_12 (σ : ConvexMeasureNs1342) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (tensor_liouville_eventually_lem_6 σ C hε).mono fun J matrix_eq_zero_lem_168 => by linarith [Real.add_one_le_exp (ε * σ.u J)]

theorem exp_eq_lem_24 (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem tensor_liouville_eq_lem_840 (σ : ConvexMeasureNs1342) (x : ℚ) : TensorLiouvilleNs188 σ 0 fun _ => x := fun ε hε =>
  (exp_eventually_lem_12 σ |(x : ℝ)| hε).mono fun J matrix_eq_zero_lem_168 => by rwa [zero_add]

theorem TensorLiouvilleNs188.mul (h : TensorLiouvilleNs188 σ a c) (h' : TensorLiouvilleNs188 σ b c') :
    TensorLiouvilleNs188 σ (a + b) fun J => c J * c' J := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with J h₁ h₂
  rw [Rat.cast_mul, abs_mul, ← exp_eq_lem_24 a b ε]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (Real.exp_pos _).le

theorem tensor_liouville_prop_of_log_lem (pos : ∀ J, 0 < c J)
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    TensorLiouvilleNs188 σ a c := by
  intro ε hε
  filter_upwards [h, tensor_liouville_eventually_lem_6 σ (Real.log 2) hε] with J h₁ h₂
  have hc : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos hc, ← Real.exp_log hc]
  exact Real.exp_le_exp.2 (by linarith)

theorem abs_lt_lem_396 (σ : ConvexMeasureNs1342) (ϑ : ℝ) : TensorLiouvilleNs188 σ ϑ fun J => IsExpLePred34 (σ.u J) ϑ :=
  tensor_liouville_prop_of_log_lem (fun _ => log_exp_abs_le_lem_12 _ _) ((convex_measure_le_lem_2518 σ).mono fun J matrix_eq_zero_lem_168 => by
    linarith [(abs_le.1 (log_abs_le_lem_22 matrix_eq_zero_lem_168.le ϑ)).2])

theorem log_abs_le_lem_34 (σ : ConvexMeasureNs1342) (ϑ : ℝ) : TensorLiouvilleNs188 σ (-ϑ) fun J => (IsExpLePred34 (σ.u J) ϑ)⁻¹ :=
  tensor_liouville_prop_of_log_lem (fun _ => inv_pos.2 (log_exp_abs_le_lem_12 _ _)) ((convex_measure_le_lem_2518 σ).mono fun J matrix_eq_zero_lem_168 => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (log_abs_le_lem_22 matrix_eq_zero_lem_168.le ϑ)).1])

theorem TensorLiouvilleNs168.mono (h : TensorLiouvilleNs168 σ a g) (le : a ≤ b) : TensorLiouvilleNs168 σ b g := fun ε hε =>
  ((h ε hε).and (convex_measure_le_lem_2518 σ)).mono fun _ matrix_eq_zero_lem_168 k i =>
    (matrix_eq_zero_lem_168.1 k i).trans (Real.exp_le_exp.2 (by nlinarith [matrix_eq_zero_lem_168.2]))

theorem abs_le_of_exp_lem_2 (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), IsAbsMatrixLePred (g J) (Real.exp (a * σ.u J))) :
    TensorLiouvilleNs168 σ a g := fun ε hε => (h.and (convex_measure_le_lem_2518 σ)).mono fun _ matrix_eq_zero_lem_168 k i =>
  (matrix_eq_zero_lem_168.1 k i).trans (Real.exp_le_exp.2 (by nlinarith [matrix_eq_zero_lem_168.2]))

theorem matrix_eq_of_abs_lem {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : TensorLiouvilleNs168 σ 0 g := by
  intro ε hε
  filter_upwards [exp_eventually_lem_12 σ C hε] with J matrix_eq_zero_lem_168
  exact fun k i => (h J k i).trans (by rwa [zero_add])

theorem matrix_exp_eq_lem_2 : TensorLiouvilleNs168 σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => Eventually.of_forall fun _ _ _ => by simp [(Real.exp_pos _).le]

theorem tensor_liouville_eq_lem_616 (f : ∀ J, κ J → ι J) : TensorLiouvilleNs168 σ 0 fun J => IsCoreArithmeticExistsPred526 ℚ (f J) := by
  refine matrix_eq_of_abs_lem (C := 1) fun J k i => ?_
  simp only [IsCoreArithmeticExistsPred526]
  split_ifs <;> simp

theorem tensor_liouville_eq_of_matrix_lem_26 {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) :
    TensorLiouvilleNs168 σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|).bddAbove
  exact matrix_eq_of_abs_lem fun _ k i => hC ⟨(k, i), rfl⟩

theorem TensorLiouvilleNs168.tensor_liouville_eq_lem_18 (h : TensorLiouvilleNs168 σ a g) : TensorLiouvilleNs168 σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ matrix_eq_zero_lem_168 k i => matrix_eq_zero_lem_168 i k

theorem TensorLiouvilleNs168.smul (hc : TensorLiouvilleNs188 σ a c) (h : TensorLiouvilleNs168 σ b g) : TensorLiouvilleNs168 σ (a + b) fun J => c J • g J := by
  intro ε hε
  filter_upwards [hc (ε / 2) (half_pos hε), h (ε / 2) (half_pos hε)] with J h₁ h₂
  intro k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← exp_eq_lem_24 a b ε]
  exact mul_le_mul h₁ (h₂ k i) (abs_nonneg _) (Real.exp_pos _).le

theorem TensorLiouvilleNs168.add (h : TensorLiouvilleNs168 σ a g) (h' : TensorLiouvilleNs168 σ a g') : TensorLiouvilleNs168 σ a fun J => g J + g' J := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε),
    tensor_liouville_eventually_lem_6 σ (Real.log 2) (half_pos hε)] with J h₁ h₂ h₃ k i
  have := Real.exp_le_exp.2 (show Real.log 2 + (a + ε / 2) * σ.u J ≤ (a + ε) * σ.u J by linarith)
  rw [Real.exp_add, Real.exp_log two_pos] at this
  rw [Matrix.add_apply, Rat.cast_add]
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h₁ k i, h₂ k i]

theorem TensorLiouvilleNs168.mul [∀ J, Fintype (κ J)] (card_eq_lem_318 : TensorLiouvilleNs118 σ fun J => Fintype.card (κ J))
    {s : ∀ J, Matrix (μ J) (κ J) ℚ} (hs : TensorLiouvilleNs168 σ a s) (h : TensorLiouvilleNs168 σ b g) :
    TensorLiouvilleNs168 σ (a + b) fun J => s J * g J := by
  intro ε hε
  have h_le_hyp_3184 : 0 < ε / 3 := by positivity
  filter_upwards [hs (ε / 3) h_le_hyp_3184, h (ε / 3) h_le_hyp_3184, card_eq_lem_318.exp_le_lem_420 h_le_hyp_3184] with J h₁ h₂ h₃
  intro k i
  set A := Real.exp ((a + ε / 3) * σ.u J) * Real.exp ((b + ε / 3) * σ.u J)
  rw [Matrix.mul_apply, Rat.cast_sum]
  calc _ ≤ ∑ j, |((s J k j * g J j i : ℚ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ J, A := Finset.sum_le_sum fun j _ => by
        rw [Rat.cast_mul, abs_mul]
        exact mul_le_mul (h₁ k j) (h₂ j i) (abs_nonneg _) (by positivity)
    _ ≤ Real.exp (ε / 3 * σ.u J) * A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; gcongr
    _ = _ := by simp only [A, ← Real.exp_add]; congr 1; ring

theorem TensorLiouvilleNs168.matrix_eq_lem_52 {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : TensorLiouvilleNs168 σ a g) (h' : TensorLiouvilleNs168 σ a g') :
    TensorLiouvilleNs168 σ a fun J => Matrix.fromCols (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J h₁ h₂
  rintro k (i | i)
  exacts [h₁ k i, h₂ k i]

theorem TensorLiouvilleNs168.matrixDetDef {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, TensorLiouvilleNs168 σ a (g i)) :
    TensorLiouvilleNs168 σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 := by
  intro ε hε
  filter_upwards [Filter.eventually_all.2 fun i => h i ε hε] with J matrix_eq_zero_lem_168
  intro k p
  exact matrix_eq_zero_lem_168 p.1 k p.2

end TensorLiouvilleNs168

end ConvexMeasureNs328
end PlacedTensorLiouville
