module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLe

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

theorem exp_lt_lem_26 (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem log_exp_abs_le_lem_12 (u ϑ : ℝ) : 0 < IsExpLePred34 u ϑ := by
  unfold IsExpLePred34
  split_ifs
  exacts [exp_lt_lem_26 _, inv_pos.2 (exp_lt_lem_26 _)]

theorem log_exp_abs_le_lem_26 {x : ℝ} (hx : 0 ≤ x) : |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have h₁ : Real.exp x ≤ (⌈Real.exp x⌉ : ℤ) := Int.le_ceil _
  have h₂ : ((⌈Real.exp x⌉ : ℤ) : ℝ) ≤ 2 * Real.exp x := by
    linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx]
  have h₃ := Real.log_le_log (Real.exp_pos x) h₁
  have h₄ := Real.log_le_log ((Real.exp_pos x).trans_le h₁) h₂
  rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne'] at h₄
  rw [Real.log_exp] at h₃ h₄
  rw [abs_of_nonneg (sub_nonneg.2 h₃)]
  linarith

theorem log_abs_le_lem_22 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (IsExpLePred34 u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold IsExpLePred34
  split_ifs with h
  · simpa using log_exp_abs_le_lem_26 (mul_nonneg h hu)
  · have := log_exp_abs_le_lem_26 (mul_nonneg (neg_nonneg.2 (not_le.1 h).le) hu)
    rw [Rat.cast_inv, Real.log_inv, Rat.cast_intCast, ← abs_neg]
    convert this using 2
    ring

variable {σ : ConvexMeasureNs1342}

theorem convex_measure_le_lem_2518 (σ : ConvexMeasureNs1342) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := σ.tendsto_eq_lem_376.eventually_gt_atTop 0

theorem tensor_liouville_eventually_lem_6 (σ : ConvexMeasureNs1342) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.tendsto_eq_lem_376.const_mul_atTop hε).eventually_ge_atTop C

def TensorLiouvilleNs120 (σ : ConvexMeasureNs1342) (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section TensorLiouvilleNs120
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem TensorLiouvilleNs120.polynomial_rings_eq_lem_18 {K : ℝ} (hK : 0 < K) (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    TensorLiouvilleNs120 σ f g := fun ε hε => (H (ε / K) (div_pos hε hK)).mono fun J matrix_eq_zero_lem_168 => by
  rwa [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at matrix_eq_zero_lem_168

theorem TensorLiouvilleNs120.trans (h₁ : TensorLiouvilleNs120 σ f g) (h₂ : TensorLiouvilleNs120 σ g h) : TensorLiouvilleNs120 σ f h :=
  .polynomial_rings_eq_lem_18 two_pos fun ε hε => by
    filter_upwards [h₁ ε hε, h₂ ε hε] with J h₁ h₂
    linarith

theorem TensorLiouvilleNs120.combinatorics_graph_le_lem_12 (H : TensorLiouvilleNs120 σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, convex_measure_le_lem_2518 σ] with J matrix_eq_zero_lem_168 pos
  rwa [div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]

theorem TensorLiouvilleNs120.core_arithmetic_prop_of_tendsto_lem (H : TensorLiouvilleNs120 σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.combinatorics_graph_le_lem_12 hε)

theorem tendsto_eq_lem_368 (h₁ : TensorLiouvilleNs120 σ f g) (h₂ : TensorLiouvilleNs120 σ g h) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (tendstoDef_26 σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendsto_eq_lem_214 σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.combinatorics_graph_le_lem_12 one_pos, h₂.combinatorics_graph_le_lem_12 one_pos, hf.eventually (lt_mem_nhds (sub_one_lt a)),
    hh.eventually (gt_mem_nhds (lt_add_one b))] with J h₁ h₂ h₃ h₄
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem tendsto_eq_lem_518 (h₁ : TensorLiouvilleNs120 σ f g) (h₂ : TensorLiouvilleNs120 σ g f) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendsto_eq_lem_368 h₁ h₂ hf hf
  rwa [le_antisymm (h₁.core_arithmetic_prop_of_tendsto_lem hf hg) (h₂.core_arithmetic_prop_of_tendsto_lem hg hf)]

theorem tendsto_log_eq_lem_24 (σ : ConvexMeasureNs1342) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((convex_measure_le_lem_2518 σ).mono fun _ matrix_eq_zero_lem_168 => (mul_div_cancel_right₀ _ matrix_eq_zero_lem_168.ne').symm)

theorem tendsto_log_eq_lem_10 (σ : ConvexMeasureNs1342) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (IsExpLePred34 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine tendsto_eq_lem_518 (fun ε hε => ?_) (fun ε hε => ?_) (tendsto_log_eq_lem_24 σ ϑ) <;>
  filter_upwards [convex_measure_le_lem_2518 σ, tensor_liouville_eventually_lem_6 σ (Real.log 2) hε] with J pos matrix_eq_zero_lem_168 <;>
  linarith [abs_le.1 (log_abs_le_lem_22 pos.le ϑ)]
end TensorLiouvilleNs120

def TensorLiouvilleNs118 (σ : ConvexMeasureNs1342) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section TensorLiouvilleNs118
variable {m m' : ℕ → ℕ}

theorem tensor_liouville_eq_lem_348 (σ : ConvexMeasureNs1342) (k : ℕ) : TensorLiouvilleNs118 σ fun _ => k :=
  ⟨1, tensor_liouville_eventually_lem_6 σ _ one_pos⟩

theorem TensorLiouvilleNs118.add (h : TensorLiouvilleNs118 σ m) (h' : TensorLiouvilleNs118 σ m') : TensorLiouvilleNs118 σ fun J => m J + m' J := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [h, h'] with J h h'
  have : ((m J : ℝ) + m' J) ^ 3 ≤ 4 * ((m J : ℝ) ^ 3 + (m' J : ℝ) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)))
      (sq_nonneg ((m J : ℝ) - m' J))]
  push_cast
  linarith

theorem TensorLiouvilleNs118.core_arithmetic_prop_lem_8 {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, TensorLiouvilleNs118 σ (m i)) :
    TensorLiouvilleNs118 σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tensor_liouville_eq_lem_348 σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem tendsto_log_le_lem_14 {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ m : ℕ, m * coreArithmeticDef_2634 m ≤ δ * (m : ℝ) ^ 3 + C := by
  have lim : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp, id]
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0))
  refine ⟨k * coreArithmeticDef_2634 k, fun m => ?_⟩
  rcases le_total k m with h | h
  · have pos : (0 : ℝ) < m := by exact_mod_cast (hk m h).2
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 (hk m h).1).le (mul_pos pos pos).le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (combinatorics_graph_le_lem_294 k)
    rw [coreArithmeticDef_2634]
    nlinarith
  · have : (m : ℝ) * coreArithmeticDef_2634 m ≤ k * coreArithmeticDef_2634 k :=
      mul_le_mul (by exact_mod_cast h) (mono_abs_le_lem_30 h) (combinatorics_graph_le_lem_294 m) (Nat.cast_nonneg k)
    have : 0 ≤ δ * (m : ℝ) ^ 3 := by positivity
    linarith

theorem TensorLiouvilleNs118.tensor_liouville_eq_lem_370 (h : TensorLiouvilleNs118 σ m) : TensorLiouvilleNs120 σ (fun J => m J * coreArithmeticDef_2634 (m J)) fun _ => 0 := by
  obtain ⟨c, h⟩ := h
  refine .polynomial_rings_eq_lem_18 (K := |c| + 1) (by positivity) fun ε hε => ?_
  obtain ⟨C, hC⟩ := tendsto_log_le_lem_14 hε
  filter_upwards [h, convex_measure_le_lem_2518 σ, tensor_liouville_eventually_lem_6 σ C hε] with J matrix_eq_zero_lem_168 pos h_abs_le_hyp_124
  have := mul_le_mul_of_nonneg_left (matrix_eq_zero_lem_168.trans (mul_le_mul_of_nonneg_right (le_abs_self c) pos.le)) hε.le
  linarith [hC (m J)]

theorem TensorLiouvilleNs118.log_le_lem_942 (h : TensorLiouvilleNs118 σ m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), coreArithmeticDef_2634 (m J) ≤ ε * σ.u J := by
  filter_upwards [h.tensor_liouville_eq_lem_370 ε hε] with J matrix_eq_zero_lem_168
  refine le_trans ?_ (matrix_eq_zero_lem_168.trans_eq (zero_add _))
  rcases (m J).eq_zero_or_pos with e | pos
  · simp [e, coreArithmeticDef_2634]
  · exact le_mul_of_one_le_left (combinatorics_graph_le_lem_294 _) (by exact_mod_cast pos)

theorem TensorLiouvilleNs118.exp_le_lem_420 (h : TensorLiouvilleNs118 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  filter_upwards [h.log_le_lem_942 hε, convex_measure_le_lem_2518 σ] with J matrix_eq_zero_lem_168 pos
  rcases (m J).eq_zero_or_pos with e | hm
  · rw [e, Nat.cast_zero]
    positivity
  · have hm : (1 : ℝ) ≤ m J := by exact_mod_cast hm
    rw [← Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ((Real.log_le_log (y := 2 * m J) (by linarith) (by linarith)).trans ?_) matrix_eq_zero_lem_168
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hm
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
  ring_nf

theorem tensor_liouville_eq_lem_840 (σ : ConvexMeasureNs1342) (x : ℚ) : TensorLiouvilleNs188 σ 0 fun _ => x := fun ε hε => by
  simpa using exp_eventually_lem_12 σ _ hε

theorem TensorLiouvilleNs188.mul (h : TensorLiouvilleNs188 σ a c) (h' : TensorLiouvilleNs188 σ b c') : TensorLiouvilleNs188 σ (a + b) fun J => c J * c' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with J h h'
  rw [Rat.cast_mul, abs_mul, ← exp_eq_lem_24]
  gcongr

theorem tensor_liouville_prop_of_log_lem (pos : ∀ J, 0 < c J) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    TensorLiouvilleNs188 σ a c := fun ε hε => by
  filter_upwards [h, tensor_liouville_eventually_lem_6 σ (Real.log 2) hε] with J h matrix_eq_zero_lem_168
  have : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos this, ← Real.log_le_iff_le_exp this]
  linarith

theorem abs_lt_lem_396 (σ : ConvexMeasureNs1342) (ϑ : ℝ) : TensorLiouvilleNs188 σ ϑ fun J => IsExpLePred34 (σ.u J) ϑ :=
  tensor_liouville_prop_of_log_lem (fun _ => log_exp_abs_le_lem_12 _ _) <| (convex_measure_le_lem_2518 σ).mono fun J matrix_eq_zero_lem_168 => by
    linarith [(abs_le.1 (log_abs_le_lem_22 matrix_eq_zero_lem_168.le ϑ)).2]

theorem log_abs_le_lem_34 (σ : ConvexMeasureNs1342) (ϑ : ℝ) : TensorLiouvilleNs188 σ (-ϑ) fun J => (IsExpLePred34 (σ.u J) ϑ)⁻¹ :=
  tensor_liouville_prop_of_log_lem (fun _ => inv_pos.2 (log_exp_abs_le_lem_12 _ _)) <| (convex_measure_le_lem_2518 σ).mono fun J matrix_eq_zero_lem_168 => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (log_abs_le_lem_22 matrix_eq_zero_lem_168.le ϑ)).1]

theorem TensorLiouvilleNs168.mono (h : TensorLiouvilleNs168 σ a g) (le : a ≤ b) : TensorLiouvilleNs168 σ b g := fun ε hε => by
  filter_upwards [h ε hε, convex_measure_le_lem_2518 σ] with J h pos k i
  exact (h k i).trans (by gcongr)

theorem abs_le_of_exp_lem_2 (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), IsAbsMatrixLePred (g J) (Real.exp (a * σ.u J))) : TensorLiouvilleNs168 σ a g :=
  fun ε hε => by
    filter_upwards [h, convex_measure_le_lem_2518 σ] with J h pos k i
    exact (h k i).trans (by gcongr; linarith)

theorem matrix_eq_of_abs_lem {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : TensorLiouvilleNs168 σ 0 g := fun ε hε => by
  filter_upwards [exp_eventually_lem_12 σ C hε] with J matrix_eq_zero_lem_168 k i
  rw [zero_add]
  exact (h J k i).trans matrix_eq_zero_lem_168

theorem matrix_exp_eq_lem_2 : TensorLiouvilleNs168 σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => .of_forall fun _ _ _ => by simp [Real.exp_nonneg]

theorem tensor_liouville_eq_lem_616 (f : ∀ J, κ J → ι J) : TensorLiouvilleNs168 σ 0 fun J => IsCoreArithmeticExistsPred526 ℚ (f J) :=
  matrix_eq_of_abs_lem (C := 1) fun J k i => by unfold IsCoreArithmeticExistsPred526; split_ifs <;> simp

theorem tensor_liouville_eq_of_matrix_lem_26 {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) : TensorLiouvilleNs168 σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|
  exact matrix_eq_of_abs_lem fun _ k i => hC ⟨(k, i), rfl⟩

theorem TensorLiouvilleNs168.tensor_liouville_eq_lem_18 (h : TensorLiouvilleNs168 σ a g) : TensorLiouvilleNs168 σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ matrix_eq_zero_lem_168 k i => matrix_eq_zero_lem_168 i k

theorem TensorLiouvilleNs168.smul (hc : TensorLiouvilleNs188 σ a c) (h : TensorLiouvilleNs168 σ b g) : TensorLiouvilleNs168 σ (a + b) fun J => c J • g J := fun ε hε => by
  filter_upwards [hc _ (half_pos hε), h _ (half_pos hε)] with J hc h k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← exp_eq_lem_24]
  exact mul_le_mul hc (h k i) (abs_nonneg _) (Real.exp_nonneg _)

theorem TensorLiouvilleNs168.add (h : TensorLiouvilleNs168 σ a g) (h' : TensorLiouvilleNs168 σ a g') : TensorLiouvilleNs168 σ a fun J => g J + g' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε), exp_eventually_lem_12 σ 2 (half_pos hε)] with J h h' two k i
  have e := exp_eq_lem_24 a 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.add_apply, Rat.cast_add, ← e]
  have := mul_le_mul_of_nonneg_left two (Real.exp_nonneg ((a + ε / 2) * σ.u J))
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h k i, h' k i]

theorem TensorLiouvilleNs168.mul [∀ J, Fintype (κ J)] (card_eq_lem_318 : TensorLiouvilleNs118 σ fun J => Fintype.card (κ J)) {s : ∀ J, Matrix (μ J) (κ J) ℚ}
    (hs : TensorLiouvilleNs168 σ a s) (h : TensorLiouvilleNs168 σ b g) : TensorLiouvilleNs168 σ (a + b) fun J => s J * g J := fun ε hε => by
  have hε' := half_pos (half_pos hε)
  filter_upwards [hs _ hε', h _ hε', card_eq_lem_318.exp_le_lem_420 (half_pos hε)] with J hs h hm k i
  have e := exp_eq_lem_24 (a + b) 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.mul_apply, Rat.cast_sum, ← e, mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp ((a + b + ε / 2) * σ.u J)) fun j _ => ?_).trans ?_
  · rw [Rat.cast_mul, abs_mul, ← exp_eq_lem_24]
    exact mul_le_mul (hs k j) (h j i) (abs_nonneg _) (Real.exp_nonneg _)
  · rw [nsmul_eq_mul, Finset.card_univ]
    gcongr

theorem TensorLiouvilleNs168.matrix_eq_lem_52 {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : TensorLiouvilleNs168 σ a g) (h' : TensorLiouvilleNs168 σ a g') :
    TensorLiouvilleNs168 σ a fun J => Matrix.fromCols (g J) (g' J) := fun ε hε => by
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases i
  exacts [h _ _, h' _ _]

theorem TensorLiouvilleNs168.matrixDetDef {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, TensorLiouvilleNs168 σ a (g i)) : TensorLiouvilleNs168 σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 :=
  fun ε hε => (eventually_all.2 fun i => h i ε hε).mono fun _ matrix_eq_zero_lem_168 k p => matrix_eq_zero_lem_168 p.1 k p.2
end TensorLiouvilleNs168

end ConvexMeasureNs328
end PlacedTensorLiouville
