module

public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1540

@[expose] public section

open Filter Topology Asymptotics
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs1618
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) {f : ℕ → ℝ}

theorem tendsto_eventually_lem_44 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendsto_eventually_lem_44.mono_left R.hU)

theorem convex_measure_eventually_lem_86 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := (tendsto_eventually_lem_44 S).eventually_ge_atTop 1

theorem core_arithmetic_eventually_lem_60 (R : ConvexMeasureNs2052) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  (R.matrix_eq_zero_lem_168.mono_left R.hU).eventually_ge_atTop 1

theorem convex_measure_eventually_lem_100 : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [convex_measure_eventually_lem_86 S, core_arithmetic_eventually_lem_60 R] with i h h'
  positivity

theorem core_arithmetic_eq_of_tendsto_lem_4 (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    f =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  isLittleO_of_tendsto' ((convex_measure_eventually_lem_86 S).mono fun _ h₁ h₀ => absurd (h₀ ▸ h₁) (by norm_num)) h

theorem tendsto_eq_of_abs_lem_12 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ c) :
    Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := c).div_atTop (tendsto_eventually_lem_44 S))
  filter_upwards [h] with i hi
  rw [norm_div, Real.norm_natCast]
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)

theorem core_arithmetic_eq_lem_24686 (R : ConvexMeasureNs2052) (c : ℝ) :
    (fun _ => c) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound |c| ?_
  filter_upwards [core_arithmetic_eventually_lem_60 R] with i hi
  exact le_mul_of_one_le_right (abs_nonneg c) ((Real.one_le_rpow hi (by norm_num)).trans (le_abs_self _))

theorem core_arithmetic_le_lem_3606 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.exp_le_lem_62, core_arithmetic_eventually_lem_60 R] with i hi matrix_eq_zero_lem_168
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_rpow_of_exponent_le matrix_eq_zero_lem_168 (by norm_num)).trans (le_abs_self _))

theorem core_arithmetic_eq_lem_6424 (h₀ : ∀ i, 0 ≤ f i) (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) (c : ℕ) :
    (fun i => ((⌈f i⌉₊ + c : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (h.add (core_arithmetic_eq_lem_24686 R (1 + c)))
  rw [Real.norm_natCast, Nat.cast_add]
  exact le_trans (by linarith [Nat.ceil_lt_add_one (h₀ i)]) (le_abs_self _)

theorem core_arithmetic_eq_lem_23224 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    (fun i => f i ^ 2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have power : (fun i => (R.J i ^ (1 / 10 : ℝ)) ^ 2) =o[(R.U : Filter ℕ)] R.J := by
    have base : (fun x : ℝ => x ^ (1 / 5 : ℝ)) =o[atTop] fun x => x ^ (1 : ℝ) := by
      refine isLittleO_of_tendsto' ((eventually_gt_atTop 0).mono fun x hx h => absurd h (by positivity)) ?_
      refine (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
      norm_num
    refine (base.comp_tendsto (R.matrix_eq_zero_lem_168.mono_left R.hU)).congr' ?_ (.of_forall fun i => Real.rpow_one _)
    filter_upwards [core_arithmetic_eventually_lem_60 R] with i hi
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  refine ((h.pow 2).trans_isLittleO power).trans_isBigO (.of_bound' ?_)
  filter_upwards [convex_measure_eventually_lem_86 S, core_arithmetic_eventually_lem_60 R] with i h₁ h₂
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ h₁)

theorem abs_eventually_lem_40 (h : f =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |f i / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ C := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, convex_measure_eventually_lem_100 S] with i hi pos
  rwa [abs_div, div_le_iff₀ (abs_pos.2 pos.ne')]

theorem abs_eq_lem_392 (i : ℕ) (a : ℝ) : |1 / (S.lam i : ℝ)| * a = a / S.lam i := by
  rw [abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]

end PlacedTensorLiouville.Heights.CoreArithmeticNs1618
