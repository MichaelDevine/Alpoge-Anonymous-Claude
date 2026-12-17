module

public import Proofs.Measure.MeasureTendstoEventuallyDefs2

@[expose] public section

open Filter Topology Asymptotics
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs2793
variable {R : AuxNs6363} (S : AuxStruct10 R) {f : ℕ → ℝ}

theorem aux_sym_9372 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.aux_sym_9372.mono_left R.hU)

theorem aux_le_lem_6335 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := (aux_sym_9372 S).eventually_ge_atTop 1

theorem aux_le_lem_4201 (R : AuxNs6363) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  (R.aux_sym_5952.mono_left R.hU).eventually_ge_atTop 1

theorem aux_lem_21404 : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [aux_le_lem_6335 S, aux_le_lem_4201 R] with i h h'
  positivity

theorem filter_of_tendsto_nhds_lem (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    f =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  isLittleO_of_tendsto' ((aux_le_lem_6335 S).mono fun _ h₁ h₀ => absurd (h₀ ▸ h₁) (by norm_num)) h

theorem tendsto_nhds_of_eventually_lem_15 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ c) :
    Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := c).div_atTop (aux_sym_9372 S))
  filter_upwards [h] with i hi
  rw [norm_div, Real.norm_natCast]
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)

theorem filter_lem_28 (R : AuxNs6363) (c : ℝ) :
    (fun _ => c) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound |c| ?_
  filter_upwards [aux_le_lem_4201 R] with i hi
  exact le_mul_of_one_le_right (abs_nonneg c) ((Real.one_le_rpow hi (by norm_num)).trans (le_abs_self _))

theorem filter_lem_14 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.aux_sym_1290, aux_le_lem_4201 R] with i hi aux_sym_5952
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_rpow_of_exponent_le aux_sym_5952 (by norm_num)).trans (le_abs_self _))

theorem filter_lem_6 (h₀ : ∀ i, 0 ≤ f i) (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) (c : ℕ) :
    (fun i => ((⌈f i⌉₊ + c : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (h.add (filter_lem_28 R (1 + c)))
  rw [Real.norm_natCast, Nat.cast_add]
  exact le_trans (by linarith [Nat.ceil_lt_add_one (h₀ i)]) (le_abs_self _)

theorem filter_lem_27 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    (fun i => f i ^ 2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have power : (fun i => (R.J i ^ (1 / 10 : ℝ)) ^ 2) =o[(R.U : Filter ℕ)] R.J := by
    have base : (fun x : ℝ => x ^ (1 / 5 : ℝ)) =o[atTop] fun x => x ^ (1 : ℝ) := by
      refine isLittleO_of_tendsto' ((eventually_gt_atTop 0).mono fun x hx h => absurd h (by positivity)) ?_
      refine (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
      norm_num
    refine (base.comp_tendsto (R.aux_sym_5952.mono_left R.hU)).congr' ?_ (.of_forall fun i => Real.rpow_one _)
    filter_upwards [aux_le_lem_4201 R] with i hi
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  refine ((h.pow 2).trans_isLittleO power).trans_isBigO (.of_bound' ?_)
  filter_upwards [aux_le_lem_6335 S, aux_le_lem_4201 R] with i h₁ h₂
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ h₁)

theorem eventually_filter_le_lem_86 (h : f =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |f i / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ C := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, aux_lem_21404 S] with i hi pos
  rwa [abs_div, div_le_iff₀ (abs_pos.2 pos.ne')]

theorem aux_eq_lem_4088 (i : ℕ) (a : ℝ) : |1 / (S.lam i : ℝ)| * a = a / S.lam i := by
  rw [abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]

end aux_sym_4249.AuxNs1028.AuxNs2793
