module

public import Proofs.Measure.MeasureTendstoEventuallyDefs2

@[expose] public section

open Filter Topology Asymptotics
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs2793
variable {R : AuxNs6363} (S : AuxStruct10 R) {f : ℕ → ℝ}

theorem aux_sym_9372 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.aux_sym_9372).mono_left R.hU

theorem aux_le_lem_6335 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i :=
  (aux_sym_9372 S).eventually (eventually_ge_atTop 1)

theorem aux_le_lem_4201 (R : AuxNs6363) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  (R.aux_sym_5952.mono_left R.hU).eventually (eventually_ge_atTop 1)

theorem aux_lem_21404 : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [aux_le_lem_6335 S, aux_le_lem_4201 R] with i hl hj
  exact mul_pos (pow_pos (by linarith) 2) (by linarith)

theorem filter_of_tendsto_nhds_lem (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    f =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  (isLittleO_iff_tendsto' ((aux_le_lem_6335 S).mono fun i hi h0 => by linarith)).2 h

theorem tendsto_nhds_of_eventually_lem_15 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ c) :
    Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  have hb : IsBoundedUnder (· ≤ ·) (R.U : Filter ℕ) (norm ∘ f) :=
    isBoundedUnder_of_eventually_le (a := c) (h.mono fun i hi => by simpa using hi)
  simpa [div_eq_mul_inv] using
    isBoundedUnder_le_mul_tendsto_zero hb (aux_sym_9372 S).inv_tendsto_atTop

theorem filter_lem_28 (R : AuxNs6363) (c : ℝ) :
    (fun _ => c) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.of_bound |c| ?_
  filter_upwards [aux_le_lem_4201 R] with i hi
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact le_mul_of_one_le_right (abs_nonneg c) (Real.one_le_rpow hi (by norm_num))

theorem filter_lem_14 :
    (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [R.hU S.aux_sym_1290, aux_le_lem_4201 R] with i hl hj
  rw [Real.norm_natCast]
  exact hl.trans (Real.rpow_le_rpow_of_exponent_le hj (by norm_num))

theorem filter_lem_6 (h₀ : ∀ i, 0 ≤ f i)
    (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) (c : ℕ) :
    (fun i => ((⌈f i⌉₊ + c : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine (IsBigO.of_norm_eventuallyLE (g := fun i => f i + (1 + c)) (.of_forall fun i => ?_)).trans
    (h.add (filter_lem_28 R _))
  simp only [Real.norm_natCast]
  push_cast
  linarith [Nat.ceil_lt_add_one (h₀ i)]

theorem filter_lem_27 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    (fun i => f i ^ 2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have h5 : (fun i => (R.J i ^ (1 / 10 : ℝ)) ^ 2) =o[(R.U : Filter ℕ)] fun i => R.J i := by
    refine (isLittleO_iff_tendsto' ((aux_le_lem_4201 R).mono fun i hi h0 => by linarith)).2 ?_
    refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp
      (R.aux_sym_5952.mono_left R.hU)).congr' ?_
    filter_upwards [aux_le_lem_4201 R] with i hi
    show R.J i ^ (-(4 / 5 : ℝ)) = (R.J i ^ (1 / 10 : ℝ)) ^ 2 / R.J i
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_sub_one (by linarith)]
    norm_num
  have aux_sym_5952 : (fun i => R.J i) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [aux_le_lem_6335 S, aux_le_lem_4201 R] with i hl hj
    rw [one_mul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hl)
  exact (h.pow 2).trans_isLittleO (h5.trans_isBigO aux_sym_5952)

theorem eventually_filter_le_lem_86 (h : f =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |f i / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ C := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, aux_lem_21404 S] with i hi hp
  rwa [abs_div, abs_of_pos hp, div_le_iff₀ hp, ← Real.norm_eq_abs, ← Real.norm_of_nonneg hp.le]

theorem aux_eq_lem_4088 (i : ℕ) (a : ℝ) : |1 / (S.lam i : ℝ)| * a = a / S.lam i := by
  rw [abs_of_nonneg (by positivity)]; ring

end aux_sym_4249.AuxNs1028.AuxNs2793
