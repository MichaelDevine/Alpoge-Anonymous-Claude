module
public import Proofs.Measure.MeasureTendstoEventually27

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs4958
variable {R : AuxNs6363} (S : AuxStruct10 R)

theorem aux_sym_9855 : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < S.lam i :=
  ((S.aux_sym_9372.mono_left R.hU).eventually_gt_atTop 0).mono fun _ h => by exact_mod_cast h

theorem tendsto_nhds_lem_301 : Tendsto (fun i => (S.lam i : ℝ) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have aux_sym_5952 := R.aux_sym_5952.mono_left R.hU
  refine squeeze_zero' ?_ ?_ ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 19 / 20)).comp aux_sym_5952)
  · filter_upwards [aux_sym_5952.eventually_gt_atTop 0] with i hi
    positivity
  · filter_upwards [R.hU S.aux_sym_1290, aux_sym_5952.eventually_gt_atTop 0] with i hl hi
    rw [Function.comp_apply, div_le_iff₀ hi, ← Real.rpow_add_one hi.ne']
    exact hl.trans_eq (by norm_num)

variable {S} {ρ : ℕ → ℕ} {c : ℝ}

theorem tendsto_nhds_exists_of_eventually_lem_2 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ q, Tendsto (fun i => (ρ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 q) := by
  have hs : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) / S.lam i ∈ Set.Icc 0 c := by
    filter_upwards [h, aux_sym_9855 S] with i hi hl
    exact ⟨by positivity, (div_le_iff₀ hl).2 hi⟩
  obtain ⟨q, -, hq⟩ := isCompact_Icc.ultrafilter_le_nhds
    (R.U.map fun i => (ρ i : ℝ) / S.lam i) (le_principal_iff.2 (Filter.mem_map.2 hs))
  exact ⟨q, hq⟩

theorem tendsto_nhds_of_eventually_lem_2 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => Real.log (ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have aux_sym_5952 := (R.aux_sym_5952.mono_left R.hU).eventually_gt_atTop 0
  refine squeeze_zero' ?_ ?_ (by simpa using (tendsto_nhds_lem_301 S).const_mul c)
  · filter_upwards [aux_sym_5952] with i hi
    exact div_nonneg (Real.log_natCast_nonneg _) hi.le
  · filter_upwards [h, aux_sym_5952] with i hi hJi
    rw [mul_div_assoc']
    gcongr
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans hi

theorem tendsto_nhds_of_eventually_lem_5 (C : ℝ) (k H : ℕ) (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => logDef_7 C k (ρ i) H / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
  have aux_sym_5952 := R.aux_sym_5952.mono_left R.hU
  obtain ⟨q, hq⟩ := tendsto_nhds_exists_of_eventually_lem_2 h
  have h₁ : Tendsto (fun i => Real.log (2 * H) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp aux_sym_5952).const_mul (Real.log (2 * H))
  have h₂ : Tendsto (fun i => Real.log (2 * k * ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have h' : ∀ᶠ i in (R.U : Filter ℕ), ((2 * k * ρ i : ℕ) : ℝ) ≤ 2 * k * c * S.lam i :=
      h.mono fun i hi => by
        push_cast
        rw [mul_assoc _ c]
        gcongr
    simpa using tendsto_nhds_of_eventually_lem_2 h'
  have lim := ((hq.pow 2).const_mul (C * k ^ 3)).mul h₁ |>.add (((hq.pow 2).const_mul (C * k ^ 2)).mul h₂)
  rw [mul_zero, mul_zero, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [aux_sym_9855 S, aux_sym_5952.eventually_gt_atTop 0] with i hl hi
  unfold logDef_7
  field_simp

theorem aux_le_lem_28 (S : AuxStruct10 R) (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [(S.aux_sym_9372.mono_left R.hU).eventually_ge_atTop 1] with i hi
  have h₁ : (1 : ℝ) ≤ S.lam i := by exact_mod_cast hi
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  linarith

end aux_sym_4249.AuxNs1028.AuxNs4958
