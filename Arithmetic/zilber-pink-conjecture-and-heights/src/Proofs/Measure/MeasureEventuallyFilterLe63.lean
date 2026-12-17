module
public import Proofs.Measure.MeasureTendstoNhdsLe11
import Proofs.Measure.MeasureEventuallyFilter38

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)

private theorem eventually_filter_le_lem_121 {u : ℕ → ℕ} (h : (aux_sym_360.inf u).AuxNs149 R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < (aux_sym_360.inf u).depth R := h.2.2 u rfl
  have lim := (h.2.1.tendsto_filter_lem_8).1
  have h_step_14484 := R.aux_sym_5952.mono_left R.hU
  refine ⟨2 / (aux_sym_360.inf u).depth R, ?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds (half_lt_self pos)), R.hU S.aux_sym_1290,
    h_step_14484.eventually_ge_atTop 1] with i aux_sym_5417 aux_sym_6910 aux_sym_5952
  have h_step_35628 : (0 : ℝ) < R.J i := by linarith
  have aux_sym_7269 : (aux_sym_360.inf u).depth R / 2 * R.J i < Real.log (u i) := (lt_div_iff₀ h_step_35628).1 aux_sym_5417
  have sq : (S.lam i : ℝ) ^ 2 ≤ R.J i := by
    calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by gcongr
      _ = R.J i ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_35628.le]
        norm_num
      _ ≤ R.J i ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_5952 (by norm_num)
      _ = R.J i := Real.rpow_one _
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  nlinarith

private theorem aux_nonempty_lem_28 : Nonempty (S.d.AuxNs1547 R.U (fun i => 2 ^ S.lam i ^ 2) S.lam) := by
  refine S.d.nonempty_of_tendsto_eventually_lem R.U R.hU _ S.lam (S.aux_sym_9372.mono_left R.hU)
    ⟨1 / Real.log 2, .of_forall fun i => ?_⟩
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_pow]
  field_simp
  rfl

theorem aux_exists_lem_110 (u : ℕ → ℕ) : ∃ v : S.AuxNs3926, (aux_sym_360.inf u).AuxNs149 R → v.AuxNs263 ∧ TendstoEventuallyNhdsStruct u v := by
  by_cases h : (aux_sym_360.inf u).AuxNs149 R
  · obtain ⟨c, hc⟩ := eventually_filter_le_lem_121 S h
    obtain ⟨P⟩ := S.d.nonempty_of_tendsto_eventually_lem R.U R.hU u S.lam (S.aux_sym_9372.mono_left R.hU) ⟨c, hc⟩
    obtain ⟨ι, hι, aux_sym_2728, val⟩ := aux_eq_lem_8598 P
    exact ⟨auxDef_5901 P ι, fun _ => ⟨aux_lem_15566 hι aux_sym_2728 val, aux_lem_15133 hι val⟩⟩
  · obtain ⟨P⟩ := aux_nonempty_lem_28 S
    exact ⟨auxDef_5901 P (aux_eq_lem_8598 P).choose, fun h' => absurd h' h⟩

end AuxStruct10

end aux_sym_4249.AuxNs1028
