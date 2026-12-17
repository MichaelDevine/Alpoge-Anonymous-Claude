module

public import Proofs.Measure.MeasureTendstoNhdsEq
import Proofs.Measure.MeasureTendstoEventually15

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
  have pos : 0 < R.aux_decl_53 fun i => Real.log (u i) := h.2.2 u rfl
  refine ⟨2 / R.aux_decl_53 fun i => Real.log (u i), ?_⟩
  filter_upwards [S.eventually_filter_le_lem_55, (AuxNs6363.AuxNs408.tendsto_filter_lem_8 h.2.1).1.eventually_const_lt (half_lt_self pos),
    AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5417 aux_sym_5952
  refine (hi.1.trans hi.2).trans ?_
  rw [lt_div_iff₀ aux_sym_5952] at aux_sym_5417
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  simp only [aux_sym_360.u] at aux_sym_5417
  linarith

theorem aux_exists_lem_110 (u : ℕ → ℕ) : ∃ v : S.AuxNs3926, (aux_sym_360.inf u).AuxNs149 R → v.AuxNs263 ∧ TendstoEventuallyNhdsStruct u v := by
  by_cases h : (aux_sym_360.inf u).AuxNs149 R
  · obtain ⟨P⟩ := S.d.nonempty_of_tendsto_eventually_lem R.U R.hU u S.lam (S.aux_sym_9372.mono_left R.hU) (S.eventually_filter_le_lem_121 h)
    obtain ⟨ι, hι, aux_sym_2728, val⟩ := aux_eq_lem_8598 P
    exact ⟨auxDef_5901 P ι, fun _ => ⟨aux_lem_15566 hι aux_sym_2728 val, aux_lem_15133 hι val⟩⟩
  · let : AuxNs355 PUnit := { fld_1023 := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul aux_sym_7646 PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, aux_sym_5047 := fun _ _ => 0 }, fun h' => absurd h' h⟩
end AuxStruct10

end aux_sym_4249.AuxNs1028
