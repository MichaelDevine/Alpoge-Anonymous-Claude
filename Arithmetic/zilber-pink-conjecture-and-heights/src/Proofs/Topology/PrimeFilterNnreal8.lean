module

public import Proofs.Measure.MeasurablePrimeDist3
import Proofs.ZMod.ZmodPrimeNnreal51
import Proofs.General.Nnreal48
import Proofs.Measure.MeasurableMatrixZmodEq2
import Proofs.Measure.MeasurableMeasureIntegrable157
import Proofs.Measure.MeasureZmodPrime152
import Proofs.Measure.MeasurableMeasureLinIndepNe4
import all Proofs.Measure.MeasureIntegrableIntegral113

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs148
open _root_.aux_sym_4249
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {η l η' l' : ℝ} {j : ℕ}
  [W.IsDense] {G G' : aux_sym_6687 W j} {O : AuxNs5555 D η l G} {O' : AuxNs5555 D η' l' G'}

private theorem indicator_of_nnreal_lem (O : AuxNs5555 D η l G) (h : aux_sym_1256.aux_sym_5591 p η l)
    (hG : aux_sym_8606 D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • auxDef_6216 G E := by
  simpa [Pi.smul_def] using (O.aux_lem_468 h hG).smul h hG c

private theorem aux_lem_369 (h' : aux_sym_1256.aux_sym_5591 p η' l') (sub : aux_sym_3054 η' l' ⊆ aux_sym_3054 η l) {μ : ℝ}
    (hμ : 1 ≤ μ) : aux_sym_18 η' l' μ ≤ (aux_sym_5292 η' l' • aux_sym_6937 η l) μ := by
  by_cases hA : μ ∈ aux_sym_3054 η l
  · simp only [Pi.smul_apply, aux_sym_6937, Set.indicator_of_mem hA, Pi.one_apply, smul_eq_mul, mul_one]
    exact Real.toNNReal_le_toNNReal ((min_le_left _ _).trans (by linarith))
  · simp [nonpos_iff_eq_zero.1 (not_lt.1 fun e => hA (sub ((h'.aux_lem_369 μ).2.1 e)))]

omit [Fact p.Prime] in
private theorem aux_le_lem_7757 (h : aux_sym_1256.aux_sym_5591 p η l) : l.toNNReal ≤ aux_sym_5292 η l :=
  Real.toNNReal_le_toNNReal (by rw [aux_sym_231]; nlinarith [h.aux_sym_5940, h.aux_decl_269])

variable (h : aux_sym_1256.aux_sym_5591 p η l) (h' : aux_sym_1256.aux_sym_5591 p η' l') (hG : aux_sym_8606 D η l j G)
  (hG' : aux_sym_8606 D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem aux_lem_477 (O : AuxNs5555 D η l G) {q' : aux_sym_6687 W (j + 1)}
    (hq' : O'.Lift (aux_sym_5292 η' l') (aux_sym_18 η' l') q') : ∃ q, O.Lift (aux_sym_5292 η' l') (aux_sym_18 η' l') q ∧ Le q' q := by
  set c := l'.toNNReal
  have hx := indicator_of_nnreal_lem O h hG c
  have hx' := indicator_of_nnreal_lem O' h' hG' c
  have y := (O.of_nnreal_lem_43 h hG c).aux_sym_2841
  have y' := (O'.of_nnreal_lem_43 h' hG' c).aux_sym_2841
  have r := (O.of_nnreal_lem_43 h hG (aux_sym_5292 η' l')).aux_sym_2841
  have r' := (O'.of_nnreal_lem_43 h' hG' (aux_sym_5292 η' l')).aux_sym_2841
  obtain ⟨q, hq, aux_sym_2906⟩ := zmod_exists_of_measurable_indicator_lem_2 O h hG h' .univ (Set.subset_univ _) hx
  refine ⟨q, hq, aux_lem_2190 hq'.aux_sym_2841 r' hq.aux_sym_2841.eqv r (aux_lem_20811
    (fun v => aux_lem_17251 hx'.aux_sym_2841.eqv y'.eqv v) (fun v => aux_lem_17251 hx.aux_sym_2841.eqv y.eqv v)
    (fun E E' hE => ?_) (fun E => aux_lem_1544 hq'.aux_sym_2841 r' _) (fun E => aux_lem_1544 hq.aux_sym_2841 r _)
    (fun E => AuxNs4037.zmod_of_measurable_indicator_lem h' hG' hq' .univ (Set.subset_univ _) hx'
      (E₁ := fun ω => (E ω).1))
    (fun E => aux_sym_2906 (fun ω => (E ω).1) (fun ω => (E ω).2)) fun v => aux_lem_19460 hx'.aux_sym_2841 y' hx.aux_sym_2841.eqv
      y.eqv ((aux_lem_32161 hG'.aux_sym_2841.eqv (hG'.aux_sym_10656 h') hG.aux_sym_2841.eqv le).smul c)
      ((AuxNs4037.aux_lem_32471 j.le_succ le).smul c) v)⟩
  exact hx'.of_zmod_lem_119 h' hG' (E₁ := fun ω => (E ω).1) hE.aux_decl_90 _ hE.aux_lem_150 _
    (fun v _ => (aux_lem_17251 hx.aux_sym_2841.eqv y.eqv v).aux_sym_35 hE.snd) _

theorem aux_lem_27545 (sub : aux_sym_3054 η' l' ⊆ aux_sym_3054 η l) {G₁ aux_sym_3778 q q' : aux_sym_6687 W (j + 1)}
    (hG₁ : aux_sym_8606 D η l (j + 1) G₁) (step : auxDef_6286 D η l G G₁ q) (aux_sym_10834 : auxDef_6286 D η' l' G' aux_sym_3778 q') :
    Le aux_sym_3778 G₁ := by
  obtain ⟨O, h_step_16513, -, -⟩ := step
  obtain ⟨O', -, hq', h_step_39170⟩ := aux_sym_10834
  set c := l'.toNNReal
  have hl : 0 < l' := by linarith [h'.aux_decl_269]
  obtain ⟨q₂, hq₂, le₂⟩ := aux_lem_477 h h' hG hG' le O hq'
  have top := h_step_16513.smul h hG (aux_sym_5292 η' l')
  have below : Le q' fun E => aux_sym_5292 η' l' • G₁ E := le₂.trans hq'.aux_sym_2841.eqv hq₂.aux_sym_2841 top.aux_sym_2841.eqv
    (hq₂.mono h hG top (mul_one _).ge fun μ hμ => aux_lem_369 h' sub hμ.1)
  set ρ : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1) ^ 2
  have one_le : ∀ n, 1 ≤ ρ n := fun n => one_le_pow₀ le_add_self
  have aux_sym_805 : ∀ n, Le (aux_decl_243 W c fun E => ρ n • q' E) fun E => c • G₁ E := fun n => by
    have hy := of_nnreal_lem_113 hG₁.aux_sym_2841 (ρ n * aux_sym_5292 η' l')
    have hc : c ≤ ρ n * aux_sym_5292 η' l' := (aux_le_lem_7757 h').trans (le_mul_of_one_le_left' (one_le n))
    have eq := fun E (hE : AuxNs2909 E) => hG₁.eq_of_zmod_nnreal_lem_72 h hc hE
    refine aux_lem_3014 (of_nnreal_lem_37 (of_nnreal_lem_113 hq'.aux_sym_2841 _) hy c
      (O'.of_nnreal_lem_220 h' hG' hq' (one_le n)).aux_sym_2841
      ⟨of_nnreal_lem_163 hy.eqv c, fun E hE => (eq E hE).symm ▸ (of_nnreal_lem_113 hG₁.aux_sym_2841 c).aux_sym_3123 E hE⟩ ?_) eq
    simpa only [smul_smul] using below.smul (ρ n)
  refine of_nnreal_lem_122 (Real.toNNReal_pos.2 hl).ne' (of_tendsto_nhds_lem aux_sym_805 fun L hL => ?_)
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (g := fun n : ℕ => l' * (1 / ((n : ℝ) + 1))) (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul l'))
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
    ((h_step_39170 _ (one_le n) L hL).trans_eq ?_)
  push_cast [ρ]
  field_simp

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs148
