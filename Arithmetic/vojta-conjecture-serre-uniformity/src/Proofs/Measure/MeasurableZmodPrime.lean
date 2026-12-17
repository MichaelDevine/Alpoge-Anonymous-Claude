module

public import Proofs.Measure.MeasurablePrimeDist
import Proofs.ZMod.ZmodPrimeNnreal13
import Proofs.General.Nnreal5
import Proofs.Measure.MeasurableZmodPrimeExists2
import Proofs.Measure.MeasurableMeasureIntegralEq7
import Proofs.Measure.MeasureZmodPrime45
import Proofs.Measure.MeasurableMeasureLinIndepNe
import all Proofs.Measure.MeasureIntegrableIntegral37

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs148
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {η l η' l' : ℝ} {j : ℕ} [W.IsDense]
  {G G' : aux_sym_6687 W j} {O : AuxNs5555 D η l G} {O' : AuxNs5555 D η' l' G'}

private theorem indicator_of_nnreal_lem (O : AuxNs5555 D η l G) (h : aux_sym_1256.aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • auxDef_6216 G E := by
  convert (O.aux_lem_468 h hG).smul h hG c using 1
  · simp
  · funext μ
    simp

private theorem aux_lem_369 (h' : aux_sym_1256.aux_sym_5591 p η' l') (sub : aux_sym_3054 η' l' ⊆ aux_sym_3054 η l) {μ : ℝ} (hμ : 1 ≤ μ) :
    aux_sym_18 η' l' μ ≤ (aux_sym_5292 η' l' • aux_sym_6937 η l) μ := by
  by_cases mem : μ ∈ aux_sym_3054 η l
  · have low : aux_sym_18 η' l' μ ≤ aux_sym_5292 η' l' := Real.toNNReal_mono ((min_le_left _ _).trans (by linarith))
    simpa [aux_sym_6937, mem] using low
  · exact (not_lt.1 fun pos => mem (sub ((h'.aux_lem_369 μ).2.1 pos))).trans zero_le

omit [Fact p.Prime] in
private theorem aux_le_lem_7757 (h : aux_sym_1256.aux_sym_5591 p η l) : l.toNNReal ≤ aux_sym_5292 η l :=
  Real.toNNReal_le_toNNReal (by rw [aux_sym_231]; nlinarith [h.aux_sym_5940, h.aux_sym_1247])

variable (h : aux_sym_1256.aux_sym_5591 p η l) (h' : aux_sym_1256.aux_sym_5591 p η' l') (hG : aux_sym_8606 D η l j G) (hG' : aux_sym_8606 D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem aux_lem_477 (O : AuxNs5555 D η l G) {q' : aux_sym_6687 W (j + 1)} (hq' : O'.Lift (aux_sym_5292 η' l') (aux_sym_18 η' l') q') :
    ∃ q, O.Lift (aux_sym_5292 η' l') (aux_sym_18 η' l') q ∧ Le q' q := by
  have hf := indicator_of_nnreal_lem O h hG l'.toNNReal
  have hf' := indicator_of_nnreal_lem O' h' hG' l'.toNNReal
  have hy := fun c => (O.of_nnreal_lem_43 h hG c).aux_sym_2841
  have hy' := fun c => (O'.of_nnreal_lem_43 h' hG' c).aux_sym_2841
  obtain ⟨q, hq, aux_sym_843⟩ := zmod_exists_of_measurable_indicator_lem_2 O h hG h' MeasurableSet.univ (Set.subset_univ _) hf
  have aux_sym_1246 : Le (auxDef_6216 G') (auxDef_6216 G) := aux_lem_32161 hG'.aux_sym_2841.eqv (hG'.aux_sym_10656 h') hG.aux_sym_2841.eqv le
  have aux_sym_5971 : Le (G'.up (j + 1)) (G.up (j + 1)) := AuxNs4037.aux_lem_32471 j.le_succ le
  have eqv := aux_lem_17251 hf.aux_sym_2841.eqv (hy l'.toNNReal).eqv
  refine ⟨q, hq, aux_lem_2190 (s := (6 : ZMod p)) hq'.aux_sym_2841 (hy' (aux_sym_5292 η' l')) hq.aux_sym_2841.eqv (hy (aux_sym_5292 η' l')) ?_⟩
  exact aux_lem_20811 (θ := aux_sym_153 η' l') (C := aux_sym_1150 p) (s := (6 : ZMod p)) (aux_lem_17251 hf'.aux_sym_2841.eqv (hy' l'.toNNReal).eqv) eqv
    (fun E E' hE => hf'.of_zmod_lem_119 h' hG' hE.aux_decl_90 _ hE.aux_lem_150 _ (fun v _ => (eqv v).aux_sym_35 hE.snd) _)
    (fun E => aux_lem_1544 hq'.aux_sym_2841 (hy' _) _) (fun E => aux_lem_1544 hq.aux_sym_2841 (hy _) _)
    (fun E hE => AuxNs4037.zmod_of_measurable_indicator_lem h' hG' hq' MeasurableSet.univ (Set.subset_univ _) hf' hE) (fun E hE => aux_sym_843 _ _ hE)
    (aux_lem_19460 hf'.aux_sym_2841 (hy' _) hf.aux_sym_2841.eqv (hy _).eqv (aux_sym_1246.smul _) (aux_sym_5971.smul _))

theorem aux_lem_27545 (sub : aux_sym_3054 η' l' ⊆ aux_sym_3054 η l) {G₁ aux_sym_3778 q q' : aux_sym_6687 W (j + 1)} (hG₁ : aux_sym_8606 D η l (j + 1) G₁)
    (step : auxDef_6286 D η l G G₁ q) (aux_sym_10834 : auxDef_6286 D η' l' G' aux_sym_3778 q') : Le aux_sym_3778 G₁ := by
  obtain ⟨O, lift, -⟩ := step
  obtain ⟨O', -, hq', aux_sym_3679⟩ := aux_sym_10834
  obtain ⟨q'', hq'', le₁⟩ := aux_lem_477 h h' hG hG' le O hq'
  have aux_sym_7269 := lift.smul h hG (aux_sym_5292 η' l')
  have le₂ : Le q' fun E => aux_sym_5292 η' l' • G₁ E := le₁.trans hq'.aux_sym_2841.eqv hq''.aux_sym_2841 aux_sym_7269.aux_sym_2841.eqv
    (hq''.mono h hG aux_sym_7269 (mul_one _).ge fun μ hμ => aux_lem_369 h' sub hμ.1)
  have h_step_29018 : ∀ ρ : ℝ≥0, 1 ≤ ρ → Le (aux_decl_243 W l'.toNNReal fun E => ρ • q' E) fun E => l'.toNNReal • G₁ E :=
    fun ρ hρ => by
      have top : ∀ E, AuxNs2909 E → aux_decl_243 W l'.toNNReal (fun E => (ρ * aux_sym_5292 η' l') • G₁ E) E = l'.toNNReal • G₁ E :=
        fun E hE => hG₁.eq_of_zmod_nnreal_lem_72 h ((aux_le_lem_7757 h').trans (le_mul_of_one_le_left' hρ)) hE
      have aux_sym_2841 := of_nnreal_lem_113 hG₁.aux_sym_2841 (ρ * aux_sym_5292 η' l')
      refine aux_lem_3014 (of_nnreal_lem_37 (of_nnreal_lem_113 hq'.aux_sym_2841 ρ) aux_sym_2841 _ (O'.of_nnreal_lem_220 h' hG' hq' hρ).aux_sym_2841
        ⟨of_nnreal_lem_163 aux_sym_2841.eqv _, fun E hE => top E hE ▸ (hG₁.aux_sym_2841.aux_sym_3123 E hE).smul _⟩ ?_) top
      simpa only [mul_smul] using le₂.smul ρ
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  refine of_nnreal_lem_122 (Real.toNNReal_pos.2 (by linarith [h'.aux_sym_1247] : 0 < l')).ne'
    (of_tendsto_nhds_lem (fun n => h_step_29018 _ (one_le n)) fun E hE => ?_)
  have lim : Tendsto (fun n : ℕ => l' ^ 2 / ((n + 1 : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l' ^ 2)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => Real.le_sqrt_of_sq_le (aux_sym_3679 _ (one_le n) E hE)) ?_)
  simpa using lim.sqrt

end aux_sym_4249.AuxNs4096.AuxNs148
