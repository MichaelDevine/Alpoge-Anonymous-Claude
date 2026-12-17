module

public import Proofs.Measure.MeasureZmodPrime38
import Proofs.Measure.MeasureIntegrableIntegralLt2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j} [W.IsDense]

theorem AuxNs5555.of_nnreal_lem_220 (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {q : aux_sym_6687 W (j + 1)}
    (hq : O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • aux_sym_18 η l) (aux_decl_243 W l.toNNReal fun E => ρ • q E) := by
  have hl : 0 < l := by linarith [h.aux_sym_1247]
  have le : l ≤ aux_sym_231 η l := by rw [aux_sym_231]; nlinarith [h.aux_sym_5940]
  refine AuxNs1266.aux_lem_9318 h hG (hq.smul h hG ρ) (Real.toNNReal_pos.2 hl).ne'
    ((Real.toNNReal_le_toNNReal le).trans (le_mul_of_one_le_left' hρ)) (fun μ => mul_le_mul_right ?_ ρ) fun μ hμ => ?_
  · exact (Real.le_toNNReal_iff_coe_le (hl.le.trans le)).2 (by nlinarith [(h.aux_lem_369 μ).1, h.aux_sym_2271])
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.aux_lem_369 μ).2.1 e)), smul_eq_mul, mul_zero]
theorem AuxNs5555.dist_nnreal_le_lem_2 (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {q : aux_sym_6687 W (j + 1)}
    (hq : O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q) : ∃ G', O.Lift 1 (aux_sym_6937 η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, AuxNs2909 L →
      dist (aux_decl_243 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : l.toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by linarith [h.aux_sym_1247])).ne'
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  obtain ⟨q', hq'⟩ := AuxNs5555.exists_of_integral_tendsto_lem h hG (fun n => O.of_nnreal_lem_220 h hG hq (one_le n)) ((aux_sym_9561 η l).smul l.toNNReal)
    (squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => AuxNs1266.integral_le_of_nnreal_lem_2 h (one_le n))
      (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l ^ 2)))
  have lift := hq'.smul h hG l.toNNReal⁻¹
  rw [inv_mul_cancel₀ hl, inv_smul_smul₀ hl] at lift
  refine ⟨_, lift, fun ρ hρ L hL => ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hl, one_smul, AuxNs1266.integral_dist_eq_lem h hG (O.of_nnreal_lem_220 h hG hq hρ) hq' hL]
  exact AuxNs1266.integral_le_of_nnreal_lem_2 h hρ
theorem AuxNs5555.Lift.aux_decl_173 {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {G' : aux_sym_6687 W (j + 1)}
    (hG' : O.Lift 1 (aux_sym_6937 η l) G') : aux_sym_8606 D η l (j + 1) G' := by
  refine ⟨hG'.aux_sym_2841, fun β E hE => hG'.aux_sym_303 h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl, fun E hE => ?_,
    fun E hE => ?_, hG.aux_lem_17071 h hG'.aux_sym_2841 (by simpa using hG'.le)
      ((O.aux_lem_27726 h hG).mono h hG hG' le_rfl fun _ _ => zero_le)
      (hG'.mono h hG (O.aux_lem_468 h hG) le_rfl fun μ _ => Set.indicator_le_self' (fun _ _ => zero_le_one) μ)⟩
  · convert hG'.aux_sym_3679 E hE using 1
    refine AuxNs1266.aux_eq_lem_11186 fun i hi => congrArg (D.aux_sym_2265 · _) (funext fun μ => ?_)
    rw [AuxNs1266.lt_of_nnreal_lem_18 (γ := aux_sym_6937 η l) fun μ hμ => Set.indicator_of_notMem hμ _, one_mul]
    split_ifs with h₁ h₂
    exacts [rfl, rfl, absurd (Finset.mem_range.1 hi) (by omega)]
  · rw [hG'.aux_sym_127 h hG hE, h.integral_eq_lem_21.1]
    push_cast
    ring

end aux_sym_4249.aux_sym_1256
