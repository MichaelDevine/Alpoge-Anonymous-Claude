module

public import Proofs.Measure.MeasureZmodPrime167

import Proofs.Measure.MeasurableMeasureIntegrableLt10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}
  [W.IsDense]

theorem AuxNs5555.of_nnreal_lem_220 (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
    {q : aux_sym_6687 W (j + 1)} (hq : O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • aux_sym_18 η l)
      (aux_decl_243 W l.toNNReal fun E => ρ • q E) := by
  have hl : (0 : ℝ) < l := by linarith [h.aux_decl_269]
  have hR : l ≤ (aux_sym_5292 η l : ℝ) := by
    rw [aux_sym_5292, Real.coe_toNNReal _ (by unfold aux_sym_231; nlinarith [h.aux_sym_5940, h.aux_decl_269])]; unfold aux_sym_231
    nlinarith [h.aux_sym_5940, h.aux_decl_269]
  refine AuxNs1266.aux_lem_9318 h hG (hq.smul h hG ρ) (by simpa using hl) ?_ (fun μ => ?_)
    (fun μ hμ => ?_)
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith [(aux_sym_5292 η l).2, (show (1 : ℝ) ≤ ρ from hρ)]
  · rw [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (by rw [← NNReal.coe_le_coe]; nlinarith [(h.aux_lem_369 μ).1, h.aux_sym_2271, h.aux_sym_5940]) bot_le
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.aux_lem_369 μ).2.1 e)),
      smul_eq_mul, mul_zero]

theorem AuxNs5555.dist_nnreal_le_lem_2 (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
    {q : aux_sym_6687 W (j + 1)} (hq : O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q) :
    ∃ G', O.Lift 1 (aux_sym_6937 η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, AuxNs2909 L →
      dist (aux_decl_243 W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.aux_decl_269]
  set φ : ℕ → ℝ → ℝ≥0 := fun n => (fun _ => l.toNNReal) ⊓ ((n : ℝ≥0) + 1) • aux_sym_18 η l
  have lim : ∀ n : ℕ, O.Lift 1 (l.toNNReal⁻¹ • φ n)
      fun E => l.toNNReal⁻¹ • aux_decl_243 W l.toNNReal (fun E => ((n : ℝ≥0) + 1) • q E) E := fun n => by
    have := (O.of_nnreal_lem_220 h hG hq (ρ := (n : ℝ≥0) + 1) (by simp)).smul h hG l.toNNReal⁻¹
    rwa [inv_mul_cancel₀ (by simpa using hl)] at this
  have e : Tendsto (fun n : ℕ => ∫ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - aux_sym_6937 η l μ) ^ 2 ∂measureEnnrealDef p)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have eq : ∀ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - aux_sym_6937 η l μ) ^ 2 =
        l⁻¹ ^ 2 * ((φ n μ : ℝ) - (l.toNNReal • aux_sym_6937 η l) μ) ^ 2 := fun μ => by
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv,
        Real.coe_toNNReal _ hl.le]; field_simp
    simp only [eq, integral_const_mul]
    calc _ ≤ l⁻¹ ^ 2 * (l ^ 2 / (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ)) :=
          mul_le_mul_of_nonneg_left (AuxNs1266.integral_le_of_nnreal_lem_2 h (by simp)) (by positivity)
      _ = 1 / ((n : ℝ) + 1) := by push_cast; field_simp
  obtain ⟨G', hG'⟩ := exists_of_integral_tendsto_lem h hG lim (aux_sym_9561 η l) e
  exact ⟨G', hG', fun ρ hρ L hL => (AuxNs1266.integral_dist_eq_lem h hG (O.of_nnreal_lem_220 h hG hq hρ)
    (x' := fun E => l.toNNReal • G' E) (by simpa using hG'.smul h hG l.toNNReal) hL).le.trans
    (AuxNs1266.integral_le_of_nnreal_lem_2 h hρ)⟩

theorem AuxNs5555.Lift.aux_decl_173 {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
    {G' : aux_sym_6687 W (j + 1)} (hG' : O.Lift 1 (aux_sym_6937 η l) G') : aux_sym_8606 D η l (j + 1) G' := by
  refine ⟨hG'.aux_sym_2841, fun β E hE => hG'.aux_sym_303 h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl,
    fun E hE => ?_, fun E hE => ?_, ?_⟩
  · have e : aux_sym_92 D η l j 1 (aux_sym_6937 η l) E = aux_sym_8376 D η l (j + 1) E := by
      refine aux_eq_lem_11186 fun i hi => congrArg (D.aux_sym_2265 · _) ?_
      have := Finset.mem_range.1 hi
      funext μ
      rw [AuxNs1266.lt_of_nnreal_lem_18 (γ := aux_sym_6937 η l) (fun μ hμ => Set.indicator_of_notMem hμ _)]
      split_ifs <;> first | omega | rfl | simp
    exact e ▸ hG'.aux_sym_3679 E hE
  · rw [hG'.aux_sym_127 h hG hE, h.integral_eq_lem_21.1]; push_cast; ring
  · exact hG.aux_lem_17071 h hG'.aux_sym_2841 (by simpa using hG'.le)
      (by simpa using (of_nnreal_lem_43 h hG O 1).mono h hG hG' le_rfl fun _ _ => bot_le)
      (hG'.mono h hG (aux_lem_468 O h hG) le_rfl fun μ _ => Set.indicator_le (fun _ _ => le_rfl) μ)

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
