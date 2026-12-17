import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs2197

lemma aux_sym_226 (c d : ℂ) (hc : c ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ENNReal.ofReal (‖c‖ ^ 2) * ∫⁻ x : ℂ, g (x * c + d) = ∫⁻ w, g w := by
  set f : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ c).restrictScalars ℝ with hf
  have aux_sym_6395 : LinearMap.det f = ‖c‖ ^ 2 := by
    rw [hf, LinearMap.det_restrictScalars, LinearMap.det_mulLeft, Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq]
  have hpos : (0 : ℝ) < ‖c‖ ^ 2 := by positivity
  have aux_sym_5060 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
    (f := f) (by rw [aux_sym_6395]; exact hpos.ne')
  have h1 : ∫⁻ x : ℂ, g (x * c + d) = ∫⁻ x : ℂ, (fun y => g (y + d)) (f x) := by
    refine lintegral_congr fun x => ?_
    simp [hf, mul_comm]
  have hm : Measurable (fun y => g (y + d)) := hg.comp (measurable_add_const d)
  rw [h1, ← lintegral_map hm (LinearMap.continuous_of_finiteDimensional f).measurable, aux_sym_5060,
    lintegral_smul_measure, lintegral_add_right_eq_self (fun y => g y) d, aux_sym_6395, smul_eq_mul,
    ← mul_assoc, abs_of_pos (inv_pos.2 hpos),
    ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

lemma aux_decl_300 (R : ℝ) (c d : ℂ) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in closedBall (0 : ℂ) R, g (x * c + d) * ENNReal.ofReal (‖c‖ ^ 2) ≤ ∫⁻ w, g w := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  calc ∫⁻ x in closedBall (0 : ℂ) R, g (x * c + d) * ENNReal.ofReal (‖c‖ ^ 2)
      ≤ ∫⁻ x, g (x * c + d) * ENNReal.ofReal (‖c‖ ^ 2) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ w, g w := by
        have hm : Measurable fun x => g (x * c + d) :=
          hg.comp ((measurable_id.mul_const c).add_const d)
        rw [lintegral_mul_const _ hm, mul_comm,
          aux_sym_226 c d hc g hg]

lemma aux_sym_110 (k : ℕ) (R : ℝ) (v : Fin (k + 1) → ℂ) (j : Fin (k + 1)) (g : ℂ → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ a, g (∑ i, a i * v i) * ENNReal.ofReal (‖v j‖ ^ 2)
        ∂Measure.pi (fun _ : Fin (k + 1) => (volume : Measure ℂ).restrict (closedBall 0 R)) ≤
      (volume (closedBall (0 : ℂ) R)) ^ k * ∫⁻ w, g w := by
  set ν : Measure ℂ := (volume : Measure ℂ).restrict (closedBall 0 R) with hν
  have : IsFiniteMeasure ν := by
    rw [hν]; exact isFiniteMeasure_restrict.2 (measure_closedBall_lt_top).ne
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℂ) j
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) j).symm e
  set F : AuxStruct22 (k + 1) → ℝ≥0∞ := fun a => g (∑ i, a i * v i) * ENNReal.ofReal (‖v j‖ ^ 2)
  have hF : Measurable F := by
    refine (hg.comp ?_).mul_const _
    exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _
  have hsum : ∀ (x : ℂ) (r : Fin k → ℂ), (∑ i, Fin.insertNth (α := fun _ => ℂ) j x r i * v i) =
      x * v j + ∑ i, r i * v (j.succAbove i) := by
    intro x r
    rw [Fin.sum_univ_succAbove _ j]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding F,
    lintegral_prod_symm (fun p => F (e.symm p)) (hF.comp e.symm.measurable).aemeasurable]
  calc ∫⁻ r, ∫⁻ x, F (e.symm (x, r)) ∂ν ∂Measure.pi (fun _ => ν)
      ≤ ∫⁻ _r, (∫⁻ w, g w) ∂Measure.pi (fun _ : Fin k => ν) := by
        refine lintegral_mono fun r => ?_
        have : ∀ x, F (e.symm (x, r)) = g (x * v j + ∑ i, r i * v (j.succAbove i)) *
            ENNReal.ofReal (‖v j‖ ^ 2) := by
          intro x
          simp only [F, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [← hsum x r]
          rfl
        simp_rw [this]
        exact aux_decl_300 R (v j) _ g hg
    _ = (volume (closedBall (0 : ℂ) R)) ^ k * ∫⁻ w, g w := by
        rw [lintegral_const, Measure.pi_univ, mul_comm]
        simp [hν, Finset.prod_const]

lemma measurable_of_nnreal_lem_15 (n : ℕ) (G : AuxStruct22 (n + 1) → ℝ≥0∞) (hG : Measurable G) :
    Measurable fun p : AuxStruct22 (n + 1) × AuxStruct22 n =>
      G (Fin.cons (p.1 0 + ∑ i, p.1 (Fin.succ i) * p.2 i) p.2) *
        ENNReal.ofReal (1 + aux_sym_1914 p.2) := by
  refine (hG.comp (Continuous.measurable ?_)).mul ?_
  · exact Continuous.finCons (by fun_prop) continuous_snd
  · refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    unfold aux_sym_1914
    fun_prop

lemma integral_complex_eq_of_measurable_lem (n : ℕ) (G : AuxStruct22 (n + 1) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z : AuxStruct22 n, ∫⁻ w : ℂ, G (Fin.cons w z) = ∫⁻ y, G y := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm e
  rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding G, Measure.volume_eq_prod,
    lintegral_prod_symm (fun p => G (e.symm p)) (hG.comp e.symm.measurable).aemeasurable]
  refine lintegral_congr fun z => lintegral_congr fun w => ?_
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [← Fin.insertNth_zero']
  rfl

lemma integral_complex_lt_of_measurable_lem (n : ℕ) (G : AuxStruct22 (n + 1) → ℝ≥0∞) (hG : Measurable G)
    (hfin : ∫⁻ z, G z < ⊤) (R : ℝ) :
    ∫⁻ a in univ.pi (fun _ : Fin (n + 1) => closedBall (0 : ℂ) R), ∫⁻ z : AuxStruct22 n,
      G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + aux_sym_1914 z) < ⊤ := by
  set ν : Measure ℂ := (volume : Measure ℂ).restrict (closedBall 0 R) with hν
  have : IsFiniteMeasure ν := by
    rw [hν]; exact isFiniteMeasure_restrict.2 (measure_closedBall_lt_top).ne
  have aux_sym_6589 : (volume : Measure (AuxStruct22 (n + 1))).restrict
      (univ.pi (fun _ : Fin (n + 1) => closedBall (0 : ℂ) R)) = Measure.pi (fun _ => ν) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  set C : ℝ≥0∞ := (volume (closedBall (0 : ℂ) R)) ^ n with hC
  have h_step_2179 : C ≠ ⊤ := (ENNReal.pow_lt_top measure_closedBall_lt_top).ne
  have h_step_32086 : ∀ z : AuxStruct22 n, Measurable fun w : ℂ => G (Fin.cons w z) := fun z =>
    hG.comp (Continuous.finCons continuous_id continuous_const).measurable
  have h_step_22721 := measurable_of_nnreal_lem_15 n G hG
  rw [aux_sym_6589, lintegral_lintegral_swap (f := fun (a : AuxStruct22 (n + 1)) (z : AuxStruct22 n) =>
    G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + aux_sym_1914 z))
    h_step_22721.aemeasurable]
  have aux_sym_2202 : ∀ z : AuxStruct22 n, ∫⁻ a, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) *
      ENNReal.ofReal (1 + aux_sym_1914 z) ∂Measure.pi (fun _ => ν) ≤
        (n + 1 : ℝ≥0∞) * (C * ∫⁻ w, G (Fin.cons w z)) := by
    intro z
    set v : Fin (n + 1) → ℂ := Fin.cons 1 z with h_step_46596
    have aux_sym_8385 : ∀ a : AuxStruct22 (n + 1), a 0 + ∑ i, a (Fin.succ i) * z i = ∑ i, a i * v i := by
      intro a
      rw [Fin.sum_univ_succ]
      simp [h_step_46596]
    have hw : ENNReal.ofReal (1 + aux_sym_1914 z) = ∑ j, ENNReal.ofReal (‖v j‖ ^ 2) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, Fin.sum_univ_succ]
      simp [h_step_46596, aux_sym_1914]
    have hrw : ∀ a : AuxStruct22 (n + 1), G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) *
        ENNReal.ofReal (1 + aux_sym_1914 z) =
          ∑ j, G (Fin.cons (∑ i, a i * v i) z) * ENNReal.ofReal (‖v j‖ ^ 2) := by
      intro a
      rw [aux_sym_8385, hw, Finset.mul_sum]
    simp_rw [hrw]
    have hm : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), Measurable fun a : AuxStruct22 (n + 1) =>
        G (Fin.cons (∑ i, a i * v i) z) * ENNReal.ofReal (‖v j‖ ^ 2) := fun j _ =>
      ((h_step_32086 z).comp (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).mul_const _)).mul_const _
    rw [lintegral_finsetSum _ hm]
    calc ∑ j, ∫⁻ a, G (Fin.cons (∑ i, a i * v i) z) * ENNReal.ofReal (‖v j‖ ^ 2)
          ∂Measure.pi (fun _ => ν)
        ≤ ∑ _j : Fin (n + 1), C * ∫⁻ w, G (Fin.cons w z) :=
          Finset.sum_le_sum fun j _ => aux_sym_110 n R v j _ (h_step_32086 z)
      _ = (n + 1 : ℝ≥0∞) * (C * ∫⁻ w, G (Fin.cons w z)) := by
          simp [Finset.sum_const]
  calc ∫⁻ z, ∫⁻ a, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) *
        ENNReal.ofReal (1 + aux_sym_1914 z) ∂Measure.pi (fun _ => ν)
      ≤ ∫⁻ z : AuxStruct22 n, (n + 1 : ℝ≥0∞) * (C * ∫⁻ w, G (Fin.cons w z)) := lintegral_mono aux_sym_2202
    _ = (n + 1 : ℝ≥0∞) * (C * ∫⁻ y, G y) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ h_step_2179,
          integral_complex_eq_of_measurable_lem n G hG]
    _ < ⊤ := ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top h_step_2179.lt_top hfin)

end AuxNs2197

theorem AuxNs2197 : measurableIntegralEnnrealDef := by
  intro n G hG hfin
  have h_step_6425 : Measurable fun a : AuxStruct22 (n + 1) => ∫⁻ z : AuxStruct22 n,
      G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + aux_sym_1914 z) :=
    (AuxNs2197.measurable_of_nnreal_lem_15 n G hG).lintegral_prod_right'
  have aux_sym_903 : ∀ R : ℕ, ∀ᵐ a : AuxStruct22 (n + 1),
      a ∈ univ.pi (fun _ : Fin (n + 1) => closedBall (0 : ℂ) R) →
        ∫⁻ z : AuxStruct22 n, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) *
          ENNReal.ofReal (1 + aux_sym_1914 z) < ⊤ := by
    intro R
    have hlt := AuxNs2197.integral_complex_lt_of_measurable_lem n G hG hfin R
    exact (ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_closedBall)).1
      (ae_lt_top h_step_6425 hlt.ne)
  filter_upwards [ae_all_iff.2 aux_sym_903] with a ha
  obtain ⟨R, hR⟩ := exists_nat_ge ‖a‖
  refine ha R ?_
  simp only [Set.mem_univ_pi, mem_closedBall, dist_zero_right]
  exact fun i => (norm_le_pi_norm a i).trans hR

end aux_sym_5167.aux_sym_7962.AuxNs20
