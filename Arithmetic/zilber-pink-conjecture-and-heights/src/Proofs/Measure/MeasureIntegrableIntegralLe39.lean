module
public import Proofs.Matrix.MatrixIdealRingHomDefs
import Proofs.Ideal.IdealRingHomEnnrealEq
import Proofs.Ideal.IdealRingHomDistEq
import Proofs.Matrix.MatrixIdealRingHomEq2
import Proofs.Measure.MeasureIntegralFilterExists2
import Proofs.Measure.MeasureMatrixTendsto15
import Proofs.Measure.MeasurableMeasureIntegrableEq39
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Measure.MeasureIntegrableIntegralLe42

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs281
open aux_sym_4249 aux_sym_10020
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}

theorem aux_le_lem_6858 (Z : aux_sym_5890 B ι R) {y z : M.F} (hy : (Set.range y.step).Finite)
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.aux_sym_195.b y (B.aux_sym_195.aux_sym_344 z) ≤ aux_sym_6129 (Z.auxDef_6224 y) (Z.auxDef_6224 z).aux_sym_2728 := by
  have aux_sym_1930 : B.aux_sym_195.aux_sym_10069 (B.aux_sym_195.aux_sym_344 z) = 0 := (B.aux_sym_195.dist_nnreal_eq_zero_lem z z).2.1
  rw [B.aux_sym_195.integral_eq_lem_105 y hy _ aux_sym_1930]
  obtain ⟨aux_sym_7579, h_step_12408⟩ := aux_sym_6440.nnreal_exists_lem_5 hy
  have hR : (0 : ℝ) ≤ aux_sym_7579 := aux_sym_7579.2
  have aux_sym_9763 : Z.red (⊥ : M.Sub Unit) = ⊥ := Z.aux_eq_lem_6033
  have aux_sym_8976 : (Z.auxDef_6224 y).step (-(aux_sym_7579 : ℝ)) = ⊤ := by
    rw [Z.aux_sym_4084, h_step_12408.low _ le_rfl, Z.aux_sym_8649]
  have h_step_30432 : ∀ a > (aux_sym_7579 : ℝ), (Z.auxDef_6224 y).step a = ⊥ := fun a ha => by
    rw [Z.aux_sym_4084, h_step_12408.high a ha, aux_sym_9763]
  have h_step_37784 : aux_sym_127 (R.Sub Unit) = 1 := Z.fld_2877
  rw [aux_sym_6440.integral_eq_lem_85 hR aux_sym_8976 h_step_30432, aux_sym_6440.aux_eq_zero_lem_991 h_step_37784, mul_zero, zero_add]
  have hbot : B.aux_sym_195.T.aux_sym_6907 (B.aux_sym_195.aux_sym_2528 (⊥ : M.Sub Unit)) (B.aux_sym_195.aux_sym_344 z).pt.1 = 0 := by
    rw [B.aux_sym_195.aux_eq_lem_7196]; exact aux_sym_223.aux_eq_zero_lem_1671 (B.aux_sym_195.aux_sym_344 z).pt.2
  have htop : B.aux_sym_195.T.aux_sym_6907 (B.aux_sym_195.aux_sym_2528 (⊤ : M.Sub Unit)) (B.aux_sym_195.aux_sym_344 z).pt.1 = 0 := by
    rw [B.aux_sym_195.aux_eq_lem_9487, aux_sym_223.AuxNs2376.aux_eq_lem_6685 (B.aux_sym_195.aux_sym_344 z).pt.2]; exact aux_sym_1930
  have aux_sym_6647 : ∀ a ∉ Set.Ioc (-(aux_sym_7579 : ℝ)) aux_sym_7579,
      B.aux_sym_195.T.aux_sym_6907 (B.aux_sym_195.aux_sym_2528 (y.step a)) (B.aux_sym_195.aux_sym_344 z).pt.1 = 0 := by
    intro a ha
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with ha | ha
    · rw [h_step_12408.low a ha]; exact htop
    · rw [h_step_12408.high a ha]; exact hbot
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero aux_sym_6647,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hfi : MeasureTheory.Integrable fun a => B.aux_sym_195.T.aux_sym_6907 (B.aux_sym_195.aux_sym_2528 (y.step a)) (B.aux_sym_195.aux_sym_344 z).pt.1 :=
    aux_sym_6440.integrable_lem_55 hy (fun S => B.aux_sym_195.T.aux_sym_6907 (B.aux_sym_195.aux_sym_2528 S) (B.aux_sym_195.aux_sym_344 z).pt.1) hbot htop
  refine intervalIntegral.integral_mono_on (by linarith) hfi.intervalIntegrable
    (aux_sym_6440.measure_lem_19 (Z.auxDef_6224 y) _ _ _) (fun a _ => ?_)
  rw [Z.aux_sym_4084]
  exact aux_le_lem_10400 Z _ hz hzi

theorem aux_le_lem_10465 (Z : aux_sym_5890 B ι R) (y : M.F) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.aux_sym_195.b y (B.aux_sym_195.aux_sym_344 z) ≤ aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z).aux_sym_2728 := by
  have aux_sym_1930 : B.aux_sym_195.aux_sym_10069 (B.aux_sym_195.aux_sym_344 z) = 0 := (B.aux_sym_195.dist_nnreal_eq_zero_lem z z).2.1
  have hm : aux_sym_127 (M.Sub Unit) = 1 := B.aux_sym_1852
  have h_step_37784 : aux_sym_127 (R.Sub Unit) = 1 := Z.fld_2877
  have hf : Continuous fun y : M.F => B.aux_sym_195.b y (B.aux_sym_195.aux_sym_344 z) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (dist (B.aux_sym_195.aux_sym_344 z) AuxNs423.o))
      fun y y' => ?_).continuous
    have h4 := (B.aux_sym_195.dist_nnreal_eq_zero_lem y y').2.2.2.2 _ AuxNs423.o aux_sym_1930 B.aux_sym_195.aux_eq_zero_lem_1065
    rw [B.aux_sym_195.aux_eq_zero_lem_492, B.aux_sym_195.aux_eq_zero_lem_492, sub_zero, sub_zero] at h4
    rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (aux_sym_6440.dist_le_lem_184 hm y y') dist_nonneg)
  have hg : Continuous fun y : M.F => aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z).aux_sym_2728 := by
    have hc : Continuous fun y : M.F => (Z.auxDef_6224 y).aux_sym_2728 :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (aux_sym_6440.dist_le_lem_184 h_step_37784 _ _).trans (Z.dist_le_lem_162 y y')).continuous
    unfold aux_sym_10020.aux_sym_6129 aux_sym_10020.aux_sym_2804
    fun_prop
  have aux_sym_446 : IsClosed {y : M.F | B.aux_sym_195.b y (B.aux_sym_195.aux_sym_344 z) ≤ aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z).aux_sym_2728} :=
    isClosed_le hf hg
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | B.aux_sym_195.b y (B.aux_sym_195.aux_sym_344 z) ≤ aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z).aux_sym_2728} := by
    intro y hy
    have e : aux_sym_6129 (Z.auxDef_6224 y).aux_sym_2728 (Z.auxDef_6224 z).aux_sym_2728 = aux_sym_6129 (Z.auxDef_6224 y) (Z.auxDef_6224 z).aux_sym_2728 := by
      rw [aux_sym_6440.aux_eq_lem_6867 h_step_37784]
      have := aux_sym_6440.aux_eq_lem_12527 (Z.auxDef_6224 y) (Z.auxDef_6224 z) (-(Z.auxDef_6224 z).aux_sym_181)
      change _ = aux_sym_6129 (Z.auxDef_6224 y) ((Z.auxDef_6224 z).aux_sym_366 (-(Z.auxDef_6224 z).aux_sym_181))
      rw [this]; ring
    simp only [Set.mem_ofPred_eq, e]
    exact aux_le_lem_6858 Z hy hz hzi
  have hd : closure {y : M.F | (Set.range y.step).Finite} = Set.univ := aux_sym_6440.aux_lem_17952.closure_eq
  exact aux_sym_446.closure_subset_iff.2 hsub (hd ▸ Set.mem_univ y)

end aux_sym_9833.Field.AuxNs281
