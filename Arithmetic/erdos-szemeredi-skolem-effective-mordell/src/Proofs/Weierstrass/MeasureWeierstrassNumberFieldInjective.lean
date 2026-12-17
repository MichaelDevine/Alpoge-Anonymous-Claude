import Proofs.Scheme.MeasureIntegralScheme3

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace AuxNs498

variable {K F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ}

theorem aux_injective_lem_218 :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F)
      (IsScalarTower.toAlgHom K K F)) := by
  have h : Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F)
      (IsScalarTower.toAlgHom K K F) = (Algebra.TensorProduct.rid K K F).toAlgHom := by
    ext a
    simp
  rw [h]
  exact (Algebra.TensorProduct.rid K K F).injective

theorem le_of_number_field_lem_19 [NumberField K] (m : AuxNs1953 K F g)
    (aux_sym_5417 : ∀ O : ValuationSubring F, InLogLatticeInternal O 1 (m.kaehlerAlgHomCoeffDef K F))
    (w : HeightOneSpectrum (𝓞 K)) : m.intermediateFieldNumberFieldIdealDef w ≤ 0 := by
  unfold AuxNs1953.intermediateFieldNumberFieldIdealDef
  refine iInf_le_of_le K ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le (Algebra.id K) ?_
  refine iInf_le_of_le F ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le (Algebra.id F) ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le w ?_
  refine iInf_le_of_le aux_injective_lem_218 ?_
  refine iInf_le_of_le ?_ ?_
  · simp
  refine iInf_le_of_le (fun c => by simp) ?_
  refine iSup_le fun O => iSup_le fun _ => iSup_le fun _ => ?_
  refine sInf_le_of_le (b := ((0 : ℝ) : EReal)) ⟨0, ⟨1, one_ne_zero, ?_, ?_⟩, rfl⟩ le_rfl
  · simpa using aux_sym_5417 O
  · simp [normalizedLogAbs_2, aux_sym_3788]

end AuxNs498

theorem AuxNs498 : numberFieldFinrankLogDef_70 := by
  intro K F _ _ _ _ g m V hV h_step_4221 aux_sym_5417
  have hfin : m.ennrealSumDef_2 ≤ 0 := by
    unfold AuxNs1953.ennrealSumDef_2
    have h0 : ∑' w : HeightOneSpectrum (𝓞 K), (m.intermediateFieldNumberFieldIdealDef w).toENNReal = 0 :=
      ENNReal.tsum_eq_zero.mpr fun w =>
        EReal.toENNReal_of_nonpos (AuxNs498.le_of_number_field_lem_19 m aux_sym_5417 w)
    rw [h0]
    simp
    exact EReal.coe_ennreal_nonneg _
  have h_step_12338 : ∀ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s) ≤
      ((Real.log V / 2 : ℝ) : EReal) := by
    intro s
    have h1 : ENNReal.log (m.integralRingHomAlgHomDef s) ≤ (Real.log V : EReal) := by
      rw [← ENNReal.log_ofReal_of_pos hV]
      exact ENNReal.log_le_log (h_step_4221 s)
    calc ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s)
        ≤ ((1 / 2 : ℝ) : EReal) * (Real.log V : EReal) :=
          mul_le_mul_of_nonneg_left h1 (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
      _ = ((Real.log V / 2 : ℝ) : EReal) := by
          rw [← EReal.coe_mul]
          congr 1
          ring
  have h_step_32388 : ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s) ≤
      ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := by
    calc ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s)
        ≤ ∑ _s : K →+* ℂ, ((Real.log V / 2 : ℝ) : EReal) :=
          Finset.sum_le_sum fun s _ => h_step_12338 s
      _ = ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := by
          rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, ← EReal.coe_nsmul,
            _root_.nsmul_eq_mul]
  unfold AuxNs1953.ringHomComplexLogDef
  rw [EReal.le_neg, ← EReal.coe_neg]
  calc m.ennrealSumDef_2 + ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s)
      ≤ 0 + ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := add_le_add hfin h_step_32388
    _ = ((-(finrank ℚ K * (-Real.log V / 2)) : ℝ) : EReal) := by
        rw [zero_add]
        congr 1
        ring

end aux_sym_5167.aux_sym_6953.aux_sym_8254
