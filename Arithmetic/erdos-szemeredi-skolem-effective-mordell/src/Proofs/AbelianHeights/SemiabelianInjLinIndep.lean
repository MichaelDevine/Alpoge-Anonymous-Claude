import Proofs.SchemesCurves.SemiabelianMvpolyPolyFinrank

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace AbelianHeightsNs28

variable {K F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ}

theorem inj_prop_of_lin_indep_lem_8 :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F)
      (IsScalarTower.toAlgHom K K F)) := by
  have h : Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F)
      (IsScalarTower.toAlgHom K K F) = (Algebra.TensorProduct.rid K K F).toAlgHom := by
    ext a
    simp
  rw [h]
  exact (Algebra.TensorProduct.rid K K F).injective

theorem abelian_heights_le_of_prime_spectrum_lem [NumberField K] (m : AbelianHeightsNs168 K F g)
    (diff_on_diff_exists_lem_8 : ∀ O : ValuationSubring F, InLogLattice O 1 (m.primeSpectrumCoeffDef K F))
    (w : HeightOneSpectrum (𝓞 K)) : m.PrimeSpectrumInjPrimeSpectrumStruct w ≤ 0 := by
  unfold AbelianHeightsNs168.PrimeSpectrumInjPrimeSpectrumStruct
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
  refine iInf_le_of_le inj_prop_of_lin_indep_lem_8 ?_
  refine iInf_le_of_le ?_ ?_
  · simp
  refine iInf_le_of_le (fun c => by simp) ?_
  refine iSup_le fun O => iSup_le fun _ => iSup_le fun _ => ?_
  refine sInf_le_of_le (b := ((0 : ℝ) : EReal)) ⟨0, ⟨1, one_ne_zero, ?_, ?_⟩, rfl⟩ le_rfl
  · simpa using diff_on_diff_exists_lem_8 O
  · simp [normalizedLogAbs, placeOrder]

end AbelianHeightsNs28

theorem AbelianHeightsNs28 : FinrankLogStruct12 := by
  intro K F _ _ _ _ g m V hV h_mem_hyp_368 diff_on_diff_exists_lem_8
  have hfin : m.primeSpectrumSumDef ≤ 0 := by
    unfold AbelianHeightsNs168.primeSpectrumSumDef
    have h0 : ∑' w : HeightOneSpectrum (𝓞 K), (m.PrimeSpectrumInjPrimeSpectrumStruct w).toENNReal = 0 :=
      ENNReal.tsum_eq_zero.mpr fun w =>
        EReal.toENNReal_of_nonpos (AbelianHeightsNs28.abelian_heights_le_of_prime_spectrum_lem m diff_on_diff_exists_lem_8 w)
    rw [h0]
    simp
    exact EReal.coe_ennreal_nonneg _
  have h_abs_hyp_36 : ∀ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.IsCoeffNormSumEqPred s) ≤
      ((Real.log V / 2 : ℝ) : EReal) := by
    intro s
    have h1 : ENNReal.log (m.IsCoeffNormSumEqPred s) ≤ (Real.log V : EReal) := by
      rw [← ENNReal.log_ofReal_of_pos hV]
      exact ENNReal.log_le_log (h_mem_hyp_368 s)
    calc ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.IsCoeffNormSumEqPred s)
        ≤ ((1 / 2 : ℝ) : EReal) * (Real.log V : EReal) :=
          mul_le_mul_of_nonneg_left h1 (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
      _ = ((Real.log V / 2 : ℝ) : EReal) := by
          rw [← EReal.coe_mul]
          congr 1
          ring
  have h_sum_hyp_186 : ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.IsCoeffNormSumEqPred s) ≤
      ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := by
    calc ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.IsCoeffNormSumEqPred s)
        ≤ ∑ _s : K →+* ℂ, ((Real.log V / 2 : ℝ) : EReal) :=
          Finset.sum_le_sum fun s _ => h_abs_hyp_36 s
      _ = ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := by
          rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, ← EReal.coe_nsmul,
            _root_.nsmul_eq_mul]
  unfold AbelianHeightsNs168.mvpolyPolyIdealDef_80
  rw [EReal.le_neg, ← EReal.coe_neg]
  calc m.primeSpectrumSumDef + ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.IsCoeffNormSumEqPred s)
      ≤ 0 + ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := add_le_add hfin h_sum_hyp_186
    _ = ((-(finrank ℚ K * (-Real.log V / 2)) : ℝ) : EReal) := by
        rw [zero_add]
        congr 1
        ring

end Arithmetic2.AbelianHeights.Semiabelian
