module
public import Proofs.SchemesCurves.SchemesCurvesNs658PrimeSpectrumStruct18

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs658

open IsLocalRing TensorProduct

public theorem inj_eq_lem_176 : IsIdealSeparableEqPred := by
  intro V O F K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmax hsep
  have h_inj_hyp_158 : Function.Injective (algebraMap V K) := by
    rw [IsScalarTower.algebraMap_eq V F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective V F)
  have h_inj_hyp_318 : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have h_inj_hyp_282 : Function.Injective (algebraMap V O) := by
    intro a b h
    apply h_inj_hyp_158
    rw [IsScalarTower.algebraMap_apply V O K, h, ← IsScalarTower.algebraMap_apply]
  have : Module.IsTorsionFree V O := Module.isTorsionFree_iff_algebraMap_injective.2 h_inj_hyp_282
  have : IsIntegrallyClosed O := (ValuationRing.integers O K).isIntegrallyClosed
  have : Module.Flat V O := inferInstance
  let C := integralClosure V K
  have : Module.Finite V C := IsIntegralClosure.finite V F K C
  have : Algebra.FinitePresentation V C := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension F K
  have : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain V F K C
  have hC : ∀ c : C, ∃ y : O, algebraMap O K y = c := fun c =>
    IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.tower_top (A := O) c.2)
  choose schemesCurvesDef_506 h_coeff_hyp using hC
  let ι : C →+* O :=
    { toFun := schemesCurvesDef_506
      map_one' := h_inj_hyp_318 (by rw [h_coeff_hyp, map_one]; rfl)
      map_mul' := fun a b => h_inj_hyp_318 (by rw [map_mul, h_coeff_hyp, h_coeff_hyp, h_coeff_hyp]; rfl)
      map_zero' := h_inj_hyp_318 (by rw [h_coeff_hyp, map_zero]; rfl)
      map_add' := fun a b => h_inj_hyp_318 (by rw [map_add, h_coeff_hyp, h_coeff_hyp, h_coeff_hyp]; rfl) }
  have hι : ∀ c : C, algebraMap O K (ι c) = algebraMap C K c := h_coeff_hyp
  let : Algebra C O := ι.toAlgebra
  have : IsScalarTower V C O := IsScalarTower.of_algebraMap_eq fun v => h_inj_hyp_318 (by
    show algebraMap O K (algebraMap V O v) = algebraMap O K (ι (algebraMap V C v))
    rw [hι, ← IsScalarTower.algebraMap_apply V O K]
    rfl)
  let P : Ideal C := (maximalIdeal O).comap ι
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have hunit : ∀ s : C, s ∉ P → IsUnit (ι s) := fun s hs => by
    by_contra h
    exact hs (show ι s ∈ maximalIdeal O from (mem_maximalIdeal _).2 h)
  have : IsLocalization P.primeCompl O := by
    refine ⟨fun s => hunit s s.2, fun y => ?_, fun {a b} h => ⟨1, ?_⟩⟩
    · by_cases hP : P = ⊥
      · obtain ⟨n, d, hd, e⟩ := IsFractionRing.div_surjective (A := C) (algebraMap O K y)
        have core_arithmetic_exists_lem_828 : d ≠ 0 := nonZeroDivisors.ne_zero hd
        refine ⟨(n, ⟨d, fun h => core_arithmetic_exists_lem_828 (by rw [hP] at h; exact Ideal.mem_bot.1 h)⟩), h_inj_hyp_318 ?_⟩
        show algebraMap O K (y * ι d) = algebraMap O K (ι n)
        rw [map_mul, hι, hι, ← e, div_mul_cancel₀]
        exact (map_ne_zero_iff _ (IsFractionRing.injective C K)).2 core_arithmetic_exists_lem_828
      · let v : IsDedekindDomain.HeightOneSpectrum C := ⟨P, inferInstance, hP⟩
        obtain ⟨n, d, h | h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (K := K) (algebraMap O K y)
        · refine ⟨(n, d), h_inj_hyp_318 ?_⟩
          show algebraMap O K (y * ι d) = algebraMap O K (ι n)
          rw [map_mul, hι, hι]; exact h
        · have h' : y * ι n = ι d := h_inj_hyp_318 (by rw [map_mul, hι, hι]; exact h)
          by_cases hn : n ∈ P
          · exfalso
            have hm : y * ι n ∈ maximalIdeal O := Ideal.mul_mem_left _ _ hn
            rw [h', mem_maximalIdeal] at hm
            exact hm (hunit d d.2)
          · exact ⟨(d, ⟨n, hn⟩), h'⟩
    · have : a = b := IsFractionRing.injective C K (by
        rw [← hι, ← hι]; exact congrArg (algebraMap O K) h)
      rw [this]
  have : Algebra.EssFiniteType C O := Algebra.EssFiniteType.of_isLocalization (S := O) P.primeCompl
  have : Algebra.EssFiniteType V O := Algebra.EssFiniteType.comp V C O
  have h_step_hyp_61286 : Algebra.FormallyUnramified V O := by
    have := hsep
    exact Algebra.FormallyUnramified.of_map_maximalIdeal hmax
  have : Algebra.FormallyEtale (ResidueField V) (ResidueField V ⊗[V] O) :=
    Algebra.FormallyEtale.of_formallyUnramified_of_field _ _
  have : Algebra.FormallySmooth V O :=
    Algebra.FormallySmooth.of_formallySmooth_residueField_tensor (P := C) P.primeCompl
  exact ⟨inferInstance, Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr
    ⟨h_step_hyp_61286, inferInstance⟩⟩

end Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs658
