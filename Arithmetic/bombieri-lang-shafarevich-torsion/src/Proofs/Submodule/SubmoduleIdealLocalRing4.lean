module
public import Proofs.NumberField.NumberFieldIdealLocalRing
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.DedekindDomain.Dvr

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs3081

open IsLocalRing

private lemma alg_hom_of_ideal_lem {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (Q : Ideal R) [Algebra.FormallySmooth R B] :
    Algebra.FormallySmooth (R ⧸ Q) (B ⧸ Q.map (algebraMap R B)) := by
  refine Algebra.FormallySmooth.iff_comp_surjective.2 fun C _ _ J aux_sym_5952 g => ?_
  letI : Algebra R C := ((algebraMap (R ⧸ Q) C).comp (Ideal.Quotient.mk Q)).toAlgebra
  haveI : IsScalarTower R (R ⧸ Q) C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g' : B →ₐ[R] C ⧸ J :=
    (g.restrictScalars R).comp (Ideal.Quotient.mkₐ R (Q.map (algebraMap R B)))
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.comp_surjective R B J aux_sym_5952 g'
  have aux_sym_5181 : ∀ b ∈ Q.map (algebraMap R B), f b = 0 := by
    intro b hb
    refine Submodule.span_induction (hx := hb) ?_ (by simp) (fun x y _ _ hx hy => by
      rw [map_add, hx, hy, add_zero]) (fun a x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero])
    rintro _ ⟨q, hq, rfl⟩
    rw [f.commutes]
    change algebraMap (R ⧸ Q) C (Ideal.Quotient.mk Q q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hq, map_zero]
  let h_step_48633 : B ⧸ Q.map (algebraMap R B) →ₐ[R ⧸ Q] C :=
    { Ideal.Quotient.lift _ f.toRingHom aux_sym_5181 with
      commutes' := fun r => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        change f (algebraMap R B r) = _
        rw [f.commutes]
        rfl }
  refine ⟨h_step_48633, AlgHom.ext fun x => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact AlgHom.congr_fun hf b

set_option maxHeartbeats 1000000 in
theorem aux_lem_1930 : idealLocalizationAlgHomDef := by
  intro h_step_1171 R F _ _ _ _ A Q _ hQ h_step_17208 hfin aux_sym_4595 aux_sym_5764 h_step_31429
  classical
  haveI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing R A
  obtain ⟨M, hM, h_step_10494⟩ := Ideal.exists_le_maximal _ h_step_31429
  haveI := hM.isPrime
  obtain ⟨P, h_step_4667, -⟩ := Ideal.exists_minimalPrimes_le h_step_10494
  haveI hPp : P.IsPrime := h_step_4667.1.1
  have hQP : Q.map (algebraMap R A) ≤ P := h_step_4667.1.2
  have hcomap : P.comap (algebraMap R A) = Q :=
    (hQ.eq_of_le (Ideal.IsPrime.comap (algebraMap R A)).ne_top
      (Ideal.map_le_iff_le_comap.1 hQP)).symm
  refine ⟨P, hPp, hcomap, ?_⟩
  let B := Localization.AtPrime P
  haveI : IsNoetherianRing B := IsLocalization.isNoetherianRing P.primeCompl B inferInstance
  haveI : IsDomain B := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  haveI : Algebra.FormallySmooth A B := Algebra.FormallySmooth.of_isLocalization P.primeCompl
  haveI : Algebra.FormallySmooth R B := Algebra.FormallySmooth.comp R A B
  haveI : Algebra.EssFiniteType A B := Algebra.EssFiniteType.of_isLocalization _ P.primeCompl
  haveI : Algebra.EssFiniteType R B := Algebra.EssFiniteType.comp R A B
  set I := Q.map (algebraMap R B) with hI
  have h_step_9325 : I = (Q.map (algebraMap R A)).map (algebraMap A B) := by
    rw [hI, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hIm : I ≤ maximalIdeal B := by
    rw [h_step_9325, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hQP
  haveI : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal B).ne_top hIm)
  haveI : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  letI : Field (R ⧸ Q) := Ideal.Quotient.field Q
  haveI : Finite (R ⧸ Q) := hfin
  letI : Algebra (R ⧸ Q) (B ⧸ I) := Ideal.Quotient.algebraQuotientMapQuotient
  have aux_sym_6822 : Algebra.FormallySmooth (R ⧸ Q) (B ⧸ I) := alg_hom_of_ideal_lem Q
  have aux_sym_2136 : Algebra.EssFiniteType (R ⧸ Q) (B ⧸ I) :=
    (inferInstance : Algebra.EssFiniteType (R ⧸ Q) (B ⧸ Q.map (algebraMap R B)))
  have hprime : ∀ p : Ideal (B ⧸ I), p.IsPrime → p.IsMaximal := by
    intro p hp
    let J := p.comap (Ideal.Quotient.mk I)
    have h_step_46070 : J.comap (algebraMap A B) = P := by
      refine le_antisymm ?_ (h_step_4667.2 ⟨Ideal.IsPrime.comap _, ?_⟩ ?_)
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.comap_maximalIdeal (I := P)).le
      · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
        intro q hq
        change Ideal.Quotient.mk I (algebraMap R B q) ∈ p
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hq)]
        exact p.zero_mem
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.comap_maximalIdeal (I := P)).le
    have aux_sym_5952 : J = maximalIdeal B := by
      rw [← IsLocalization.map_comap P.primeCompl B J]
      change Ideal.map (algebraMap A B) (J.comap (algebraMap A B)) = _
      rw [h_step_46070, Localization.AtPrime.map_eq_maximalIdeal]
    have aux_sym_6094 : p = maximalIdeal (B ⧸ I) := by
      refine le_antisymm (le_maximalIdeal hp.ne_top) fun x hx => ?_
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hb : b ∈ maximalIdeal B := by
        by_contra h
        exact hx ((notMem_maximalIdeal.1 h).map _)
      rw [← aux_sym_5952] at hb
      exact hb
    rw [aux_sym_6094]
    exact maximalIdeal.isMaximal _
  haveI : Ring.KrullDimLE 0 (B ⧸ I) := Ring.krullDimLE_zero_iff.2 hprime
  haveI : IsArtinianRing (B ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have h_step_16375 : IsField (B ⧸ I) := h_step_1171 (R ⧸ Q) (B ⧸ I) aux_sym_2136 aux_sym_6822
  have h_step_36687 : I.IsMaximal := Ideal.Quotient.maximal_of_isField I h_step_16375
  have h_step_21403 : I = maximalIdeal B := IsLocalRing.eq_maximalIdeal h_step_36687
  haveI : Q.IsPrime := hQ.isPrime
  let aux_sym_3376 := Localization.AtPrime Q
  haveI : IsDiscreteValuationRing aux_sym_3376 :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h_step_17208 aux_sym_3376
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible aux_sym_3376
  have hunit : ∀ y : Q.primeCompl, IsUnit (algebraMap R B y) := by
    rintro ⟨y, hy⟩
    change IsUnit (algebraMap R B y)
    rw [IsScalarTower.algebraMap_apply R A B]
    exact IsLocalization.map_units B (⟨algebraMap R A y, fun h => hy (by rw [← hcomap]; exact h)⟩ :
      P.primeCompl)
  let φ : aux_sym_3376 →+* B := IsLocalization.lift hunit
  have hφ : φ.comp (algebraMap R aux_sym_3376) = algebraMap R B := IsLocalization.lift_comp hunit
  have hprinc : (maximalIdeal B).IsPrincipal := by
    refine ⟨⟨φ ϖ, ?_⟩⟩
    rw [← h_step_21403, hI, ← hφ, ← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.map_span,
      Set.image_singleton]
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := B)).out 5 2).1 hprinc

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs3081
