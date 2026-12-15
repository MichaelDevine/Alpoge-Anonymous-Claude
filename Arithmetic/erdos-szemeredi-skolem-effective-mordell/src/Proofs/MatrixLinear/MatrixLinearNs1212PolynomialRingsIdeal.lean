module
public import Proofs.AbelianHeights.MatrixLinearNs1212AbelianHeightsStruct122
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.DedekindDomain.Dvr

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.MatrixLinearNs1212

open IsLocalRing

private lemma polynomial_rings_prop_of_ideal_lem_2 {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (Q : Ideal R) [Algebra.FormallySmooth R B] :
    Algebra.FormallySmooth (R ⧸ Q) (B ⧸ Q.map (algebraMap R B)) := by
  refine Algebra.FormallySmooth.iff_comp_surjective.2 fun C _ _ J matrix_eq_zero_lem_168 g => ?_
  letI : Algebra R C := ((algebraMap (R ⧸ Q) C).comp (Ideal.Quotient.mk Q)).toAlgebra
  haveI : IsScalarTower R (R ⧸ Q) C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g' : B →ₐ[R] C ⧸ J :=
    (g.restrictScalars R).comp (Ideal.Quotient.mkₐ R (Q.map (algebraMap R B)))
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.comp_surjective R B J matrix_eq_zero_lem_168 g'
  have det_exists_lem_30 : ∀ b ∈ Q.map (algebraMap R B), f b = 0 := by
    intro b hb
    refine Submodule.span_induction (hx := hb) ?_ (by simp) (fun x y _ _ hx hy => by
      rw [map_add, hx, hy, add_zero]) (fun a x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero])
    rintro _ ⟨q, hq, rfl⟩
    rw [f.commutes]
    change algebraMap (R ⧸ Q) C (Ideal.Quotient.mk Q q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hq, map_zero]
  let h_step_hyp_54928 : B ⧸ Q.map (algebraMap R B) →ₐ[R ⧸ Q] C :=
    { Ideal.Quotient.lift _ f.toRingHom det_exists_lem_30 with
      commutes' := fun r => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        change f (algebraMap R B r) = _
        rw [f.commutes]
        rfl }
  refine ⟨h_step_hyp_54928, AlgHom.ext fun x => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact AlgHom.congr_fun hf b

set_option maxHeartbeats 1000000 in
theorem matrix_linear_eq_lem_770 : IsIdealPrimeInjExistsPred := by
  intro h_step_hyp_1374 R F _ _ _ _ A Q _ hQ h_ne_zero_hyp_604 hfin polynomial_rings_eq_of_mvpoly_poly_lem_560 deriv_sum_eq_of_diff_lem_2 h_le_hyp_8790
  classical
  haveI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing R A
  obtain ⟨M, hM, h_le_hyp_2852⟩ := Ideal.exists_le_maximal _ h_le_hyp_8790
  haveI := hM.isPrime
  obtain ⟨P, h_step_hyp_5310, -⟩ := Ideal.exists_minimalPrimes_le h_le_hyp_2852
  haveI hPp : P.IsPrime := h_step_hyp_5310.1.1
  have hQP : Q.map (algebraMap R A) ≤ P := h_step_hyp_5310.1.2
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
  have h_step_hyp_10612 : I = (Q.map (algebraMap R A)).map (algebraMap A B) := by
    rw [hI, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hIm : I ≤ maximalIdeal B := by
    rw [h_step_hyp_10612, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hQP
  haveI : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal B).ne_top hIm)
  haveI : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  letI : Field (R ⧸ Q) := Ideal.Quotient.field Q
  haveI : Finite (R ⧸ Q) := hfin
  letI : Algebra (R ⧸ Q) (B ⧸ I) := Ideal.Quotient.algebraQuotientMapQuotient
  have matrix_eq_lem_1888 : Algebra.FormallySmooth (R ⧸ Q) (B ⧸ I) := polynomial_rings_prop_of_ideal_lem_2 Q
  have core_arithmetic_eq_lem_4516 : Algebra.EssFiniteType (R ⧸ Q) (B ⧸ I) :=
    (inferInstance : Algebra.EssFiniteType (R ⧸ Q) (B ⧸ Q.map (algebraMap R B)))
  have hprime : ∀ p : Ideal (B ⧸ I), p.IsPrime → p.IsMaximal := by
    intro p hp
    let J := p.comap (Ideal.Quotient.mk I)
    have h_mem_hyp_3576 : J.comap (algebraMap A B) = P := by
      refine le_antisymm ?_ (h_step_hyp_5310.2 ⟨Ideal.IsPrime.comap _, ?_⟩ ?_)
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.comap_maximalIdeal (I := P)).le
      · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
        intro q hq
        change Ideal.Quotient.mk I (algebraMap R B q) ∈ p
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hq)]
        exact p.zero_mem
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.comap_maximalIdeal (I := P)).le
    have matrix_eq_zero_lem_168 : J = maximalIdeal B := by
      rw [← IsLocalization.map_comap P.primeCompl B J]
      change Ideal.map (algebraMap A B) (J.comap (algebraMap A B)) = _
      rw [h_mem_hyp_3576, Localization.AtPrime.map_eq_maximalIdeal]
    have matrix_linear_eq_lem_7668 : p = maximalIdeal (B ⧸ I) := by
      refine le_antisymm (le_maximalIdeal hp.ne_top) fun x hx => ?_
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hb : b ∈ maximalIdeal B := by
        by_contra h
        exact hx ((notMem_maximalIdeal.1 h).map _)
      rw [← matrix_eq_zero_lem_168] at hb
      exact hb
    rw [matrix_linear_eq_lem_7668]
    exact maximalIdeal.isMaximal _
  haveI : Ring.KrullDimLE 0 (B ⧸ I) := Ring.krullDimLE_zero_iff.2 hprime
  haveI : IsArtinianRing (B ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have h_step_hyp_18522 : IsField (B ⧸ I) := h_step_hyp_1374 (R ⧸ Q) (B ⧸ I) core_arithmetic_eq_lem_4516 matrix_eq_lem_1888
  have h_step_hyp_41578 : I.IsMaximal := Ideal.Quotient.maximal_of_isField I h_step_hyp_18522
  have h_step_hyp_24160 : I = maximalIdeal B := IsLocalRing.eq_maximalIdeal h_step_hyp_41578
  haveI : Q.IsPrime := hQ.isPrime
  let SubmoduleMatrixStruct := Localization.AtPrime Q
  haveI : IsDiscreteValuationRing SubmoduleMatrixStruct :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h_ne_zero_hyp_604 SubmoduleMatrixStruct
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible SubmoduleMatrixStruct
  have hunit : ∀ y : Q.primeCompl, IsUnit (algebraMap R B y) := by
    rintro ⟨y, hy⟩
    change IsUnit (algebraMap R B y)
    rw [IsScalarTower.algebraMap_apply R A B]
    exact IsLocalization.map_units B (⟨algebraMap R A y, fun h => hy (by rw [← hcomap]; exact h)⟩ :
      P.primeCompl)
  let φ : SubmoduleMatrixStruct →+* B := IsLocalization.lift hunit
  have hφ : φ.comp (algebraMap R SubmoduleMatrixStruct) = algebraMap R B := IsLocalization.lift_comp hunit
  have hprinc : (maximalIdeal B).IsPrincipal := by
    refine ⟨⟨φ ϖ, ?_⟩⟩
    rw [← h_step_hyp_24160, hI, ← hφ, ← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.map_span,
      Set.image_singleton]
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := B)).out 5 2).1 hprinc

end Arithmetic2.AbelianHeights.Neron.MatrixLinearNs1212
