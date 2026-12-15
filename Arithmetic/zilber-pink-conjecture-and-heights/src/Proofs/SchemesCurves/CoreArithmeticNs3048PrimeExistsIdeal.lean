module
public import Proofs.CoreArithmetic.CoreArithmeticNs3048Bij14
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

@[expose] public section

open TensorProduct

namespace CoreArithmeticNs3048

universe w

variable {P C : Type*} [CommRing P] [CommRing C] [Algebra P C]

private lemma prime_exists_of_ideal_lem {L : Set (PrimeSpectrum C)} (hL : IsOpen L)
    (T : Submonoid C) (h : ∀ p : PrimeSpectrum C, Disjoint (T : Set C) p.asIdeal → p ∈ L) :
    ∃ t ∈ T, (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum C)) ⊆ L := by
  set J := PrimeSpectrum.vanishingIdeal Lᶜ
  have matrix_eq_zero_lem_168 : PrimeSpectrum.zeroLocus (J : Set C) = Lᶜ := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hL.isClosed_compl.closure_eq]
  by_cases hd : Disjoint (J : Set C) T
  · obtain ⟨p, hp, h_step_hyp_17242, core_arithmetic_prop_of_abs_lem_6⟩ := Ideal.exists_le_prime_disjoint J T hd
    have hpL : (⟨p, hp⟩ : PrimeSpectrum C) ∈ Lᶜ := matrix_eq_zero_lem_168 ▸ h_step_hyp_17242
    exact absurd (h ⟨p, hp⟩ core_arithmetic_prop_of_abs_lem_6.symm) hpL
  · obtain ⟨t, htJ, htT⟩ := Set.not_disjoint_iff.mp hd
    refine ⟨t, htT, fun q hq ↦ ?_⟩
    by_contra h_ne_zero_hyp_30
    have h_le_hyp_12064 : q ∈ PrimeSpectrum.zeroLocus (J : Set C) := matrix_eq_zero_lem_168 ▸ h_ne_zero_hyp_30
    exact hq (h_le_hyp_12064 htJ)

private lemma ideal_prime_exists_lem (T : Submonoid C) (C' : Type*) [CommRing C'] [Algebra C C']
    [Algebra P C'] [IsScalarTower P C C'] [IsLocalization T C'] (p : PrimeSpectrum C)
    (hp : Disjoint (T : Set C) p.asIdeal) :
    ∃ (q : Ideal C') (_ : q.IsPrime),
      Nonempty (Localization.AtPrime p.asIdeal ≃ₐ[P] Localization.AtPrime q) := by
  have hq := IsLocalization.isPrime_of_isPrime_disjoint T C' p.asIdeal p.2 hp
  refine ⟨_, hq, ?_⟩
  have hc := IsLocalization.under_map_of_isPrime_disjoint T C' p.2 hp
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization T
    (Localization.AtPrime (p.asIdeal.map (algebraMap C C'))) (p.asIdeal.map (algebraMap C C'))
  have hs : (Ideal.comap (algebraMap C C') (p.asIdeal.map (algebraMap C C'))).primeCompl =
      p.asIdeal.primeCompl := by
    ext x
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, ← Ideal.under, hc]
  have : IsLocalization p.asIdeal.primeCompl
      (Localization.AtPrime (p.asIdeal.map (algebraMap C C'))) := hs ▸ this
  exact ⟨(IsLocalization.algEquiv p.asIdeal.primeCompl _ _).restrictScalars P⟩

theorem schemes_curves_exists_lem_82 [Algebra.FinitePresentation P C] (T : Submonoid C) (C' : Type*)
    [CommRing C'] [Algebra C C'] [Algebra P C'] [IsScalarTower P C C'] [IsLocalization T C']
    [Algebra.FormallySmooth P C'] : ∃ t ∈ T, Algebra.Smooth P (Localization.Away t) := by
  obtain ⟨t, htT, ht⟩ := prime_exists_of_ideal_lem
    (Algebra.isOpen_smoothLocus (R := P) (A := C)) T fun p hp ↦ by
      obtain ⟨q, _, ⟨e⟩⟩ := ideal_prime_exists_lem (P := P) T C' p hp
      exact Algebra.FormallySmooth.of_equiv e.symm
  exact ⟨t, htT, Algebra.basicOpen_subset_smoothLocus_iff_smooth.mp ht⟩

theorem schemes_curves_exists_lem_108 [Algebra.FinitePresentation P C] (T : Submonoid C) (C' : Type*)
    [CommRing C'] [Algebra C C'] [Algebra P C'] [IsScalarTower P C C'] [IsLocalization T C']
    [Algebra.FormallyEtale P C'] : ∃ t ∈ T, Algebra.Etale P (Localization.Away t) := by
  obtain ⟨t, htT, ht⟩ := prime_exists_of_ideal_lem
    (Algebra.isOpen_etaleLocus (R := P) (A := C)) T fun p hp ↦ by
      obtain ⟨q, _, ⟨e⟩⟩ := ideal_prime_exists_lem (P := P) T C' p hp
      exact Algebra.FormallyEtale.of_equiv e.symm
  exact ⟨t, htT, Algebra.basicOpen_subset_etaleLocus_iff_etale.mp ht⟩

theorem SchemesCurvesStruct174 [Algebra.FinitePresentation P C] (M : Submonoid P)
    (P' C' : Type*) [CommRing P'] [CommRing C'] [Algebra P P'] [Algebra C C'] [Algebra P C']
    [Algebra P' C'] [IsScalarTower P C C'] [IsScalarTower P P' C'] [IsLocalization M P']
    [IsLocalization (Algebra.algebraMapSubmonoid C M) C'] [Algebra.FormallySmooth P' C'] :
    ∃ a ∈ M, ∀ (Q : Type w) [CommRing Q] [Algebra P Q], IsUnit (algebraMap P Q a) →
      Algebra.Smooth Q (Q ⊗[P] C) := by
  have : Algebra.FormallySmooth P P' := .of_isLocalization M
  have : Algebra.FormallySmooth P C' := .comp P P' C'
  obtain ⟨t, htT, _⟩ := schemes_curves_exists_lem_82 (P := P) (Algebra.algebraMapSubmonoid C M) C'
  obtain ⟨a, haM, rfl⟩ := htT
  refine ⟨a, haM, fun Q _ _ ha ↦ ?_⟩
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective _ (bij_prop_lem_22 (k := Q)
    (R' := Localization.Away (algebraMap P C a)) a ha)).symm

theorem schemes_curves_exists_of_mvpoly_poly_lem_8 {ι : Type*} [Algebra.FinitePresentation P C]
    [Finite ι] (x : ι → C) (M : Submonoid P)
    (P' C' : Type*) [CommRing P'] [CommRing C'] [Algebra P P'] [Algebra C C'] [Algebra P C']
    [Algebra P' C'] [IsScalarTower P C C'] [IsScalarTower P P' C'] [IsLocalization M P']
    [IsLocalization (Algebra.algebraMapSubmonoid C M) C']
    (h : (MvPolynomial.aeval (fun i ↦ algebraMap C C' (x i)) :
      MvPolynomial ι P' →ₐ[P'] C').toRingHom.Etale) :
    ∃ a ∈ M, ∀ (Q : Type w) [CommRing Q] [Algebra P Q], IsUnit (algebraMap P Q a) →
      (MvPolynomial.aeval (fun i ↦ (1 : Q) ⊗ₜ[P] x i) :
        MvPolynomial ι Q →ₐ[Q] Q ⊗[P] C).toRingHom.Etale := by
  classical
  have := Fintype.ofFinite ι
  let _ : Algebra (MvPolynomial ι P) C := (MvPolynomial.aeval x).toRingHom.toAlgebra
  have : IsScalarTower P (MvPolynomial ι P) C :=
    IsScalarTower.of_algebraMap_eq' (MvPolynomial.aeval x).comp_algebraMap.symm
  have : Algebra.FinitePresentation (MvPolynomial ι P) C :=
    .of_restrict_scalars_finitePresentation P (MvPolynomial ι P) C
  let _ : Algebra (MvPolynomial ι P) C' :=
    ((algebraMap C C').comp (algebraMap (MvPolynomial ι P) C)).toAlgebra
  have : IsScalarTower (MvPolynomial ι P) C C' := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra (MvPolynomial ι P') C' :=
    (MvPolynomial.aeval fun i ↦ algebraMap C C' (x i)).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial ι P') C' := h
  let _ : Algebra (MvPolynomial ι P) (MvPolynomial ι P') := MvPolynomial.algebraMvPolynomial
  have : IsScalarTower (MvPolynomial ι P) (MvPolynomial ι P') C' := by
    refine IsScalarTower.of_algebraMap_eq'
      (MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_))
    · simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
    · simp [RingHom.algebraMap_toAlgebra]
  have : Algebra.FormallyEtale (MvPolynomial ι P) (MvPolynomial ι P') :=
    .of_isLocalization (M.map MvPolynomial.C)
  have : Algebra.FormallyEtale (MvPolynomial ι P) C' := .comp _ (MvPolynomial ι P') C'
  obtain ⟨t, htT, hL⟩ :=
    schemes_curves_exists_lem_108 (P := MvPolynomial ι P) (Algebra.algebraMapSubmonoid C M) C'
  obtain ⟨a, haM, rfl⟩ := htT
  refine ⟨a, haM, fun Q _ _ ha ↦ ?_⟩
  let _ : Algebra (MvPolynomial ι P) (MvPolynomial ι Q) := MvPolynomial.algebraMvPolynomial
  let e := Algebra.IsPushout.cancelBaseChangeAlg P Q (MvPolynomial ι P) (MvPolynomial ι Q)
    (Localization.Away (algebraMap P C a))
  let φ := Algebra.TensorProduct.map (AlgHom.id Q Q)
    (IsScalarTower.toAlgHom P C (Localization.Away (algebraMap P C a)))
  let h_step_hyp_60618 := AlgEquiv.ofBijective φ (bij_prop_lem_22 (k := Q)
    (R' := Localization.Away (algebraMap P C a)) a ha)
  have key : e.toAlgHom.comp (IsScalarTower.toAlgHom Q (MvPolynomial ι Q)
      (MvPolynomial ι Q ⊗[MvPolynomial ι P] Localization.Away (algebraMap P C a))) =
      φ.comp (MvPolynomial.aeval fun i ↦ (1 : Q) ⊗ₜ[P] x i) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    change e (algebraMap _ _ (MvPolynomial.X i)) = φ (MvPolynomial.aeval _ (MvPolynomial.X i))
    simp only [MvPolynomial.aeval_X, φ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    apply e.symm.injective
    rw [e.symm_apply_apply, Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul,
      map_one, Algebra.TensorProduct.algebraMap_apply, ← MvPolynomial.map_X (algebraMap P Q) i,
      ← MvPolynomial.algebraMap_def, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.TensorProduct.tmul_one_eq_one_tmul,
      IsScalarTower.algebraMap_apply (MvPolynomial ι P) C, RingHom.algebraMap_toAlgebra]
    simp
  let _ : Algebra (MvPolynomial ι Q) (Q ⊗[P] C) :=
    (MvPolynomial.aeval fun i ↦ (1 : Q) ⊗ₜ[P] x i).toRingHom.toAlgebra
  let E : MvPolynomial ι Q ⊗[MvPolynomial ι P] Localization.Away (algebraMap P C a)
      ≃ₐ[MvPolynomial ι Q] Q ⊗[P] C :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv.trans h_step_hyp_60618.symm.toRingEquiv) fun b ↦ by
      have hb : e (algebraMap _ _ b) = φ (MvPolynomial.aeval _ b) := AlgHom.congr_fun key b
      change h_step_hyp_60618.symm (e _) = _
      rw [hb, RingHom.algebraMap_toAlgebra]
      exact h_step_hyp_60618.symm_apply_apply _
  exact Algebra.Etale.of_equiv E

end CoreArithmeticNs3048
