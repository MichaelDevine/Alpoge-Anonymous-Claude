module
public import Proofs.AbelianHeights.AbelianHeightsNs340AbelianHeightsLe
public import Proofs.MatrixLinear.MatrixLinearNs1212MatrixLinear716
public import Proofs.MatrixLinear.MatrixLinearNs1212MatrixLinearEq
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.DedekindDomain.Dvr

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Dual.AbelianHeightsNs526.AbelianHeightsNs340

open NumberField IsDedekindDomain IsLocalRing
open scoped NNReal

private theorem polynomial_rings_prop_of_ideal_lem_2 {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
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
theorem val_eq_lem_114 {R F : Type} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
    (A : Subalgebra R F) (Q : Ideal R) (hinj : Function.Injective (algebraMap R F)) (hQ : Q.IsMaximal)
    (h_ne_zero_hyp_604 : Q ≠ ⊥) (hfin : Finite (R ⧸ Q)) [Algebra.FormallySmooth R A] [Algebra.EssFiniteType R A]
    (P : Ideal A) [hPp : P.IsPrime] (hQP : Q.map (algebraMap R A) ≤ P)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ P' : Ideal A, P'.IsPrime → Q.map (algebraMap R A) ≤ P' → P' ≤ P → P ≤ P') :
    ∃ r : R, algebraMap R A r ∈ P ∧ algebraMap R A r ≠ 0 ∧
      ∀ a : A, a ≠ 0 → ∃ (n : ℕ) (s t : A), s ∉ P ∧ t ∉ P ∧ a * s = algebraMap R A r ^ n * t := by
  classical
  haveI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing R A
  have hcomap : P.comap (algebraMap R A) = Q :=
    (hQ.eq_of_le (Ideal.IsPrime.comap (algebraMap R A)).ne_top
      (Ideal.map_le_iff_le_comap.1 hQP)).symm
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
      refine le_antisymm ?_ (artin_galois_exists_of_submodule_matrix_lem _ (Ideal.IsPrime.comap _) ?_ ?_)
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.under_maximalIdeal (I := P)).le
      · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
        intro q hq
        change Ideal.Quotient.mk I (algebraMap R B q) ∈ p
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hq)]
        exact p.zero_mem
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.under_maximalIdeal (I := P)).le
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
  have h_step_hyp_18522 : IsField (B ⧸ I) := Neron.MatrixLinearNs1212.matrix_linear_eq_lem_6344 (R ⧸ Q) (B ⧸ I) core_arithmetic_eq_lem_4516 matrix_eq_lem_1888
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
  have h_ideal_hyp_94 : maximalIdeal B = Ideal.span {φ ϖ} := by
    rw [← h_step_hyp_24160, hI, ← hφ, ← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.map_span,
      Set.image_singleton]
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective Q.primeCompl ϖ
  change IsLocalization.mk' SubmoduleMatrixStruct r s = ϖ at hrs
  have artin_galois_eq_lem_9628 : IsUnit (φ (algebraMap R SubmoduleMatrixStruct s)) := by
    rw [← RingHom.comp_apply, hφ]
    exact hunit s
  have hmax : maximalIdeal B = Ideal.span {algebraMap A B (algebraMap R A r)} := by
    rw [h_ideal_hyp_94, ← Ideal.span_singleton_mul_right_unit artin_galois_eq_lem_9628, ← map_mul, ← hrs, IsLocalization.mk'_spec,
      ← RingHom.comp_apply, hφ, IsScalarTower.algebraMap_apply R A B]
  have coeff_ne_zero_of_val_lem : maximalIdeal B ≠ ⊥ := by
    rw [← h_step_hyp_24160]
    obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_ne_zero_hyp_604
    intro hbot
    have hmem : algebraMap R B q ∈ I := Ideal.mem_map_of_mem _ hq
    rw [hbot, Ideal.mem_bot, IsScalarTower.algebraMap_apply R A B] at hmem
    have h_ne_zero_hyp_1368 : algebraMap R A q = 0 :=
      IsLocalization.injective (M := P.primeCompl) (S := B) P.primeCompl_le_nonZeroDivisors
        (by rw [hmem, map_zero])
    have hF0 : algebraMap R F q = 0 := congrArg Subtype.val h_ne_zero_hyp_1368
    exact polynomial_rings_eq_lem_1442 (hinj (hF0.trans (map_zero _).symm))
  haveI : IsPrincipalIdealRing B :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := B)).out 5 1).1
      (show (maximalIdeal B).IsPrincipal from ⟨⟨_, hmax⟩⟩)
  haveI : IsDiscreteValuationRing B := ⟨coeff_ne_zero_of_val_lem⟩
  have hirr : Irreducible (algebraMap A B (algebraMap R A r)) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 hmax
  have h_inj_hyp_122 : Function.Injective (algebraMap A B) :=
    IsLocalization.injective (M := P.primeCompl) (S := B) P.primeCompl_le_nonZeroDivisors
  refine ⟨r, ?_, fun h => hirr.ne_zero (by rw [h, map_zero]), fun a ha => ?_⟩
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B P (algebraMap R A r)).1
      (by rw [hmax]; exact Ideal.mem_span_singleton_self _)
  have hb : algebraMap A B a ≠ 0 := fun h => ha (h_inj_hyp_122 (by rw [h, map_zero]))
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hirr
  obtain ⟨⟨t, s⟩, primeSpectrumIdealPrimeDef⟩ := IsLocalization.surj P.primeCompl (u : B)
  have ht : t ∉ P := by
    have hu' : IsUnit (algebraMap A B t) := by
      rw [← primeSpectrumIdealPrimeDef]
      exact u.isUnit.mul (IsLocalization.map_units B s)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff B P t).1 hu'
  refine ⟨n, s, t, s.2, ht, h_inj_hyp_122 ?_⟩
  rw [map_mul, map_mul, map_pow, hu, ← primeSpectrumIdealPrimeDef]
  ring

public theorem matrix_linear_eq_lem_6106 : AbelianHeightsNs340 := by
  intro L K L' K' _ _ _ _ _ _ _ _ _ _ w w' O v polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_61662 hcomp h_step_hyp_28640 hO hL
  obtain ⟨matrix_eq_lem_1888, hef, -⟩ := Neron.MatrixLinearNs1212.matrix_linear_eq_lem_2594 L K L' K' w w' O polynomial_rings_eq_of_mvpoly_poly_lem_560.2.2 polynomial_rings_eq_of_mvpoly_poly_lem_560.2.1 h_step_hyp_61662 hcomp h_step_hyp_28640
  haveI := matrix_eq_lem_1888
  haveI := hef
  have hA1 : ∀ a ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O), v a ≤ 1 :=
    fun a ha => abelian_heights_le_of_prime_spectrum_val_lem_20 hO hL ha
  obtain ⟨P, hPp, hP⟩ := abelian_heights_iff_of_ideal_prime_lem _ hA1
  have hwP : w'.asIdeal.map (algebraMap (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O))) ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    intro c hc
    exact (hP _).2 (abelian_heights_lt_of_prime_spectrum_val_lem_6 hL ((w'.valuation_lt_one_iff_mem (K := L') c).2 hc))
  haveI : Finite (𝓞 L' ⧸ w'.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w'.asIdeal w'.ne_bot
  obtain ⟨r, h_poly_hyp_56, hr0, hfac⟩ := val_eq_lem_114 (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)) w'.asIdeal
    ((algebraMap L' K').injective.comp (IsFractionRing.injective (𝓞 L') L')) w'.isMaximal w'.ne_bot
    inferInstance P hwP (fun P' hP' hw hle => abelian_heights_prop_of_prime_spectrum_ideal_lem (hP' := hP') h_step_hyp_61662 hcomp.1 h_step_hyp_28640 hO P hP P' hw hle)
  have hv1 : ∀ a : Algebra.adjoin (𝓞 L') (algebraMap K K' '' O), a ∉ P → v (a : K') = 1 :=
    fun a ha => le_antisymm (hA1 _ a.2) (not_lt.1 fun h => ha ((hP a).2 h))
  have h_step_hyp_868 : v (algebraMap (𝓞 L') K' r) < 1 := (hP _).1 h_poly_hyp_56
  have h_step_hyp_14068 : algebraMap (𝓞 L') K' r ≠ 0 := fun h => hr0 (Subtype.ext h)
  have h_step_hyp_17398 : v (algebraMap (𝓞 L') K' r) ≠ 0 := (Valuation.ne_zero_iff v).2 h_step_hyp_14068
  have h_dvd_hyp_16 : ∀ y ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O), y ≠ 0 → ∃ (n : ℕ) (s t : K'),
      s ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O) ∧ t ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O) ∧
      v s = 1 ∧ v t = 1 ∧ y * s = algebraMap (𝓞 L') K' r ^ n * t ∧ v y = v (algebraMap (𝓞 L') K' r) ^ n := by
    intro y hy hy0
    obtain ⟨n, s, t, hs, ht, e⟩ := hfac ⟨y, hy⟩ (fun h => hy0 (congrArg Subtype.val h))
    have e' : y * s = algebraMap (𝓞 L') K' r ^ n * t := congrArg Subtype.val e
    refine ⟨n, s, t, s.2, t.2, hv1 s hs, hv1 t ht, e', ?_⟩
    have core_arithmetic_eq_lem_15176 := congrArg v e'
    rwa [map_mul, map_mul, map_pow, hv1 s hs, hv1 t ht, mul_one, mul_one] at core_arithmetic_eq_lem_15176
  refine ⟨r, h_step_hyp_868, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, t, ht, matrix_linear_exists_lem_1318, hxt⟩ := abelian_heights_exists_lem_114 polynomial_rings_eq_of_mvpoly_poly_lem_560.1 hcomp.2.2 x
    have hy0 : y ≠ 0 := by rw [← hxt]; exact mul_ne_zero hx matrix_linear_exists_lem_1318
    obtain ⟨n, -, -, -, -, -, -, -, hvy⟩ := h_dvd_hyp_16 y hy hy0
    obtain ⟨m, -, -, -, -, -, -, -, hvt⟩ := h_dvd_hyp_16 t ht matrix_linear_exists_lem_1318
    have h_ne_zero_hyp_1096 : v t ≠ 0 := (Valuation.ne_zero_iff v).2 matrix_linear_exists_lem_1318
    refine ⟨(n : ℤ) - m, ?_⟩
    show v x = v (algebraMap (𝓞 L') K' r) ^ ((n : ℤ) - m)
    rw [zpow_sub₀ h_step_hyp_17398, zpow_natCast, zpow_natCast, ← hvy, ← hvt, ← hxt, map_mul,
      mul_div_cancel_right₀ _ h_ne_zero_hyp_1096]
  · obtain ⟨y, hy, t, ht, matrix_linear_exists_lem_1318, hxt⟩ := abelian_heights_exists_lem_114 polynomial_rings_eq_of_mvpoly_poly_lem_560.1 hcomp.2.2 x
    by_cases hx0 : x = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, map_one v, by rw [hx0, zero_mul]⟩
    have hy0 : y ≠ 0 := by rw [← hxt]; exact mul_ne_zero hx0 matrix_linear_exists_lem_1318
    obtain ⟨n, s₁, t₁, hs₁, ht₁, h_step_hyp_26156, h_step_hyp_25580, e₁, hvy⟩ := h_dvd_hyp_16 y hy hy0
    obtain ⟨m, s₂, t₂, hs₂, ht₂, h_step_hyp_5658, h_step_hyp_53336, e₂, hvt⟩ := h_dvd_hyp_16 t ht matrix_linear_exists_lem_1318
    have hmn : m ≤ n := by
      have h : v y ≤ v t := by
        rw [← hxt, map_mul]
        exact mul_le_of_le_one_left' hx
      rw [hvy, hvt] at h
      exact (pow_le_pow_iff_right_of_lt_one₀ (pos_iff_ne_zero.2 h_step_hyp_17398) h_step_hyp_868).1 h
    refine ⟨algebraMap (𝓞 L') K' r ^ (n - m) * (t₁ * s₂),
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ r) _)
        (Subalgebra.mul_mem _ ht₁ hs₂),
      s₁ * t₂, Subalgebra.mul_mem _ hs₁ ht₂, by rw [map_mul, h_step_hyp_26156, h_step_hyp_53336, mul_one], ?_⟩
    refine mul_left_cancel₀ (pow_ne_zero m h_step_hyp_14068) ?_
    calc algebraMap (𝓞 L') K' r ^ m * (x * (s₁ * t₂))
        = x * s₁ * (algebraMap (𝓞 L') K' r ^ m * t₂) := by ring
      _ = x * t * s₁ * s₂ := by rw [← e₂]; ring
      _ = algebraMap (𝓞 L') K' r ^ n * t₁ * s₂ := by rw [hxt, e₁]
      _ = algebraMap (𝓞 L') K' r ^ m * (algebraMap (𝓞 L') K' r ^ (n - m) * (t₁ * s₂)) := by
        rw [show algebraMap (𝓞 L') K' r ^ n = algebraMap (𝓞 L') K' r ^ m * algebraMap (𝓞 L') K' r ^ (n - m) by
          rw [← pow_add, Nat.add_sub_cancel' hmn]]
        ring

end Arithmetic2.AbelianHeights.Dual.AbelianHeightsNs526.AbelianHeightsNs340
