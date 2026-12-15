import Mathlib
import Proofs.ArtinGalois.E7PrimeCoprimeLe
import Proofs.ArtinGalois.EIffPred16
import Proofs.PolynomialRings.PolynomialRingsEqPart7
import Proofs.ArtinGalois.FArtinGalois2266

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Polynomial Complex ComplexConjugate NumberField

def artinGaloisDef_176 (P : ℚ[X]) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)

instance h_step_hyp_20048 (P : ℚ[X]) : IsSplittingField ℚ (artinGaloisDef_176 P) P :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance h_step_hyp_24722 (P : ℚ[X]) : FiniteDimensional ℚ (artinGaloisDef_176 P) := IsSplittingField.finiteDimensional _ P

instance h_step_hyp_50774 (P : ℚ[X]) : Normal ℚ (artinGaloisDef_176 P) := Normal.of_isSplittingField P

instance h_step_hyp_9202 (P : ℚ[X]) : IsGalois ℚ (artinGaloisDef_176 P) := isGalois_iff.2 ⟨inferInstance, inferInstance⟩

instance h_step_hyp_55334 (P : ℚ[X]) : NumberField (artinGaloisDef_176 P) := {}

theorem artin_galois_le_lem_886 (P : ℚ[X]) (h : ∀ z ∈ P.rootSet ℂ, conj z = z) : IsTotallyReal (artinGaloisDef_176 P) := by
  have hle : artinGaloisDef_176 P ≤ (Complex.ofRealAm.restrictScalars ℚ).fieldRange := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    intro z hz
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (h z hz)
    exact ⟨r, hr.symm⟩
  have hR : ∀ x ∈ artinGaloisDef_176 P, conj x = x := by
    intro x hx
    obtain ⟨r, hr⟩ := hle hx
    rw [← hr]
    exact Complex.conj_ofReal r
  constructor
  intro w
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext x
  have hφ := (AlgHom.fieldRange_of_normal (E := artinGaloisDef_176 P) w.embedding.toRatAlgHom).le
  have hx : w.embedding x ∈ artinGaloisDef_176 P := hφ ⟨x, rfl⟩
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
  exact hR _ hx

theorem artin_galois_eq_lem_2478 {z : ℂ} (hz : ∀ σ : ℂ ≃+* ℂ, conj (σ z) = σ z) : IsAlgebraic ℚ z := by
  by_contra hna
  let F : IntermediateField ℚ ℂ := ⊥
  have hc : Countable F.toSubfield := by
    have hs : ((F.toSubfield : Subfield ℂ) : Set ℂ) ⊆ Set.range (algebraMap ℚ ℂ) :=
      fun x hx => IntermediateField.mem_bot.1 hx
    exact ((Set.countable_range _).mono hs).to_subtype
  have matrix_linear_mem_lem_1702 : Transcendental F.toSubfield z := by
    intro ha
    exact hna (IsAlgebraic.restrictScalars (R := ℚ) (S := F) ha)
  have hI : IsIntegral F.toSubfield I := by
    refine ⟨X ^ 2 + 1, ?_, ?_⟩
    · exact (monic_X_pow 2).add_of_left (by rw [degree_one, degree_X_pow]; norm_num)
    · simp
  have h_step_hyp_43002 : Transcendental F.toSubfield (z + I) := by
    intro ha
    apply matrix_linear_mem_lem_1702
    have := (ha.isIntegral.sub hI)
    simpa using this.isAlgebraic
  obtain ⟨σ, -, hσ⟩ := ((MatrixLinearNs2372.F.artin_galois_eq_lem_8254 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770) F.toSubfield hc).1 1 ![z] ![z + I]
    (algebraicIndependent_unique_type_iff.2 matrix_linear_mem_lem_1702) (algebraicIndependent_unique_type_iff.2 h_step_hyp_43002)
  have h1 : σ z = z + I := by simpa using hσ 0
  have h2 := hz σ
  have h3 := hz (RingEquiv.refl ℂ)
  rw [h1, map_add, Complex.conj_I] at h2
  simp only [RingEquiv.refl_apply] at h3
  have h4 : (2 : ℂ) * I = 0 := by linear_combination h3 - h2
  simp [Complex.I_ne_zero] at h4

theorem artin_galois_mem_lem_634 {z : ℂ} (hz : ∀ σ : ℂ ≃+* ℂ, conj (σ z) = σ z) (ha : IsIntegral ℚ z) :
    ∀ r ∈ (minpoly ℚ z).rootSet ℂ, conj r = r := by
  intro r hr
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {z}
  haveI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional ha
  have hK : Countable K.toSubfield := by
    show Countable K
    exact (Module.finBasis ℚ K).equivFun.injective.countable
  have hr' : r ∈ (minpoly ℚ z).aroots ℂ := by
    rw [Polynomial.mem_rootSet] at hr
    rw [Polynomial.mem_aroots]
    exact hr
  let ι : K →ₐ[ℚ] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ ha).symm ⟨r, hr'⟩
  obtain ⟨σ, hσ⟩ := (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 K.toSubfield hK).1 ι.toRingHom
  have hg : σ z = r := by
    have h1 := hσ (IntermediateField.AdjoinSimple.gen ℚ z)
    have h2 := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ ha ⟨r, hr'⟩
    exact h1.trans h2
  rw [← hg]
  exact hz σ

theorem artin_galois_eq_lem_8882 : PolynomialRingsStruct412 := by
  intro l _ s hs
  obtain ⟨h_lt_hyp_930⟩ := PureShimura.E.ArtinGaloisNs2094.schemes_curves_eq_lem_1428 (p := l)
  have hz : ∀ c ∈ s, ∀ σ : ℂ ≃+* ℂ, conj (σ (h_lt_hyp_930.symm c)) = σ (h_lt_hyp_930.symm c) := by
    intro c hc σ
    have := hs (h_lt_hyp_930.symm.trans σ) c hc
    rw [Complex.star_def] at this
    simpa using this
  have hint : ∀ c ∈ s, IsIntegral ℚ (h_lt_hyp_930.symm c) := fun c hc => (artin_galois_eq_lem_2478 (hz c hc)).isIntegral
  let P : ℚ[X] := ∏ c ∈ s, minpoly ℚ (h_lt_hyp_930.symm c)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun c hc => minpoly.ne_zero (hint c hc)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ z ∈ P.rootSet ℂ, conj z = z := by
    intro z hz'
    rw [Polynomial.mem_rootSet] at hz'
    obtain ⟨-, h_step_hyp_21172⟩ := hz'
    have : ∏ c ∈ s, aeval z (minpoly ℚ (h_lt_hyp_930.symm c)) = 0 := by
      rw [← map_prod]; exact h_step_hyp_21172
    obtain ⟨c, hc, hc0⟩ := Finset.prod_eq_zero_iff.1 this
    exact artin_galois_mem_lem_634 (hz c hc) (hint c hc) z
      (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (hint c hc), hc0⟩)
  have hmem : ∀ c ∈ s, h_lt_hyp_930.symm c ∈ artinGaloisDef_176 P := by
    intro c hc
    refine IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.2 ⟨hP0, ?_⟩)
    rw [map_prod]
    exact Finset.prod_eq_zero hc (minpoly.aeval ℚ _)
  refine ⟨artinGaloisDef_176 P, inferInstance, artin_galois_le_lem_886 P witt_subspace_prop_of_mvpoly_poly_lem_138, inferInstance,
    h_lt_hyp_930.toRingHom.comp (algebraMap (artinGaloisDef_176 P) ℂ), ?_⟩
  intro c hc
  refine ⟨⟨h_lt_hyp_930.symm c, hmem c hc⟩, ?_⟩
  simp

end PureShimura.E7
