import Mathlib
import Proofs.Galois.GaloisNumberFieldMatrix41
import Proofs.Galois.GaloisNumberFieldValuation8
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Polynomial Complex ComplexConjugate NumberField

def intermediateFieldPolyComplexDef (P : ℚ[X]) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)

instance h_step_17741 (P : ℚ[X]) : IsSplittingField ℚ (intermediateFieldPolyComplexDef P) P :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance h_step_21877 (P : ℚ[X]) : FiniteDimensional ℚ (intermediateFieldPolyComplexDef P) := IsSplittingField.finiteDimensional _ P

instance h_step_44960 (P : ℚ[X]) : Normal ℚ (intermediateFieldPolyComplexDef P) := Normal.of_isSplittingField P

instance h_step_8095 (P : ℚ[X]) : IsGalois ℚ (intermediateFieldPolyComplexDef P) := isGalois_iff.2 ⟨inferInstance, inferInstance⟩

instance h_step_48991 (P : ℚ[X]) : NumberField (intermediateFieldPolyComplexDef P) := {}

theorem of_poly_complex_lem_6 (P : ℚ[X]) (h : ∀ z ∈ P.rootSet ℂ, conj z = z) : IsTotallyReal (intermediateFieldPolyComplexDef P) := by
  have hle : intermediateFieldPolyComplexDef P ≤ (Complex.ofRealAm.restrictScalars ℚ).fieldRange := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    intro z hz
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (h z hz)
    exact ⟨r, hr.symm⟩
  have hR : ∀ x ∈ intermediateFieldPolyComplexDef P, conj x = x := by
    intro x hx
    obtain ⟨r, hr⟩ := hle hx
    rw [← hr]
    exact Complex.conj_ofReal r
  constructor
  intro w
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext x
  have hφ := (AlgHom.fieldRange_of_normal (E := intermediateFieldPolyComplexDef P) w.embedding.toRatAlgHom).le
  have hx : w.embedding x ∈ intermediateFieldPolyComplexDef P := hφ ⟨x, rfl⟩
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
  exact hR _ hx

theorem of_ring_hom_complex_lem_17 {z : ℂ} (hz : ∀ σ : ℂ ≃+* ℂ, conj (σ z) = σ z) : IsAlgebraic ℚ z := by
  by_contra hna
  let F : IntermediateField ℚ ℂ := ⊥
  have hc : Countable F.toSubfield := by
    have hs : ((F.toSubfield : Subfield ℂ) : Set ℂ) ⊆ Set.range (algebraMap ℚ ℂ) :=
      fun x hx => IntermediateField.mem_bot.1 hx
    exact ((Set.countable_range _).mono hs).to_subtype
  have aux_sym_6778 : Transcendental F.toSubfield z := by
    intro ha
    exact hna (IsAlgebraic.restrictScalars (R := ℚ) (S := F) ha)
  have hI : IsIntegral F.toSubfield I := by
    refine ⟨X ^ 2 + 1, ?_, ?_⟩
    · exact (monic_X_pow 2).add_of_left (by rw [degree_one, degree_X_pow]; norm_num)
    · simp
  have h_step_37980 : Transcendental F.toSubfield (z + I) := by
    intro ha
    apply aux_sym_6778
    have := (ha.isIntegral.sub hI)
    simpa using this.isAlgebraic
  obtain ⟨σ, -, hσ⟩ := ((aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728) F.toSubfield hc).1 1 ![z] ![z + I]
    (algebraicIndependent_unique_type_iff.2 aux_sym_6778) (algebraicIndependent_unique_type_iff.2 h_step_37980)
  have h1 : σ z = z + I := by simpa using hσ 0
  have h2 := hz σ
  have h3 := hz (RingEquiv.refl ℂ)
  rw [h1, map_add, Complex.conj_I] at h2
  simp only [RingEquiv.refl_apply] at h3
  have h4 : (2 : ℂ) * I = 0 := by linear_combination h3 - h2
  simp [Complex.I_ne_zero] at h4

theorem complex_eq_of_ring_hom_lem_9 {z : ℂ} (hz : ∀ σ : ℂ ≃+* ℂ, conj (σ z) = σ z) (ha : IsIntegral ℚ z) :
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
  obtain ⟨σ, hσ⟩ := (aux_sym_9078.F.aux_lem_3728 K.toSubfield hK).1 ι.toRingHom
  have hg : σ z = r := by
    have h1 := hσ (IntermediateField.AdjoinSimple.gen ℚ z)
    have h2 := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ ha ⟨r, hr'⟩
    exact h1.trans h2
  rw [← hg]
  exact hz σ

theorem aux_lem_28049 : auxDef_12483 := by
  intro l _ s hs
  obtain ⟨h_step_23458⟩ := aux_sym_6671.E.AuxNs4533.aux_lem_11617 (p := l)
  have hz : ∀ c ∈ s, ∀ σ : ℂ ≃+* ℂ, conj (σ (h_step_23458.symm c)) = σ (h_step_23458.symm c) := by
    intro c hc σ
    have := hs (h_step_23458.symm.trans σ) c hc
    rw [Complex.star_def] at this
    simpa using this
  have hint : ∀ c ∈ s, IsIntegral ℚ (h_step_23458.symm c) := fun c hc => (of_ring_hom_complex_lem_17 (hz c hc)).isIntegral
  let P : ℚ[X] := ∏ c ∈ s, minpoly ℚ (h_step_23458.symm c)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun c hc => minpoly.ne_zero (hint c hc)
  have aux_sym_5102 : ∀ z ∈ P.rootSet ℂ, conj z = z := by
    intro z hz'
    rw [Polynomial.mem_rootSet] at hz'
    obtain ⟨-, h_step_18726⟩ := hz'
    have : ∏ c ∈ s, aeval z (minpoly ℚ (h_step_23458.symm c)) = 0 := by
      rw [← map_prod]; exact h_step_18726
    obtain ⟨c, hc, hc0⟩ := Finset.prod_eq_zero_iff.1 this
    exact complex_eq_of_ring_hom_lem_9 (hz c hc) (hint c hc) z
      (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (hint c hc), hc0⟩)
  have hmem : ∀ c ∈ s, h_step_23458.symm c ∈ intermediateFieldPolyComplexDef P := by
    intro c hc
    refine IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.2 ⟨hP0, ?_⟩)
    rw [map_prod]
    exact Finset.prod_eq_zero hc (minpoly.aeval ℚ _)
  refine ⟨intermediateFieldPolyComplexDef P, inferInstance, of_poly_complex_lem_6 P aux_sym_5102, inferInstance,
    h_step_23458.toRingHom.comp (algebraMap (intermediateFieldPolyComplexDef P) ℂ), ?_⟩
  intro c hc
  refine ⟨⟨h_step_23458.symm c, hmem c hc⟩, ?_⟩
  simp

end aux_sym_6671.E7
