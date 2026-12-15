module

public import Proofs.ArtinGalois.PolynomialRingsNs1968MvpolyPolyMvpoly
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Ideal.GoingDown

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open MvPolynomial

namespace MatrixLinearNs1908

variable {ι A : Type} [DecidableEq ι] [CommRing A] (T : Finset ι)

def matrixLinearDef_814 : ι ≃ {l // l ∉ T} ⊕ T :=
  (Equiv.sumCompl (· ∈ T)).symm.trans (Equiv.sumComm _ _)

lemma matrix_linear_eq_lem_3536 (j : {l // l ∉ T}) : matrixLinearDef_814 T j.1 = Sum.inl j := by
  simp [matrixLinearDef_814, Equiv.sumCompl_symm_apply_of_neg, j.2]

lemma mvpoly_poly_eq_lem_2104 (t : T) : matrixLinearDef_814 T t.1 = Sum.inr t := by
  simp [matrixLinearDef_814, Equiv.sumCompl_symm_apply_of_pos, t.2]

def split : MvPolynomial ι A ≃ₐ[A] MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  (renameEquiv A (matrixLinearDef_814 T)).trans (sumAlgEquiv A _ _)

lemma mvpoly_poly_eq_lem_166 (f : MvPolynomial T A) : split T (rename Subtype.val f) = C f := by
  have h : ((split T).toAlgHom.comp (rename Subtype.val) : MvPolynomial T A →ₐ[A] _) =
      IsScalarTower.toAlgHom A (MvPolynomial T A) _ := by
    ext t
    simp [split, mvpoly_poly_eq_lem_2104, sumAlgEquiv_X_inr]
  simpa using congr($h f)

lemma deriv_eq_of_mvpoly_poly_lem_162 (j : {l // l ∉ T}) (p : MvPolynomial ι A) :
    pderiv j (split T p) = split T (pderiv (j : ι) p) := by
  simp only [split, AlgEquiv.trans_apply, renameEquiv_apply, pderiv_sumAlgEquiv]
  rw [← matrix_linear_eq_lem_3536, pderiv_rename (matrixLinearDef_814 T).injective]

variable [Fintype ι] (ρ : ι → MvPolynomial ι A)

def equations (i : {l // l ∉ T}) : MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  split T (ρ i)

abbrev mvpolyPolyDef_514 := MvPolynomial {l // l ∉ T} (MvPolynomial T A) ⧸ Ideal.span (Set.range (equations T ρ))

def mvpolyPolyIdealDef_4 : Algebra.PreSubmersivePresentation (MvPolynomial T A) (mvpolyPolyDef_514 T ρ) {l // l ∉ T} {l // l ∉ T} :=
  .naive id Function.injective_id

lemma ideal_eq_lem_364 :
    (mvpolyPolyIdealDef_4 T ρ).jacobian = Ideal.Quotient.mk _ (split T (mvpolyPolyMvpolyDef_112 T ρ)) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have hM : (mvpolyPolyIdealDef_4 T ρ).jacobiMatrix =
      (Matrix.map (fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)) (split T)).transpose := by
    ext i j : 1
    change _ = split T (pderiv (i : ι) (ρ j))
    simp [mvpolyPolyIdealDef_4, equations, deriv_eq_of_mvpoly_poly_lem_162]
  have h := RingHom.map_det (split T).toRingHom fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)
  rw [hM, Matrix.det_transpose, mvpolyPolyMvpolyDef_112]
  exact congrArg (Ideal.Quotient.mk _) h.symm

abbrev mvpolyPolyDef_230 := Localization.Away (mvpolyPolyIdealDef_4 T ρ).jacobian

instance flat : Module.Flat (MvPolynomial T A) (mvpolyPolyDef_230 T ρ) := by
  have hunit : IsUnit ((Algebra.PreSubmersivePresentation.localizationAway (mvpolyPolyDef_230 T ρ)
      (mvpolyPolyIdealDef_4 T ρ).jacobian).comp (mvpolyPolyIdealDef_4 T ρ)).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    have h := IsLocalization.map_units (mvpolyPolyDef_230 T ρ)
      (⟨_, 1, pow_one _⟩ : Submonoid.powers (mvpolyPolyIdealDef_4 T ρ).jacobian)
    exact h.mul h
  have : Algebra.IsStandardSmooth (MvPolynomial T A) (mvpolyPolyDef_230 T ρ) :=
    ⟨_, _, inferInstance, inferInstance, ⟨⟨_, hunit⟩⟩⟩
  exact Algebra.Smooth.flat _ _

end MatrixLinearNs1908
open MatrixLinearNs1908 in
theorem matrix_linear_eq_lem_2458 : MatrixLinearNs1908 := by
  intro ι A _ _ _ _ T ρ P hP hρ matrix_eq_zero_lem_168
  let J := Ideal.span (Set.range (equations T ρ))
  let P' : Ideal (MvPolynomial {l // l ∉ T} (MvPolynomial T A)) := P.comap (split T).symm
  have hP' : P'.IsPrime := Ideal.comap_isPrime _ _
  have hJP : J ≤ P' := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simpa [P', equations] using hρ i i.2
  have det_exists_lem_30 : RingHom.ker (Ideal.Quotient.mk J) ≤ P' := by rw [Ideal.mk_ker]; exact hJP
  let P'' := P'.map (Ideal.Quotient.mk J)
  have hP'' : P''.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective det_exists_lem_30
  have hcomap : P''.comap (Ideal.Quotient.mk J) = P' := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 det_exists_lem_30]
  have hr : (mvpolyPolyIdealDef_4 T ρ).jacobian ∉ P'' := by
    rw [ideal_eq_lem_364]
    intro h
    have h' : split T (mvpolyPolyMvpolyDef_112 T ρ) ∈ P' := by rw [← hcomap]; exact h
    exact matrix_eq_zero_lem_168 (by simpa [P'] using h')
  have hdisj : Disjoint (Submonoid.powers (mvpolyPolyIdealDef_4 T ρ).jacobian : Set (mvpolyPolyDef_514 T ρ)) P'' := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ h
    exact hr (hP''.mem_of_pow_mem n h)
  let PB := P''.map (algebraMap (mvpolyPolyDef_514 T ρ) (mvpolyPolyDef_230 T ρ))
  have h_le_hyp_15198 : PB.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ _ hP'' hdisj
  have h_eq_hyp_5534 : PB.under (mvpolyPolyDef_514 T ρ) = P'' := IsLocalization.under_map_of_isPrime_disjoint _ _ hP'' hdisj
  have : Algebra.HasGoingDown (MvPolynomial T A) (mvpolyPolyDef_230 T ρ) := Algebra.HasGoingDown.of_flat
  obtain ⟨Q, h_mem_hyp_1032, hQ, h_ne_hyp_150⟩ : ∃ Q ≤ PB, Q.IsPrime ∧ Q.under (MvPolynomial T A) = ⊥ := by
    by_cases h : PB.under (MvPolynomial T A) = ⊥
    · exact ⟨PB, le_rfl, h_le_hyp_15198, h⟩
    · obtain ⟨Q, h_mem_hyp_1032, hQ, h_le_hyp_1082⟩ := Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt
        (p := (⊥ : Ideal (MvPolynomial T A))) PB (bot_lt_iff_ne_bot.2 h)
      exact ⟨Q, h_mem_hyp_1032, hQ, h_le_hyp_1082.over.symm⟩
  let φ : MvPolynomial ι A →+* mvpolyPolyDef_230 T ρ :=
    (algebraMap (mvpolyPolyDef_514 T ρ) (mvpolyPolyDef_230 T ρ)).comp ((Ideal.Quotient.mk J).comp (split T).toRingHom)
  refine ⟨Q.comap φ, Ideal.comap_isPrime _ _, fun x hx => ?_, fun i hi => ?_, fun f hf => ?_⟩
  · have h1 : Ideal.Quotient.mk J (split T x) ∈ P'' := by rw [← h_eq_hyp_5534]; exact h_mem_hyp_1032 hx
    have h2 : split T x ∈ P' := by rw [← hcomap]; exact h1
    simpa [P'] using h2
  · have h0 : Ideal.Quotient.mk J (split T (ρ i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩)
    change algebraMap (mvpolyPolyDef_514 T ρ) (mvpolyPolyDef_230 T ρ) (Ideal.Quotient.mk J (split T (ρ i))) ∈ Q
    rw [h0, map_zero]
    exact Q.zero_mem
  · have h1 : φ (rename Subtype.val f) = algebraMap (MvPolynomial T A) (mvpolyPolyDef_230 T ρ) f := by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial T A) (mvpolyPolyDef_514 T ρ) (mvpolyPolyDef_230 T ρ)]
      change algebraMap (mvpolyPolyDef_514 T ρ) (mvpolyPolyDef_230 T ρ) (Ideal.Quotient.mk J (split T (rename Subtype.val f))) = _
      rw [mvpoly_poly_eq_lem_166]
      rfl
    have h2 : f ∈ Q.under (MvPolynomial T A) := by
      rw [Ideal.under, Ideal.mem_comap, ← h1]
      exact hf
    rwa [h_ne_hyp_150, Ideal.mem_bot] at h2

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
