module

public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix15
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Ideal.GoingDown

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
open MvPolynomial

namespace AuxNs4768

variable {ι A : Type} [DecidableEq ι] [CommRing A] (T : Finset ι)

def auxDef_7381 : ι ≃ {l // l ∉ T} ⊕ T :=
  (Equiv.sumCompl (· ∈ T)).symm.trans (Equiv.sumComm _ _)

lemma aux_eq_lem_4270 (j : {l // l ∉ T}) : auxDef_7381 T j.1 = Sum.inl j := by
  simp [auxDef_7381, Equiv.sumCompl_symm_apply_of_neg, j.2]

lemma aux_eq_lem_13175 (t : T) : auxDef_7381 T t.1 = Sum.inr t := by
  simp [auxDef_7381, Equiv.sumCompl_symm_apply_of_pos, t.2]

def split : MvPolynomial ι A ≃ₐ[A] MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  (renameEquiv A (auxDef_7381 T)).trans (sumAlgEquiv A _ _)

lemma eq_of_mvpoly_lem_16 (f : MvPolynomial T A) : split T (rename Subtype.val f) = C f := by
  have h : ((split T).toAlgHom.comp (rename Subtype.val) : MvPolynomial T A →ₐ[A] _) =
      IsScalarTower.toAlgHom A (MvPolynomial T A) _ := by
    ext t
    simp [split, aux_eq_lem_13175, sumAlgEquiv_X_inr]
  simpa using congr($h f)

lemma mvpoly_eq_lem_189 (j : {l // l ∉ T}) (p : MvPolynomial ι A) :
    pderiv j (split T p) = split T (pderiv (j : ι) p) := by
  simp only [split, AlgEquiv.trans_apply, renameEquiv_apply, pderiv_sumAlgEquiv]
  rw [← aux_eq_lem_4270, pderiv_rename (auxDef_7381 T).injective]

variable [Fintype ι] (ρ : ι → MvPolynomial ι A)

def equations (i : {l // l ∉ T}) : MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  split T (ρ i)

abbrev mvpolyIdealDef_17 := MvPolynomial {l // l ∉ T} (MvPolynomial T A) ⧸ Ideal.span (Set.range (equations T ρ))

def aux_decl_393 : Algebra.PreSubmersivePresentation (MvPolynomial T A) (mvpolyIdealDef_17 T ρ) {l // l ∉ T} {l // l ∉ T} :=
  .naive id Function.injective_id

lemma ideal_eq_lem_52 :
    (aux_decl_393 T ρ).jacobian = Ideal.Quotient.mk _ (split T (mvpolyMatrixDetDef_9 T ρ)) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have hM : (aux_decl_393 T ρ).jacobiMatrix =
      (Matrix.map (fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)) (split T)).transpose := by
    ext i j : 1
    change _ = split T (pderiv (i : ι) (ρ j))
    simp [aux_decl_393, equations, mvpoly_eq_lem_189]
  have h := RingHom.map_det (split T).toRingHom fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)
  rw [hM, Matrix.det_transpose, mvpolyMatrixDetDef_9]
  exact congrArg (Ideal.Quotient.mk _) h.symm

abbrev localizationDef := Localization.Away (aux_decl_393 T ρ).jacobian

instance flat : Module.Flat (MvPolynomial T A) (localizationDef T ρ) := by
  have hunit : IsUnit ((Algebra.PreSubmersivePresentation.localizationAway (localizationDef T ρ)
      (aux_decl_393 T ρ).jacobian).comp (aux_decl_393 T ρ)).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    have h := IsLocalization.map_units (localizationDef T ρ)
      (⟨_, 1, pow_one _⟩ : Submonoid.powers (aux_decl_393 T ρ).jacobian)
    exact h.mul h
  have : Algebra.IsStandardSmooth (MvPolynomial T A) (localizationDef T ρ) :=
    ⟨_, _, inferInstance, inferInstance, ⟨⟨_, hunit⟩⟩⟩
  exact Algebra.Smooth.flat _ _

end AuxNs4768
open AuxNs4768 in
theorem aux_lem_5840 : AuxNs4768 := by
  intro ι A _ _ _ _ T ρ P hP hρ aux_sym_5952
  let J := Ideal.span (Set.range (equations T ρ))
  let P' : Ideal (MvPolynomial {l // l ∉ T} (MvPolynomial T A)) := P.comap (split T).symm
  have hP' : P'.IsPrime := Ideal.comap_isPrime _ _
  have hJP : J ≤ P' := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simpa [P', equations] using hρ i i.2
  have aux_sym_5181 : RingHom.ker (Ideal.Quotient.mk J) ≤ P' := by rw [Ideal.mk_ker]; exact hJP
  let P'' := P'.map (Ideal.Quotient.mk J)
  have hP'' : P''.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective aux_sym_5181
  have hcomap : P''.comap (Ideal.Quotient.mk J) = P' := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 aux_sym_5181]
  have hr : (aux_decl_393 T ρ).jacobian ∉ P'' := by
    rw [ideal_eq_lem_52]
    intro h
    have h' : split T (mvpolyMatrixDetDef_9 T ρ) ∈ P' := by rw [← hcomap]; exact h
    exact aux_sym_5952 (by simpa [P'] using h')
  have hdisj : Disjoint (Submonoid.powers (aux_decl_393 T ρ).jacobian : Set (mvpolyIdealDef_17 T ρ)) P'' := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ h
    exact hr (hP''.mem_of_pow_mem n h)
  let PB := P''.map (algebraMap (mvpolyIdealDef_17 T ρ) (localizationDef T ρ))
  have h_step_55255 : PB.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ _ hP'' hdisj
  have h_step_31812 : PB.under (mvpolyIdealDef_17 T ρ) = P'' := IsLocalization.under_map_of_isPrime_disjoint _ _ hP'' hdisj
  have : Algebra.HasGoingDown (MvPolynomial T A) (localizationDef T ρ) := Algebra.HasGoingDown.of_flat
  obtain ⟨Q, h_step_12739, hQ, h_step_18974⟩ : ∃ Q ≤ PB, Q.IsPrime ∧ Q.under (MvPolynomial T A) = ⊥ := by
    by_cases h : PB.under (MvPolynomial T A) = ⊥
    · exact ⟨PB, le_rfl, h_step_55255, h⟩
    · obtain ⟨Q, h_step_12739, hQ, h_step_3913⟩ := Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt
        (p := (⊥ : Ideal (MvPolynomial T A))) PB (bot_lt_iff_ne_bot.2 h)
      exact ⟨Q, h_step_12739, hQ, h_step_3913.over.symm⟩
  let φ : MvPolynomial ι A →+* localizationDef T ρ :=
    (algebraMap (mvpolyIdealDef_17 T ρ) (localizationDef T ρ)).comp ((Ideal.Quotient.mk J).comp (split T).toRingHom)
  refine ⟨Q.comap φ, Ideal.comap_isPrime _ _, fun x hx => ?_, fun i hi => ?_, fun f hf => ?_⟩
  · have h1 : Ideal.Quotient.mk J (split T x) ∈ P'' := by rw [← h_step_31812]; exact h_step_12739 hx
    have h2 : split T x ∈ P' := by rw [← hcomap]; exact h1
    simpa [P'] using h2
  · have h0 : Ideal.Quotient.mk J (split T (ρ i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩)
    change algebraMap (mvpolyIdealDef_17 T ρ) (localizationDef T ρ) (Ideal.Quotient.mk J (split T (ρ i))) ∈ Q
    rw [h0, map_zero]
    exact Q.zero_mem
  · have h1 : φ (rename Subtype.val f) = algebraMap (MvPolynomial T A) (localizationDef T ρ) f := by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial T A) (mvpolyIdealDef_17 T ρ) (localizationDef T ρ)]
      change algebraMap (mvpolyIdealDef_17 T ρ) (localizationDef T ρ) (Ideal.Quotient.mk J (split T (rename Subtype.val f))) = _
      rw [eq_of_mvpoly_lem_16]
      rfl
    have h2 : f ∈ Q.under (MvPolynomial T A) := by
      rw [Ideal.under, Ideal.mem_comap, ← h1]
      exact hf
    rwa [h_step_18974, Ideal.mem_bot] at h2

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
