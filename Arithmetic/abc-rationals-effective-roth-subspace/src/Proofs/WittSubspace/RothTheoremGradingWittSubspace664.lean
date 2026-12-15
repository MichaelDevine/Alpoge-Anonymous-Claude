import Proofs.WittSubspace.RothTheoremWittSubspace418

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Grading
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

omit [Fact p.Prime] in
def wittSubspaceDef_664 (v : ConvexMeasureNs106 (wittPrimeDef_20 n)) : ℤ := (p : ℤ) ^ v.1.2

def wittSubspaceDef_498 : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) where
  F N := (weightedHomogeneousSubmodule (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_664 p n) N).toAddSubgroup
  one := show IsWeightedHomogeneous (wittSubspaceDef_664 p n) (1 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) 0 from
    isWeightedHomogeneous_one _ _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from
      IsWeightedHomogeneous.mul ha hb

theorem weighted_homog_iff_lem_4 {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)} {N : ℤ} :
    P ∈ (wittSubspaceDef_498 p n).F N ↔ IsWeightedHomogeneous (wittSubspaceDef_664 p n) P N := Iff.rfl

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_3108 (a : CombinatoricsGraphNs4 (wittPrimeDef_20 n)) :
    deg_ne_lem p 1 a = (Finsupp.weight (wittSubspaceDef_664 p n) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum,
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only
      [val_iff_lem_160, wittSubspaceDef_664, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Int.cast_mul,
      Int.cast_pow,
    Int.cast_natCast, wittPrimeDef_20]
  ring

theorem witt_subspace_mem_lem_604 {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)} {N : ℤ}
    (hP : P ∈ (wittSubspaceDef_498 p n).F N) :
    P ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((N : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport (MatrixLinearNs370.AlgClosureLoc6 p) {a | deg_ne_lem p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  show deg_ne_lem p 1 a = _
  rw [witt_subspace_eq_lem_3108, (weighted_homog_iff_lem_4 p n).1 hP (mem_support_iff.1 ha)]

theorem witt_subspace_mem_lem_322 (c : MatrixLinearNs370.AlgClosureLoc6 p) :
    algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) c ∈ (wittSubspaceDef_498 p n).F 0 := by
  rw [weighted_homog_iff_lem_4, MvPolynomial.algebraMap_eq]
  exact isWeightedHomogeneous_C _ _

theorem witt_subspace_prop_lem_208 (l : Fin 2) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_498 p n) 1 m (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) l) := fun j _ => by
  by_cases h : j < n
  · have e : (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]; exact dif_pos h
    rw [e, one_mul]
    exact (weighted_homog_iff_lem_4 p n).2 (isWeightedHomogeneous_X _ _ _)
  · have e : (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff j = 0 := by
      simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]; exact dif_neg h
    rw [e]; exact zero_mem _

end Grading

section Substitution
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

def wittMatrixDef_10 (B : Matrix (Fin 2) (Fin 2) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →ₐ[MatrixLinearNs370.AlgClosureLoc6 p] CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) :=
  aeval fun v => (WittJetPolynomials.arithmeticAction B (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) v.1.1).coeff v.1.2

variable {p n}

theorem coeff_eq_of_witt_matrix_lem_2 (B : Matrix (Fin 2) (Fin 2) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (v : ConvexMeasureNs106 (wittPrimeDef_20 n)) :
    wittMatrixDef_10 p n B (X v) = (WittJetPolynomials.arithmeticAction B (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) v.1.1).coeff v.1.2 := by
  rw [wittMatrixDef_10, aeval_X]

theorem coeff_eq_lem_846 (l : Fin 2) {j : ℕ} (h : j < n) :
    (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff j = X ⟨(l, j), h⟩ := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]; exact dif_pos h

theorem witt_subspace_eq_of_witt_matrix_lem_30 (B C : Matrix (Fin 2) (Fin 2) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) :
    (wittMatrixDef_10 p n B).comp (wittMatrixDef_10 p n C) = wittMatrixDef_10 p n (C * B) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, coeff_eq_of_witt_matrix_lem_2, coeff_eq_of_witt_matrix_lem_2, ← WittJetPolynomials.core_arithmetic_eq_lem_6568]
  have mvpoly_poly_coeff_eq_lem_106 : wittMatrixDef_10 p n B ((WittJetPolynomials.arithmeticAction C (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) v.1.1).coeff v.1.2) =
      (WittVector.map
          (wittMatrixDef_10 p n B : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n))
        (WittJetPolynomials.arithmeticAction C (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) v.1.1)).coeff v.1.2 := by
    rw [WittVector.map_coeff]; rfl
  rw [mvpoly_poly_coeff_eq_lem_106, WittJetPolynomials.matrix_linear_eq_lem_50]
  have ht : ∀ i, WittVector.truncate n
      (WittVector.map
          (wittMatrixDef_10 p n B : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n))
        (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) i)) =
      WittVector.truncate n (WittJetPolynomials.arithmeticAction B (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) i) := fun i => by
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
        coeff_eq_lem_846 i j.2]
    exact coeff_eq_of_witt_matrix_lem_2 B _
  have h := congrArg (TruncatedWittVector.coeff (⟨v.1.2, v.2⟩ : Fin n))
      (WittJetPolynomials.witt_eq_of_matrix_lem C ht v.1.1)
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

theorem witt_matrix_eq_lem_2 : wittMatrixDef_10 p n (1 : Matrix (Fin 2) (Fin 2) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) =
    AlgHom.id (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [coeff_eq_of_witt_matrix_lem_2, WittJetPolynomials.core_arithmetic_eq_lem_248, AlgHom.id_apply, coeff_eq_lem_846 v.1.1 v.2]
  rfl

theorem inj_prop_of_witt_matrix_lem {B : Matrix (Fin 2) (Fin 2) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))}
    (hB : IsUnit B.det) :
    Function.Injective (wittMatrixDef_10 p n B) := by
  have h : (wittMatrixDef_10 p n B⁻¹).comp (wittMatrixDef_10 p n B) =
      AlgHom.id (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)) := by
    rw [witt_subspace_eq_of_witt_matrix_lem_30, Matrix.mul_nonsing_inv _ hB, witt_matrix_eq_lem_2]
  exact Function.LeftInverse.injective (g := wittMatrixDef_10 p n B⁻¹) fun Q => by
    simpa using DFunLike.congr_fun h Q

theorem coeff_mem_of_witt_matrix_lem_16 (B : Matrix (Fin 2) (Fin 2) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (v : ConvexMeasureNs106 (wittPrimeDef_20 n)) :
    (WittJetPolynomials.arithmeticAction B (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) v.1.1).coeff v.1.2 ∈
      (wittSubspaceDef_498 p n).F (wittSubspaceDef_664 p n v) := by
  have h := WittJetPolynomials.LinearRecurrenceNs54.arithmeticAction (witt_subspace_mem_lem_322 p n) B
    (fun i => witt_subspace_prop_lem_208 p n i v.1.2) v.1.1 v.1.2 le_rfl
  rw [one_mul] at h
  exact h

theorem weighted_homog_prop_of_witt_matrix_lem
    (B : Matrix (Fin 2) (Fin 2) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (a : CombinatoricsGraphNs4 (wittPrimeDef_20 n)) (c : MatrixLinearNs370.AlgClosureLoc6 p) :
    IsWeightedHomogeneous (wittSubspaceDef_664 p n) (wittMatrixDef_10 p n B (monomial a c))
      (Finsupp.weight (wittSubspaceDef_664 p n) a) := by
  have mvpoly_poly_tot_deg_le_lem_206 := IsWeightedHomogeneous.prod a.support
    (fun v => (WittJetPolynomials.arithmeticAction B (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) v.1.1).coeff v.1.2 ^ a v)
    (fun v => a v • wittSubspaceDef_664 p n v)
    fun v _ => ((weighted_homog_iff_lem_4 p n).1 (coeff_mem_of_witt_matrix_lem_16 B v)).pow (a v)
  have h := (isWeightedHomogeneous_C (wittSubspaceDef_664 p n) c).mul mvpoly_poly_tot_deg_le_lem_206
  rw [zero_add] at h
  rw [wittMatrixDef_10, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.weight_apply]
  exact h

theorem witt_subspace_mem_of_witt_matrix_lem_6 (B : Matrix (Fin 2) (Fin 2) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) {γ : ℝ}
    {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)} (hQ : Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ) :
    wittMatrixDef_10 p n B Q ∈ submoduleAbsDef_16 p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 a = γ := ((mem_restrictSupport_iff _).1 hQ) ha
  have h := witt_subspace_mem_lem_604 p n
    ((weighted_homog_iff_lem_4 p n).2 (weighted_homog_prop_of_witt_matrix_lem B a (Q.coeff a)))
  rwa [← witt_subspace_eq_lem_3108, IsPolyCoeffNatDegLePred6] at h

theorem witt_subspace_eq_of_witt_matrix_lem_16 (B : Matrix (Fin 2) (Fin 2) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) :
    (wittMatrixDef_10 p n B).comp
        (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n) (fun _ => threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 0)) =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Unit => n)
          (fun _ => WittJetPolynomials.arithmeticAction B (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) 0) := by
  refine MvPolynomial.algHom_ext fun w => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  rw [coeff_eq_lem_846 0 w.2]
  exact coeff_eq_of_witt_matrix_lem_2 B _

theorem witt_subspace_eq_of_witt_matrix_lem_32 (B : Matrix (Fin 2) (Fin 2) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) :
    WittJetPolynomials.arithmeticAction B (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p)) 0 = wittWittPrimeDef p n (B 0 0) (B 0 1) := by
  simp only [WittJetPolynomials.arithmeticAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, WittJetPolynomials.IsAbelianHeightsLePred24, wittWittPrimeDef]

theorem witt_subspace_mem_of_witt_matrix_lem_4 (B : Matrix (Fin 2) (Fin 2) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) {t : ℝ}
    {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n)}
    (hQ : Q ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 0) t) :
    wittMatrixDef_10 p n B Q ∈ idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n (B 0 0) (B 0 1)) t := by
  have hle : idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (threeSiteGhzOrWittVar p (wittPrimeDef_20 n) (MatrixLinearNs370.AlgClosureLoc6 p) 0) t ≤
      (idealWittPrimeDef p (MatrixLinearNs370.AlgClosureLoc6 p) (wittPrimeDef_20 n) n (wittWittPrimeDef p n (B 0 0) (B 0 1)) t).comap
          (wittMatrixDef_10 p n B) := by
    refine Ideal.span_le.2 fun g hg => ?_
    obtain ⟨P, hP, rfl⟩ := hg
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.subset_span (Submodule.mem_map.2 ⟨P, hP, ?_⟩)
    have e := DFunLike.congr_fun (witt_subspace_eq_of_witt_matrix_lem_16 (n := n) B) P
    rw [AlgHom.comp_apply, witt_subspace_eq_of_witt_matrix_lem_32] at e
    simpa using e.symm
  exact hle hQ

end Substitution

theorem witt_matrix_det_exists_lem : IsWittPrimeInjExistsPred := by
  intro p _ n α β h
  obtain ⟨B, hB, h0, h1⟩ : ∃ B : Matrix (Fin 2) (Fin 2) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)),
      IsUnit B.det ∧ B 0 0 = α ∧ B 0 1 = β := by
    rcases h with hα | hβ
    · refine ⟨!![α, β; 0, 1], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
      exact WittVector.isUnit_of_coeff_zero_ne_zero α hα
    · refine ⟨!![α, β; 1, 0], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_zero, mul_one, zero_sub]
      exact (WittVector.isUnit_of_coeff_zero_ne_zero β hβ).neg
  subst h0 h1
  exact ⟨wittMatrixDef_10 p n B, inj_prop_of_witt_matrix_lem hB, fun γ Q hQ => witt_subspace_mem_of_witt_matrix_lem_6 B hQ,
    fun t Q hQ => witt_subspace_mem_of_witt_matrix_lem_4 B hQ⟩

end ExplicitBounds.RothTheorem
