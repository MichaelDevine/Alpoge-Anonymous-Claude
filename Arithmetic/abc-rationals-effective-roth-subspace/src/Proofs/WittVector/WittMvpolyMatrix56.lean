import Proofs.WittVector.WittMvpolyAlgHom10

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Grading
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

omit [Fact p.Prime] in
def auxDef_8645 (v : aux_sym_384 (auxDef_9200 n)) : ℤ := (p : ℤ) ^ v.1.2

def auxDef_6268 : aux_sym_6310.aux_sym_6440 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) where
  F N := (weightedHomogeneousSubmodule (aux_sym_1256.aux_sym_7932 p) (auxDef_8645 p n) N).toAddSubgroup
  one := show IsWeightedHomogeneous (auxDef_8645 p n) (1 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) 0 from
    isWeightedHomogeneous_one _ _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from
      IsWeightedHomogeneous.mul ha hb

theorem aux_iff_lem_1908 {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)} {N : ℤ} :
    P ∈ (auxDef_6268 p n).F N ↔ IsWeightedHomogeneous (auxDef_8645 p n) P N := Iff.rfl

omit [Fact p.Prime] in
theorem finsupp_eq_lem_158 (a : aux_sym_87 (auxDef_9200 n)) :
    aux_sym_377 p 1 a = (Finsupp.weight (auxDef_8645 p n) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [aux_sym_377, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum,
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only
      [aux_sym_3308, auxDef_8645, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Int.cast_mul,
      Int.cast_pow,
    Int.cast_natCast, auxDef_9200]
  ring

theorem aux_mem_lem_2544 {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)} {N : ℤ}
    (hP : P ∈ (auxDef_6268 p n).F N) :
    P ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 ((N : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport (aux_sym_1256.aux_sym_7932 p) {a | aux_sym_377 p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  show aux_sym_377 p 1 a = _
  rw [finsupp_eq_lem_158, (aux_iff_lem_1908 p n).1 hP (mem_support_iff.1 ha)]

theorem alg_hom_mem_lem_35 (c : aux_sym_1256.aux_sym_7932 p) :
    algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) c ∈ (auxDef_6268 p n).F 0 := by
  rw [aux_iff_lem_1908, MvPolynomial.algebraMap_eq]
  exact isWeightedHomogeneous_C _ _

theorem aux_lem_7089 (l : Fin 2) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (auxDef_6268 p n) 1 m (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) l) := fun j _ => by
  by_cases h : j < n
  · have e : (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [aux_sym_3790, WittVector.coeff_mk]; exact dif_pos h
    rw [e, one_mul]
    exact (aux_iff_lem_1908 p n).2 (isWeightedHomogeneous_X _ _ _)
  · have e : (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) l).coeff j = 0 := by
      simp only [aux_sym_3790, WittVector.coeff_mk]; exact dif_neg h
    rw [e]; exact zero_mem _

end Grading

section Substitution
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

def wittMatrixAlgHomDef (B : Matrix (Fin 2) (Fin 2) (WittVector p (aux_sym_1256.aux_sym_7932 p))) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) :=
  aeval fun v => (aux_sym_6310.aux_sym_47 B (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) v.1.1).coeff v.1.2

variable {p n}

theorem coeff_eq_of_witt_matrix_lem_2 (B : Matrix (Fin 2) (Fin 2) (WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (v : aux_sym_384 (auxDef_9200 n)) :
    wittMatrixAlgHomDef p n B (X v) = (aux_sym_6310.aux_sym_47 B (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) v.1.1).coeff v.1.2 := by
  rw [wittMatrixAlgHomDef, aeval_X]

theorem aux_sym_9336 (l : Fin 2) {j : ℕ} (h : j < n) :
    (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) l).coeff j = X ⟨(l, j), h⟩ := by
  simp only [aux_sym_3790, WittVector.coeff_mk]; exact dif_pos h

theorem eq_of_witt_matrix_lem_6 (B C : Matrix (Fin 2) (Fin 2) (WittVector p (aux_sym_1256.aux_sym_7932 p))) :
    (wittMatrixAlgHomDef p n B).comp (wittMatrixAlgHomDef p n C) = wittMatrixAlgHomDef p n (C * B) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, coeff_eq_of_witt_matrix_lem_2, coeff_eq_of_witt_matrix_lem_2, ← aux_sym_6310.aux_sym_2966]
  have aux_sym_5060 : wittMatrixAlgHomDef p n B ((aux_sym_6310.aux_sym_47 C (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) v.1.1).coeff v.1.2) =
      (WittVector.map
          (wittMatrixAlgHomDef p n B : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))
        (aux_sym_6310.aux_sym_47 C (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) v.1.1)).coeff v.1.2 := by
    rw [WittVector.map_coeff]; rfl
  rw [aux_sym_5060, aux_sym_6310.aux_lem_148]
  have ht : ∀ i, WittVector.truncate n
      (WittVector.map
          (wittMatrixAlgHomDef p n B : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))
        (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) i)) =
      WittVector.truncate n (aux_sym_6310.aux_sym_47 B (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) i) := fun i => by
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
        aux_sym_9336 i j.2]
    exact coeff_eq_of_witt_matrix_lem_2 B _
  have h := congrArg (TruncatedWittVector.coeff (⟨v.1.2, v.2⟩ : Fin n))
      (aux_sym_6310.witt_eq_of_matrix_lem C ht v.1.1)
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

theorem witt_matrix_lem_2 : wittMatrixAlgHomDef p n (1 : Matrix (Fin 2) (Fin 2) (WittVector p (aux_sym_1256.aux_sym_7932 p))) =
    AlgHom.id (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [coeff_eq_of_witt_matrix_lem_2, aux_sym_6310.aux_sym_324, AlgHom.id_apply, aux_sym_9336 v.1.1 v.2]
  rfl

theorem injective_of_witt_matrix_lem {B : Matrix (Fin 2) (Fin 2) (WittVector p (aux_sym_1256.aux_sym_7932 p))}
    (hB : IsUnit B.det) :
    Function.Injective (wittMatrixAlgHomDef p n B) := by
  have h : (wittMatrixAlgHomDef p n B⁻¹).comp (wittMatrixAlgHomDef p n B) =
      AlgHom.id (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) := by
    rw [eq_of_witt_matrix_lem_6, Matrix.mul_nonsing_inv _ hB, witt_matrix_lem_2]
  exact Function.LeftInverse.injective (g := wittMatrixAlgHomDef p n B⁻¹) fun Q => by
    simpa using DFunLike.congr_fun h Q

theorem coeff_mem_of_witt_matrix_lem_10 (B : Matrix (Fin 2) (Fin 2) (WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (v : aux_sym_384 (auxDef_9200 n)) :
    (aux_sym_6310.aux_sym_47 B (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) v.1.1).coeff v.1.2 ∈
      (auxDef_6268 p n).F (auxDef_8645 p n v) := by
  have h := aux_sym_6310.aux_sym_3264.aux_sym_47 (alg_hom_mem_lem_35 p n) B
    (fun i => aux_lem_7089 p n i v.1.2) v.1.1 v.1.2 le_rfl
  rw [one_mul] at h
  exact h

theorem finsupp_of_witt_matrix_lem
    (B : Matrix (Fin 2) (Fin 2) (WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (a : aux_sym_87 (auxDef_9200 n)) (c : aux_sym_1256.aux_sym_7932 p) :
    IsWeightedHomogeneous (auxDef_8645 p n) (wittMatrixAlgHomDef p n B (monomial a c))
      (Finsupp.weight (auxDef_8645 p n) a) := by
  have aux_sym_8200 := IsWeightedHomogeneous.prod a.support
    (fun v => (aux_sym_6310.aux_sym_47 B (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) v.1.1).coeff v.1.2 ^ a v)
    (fun v => a v • auxDef_8645 p n v)
    fun v _ => ((aux_iff_lem_1908 p n).1 (coeff_mem_of_witt_matrix_lem_10 B v)).pow (a v)
  have h := (isWeightedHomogeneous_C (auxDef_8645 p n) c).mul aux_sym_8200
  rw [zero_add] at h
  rw [wittMatrixAlgHomDef, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.weight_apply]
  exact h

theorem mem_of_witt_matrix_lem_8 (B : Matrix (Fin 2) (Fin 2) (WittVector p (aux_sym_1256.aux_sym_7932 p))) {γ : ℝ}
    {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)} (hQ : Q ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 γ) :
    wittMatrixAlgHomDef p n B Q ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have aux_sym_8921 : aux_sym_377 p 1 a = γ := ((mem_restrictSupport_iff _).1 hQ) ha
  have h := aux_mem_lem_2544 p n
    ((aux_iff_lem_1908 p n).2 (finsupp_of_witt_matrix_lem B a (Q.coeff a)))
  rwa [← finsupp_eq_lem_158, aux_sym_8921] at h

theorem of_witt_matrix_lem_4 (B : Matrix (Fin 2) (Fin 2) (WittVector p (aux_sym_1256.aux_sym_7932 p))) :
    (wittMatrixAlgHomDef p n B).comp
        (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (fun _ => aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 0)) =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n)
          (fun _ => aux_sym_6310.aux_sym_47 B (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) 0) := by
  refine MvPolynomial.algHom_ext fun w => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  rw [aux_sym_9336 0 w.2]
  exact coeff_eq_of_witt_matrix_lem_2 B _

theorem eq_of_witt_matrix_lem_8 (B : Matrix (Fin 2) (Fin 2) (WittVector p (aux_sym_1256.aux_sym_7932 p))) :
    aux_sym_6310.aux_sym_47 B (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) 0 = wittAlgHomPrimeDef_5 p n (B 0 0) (B 0 1) := by
  simp only [aux_sym_6310.aux_sym_47, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, aux_sym_6310.aux_sym_2745, wittAlgHomPrimeDef_5]

theorem mem_of_witt_matrix_lem_6 (B : Matrix (Fin 2) (Fin 2) (WittVector p (aux_sym_1256.aux_sym_7932 p))) {t : ℝ}
    {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)}
    (hQ : Q ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 0) t) :
    wittMatrixAlgHomDef p n B Q ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n (B 0 0) (B 0 1)) t := by
  have hle : wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 0) t ≤
      (wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n (B 0 0) (B 0 1)) t).comap
          (wittMatrixAlgHomDef p n B) := by
    refine Ideal.span_le.2 fun g hg => ?_
    obtain ⟨P, hP, rfl⟩ := hg
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.subset_span (Submodule.mem_map.2 ⟨P, hP, ?_⟩)
    have e := DFunLike.congr_fun (of_witt_matrix_lem_4 (n := n) B) P
    rw [AlgHom.comp_apply, eq_of_witt_matrix_lem_8] at e
    simpa using e.symm
  exact hle hQ

end Substitution

theorem aux_lem_11538 : wittAlgHomPrimeDef := by
  intro p _ n α β h
  obtain ⟨B, hB, h0, h1⟩ : ∃ B : Matrix (Fin 2) (Fin 2) (WittVector p (aux_sym_1256.aux_sym_7932 p)),
      IsUnit B.det ∧ B 0 0 = α ∧ B 0 1 = β := by
    rcases h with hα | hβ
    · refine ⟨!![α, β; 0, 1], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
      exact WittVector.isUnit_of_coeff_zero_ne_zero α hα
    · refine ⟨!![α, β; 1, 0], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_zero, mul_one, zero_sub]
      exact (WittVector.isUnit_of_coeff_zero_ne_zero β hβ).neg
  subst h0 h1
  exact ⟨wittMatrixAlgHomDef p n B, injective_of_witt_matrix_lem hB, fun γ Q hQ => mem_of_witt_matrix_lem_8 B hQ,
    fun t Q hQ => mem_of_witt_matrix_lem_6 B hQ⟩

end aux_sym_4781.AuxNs6450
