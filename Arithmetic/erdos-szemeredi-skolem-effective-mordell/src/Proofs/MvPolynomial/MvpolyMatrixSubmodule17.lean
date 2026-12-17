module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule29

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private def mvpolyLinearMapComplexDef_2 {X : Type*} (S : Finset (X →₀ ℕ)) :
    (S → ℂ) →ₗ[ℂ] MvPolynomial X ℂ where
  toFun q := ∑ m : S, monomial (m : X →₀ ℕ) (q m)
  map_add' q q' := by simp [Finset.sum_add_distrib]
  map_smul' c q := by simp [Finset.smul_sum, smul_monomial]

private theorem coeff_eq_of_complex_finset_lem {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    (m : S) :
    (mvpolyLinearMapComplexDef_2 S q).coeff m = q m := by
  classical
  change (∑ m' : S, monomial (m' : X →₀ ℕ) (q m')).coeff m = q m
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp [coeff_monomial]
  · intro b _ hb
    have hb' : (b : X →₀ ℕ) ≠ m := fun h => hb (Subtype.ext h)
    simp [coeff_monomial, hb']
  · exact fun h => absurd (Finset.mem_univ m) h

private theorem coeff_mem_of_subfield_complex_lem {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    {K : Subfield ℂ} (hq : ∀ m, q m ∈ K) (n : X →₀ ℕ) :
    (mvpolyLinearMapComplexDef_2 S q).coeff n ∈ K := by
  classical
  change (∑ m : S, monomial (m : X →₀ ℕ) (q m)).coeff n ∈ K
  rw [coeff_sum]
  refine sum_mem fun m _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq m
  · exact zero_mem _

private theorem subset_of_complex_finset_lem {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ) :
    (mvpolyLinearMapComplexDef_2 S q).support ⊆ S := by
  classical
  intro n hn
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp (support_sum hn)
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
  exact m.2

private theorem coeff_eq_of_mvpoly_complex_lem_6 {X : Type*} (Q : MvPolynomial X ℂ) :
    mvpolyLinearMapComplexDef_2 Q.support (fun m => Q.coeff m) = Q := by
  change ∑ m : Q.support, monomial (m : X →₀ ℕ) (Q.coeff m) = Q
  rw [Finset.sum_coe_sort Q.support (fun m => monomial m (Q.coeff m))]
  exact support_sum_monomial_coeff Q

private theorem aux_sym_7195
    {Q : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, sumDef_212 m = d ∧ sumDef_172 m = e) (d' e' : ℕ) :
    complexDef_331 d' e' Q = Q ∨ complexDef_331 d' e' Q = 0 := by
  unfold complexDef_331
  by_cases hde : d' = d ∧ e' = e
  · left
    obtain ⟨rfl, rfl⟩ := hde
    rw [Finset.filter_true_of_mem hQ]
    exact support_sum_monomial_coeff Q
  · right
    rw [Finset.filter_false_of_mem]
    · simp
    · rintro m hm ⟨h1, h2⟩
      exact hde ⟨h1.symm.trans (hQ m hm).1, h2.symm.trans (hQ m hm).2⟩

private theorem mem_of_mvpoly_complex_lem
    (hcomp : mvpolyMatrixComplexDef_48 g M) (aux_sym_4200 : mvpolyMatrixComplexDef_43 g M) (hM : 0 < M)
    {Q : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, sumDef_212 m = d ∧ sumDef_172 m = e)
    (hF : ∀ A v, mvpolyMatrixComplexDef_45 Q A v = 0) : Q ∈ mvpolyIdealComplexDef_17 g M := by
  rw [hcomp]
  intro d' e' τ z hτ
  have aux_sym_6589 : eval (matrixComplexDef_134 M τ z) Q = 0 := by
    obtain ⟨-, hs⟩ := aux_sym_4200 hM Q τ z hτ
    simp only [hF, zero_mul] at hs
    exact hs.unique hasSum_zero
  rcases aux_sym_7195 hQ d' e' with h | h
  · rw [h]; exact aux_sym_6589
  · rw [h]; exact map_zero _

private theorem eq_zero_of_mvpoly_matrix_lem_3
    (hfin : matrixDef_340 g M) (aux_sym_4200 : mvpolyMatrixComplexDef_43 g M)
    (huniq : matrixComplexNormDef_13 g) (h_step_6662 : matrixDef_299 g M) (hM : 0 < M)
    {Q : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ}
    (hQ : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), AuxNs1421 τ →
      eval (matrixComplexDef_134 M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : mvpolyMatrixComplexDef_45 Q A v = 0 := by
  have h := huniq (M ^ 2) (fun aux_sym_3574 => mvpolyMatrixComplexDef_45 Q aux_sym_3574.1 aux_sym_3574.2) (pow_pos hM 2) ?_ ?_
  · exact congrFun h (A, v)
  · intro aux_sym_3574 aux_sym_8036
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_8036
    exact (h_step_6662 hfin hM m aux_sym_3574.1 aux_sym_3574.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hh⟩ := aux_sym_4200 hM Q τ z hτ
    rw [hQ τ z hτ] at hh
    exact ⟨hs, hh⟩

private theorem mvpoly_submodule_mem_lem_3
    (hcomp : mvpolyMatrixComplexDef_48 g M) (hfin : matrixDef_340 g M)
    (aux_sym_4200 : mvpolyMatrixComplexDef_43 g M) (h_step_6662 : matrixDef_299 g M)
    (aux_sym_5181 : submoduleSubfieldComplexDef) (hM : 0 < M)
    {Q : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, sumDef_212 m = d ∧ sumDef_172 m = e)
    (hF : ∀ A v, mvpolyMatrixComplexDef_45 Q A v = 0) :
    Q ∈ Submodule.span ℂ {P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ |
      P ∈ mvpolyIdealComplexDef_17 g M ∧ ∀ m, P.coeff m ∈ subfieldComplexDef M} := by
  classical
  set S := Q.support
  let a : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → S → ℂ :=
    fun aux_sym_3574 m =>
      matrixComplexSumDef_21 (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) aux_sym_3574.1 aux_sym_3574.2
  have ha : ∀ j s, a j s ∈ subfieldComplexDef M := fun j s => (h_step_6662 hfin hM s.1 j.1 j.2).1
  have hsum : ∀ q : S → ℂ, ∀ aux_sym_3574, mvpolyMatrixComplexDef_45 (mvpolyLinearMapComplexDef_2 S q) aux_sym_3574.1 aux_sym_3574.2 =
      ∑ s, q s * a aux_sym_3574 s := by
    intro q aux_sym_3574
    unfold mvpolyMatrixComplexDef_45
    rw [Finset.sum_subset (subset_of_complex_finset_lem S q)]
    · rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [coeff_eq_of_complex_finset_lem]
    · intro m _ hm
      rw [notMem_support_iff.mp hm, zero_mul]
  have hp : ∀ j, ∑ s, (fun m : S => Q.coeff m) s * a j s = 0 := by
    intro j
    rw [← hsum, coeff_eq_of_mvpoly_complex_lem_6]
    exact hF j.1 j.2
  have h_step_26873 := aux_sym_5181 (subfieldComplexDef M) S _ a ha _ hp
  have aux_sym_5060 := Submodule.mem_map_of_mem (f := mvpolyLinearMapComplexDef_2 S) h_step_26873
  rw [Submodule.map_span, coeff_eq_of_mvpoly_complex_lem_6] at aux_sym_5060
  refine Submodule.span_mono ?_ aux_sym_5060
  rintro _ ⟨q, ⟨h_step_26473, aux_sym_2439⟩, rfl⟩
  refine ⟨mem_of_mvpoly_complex_lem hcomp aux_sym_4200 hM (d := d) (e := e) ?_ ?_, ?_⟩
  · intro m hm
    exact hQ m (subset_of_complex_finset_lem S q hm)
  · intro A v
    rw [hsum q (A, v)]
    exact aux_sym_2439 (A, v)
  · exact coeff_mem_of_subfield_complex_lem S q h_step_26473

theorem aux_lem_20757 : auxDef_13144 := by
  intro g M hcomp hfin aux_sym_4200 huniq h_step_6662 aux_sym_5181 hM P hP
  classical
  set B := P.support.image fun m => (sumDef_212 m, sumDef_172 m)
  have hsum : ∑ de ∈ B, complexDef_331 de.1 de.2 P = P := by
    unfold complexDef_331
    calc ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => sumDef_212 m = de.1 ∧ sumDef_172 m = de.2), monomial m (P.coeff m)
        = ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => (sumDef_212 m, sumDef_172 m) = de), monomial m (P.coeff m) := by
          refine Finset.sum_congr rfl fun de _ => ?_
          congr 1
          ext m
          simp [Prod.ext_iff]
      _ = ∑ m ∈ P.support, monomial m (P.coeff m) :=
          Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem _ hm) _
      _ = P := support_sum_monomial_coeff P
  rw [← hsum]
  refine Submodule.sum_mem _ fun de _ => ?_
  refine mvpoly_submodule_mem_lem_3 hcomp hfin aux_sym_4200 h_step_6662 aux_sym_5181 hM (d := de.1) (e := de.2) ?_ ?_
  · intro m hm
    have hm' := support_sum hm
    obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp hm'
    rw [Finset.mem_singleton.mp (support_monomial_subset hmn)]
    exact (Finset.mem_filter.mp hn).2
  · exact eq_zero_of_mvpoly_matrix_lem_3 hfin aux_sym_4200 huniq h_step_6662 hM
      (fun τ z hτ => (hcomp P).1 hP de.1 de.2 τ z hτ)

end aux_sym_5167.aux_sym_6953
