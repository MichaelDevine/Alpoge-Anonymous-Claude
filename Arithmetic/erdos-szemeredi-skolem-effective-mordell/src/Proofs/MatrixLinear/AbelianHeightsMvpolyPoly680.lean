module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearStruct240

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private def mvpolyPolyDef_680 {X : Type*} (S : Finset (X →₀ ℕ)) :
    (S → ℂ) →ₗ[ℂ] MvPolynomial X ℂ where
  toFun q := ∑ m : S, monomial (m : X →₀ ℕ) (q m)
  map_add' q q' := by simp [Finset.sum_add_distrib]
  map_smul' c q := by simp [Finset.smul_sum, smul_monomial]

private theorem coeff_eq_lem_608 {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    (m : S) :
    (mvpolyPolyDef_680 S q).coeff m = q m := by
  classical
  change (∑ m' : S, monomial (m' : X →₀ ℕ) (q m')).coeff m = q m
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp [coeff_monomial]
  · intro b _ hb
    have hb' : (b : X →₀ ℕ) ≠ m := fun h => hb (Subtype.ext h)
    simp [coeff_monomial, hb']
  · exact fun h => absurd (Finset.mem_univ m) h

private theorem coeff_mem_lem_2 {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    {K : Subfield ℂ} (hq : ∀ m, q m ∈ K) (n : X →₀ ℕ) :
    (mvpolyPolyDef_680 S q).coeff n ∈ K := by
  classical
  change (∑ m : S, monomial (m : X →₀ ℕ) (q m)).coeff n ∈ K
  rw [coeff_sum]
  refine sum_mem fun m _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq m
  · exact zero_mem _

private theorem supp_subset_lem_76 {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ) :
    (mvpolyPolyDef_680 S q).support ⊆ S := by
  classical
  intro n hn
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp (support_sum hn)
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
  exact m.2

private theorem supp_coeff_eq_of_mvpoly_poly_lem_14 {X : Type*} (Q : MvPolynomial X ℂ) :
    mvpolyPolyDef_680 Q.support (fun m => Q.coeff m) = Q := by
  change ∑ m : Q.support, monomial (m : X →₀ ℕ) (Q.coeff m) = Q
  rw [Finset.sum_coe_sort Q.support (fun m => monomial m (Q.coeff m))]
  exact support_sum_monomial_coeff Q

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_98
    {Q : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, sumDef_572 m = d ∧ mvpolyPolySumDef_80 m = e) (d' e' : ℕ) :
    mvpolyPolyMvpolyDef_232 d' e' Q = Q ∨ mvpolyPolyMvpolyDef_232 d' e' Q = 0 := by
  unfold mvpolyPolyMvpolyDef_232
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

private theorem matrix_linear_mem_of_mvpoly_poly_lem_6
    (hcomp : IsMvpolyPolyMatrixIffPred14 g M) (matrix_linear_eq_lem_5150 : IsMvpolyPolyMatrixLtPred18 g M) (hM : 0 < M)
    {Q : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, sumDef_572 m = d ∧ mvpolyPolySumDef_80 m = e)
    (hF : ∀ A v, mvpolyPolyDef_1262 Q A v = 0) : Q ∈ mvpolyPolyIdealDef_52 g M := by
  rw [hcomp]
  intro d' e' τ z hτ
  have core_arithmetic_eq_lem_15176 : eval (matrixDef_648 M τ z) Q = 0 := by
    obtain ⟨-, hs⟩ := matrix_linear_eq_lem_5150 hM Q τ z hτ
    simp only [hF, zero_mul] at hs
    exact hs.unique hasSum_zero
  rcases matrix_linear_eq_zero_of_mvpoly_poly_lem_98 hQ d' e' with h | h
  · rw [h]; exact core_arithmetic_eq_lem_15176
  · rw [h]; exact map_zero _

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_38
    (hfin : IsMatrixAbsLtPred2 g M) (matrix_linear_eq_lem_5150 : IsMvpolyPolyMatrixLtPred18 g M)
    (huniq : IsMatrixHasSumNormNeZeroPred g) (h_step_hyp_7594 : IsMatrixNeZeroPred12 g M) (hM : 0 < M)
    {Q : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ}
    (hQ : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), Siegel τ →
      eval (matrixDef_648 M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : mvpolyPolyDef_1262 Q A v = 0 := by
  have h := huniq (M ^ 2) (fun MatrixLinearOneNs2 => mvpolyPolyDef_1262 Q MatrixLinearOneNs2.1 MatrixLinearOneNs2.2) (pow_pos hM 2) ?_ ?_
  · exact congrFun h (A, v)
  · intro MatrixLinearOneNs2 coeff_ne_zero_of_val_lem
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero coeff_ne_zero_of_val_lem
    exact (h_step_hyp_7594 hfin hM m MatrixLinearOneNs2.1 MatrixLinearOneNs2.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hh⟩ := matrix_linear_eq_lem_5150 hM Q τ z hτ
    rw [hQ τ z hτ] at hh
    exact ⟨hs, hh⟩

private theorem mvpoly_poly_submodule_mem_lem_12
    (hcomp : IsMvpolyPolyMatrixIffPred14 g M) (hfin : IsMatrixAbsLtPred2 g M)
    (matrix_linear_eq_lem_5150 : IsMvpolyPolyMatrixLtPred18 g M) (h_step_hyp_7594 : IsMatrixNeZeroPred12 g M)
    (det_exists_lem_30 : IsSubmoduleAbsSumEqZeroPred) (hM : 0 < M)
    {Q : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, sumDef_572 m = d ∧ mvpolyPolySumDef_80 m = e)
    (hF : ∀ A v, mvpolyPolyDef_1262 Q A v = 0) :
    Q ∈ Submodule.span ℂ {P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ |
      P ∈ mvpolyPolyIdealDef_52 g M ∧ ∀ m, P.coeff m ∈ mvpolyPolyDef_190 M} := by
  classical
  set S := Q.support
  let a : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → S → ℂ :=
    fun MatrixLinearOneNs2 m =>
      matrixDef_918 (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) MatrixLinearOneNs2.1 MatrixLinearOneNs2.2
  have ha : ∀ j s, a j s ∈ mvpolyPolyDef_190 M := fun j s => (h_step_hyp_7594 hfin hM s.1 j.1 j.2).1
  have hsum : ∀ q : S → ℂ, ∀ MatrixLinearOneNs2, mvpolyPolyDef_1262 (mvpolyPolyDef_680 S q) MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 =
      ∑ s, q s * a MatrixLinearOneNs2 s := by
    intro q MatrixLinearOneNs2
    unfold mvpolyPolyDef_1262
    rw [Finset.sum_subset (supp_subset_lem_76 S q)]
    · rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [coeff_eq_lem_608]
    · intro m _ hm
      rw [notMem_support_iff.mp hm, zero_mul]
  have hp : ∀ j, ∑ s, (fun m : S => Q.coeff m) s * a j s = 0 := by
    intro j
    rw [← hsum, supp_coeff_eq_of_mvpoly_poly_lem_14]
    exact hF j.1 j.2
  have h_mem_hyp_2074 := det_exists_lem_30 (mvpolyPolyDef_190 M) S _ a ha _ hp
  have mvpoly_poly_coeff_eq_lem_106 := Submodule.mem_map_of_mem (f := mvpolyPolyDef_680 S) h_mem_hyp_2074
  rw [Submodule.map_span, supp_coeff_eq_of_mvpoly_poly_lem_14] at mvpoly_poly_coeff_eq_lem_106
  refine Submodule.span_mono ?_ mvpoly_poly_coeff_eq_lem_106
  rintro _ ⟨q, ⟨h_step_hyp_29984, polynomial_rings_eq_lem_1442⟩, rfl⟩
  refine ⟨matrix_linear_mem_of_mvpoly_poly_lem_6 hcomp matrix_linear_eq_lem_5150 hM (d := d) (e := e) ?_ ?_, ?_⟩
  · intro m hm
    exact hQ m (supp_subset_lem_76 S q hm)
  · intro A v
    rw [hsum q (A, v)]
    exact polynomial_rings_eq_lem_1442 (A, v)
  · exact coeff_mem_lem_2 S q h_step_hyp_29984

theorem matrix_linear_eq_lem_8836 : IsMatrixLinearEqPred1858 := by
  intro g M hcomp hfin matrix_linear_eq_lem_5150 huniq h_step_hyp_7594 det_exists_lem_30 hM P hP
  classical
  set B := P.support.image fun m => (sumDef_572 m, mvpolyPolySumDef_80 m)
  have hsum : ∑ de ∈ B, mvpolyPolyMvpolyDef_232 de.1 de.2 P = P := by
    unfold mvpolyPolyMvpolyDef_232
    calc ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => sumDef_572 m = de.1 ∧ mvpolyPolySumDef_80 m = de.2), monomial m (P.coeff m)
        = ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => (sumDef_572 m, mvpolyPolySumDef_80 m) = de), monomial m (P.coeff m) := by
          refine Finset.sum_congr rfl fun de _ => ?_
          congr 1
          ext m
          simp [Prod.ext_iff]
      _ = ∑ m ∈ P.support, monomial m (P.coeff m) :=
          Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem _ hm) _
      _ = P := support_sum_monomial_coeff P
  rw [← hsum]
  refine Submodule.sum_mem _ fun de _ => ?_
  refine mvpoly_poly_submodule_mem_lem_12 hcomp hfin matrix_linear_eq_lem_5150 h_step_hyp_7594 det_exists_lem_30 hM (d := de.1) (e := de.2) ?_ ?_
  · intro m hm
    have hm' := support_sum hm
    obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp hm'
    rw [Finset.mem_singleton.mp (support_monomial_subset hmn)]
    exact (Finset.mem_filter.mp hn).2
  · exact matrix_linear_eq_zero_of_mvpoly_poly_lem_38 hfin matrix_linear_eq_lem_5150 huniq h_step_hyp_7594 hM
      (fun τ z hτ => (hcomp P).1 hP de.1 de.2 τ z hτ)

end Arithmetic2.AbelianHeights
