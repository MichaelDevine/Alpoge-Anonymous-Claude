import Proofs.WittSubspace.PolynomialRingsNs482PolynomialRingsNs232
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs494CardDegLe

noncomputable section

open MvPolynomial Matrix

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CombinatoricsGraphNs18.PolynomialRingsNs1878

open CombinatoricsGraphNs494

variable {R : Type*} [CommRing R]

private theorem deg_sum_eq_zero_lem (d : Fin 3 →₀ ℕ) : Finsupp.degree d = ∑ i, d i := by
  rw [Finsupp.degree]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi

private theorem polynomial_rings_lt_of_sum_lem {n : ℕ} {α μ : Fin 3 →₀ ℕ} (hα : ∑ i, α i + 1 = n)
    (hμ : μ ∈ IsCardDegLePred n) : α (IsMvpolyPolyLtPred12 α μ) < μ (IsMvpolyPolyLtPred12 α μ) := by
  rw [Finset.mem_finsuppAntidiag] at hμ
  have h := hμ.1
  simp only [Fin.sum_univ_three] at hα h
  unfold IsMvpolyPolyLtPred12
  split_ifs with h0 h1 <;> omega

private theorem polynomial_rings_eq_lem_2688 {j : Fin 3} {k : ℕ} {μ : Fin 3 →₀ ℕ} (h : k ≤ μ j) (c : R) :
    X j ^ k * monomial (μ - Finsupp.single j k) c = monomial μ c := by
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 h)]

private theorem supp_subset_of_mvpoly_poly_lem_6 {n : ℕ} {F : MvPolynomial (Fin 3) R} (hF : F.IsHomogeneous n) :
    F.support ⊆ IsCardDegLePred n := by
  intro μ hμ
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, Finset.subset_univ _⟩
  by_contra h
  exact (mem_support_iff.1 hμ) (hF.coeff_eq_zero (by rw [deg_sum_eq_zero_lem]; exact h))

theorem sum_eq_of_mvpoly_poly_lem_26 {n : ℕ} {α : Fin 3 →₀ ℕ} {F : MvPolynomial (Fin 3) R}
    (hF : F.IsHomogeneous n) (hα : ∑ i, α i + 1 = n) :
    ∑ j, X j ^ (α j + 1) * matrix_linear_prop_lem_1608 n α F j = F := by
  simp only [matrix_linear_prop_lem_1608, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  have : ∀ μ ∈ IsCardDegLePred n, (∑ j, if IsMvpolyPolyLtPred12 α μ = j then
      X j ^ (α j + 1) * monomial (μ - Finsupp.single j (α j + 1)) (F.coeff μ) else 0) =
      monomial μ (F.coeff μ) := by
    intro μ hμ
    rw [Finset.sum_ite_eq Finset.univ (IsMvpolyPolyLtPred12 α μ)]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact polynomial_rings_eq_lem_2688 (polynomial_rings_lt_of_sum_lem hα hμ) _
  rw [Finset.sum_congr rfl this]
  conv_rhs => rw [F.as_sum]
  refine (Finset.sum_subset (supp_subset_of_mvpoly_poly_lem_6 hF) fun μ _ hμ => ?_).symm
  rw [notMem_support_iff.1 hμ, monomial_zero]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_278 {n : ℕ} {α : Fin 3 →₀ ℕ} {F : Fin 3 → MvPolynomial (Fin 3) R}
    (hF : ∀ i, (F i).IsHomogeneous n) (hα : ∑ i, α i + 1 = n) :
    mvpolyPolyMatrixDef_50 n α F *ᵥ (fun j => X j ^ (α j + 1)) = F := by
  funext i
  simp only [mulVec, dotProduct, mvpolyPolyMatrixDef_50, of_apply]
  exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans (sum_eq_of_mvpoly_poly_lem_26 (hF i) hα)

theorem ideal_det_mem_of_mvpoly_poly_lem {n : ℕ} {α β : Fin 3 →₀ ℕ}
    {F : Fin 3 → MvPolynomial (Fin 3) R} (hF : ∀ i, (F i).IsHomogeneous n) (hα : ∑ i, α i + 1 = n)
    (hβ : ∑ i, β i = ∑ i, α i) (coeff_ne_zero_of_val_lem : β ≠ α) :
    monomial β 1 * (mvpolyPolyMatrixDef_50 n α F).det ∈ Ideal.span (Set.range F) := by
  obtain ⟨j, hj⟩ : ∃ j, α j < β j := by
    by_contra! h
    apply coeff_ne_zero_of_val_lem
    simp only [Fin.sum_univ_three] at hβ
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have e0 : β 0 = α 0 := by omega
    have e1 : β 1 = α 1 := by omega
    have e2 : β 2 = α 2 := by omega
    ext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  have key : (mvpolyPolyMatrixDef_50 n α F).det * X j ^ (α j + 1) ∈ Ideal.span (Set.range F) := by
    have h := congrArg (fun v => (adjugate (mvpolyPolyMatrixDef_50 n α F) *ᵥ v) j) (polynomial_rings_eq_of_mvpoly_poly_lem_278 hF hα)
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
      smul_eq_mul] at h
    rw [h]
    simp only [mulVec, dotProduct]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hm : monomial β (1 : R) =
      monomial (β - Finsupp.single j (α j + 1)) 1 * X j ^ (α j + 1) := by
    rw [mul_comm, polynomial_rings_eq_lem_2688 hj]
  rw [hm, mul_assoc, mul_comm (X j ^ _) _]
  exact Ideal.mul_mem_left _ _ key

theorem det_eq_zero_of_mvpoly_poly_lem {L : Type*} [Field L] {n : ℕ} {α : Fin 3 →₀ ℕ}
    {F : Fin 3 → MvPolynomial (Fin 3) L} (hF : ∀ i, (F i).IsHomogeneous n) (hα : ∑ i, α i + 1 = n)
    {x : Fin 3 → L} (hx : x ≠ 0) (witt_subspace_eq_zero_lem_174 : ∀ i, eval x (F i) = 0) :
    eval x (mvpolyPolyMatrixDef_50 n α F).det = 0 := by
  rw [RingHom.map_det]
  refine exists_mulVec_eq_zero_iff.1 ⟨fun j => x j ^ (α j + 1), ?_, ?_⟩
  · intro h
    apply hx
    funext j
    exact pow_eq_zero_iff (Nat.succ_ne_zero _) |>.1 (congrFun h j)
  · funext i
    have h := congrArg (eval x) (congrFun (polynomial_rings_eq_of_mvpoly_poly_lem_278 hF hα) i)
    simp only [mulVec, dotProduct, map_sum, map_mul, map_pow, eval_X] at h
    rw [witt_subspace_eq_zero_lem_174 i] at h
    simpa [mulVec, dotProduct, RingHom.mapMatrix_apply] using h

private theorem ideal_mem_of_mvpoly_poly_lem_36 {L : Type} [Field L] [IsAlgClosed L]
    {F : Fin 3 → MvPolynomial (Fin 3) L} (witt_subspace_eq_zero_lem_174 : ∀ x : Fin 3 → L, (∀ i, eval x (F i) = 0) → x = 0) :
    ∃ e : ℕ, ∀ i, X i ^ e ∈ Ideal.span (Set.range F) := by
  set I := Ideal.span (Set.range F)
  have h_integral_hyp_2 : ∀ i, X i ∈ I.radical := by
    intro i
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := witt_subspace_eq_zero_lem_174 x fun j => by
      simpa using (mem_zeroLocus_iff.1 hx) (F j) (Ideal.subset_span ⟨j, rfl⟩)
    simp [hx0]
  choose e he using h_integral_hyp_2
  refine ⟨∑ i, e i, fun i => I.pow_mem_of_pow_mem (he i) ?_⟩
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem ideal_det_prop_of_mvpoly_poly_lem {L : Type} [Field L] [IsAlgClosed L] (hS : IdealMatrixDetStruct)
    {n : ℕ} {α : Fin 3 →₀ ℕ} {F : Fin 3 → MvPolynomial (Fin 3) L}
    (hF : ∀ i, (F i).IsHomogeneous n) (hα : ∑ i, α i + 1 = n)
    (witt_subspace_eq_zero_lem_174 : ∀ x : Fin 3 → L, (∀ i, eval x (F i) = 0) → x = 0) :
    monomial α 1 * (mvpolyPolyMatrixDef_50 n α F).det ∉ Ideal.span (Set.range F) := by
  set A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) L) :=
    of fun i j => X j ^ α j * matrix_linear_prop_lem_1608 n α (F i) j
  have hA : A *ᵥ X = F := by
    funext i
    simp only [A, mulVec, dotProduct, of_apply]
    exact (Finset.sum_congr rfl fun j _ => by ring).trans (sum_eq_of_mvpoly_poly_lem_26 (hF i) hα)
  have diff_det_eq_of_matrix_lem_6 : A.det = monomial α 1 * (mvpolyPolyMatrixDef_50 n α F).det := by
    rw [show A = of fun i j => X j ^ α j * mvpolyPolyMatrixDef_50 n α F i j from rfl, det_mul_row,
      ← prod_X_pow_eq_monomial]
    congr 1
    exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      rw [Finsupp.notMem_support_iff.1 hi, pow_zero]).symm
  obtain ⟨e, he⟩ := ideal_mem_of_mvpoly_poly_lem_36 witt_subspace_eq_zero_lem_174
  have := (hS L A).2 e (by rw [hA]; exact he)
  rwa [hA, diff_det_eq_of_matrix_lem_6] at this

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CombinatoricsGraphNs18.PolynomialRingsNs1878
