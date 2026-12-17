import Proofs.Measure.MeasureIntegralNumberField7
import Proofs.MvPolynomial.MvpolyMatrixDet142

noncomputable section

open MvPolynomial Matrix

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs287.MvpolyMatrixNs38

open MvpolyMatrixNs22

variable {R : Type*} [CommRing R]

private theorem sum_eq_lem_7 (d : Fin 3 →₀ ℕ) : Finsupp.degree d = ∑ i, d i := by
  rw [Finsupp.degree]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi

private theorem lt_of_sum_lem_5 {n : ℕ} {α μ : Fin 3 →₀ ℕ} (hα : ∑ i, α i + 1 = n)
    (hμ : μ ∈ finsetDef_264 n) : α (auxDef_2348 α μ) < μ (auxDef_2348 α μ) := by
  rw [Finset.mem_finsuppAntidiag] at hμ
  have h := hμ.1
  simp only [Fin.sum_univ_three] at hα h
  unfold auxDef_2348
  split_ifs with h0 h1 <;> omega

private theorem finsupp_eq_lem_59 {j : Fin 3} {k : ℕ} {μ : Fin 3 →₀ ℕ} (h : k ≤ μ j) (c : R) :
    X j ^ k * monomial (μ - Finsupp.single j k) c = monomial μ c := by
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 h)]

private theorem aux_lem_11132 {n : ℕ} {F : MvPolynomial (Fin 3) R} (hF : F.IsHomogeneous n) :
    F.support ⊆ finsetDef_264 n := by
  intro μ hμ
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, Finset.subset_univ _⟩
  by_contra h
  exact (mem_support_iff.1 hμ) (hF.coeff_eq_zero (by rw [sum_eq_lem_7]; exact h))

theorem sum_eq_of_mvpoly_lem_3 {n : ℕ} {α : Fin 3 →₀ ℕ} {F : MvPolynomial (Fin 3) R}
    (hF : F.IsHomogeneous n) (hα : ∑ i, α i + 1 = n) :
    ∑ j, X j ^ (α j + 1) * aux_decl_810 n α F j = F := by
  simp only [aux_decl_810, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  have : ∀ μ ∈ finsetDef_264 n, (∑ j, if auxDef_2348 α μ = j then
      X j ^ (α j + 1) * monomial (μ - Finsupp.single j (α j + 1)) (F.coeff μ) else 0) =
      monomial μ (F.coeff μ) := by
    intro μ hμ
    rw [Finset.sum_ite_eq Finset.univ (auxDef_2348 α μ)]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact finsupp_eq_lem_59 (lt_of_sum_lem_5 hα hμ) _
  rw [Finset.sum_congr rfl this]
  conv_rhs => rw [F.as_sum]
  refine (Finset.sum_subset (aux_lem_11132 hF) fun μ _ hμ => ?_).symm
  rw [notMem_support_iff.1 hμ, monomial_zero]

private theorem eq_of_mvpoly_sum_lem {n : ℕ} {α : Fin 3 →₀ ℕ} {F : Fin 3 → MvPolynomial (Fin 3) R}
    (hF : ∀ i, (F i).IsHomogeneous n) (hα : ∑ i, α i + 1 = n) :
    matrixDef_138 n α F *ᵥ (fun j => X j ^ (α j + 1)) = F := by
  funext i
  simp only [mulVec, dotProduct, matrixDef_138, of_apply]
  exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans (sum_eq_of_mvpoly_lem_3 (hF i) hα)

theorem det_ideal_mem_of_mvpoly_lem {n : ℕ} {α β : Fin 3 →₀ ℕ}
    {F : Fin 3 → MvPolynomial (Fin 3) R} (hF : ∀ i, (F i).IsHomogeneous n) (hα : ∑ i, α i + 1 = n)
    (hβ : ∑ i, β i = ∑ i, α i) (aux_sym_8036 : β ≠ α) :
    monomial β 1 * (matrixDef_138 n α F).det ∈ Ideal.span (Set.range F) := by
  obtain ⟨j, hj⟩ : ∃ j, α j < β j := by
    by_contra! h
    apply aux_sym_8036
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
  have key : (matrixDef_138 n α F).det * X j ^ (α j + 1) ∈ Ideal.span (Set.range F) := by
    have h := congrArg (fun v => (adjugate (matrixDef_138 n α F) *ᵥ v) j) (eq_of_mvpoly_sum_lem hF hα)
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
      smul_eq_mul] at h
    rw [h]
    simp only [mulVec, dotProduct]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hm : monomial β (1 : R) =
      monomial (β - Finsupp.single j (α j + 1)) 1 * X j ^ (α j + 1) := by
    rw [mul_comm, finsupp_eq_lem_59 hj]
  rw [hm, mul_assoc, mul_comm (X j ^ _) _]
  exact Ideal.mul_mem_left _ _ key

theorem det_eval_eq_zero_of_mvpoly_lem {L : Type*} [Field L] {n : ℕ} {α : Fin 3 →₀ ℕ}
    {F : Fin 3 → MvPolynomial (Fin 3) L} (hF : ∀ i, (F i).IsHomogeneous n) (hα : ∑ i, α i + 1 = n)
    {x : Fin 3 → L} (hx : x ≠ 0) (aux_sym_6647 : ∀ i, eval x (F i) = 0) :
    eval x (matrixDef_138 n α F).det = 0 := by
  rw [RingHom.map_det]
  refine exists_mulVec_eq_zero_iff.1 ⟨fun j => x j ^ (α j + 1), ?_, ?_⟩
  · intro h
    apply hx
    funext j
    exact pow_eq_zero_iff (Nat.succ_ne_zero _) |>.1 (congrFun h j)
  · funext i
    have h := congrArg (eval x) (congrFun (eq_of_mvpoly_sum_lem hF hα) i)
    simp only [mulVec, dotProduct, map_sum, map_mul, map_pow, eval_X] at h
    rw [aux_sym_6647 i] at h
    simpa [mulVec, dotProduct, RingHom.mapMatrix_apply] using h

private theorem ideal_mem_of_mvpoly_eval_lem {L : Type} [Field L] [IsAlgClosed L]
    {F : Fin 3 → MvPolynomial (Fin 3) L} (aux_sym_6647 : ∀ x : Fin 3 → L, (∀ i, eval x (F i) = 0) → x = 0) :
    ∃ e : ℕ, ∀ i, X i ^ e ∈ Ideal.span (Set.range F) := by
  set I := Ideal.span (Set.range F)
  have h_step_3470 : ∀ i, X i ∈ I.radical := by
    intro i
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := aux_sym_6647 x fun j => by
      simpa using (mem_zeroLocus_iff.1 hx) (F j) (Ideal.subset_span ⟨j, rfl⟩)
    simp [hx0]
  choose e he using h_step_3470
  refine ⟨∑ i, e i, fun i => I.pow_mem_of_pow_mem (he i) ?_⟩
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem det_ideal_of_mvpoly_lem {L : Type} [Field L] [IsAlgClosed L] (hS : auxDef_13564)
    {n : ℕ} {α : Fin 3 →₀ ℕ} {F : Fin 3 → MvPolynomial (Fin 3) L}
    (hF : ∀ i, (F i).IsHomogeneous n) (hα : ∑ i, α i + 1 = n)
    (aux_sym_6647 : ∀ x : Fin 3 → L, (∀ i, eval x (F i) = 0) → x = 0) :
    monomial α 1 * (matrixDef_138 n α F).det ∉ Ideal.span (Set.range F) := by
  set A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) L) :=
    of fun i j => X j ^ α j * aux_decl_810 n α (F i) j
  have hA : A *ᵥ X = F := by
    funext i
    simp only [A, mulVec, dotProduct, of_apply]
    exact (Finset.sum_congr rfl fun j _ => by ring).trans (sum_eq_of_mvpoly_lem_3 (hF i) hα)
  have aux_sym_6395 : A.det = monomial α 1 * (matrixDef_138 n α F).det := by
    rw [show A = of fun i j => X j ^ α j * matrixDef_138 n α F i j from rfl, det_mul_row,
      ← prod_X_pow_eq_monomial]
    congr 1
    exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      rw [Finsupp.notMem_support_iff.1 hi, pow_zero]).symm
  obtain ⟨e, he⟩ := ideal_mem_of_mvpoly_eval_lem aux_sym_6647
  have := (hS L A).2 e (by rw [hA]; exact he)
  rwa [hA, aux_sym_6395] at this

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs287.MvpolyMatrixNs38
