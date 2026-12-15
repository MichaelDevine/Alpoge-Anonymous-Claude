import Proofs.CombinatoricsGraph.CombinatoricsGraphNs494CardDegLe

noncomputable section

open MvPolynomial Matrix

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CombinatoricsGraphNs18.MatrixLinearNs2078

open CombinatoricsGraphNs494

variable {R : Type*} [CommRing R]

private theorem matrix_linear_lt_of_sum_lem_4 {α μ : Fin 3 →₀ ℕ} {j : Fin 3}
    (hμ : ∑ i, μ i = ∑ i, α i + 1) (h : IsMvpolyPolyLtPred12 α μ = j) : α j < μ j := by
  unfold IsMvpolyPolyLtPred12 at h
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hμ
  split_ifs at h with h0 h1 <;> subst h
  · exact h0
  · exact h1
  · simp only [not_lt] at h0 h1
    show α 2 < μ 2
    omega

private theorem matrix_linear_prop_of_mvpoly_poly_lem_332 {n : ℕ} {α : Fin 3 →₀ ℕ} (hα : ∑ i, α i + 1 = n)
    (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    (matrix_linear_prop_lem_1608 n α F j).IsHomogeneous (n - (α j + 1)) := by
  unfold matrix_linear_prop_lem_1608
  refine IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  split_ifs with h
  · rw [Finset.mem_finsuppAntidiag] at hμ
    have hlt := matrix_linear_lt_of_sum_lem_4 (hμ.1.trans hα.symm) h
    refine isHomogeneous_monomial _ ?_
    have hsum := hμ.1
    rw [Fin.sum_univ_three] at hsum
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
    rw [Fin.sum_univ_three] at hα
    fin_cases j <;> simp at hlt ⊢ <;> omega
  · exact isHomogeneous_zero _ _ _

private theorem det_prop_of_mvpoly_poly_lem {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R)}
    {d : Fin 3 → ℕ} (h : ∀ i j, (M i j).IsHomogeneous (d j)) :
    M.det.IsHomogeneous (d 0 + d 1 + d 2) := by
  have e : ∀ {p : MvPolynomial (Fin 3) R} {a b : ℕ}, p.IsHomogeneous a → a = b →
      p.IsHomogeneous b := fun h e => e ▸ h
  rw [det_fin_three]
  refine IsHomogeneous.sub (IsHomogeneous.add (IsHomogeneous.add
    (IsHomogeneous.sub (IsHomogeneous.sub ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact e (((h _ _).mul (h _ _)).mul (h _ _)) (by omega)

theorem matrix_linear_prop_of_mvpoly_poly_lem_162 {δ : ℕ} (hδ : 2 ≤ δ) {G : MvPolynomial (Fin 3) R}
    (hG : G.IsHomogeneous δ) (r : CombinatoricsGraphStruct24 δ) :
    (matrixMvpolyPolyDef_14 δ G r).IsHomogeneous (2 * δ - 4) := by
  rcases r with ⟨i, β, hβ⟩ | ⟨α, hα⟩
  · unfold IsCombinatoricsGraphLePred76 at hβ
    split_ifs at hβ with h3
    · rw [Finset.mem_finsuppAntidiag] at hβ
      have := (isHomogeneous_monomial (1 : R)
        (show β.degree = δ - 3 by rw [Finsupp.degree_eq_sum]; exact hβ.1)).mul (hG.pderiv (i := i))
      simp only [matrixMvpolyPolyDef_14]
      convert this using 1
      omega
    · simp at hβ
  · rw [Finset.mem_finsuppAntidiag] at hα
    have hα' : ∑ i, α i = δ - 2 := hα.1
    have hα3 : α 0 + α 1 + α 2 = δ - 2 := by rw [← Fin.sum_univ_three]; exact hα'
    simp only [matrixMvpolyPolyDef_14]
    have := det_prop_of_mvpoly_poly_lem (M := mvpolyPolyMatrixDef_50 (δ - 1) α fun i => pderiv i G)
      (d := fun j => δ - 1 - (α j + 1)) (fun i j => matrix_linear_prop_of_mvpoly_poly_lem_332 (by omega) _ j)
    convert this using 1
    omega

private def MatrixLinearNs366 (k : ℕ) (p : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)) :
    Prop :=
  ∀ γ, (p.coeff γ).IsHomogeneous k

variable {p q : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)} {k l : ℕ}

private theorem MatrixLinearNs366.add (hp : MatrixLinearNs366 k p) (hq : MatrixLinearNs366 k q) :
    MatrixLinearNs366 k (p + q) := fun γ => (hp γ).add (hq γ)

private theorem MatrixLinearNs366.core_arithmetic_prop_lem_12 (hp : MatrixLinearNs366 k p) (hq : MatrixLinearNs366 k q) :
    MatrixLinearNs366 k (p - q) := fun γ => by
  rw [MvPolynomial.coeff_sub]; exact (hp γ).sub (hq γ)

private theorem MatrixLinearNs366.mul (hp : MatrixLinearNs366 k p) (hq : MatrixLinearNs366 l q) :
    MatrixLinearNs366 (k + l) (p * q) := fun γ => by
  rw [MvPolynomial.coeff_mul]; exact IsHomogeneous.sum _ _ _ fun x _ => (hp x.1).mul (hq x.2)

private theorem sum_mem_of_mvpoly_poly_lem_106 {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ))
    (h : ∀ i ∈ s, MatrixLinearNs366 k (f i)) : MatrixLinearNs366 k (∑ i ∈ s, f i) := fun γ => by
  rw [MvPolynomial.coeff_sum]; exact IsHomogeneous.sum _ _ _ fun i hi => h i hi γ

private theorem matrix_linear_prop_of_mvpoly_poly_lem_168 {s : Fin 3 →₀ ℕ} {a : MvPolynomial (Fin 3 →₀ ℕ) ℤ}
    (ha : a.IsHomogeneous k) : MatrixLinearNs366 k (monomial s a) := fun γ => by
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [ha, isHomogeneous_zero _ _ _]

private theorem MatrixLinearNs366.mvpoly_poly_eq_of_computable_lem (hp : MatrixLinearNs366 k p) (i : Fin 3) :
    MatrixLinearNs366 k (pderiv i p) := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine sum_mem_of_mvpoly_poly_lem_106 _ _ fun s _ => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine matrix_linear_prop_of_mvpoly_poly_lem_168 ?_
  rw [← nsmul_eq_mul', ← mem_homogeneousSubmodule]
  exact nsmul_mem ((mem_homogeneousSubmodule _ _).2 (hp s)) _

private theorem MatrixLinearNs366.matrix_linear_prop_lem_1608 (hp : MatrixLinearNs366 k p) (n : ℕ)
    (α : Fin 3 →₀ ℕ) (j : Fin 3) : MatrixLinearNs366 k (matrix_linear_prop_lem_1608 n α p j) := by
  unfold CombinatoricsGraphNs494.matrix_linear_prop_lem_1608
  refine sum_mem_of_mvpoly_poly_lem_106 _ _ fun μ _ => ?_
  split_ifs
  · exact matrix_linear_prop_of_mvpoly_poly_lem_168 (hp μ)
  · exact fun _ => isHomogeneous_zero _ _ _

private theorem det_prop_of_mvpoly_poly_lem_10
    {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ))}
    (h : ∀ i j, MatrixLinearNs366 1 (M i j)) : MatrixLinearNs366 3 M.det := by
  rw [det_fin_three]
  refine MatrixLinearNs366.core_arithmetic_prop_lem_12 (MatrixLinearNs366.add (MatrixLinearNs366.add
    (MatrixLinearNs366.core_arithmetic_prop_lem_12 (MatrixLinearNs366.core_arithmetic_prop_lem_12 ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact ((h _ _).mul (h _ _)).mul (h _ _)

private theorem abs_eq_lem_1262 (δ : ℕ) : MatrixLinearNs366 1 (mvpolyPolySumDef_76 δ) :=
  sum_mem_of_mvpoly_poly_lem_106 _ _ fun _ _ => matrix_linear_prop_of_mvpoly_poly_lem_168 (isHomogeneous_X _ _)

private def absDef_588 {δ : ℕ} : CombinatoricsGraphStruct24 δ → ℕ
  | .inl _ => 1
  | .inr _ => 3

private theorem matrix_linear_prop_lem_1726 (δ : ℕ) (r : CombinatoricsGraphStruct24 δ) :
    MatrixLinearNs366 (absDef_588 r) (matrixMvpolyPolyDef_14 δ (mvpolyPolySumDef_76 δ) r) := by
  rcases r with ⟨i, β⟩ | α
  · have := (matrix_linear_prop_of_mvpoly_poly_lem_168 (s := β.1) (isHomogeneous_one _ _)).mul
      ((abs_eq_lem_1262 δ).mvpoly_poly_eq_of_computable_lem i)
    simpa [matrixMvpolyPolyDef_14, absDef_588] using this
  · exact det_prop_of_mvpoly_poly_lem_10 fun i j => ((abs_eq_lem_1262 δ).mvpoly_poly_eq_of_computable_lem i).matrix_linear_prop_lem_1608 _ _ _

private theorem sum_eq_lem_2544 {δ : ℕ} (hδ : 2 ≤ δ) :
    ∑ c, absDef_588 (mvpolyPolyMatrixDef_150 δ c) = 3 * (δ - 1) ^ 2 := by
  rw [Equiv.sum_comp (mvpolyPolyMatrixDef_150 δ) absDef_588, Fintype.sum_sum_type]
  simp only [absDef_588, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, smul_eq_mul, mul_one, card_le_lem_1242, card_le_lem_708]
  rcases Nat.lt_or_ge δ 3 with h | h
  · obtain rfl : δ = 2 := by omega
    decide
  · obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    simp only [h, ↓reduceIte]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 + 2 = k + 3 by omega]
    have key : ∀ a : ℕ, ((a.choose 2 : ℕ) : ℚ) = a * (a - 1) / 2 := fun a => Nat.cast_choose_two ℚ a
    have : ((3 * (k + 2).choose 2 + (k + 3).choose 2 * 3 : ℕ) : ℚ) = ((3 * (k + 2) ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [key, key]; push_cast; ring
    exact_mod_cast this

theorem matrix_linear_prop_lem_142 {δ : ℕ} (hδ : 2 ≤ δ) :
    (mvpolyPolyDetDef_16 δ).IsHomogeneous (3 * (δ - 1) ^ 2) := by
  have hentry : ∀ c γ, ((mvpolyPolyMatrixDef_60 δ (mvpolyPolySumDef_76 δ)) c γ).IsHomogeneous
      (absDef_588 (mvpolyPolyMatrixDef_150 δ c)) :=
    fun c γ => matrix_linear_prop_lem_1726 δ (mvpolyPolyMatrixDef_150 δ c) γ.1
  rw [← sum_eq_lem_2544 hδ]
  unfold mvpolyPolyDetDef_16
  rw [det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def, ← mem_homogeneousSubmodule]
  refine zsmul_mem ?_ _
  rw [mem_homogeneousSubmodule]
  have := IsHomogeneous.prod Finset.univ (fun i => mvpolyPolyMatrixDef_60 δ (mvpolyPolySumDef_76 δ) (σ i) i)
    (fun i => absDef_588 (mvpolyPolyMatrixDef_150 δ (σ i))) (fun i _ => hentry _ _)
  rwa [Equiv.sum_comp σ (fun c => absDef_588 (mvpolyPolyMatrixDef_150 δ c))] at this

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CombinatoricsGraphNs18.MatrixLinearNs2078
