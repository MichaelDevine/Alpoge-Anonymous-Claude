import Proofs.MatrixLinear.AllDegreesFormDefsWittSubspaceExists
import Proofs.PolynomialRings.AllDegreesFormPolynomialRingsEqPart6

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial Finset PolynomialRingsNs322

variable {r k : ℕ}

private def CoreArithmeticNs3010 (I : Finset (Fin (r * k))) : Prop := IsCardLtPred8 (k := k) (IsCoreArithmeticIffPred2 I) = I

private instance : DecidablePred (CoreArithmeticNs3010 (r := r) (k := k)) := fun _ => decEq _ _

private theorem matrix_linear_le_lem_1414 {m : ℕ} (hm : m ≤ k) {μ : Fin r →₀ ℕ} (h : μ ∈ mvpolyPolyIdealDef_196 r m)
    (i : Fin r) : μ i ≤ k :=
  ((Finsupp.le_degree i μ).trans_lt (deg_iff_lem.1 h).2).le.trans hm

private theorem matrix_linear_prop_lem_546 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (IsCardLtPred8 (k := k) μ).card = μ.degree := by
  rw [← card_deg_prod_mem_lem, polynomial_rings_prop_lem_1084 hμ]

private theorem matrix_linear_prop_lem_1708 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    CoreArithmeticNs3010 (IsCardLtPred8 (k := k) μ) := by
  unfold CoreArithmeticNs3010
  rw [polynomial_rings_prop_lem_1084 hμ]

private def matrixLinearDef_1030 {m : ℕ} (hm : m ≤ k) :
    {I : CardStruct74 m (r * k) // CoreArithmeticNs3010 I.1} ≃ {μ // μ ∈ mvpolyPolyIdealDef_196 r m} where
  toFun I := ⟨IsCoreArithmeticIffPred2 I.1.1, mvpoly_poly_mem_lem_154 I.1⟩
  invFun μ := ⟨⟨IsCardLtPred8 μ.1, by
    rw [matrix_linear_prop_lem_546 (matrix_linear_le_lem_1414 hm μ.2)]
    exact deg_iff_lem.1 μ.2⟩, matrix_linear_prop_lem_1708 (matrix_linear_le_lem_1414 hm μ.2)⟩
  left_inv I := Subtype.ext (Subtype.ext I.2)
  right_inv μ := Subtype.ext (polynomial_rings_prop_lem_1084 (matrix_linear_le_lem_1414 hm μ.2))

private def matrixMvpolyPolyDef_6 {R : Type} [CommRing R] (m : ℕ) (Φ : Fin r → MvPolynomial (Fin r) R) :
    Matrix (CardStruct74 m (r * k)) (CardStruct74 m (r * k)) R := fun I I' =>
  if CoreArithmeticNs3010 I.1 then mvpolyPolyDef_1418 Φ (IsCoreArithmeticIffPred2 I.1) (IsCoreArithmeticIffPred2 I'.1) else if I' = I then 1 else 0

private theorem matrix_linear_prop_of_mvpoly_poly_lem_262 {R : Type} [CommRing R] {m : ℕ} (hm : m ≤ k)
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : IsMvpolyPolyMvpolyEqZeroPred2 m Φ G) :
    IsUnit (matrixMvpolyPolyDef_6 (k := k) m Φ).det := by
  have hΦ : ∀ i, constantCoeff (Φ i) = 0 := fun i => (h.1 i).1
  have hG : ∀ i, constantCoeff (G i) = 0 := fun i => (h.1 i).2
  rw [Matrix.twoBlockTriangular_det _ (fun I => CoreArithmeticNs3010 I.1) (fun I hI I' hI' => by
    simp only [matrixMvpolyPolyDef_6, ite_eq_right hI]
    rw [ite_eq_right]
    rintro rfl
    exact hI hI')]
  have hoff :
      Matrix.toSquareBlockProp (matrixMvpolyPolyDef_6 (k := k) m Φ) (fun I => ¬CoreArithmeticNs3010 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold matrixMvpolyPolyDef_6
    rw [ite_eq_right I.2]
    by_cases h_step_hyp_47430 : I = I'
    · subst h_step_hyp_47430
      simp
    · rw [ite_eq_right h_step_hyp_47430, ite_eq_right (fun h => h_step_hyp_47430 (Subtype.ext h.symm))]
  let A : Matrix {μ // μ ∈ mvpolyPolyIdealDef_196 r m} {μ // μ ∈ mvpolyPolyIdealDef_196 r m} R := fun μ ν =>
    mvpolyPolyDef_1418 Φ μ.1 ν.1
  let B : Matrix {μ // μ ∈ mvpolyPolyIdealDef_196 r m} {μ // μ ∈ mvpolyPolyIdealDef_196 r m} R := fun μ ν =>
    mvpolyPolyDef_1418 G μ.1 ν.1
  have h_eq_hyp_6100 : Matrix.toSquareBlockProp (matrixMvpolyPolyDef_6 (k := k) m Φ) (fun I => CoreArithmeticNs3010 I.1) =
      A.submatrix (matrixLinearDef_1030 hm) (matrixLinearDef_1030 hm) := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply]
    unfold matrixMvpolyPolyDef_6
    rw [ite_eq_left I.2]
    rfl
  have hAB : A * B = 1 := by
    ext μ ν
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hT : constantCoeff (aeval G (monomial ν.1 (1 : R))) = 0 := by
      rw [constantCoeff_eq]
      exact deg_prop_of_mvpoly_poly_lem hG ν.1 0 (by
        rw [map_zero]
        exact (deg_iff_lem.1 ν.2).1)
    have hcoeff := (h.2 (monomial ν.1 1)).1 μ.1 (deg_iff_lem.1 μ.2).2
    rw [coeff_sum_mem_of_mvpoly_poly_lem_70 hΦ hT (deg_iff_lem.1 μ.2).2, coeff_monomial, ← sum_coe_sort (mvpolyPolyIdealDef_196 r m)]
      at hcoeff
    have hsum : ∑ x, A μ x * B x ν =
        ∑ x : {x // x ∈ mvpolyPolyIdealDef_196 r m},
          (aeval G (monomial ν.1 (1 : R))).coeff x.1 * mvpolyPolyDef_1418 Φ μ.1 x.1 :=
      sum_congr rfl fun x _ => mul_comm _ _
    rw [hsum, hcoeff]
    simp only [Subtype.ext_iff, eq_comm]
  rw [hoff, Matrix.det_one, mul_one, h_eq_hyp_6100, Matrix.det_submatrix_equiv_self]
  exact Matrix.isUnit_det_of_right_inverse hAB

private def IsCardLtPred6 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) (I : CardStruct74 m (r * k)) : ℕ :=
  if CoreArithmeticNs3010 I.1 then m * Fintype.card (CardStruct74 m (r * k)) + ρ (IsCoreArithmeticIffPred2 I.1)
  else
    (Fintype.equivFin (CardStruct74 m (r * k)) I : ℕ) + Fintype.card (CardStruct74 m (r * k)) * I.1.card

private theorem card_lt_lem_20 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : CardStruct74 m (r * k)}
    (hI : ¬CoreArithmeticNs3010 I.1) : IsCardLtPred6 ρ I < m * Fintype.card (CardStruct74 m (r * k)) := by
  simp only [IsCardLtPred6, ite_eq_right hI]
  have h1 := (Fintype.equivFin (CardStruct74 m (r * k)) I).2
  have h2 : Fintype.card (CardStruct74 m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (CardStruct74 m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  rw [mul_comm m]
  omega

private theorem card_le_lem_302 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ) {I : CardStruct74 m (r * k)}
    (hI : CoreArithmeticNs3010 I.1) : m * Fintype.card (CardStruct74 m (r * k)) ≤ IsCardLtPred6 ρ I := by
  simp only [IsCardLtPred6, ite_eq_left hI]
  omega

private theorem matrix_linear_lt_of_card_lem {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : CardStruct74 m (r * k)} (hI : ¬CoreArithmeticNs3010 I.1) (hI' : ¬CoreArithmeticNs3010 I'.1)
    (h : I.1.card < I'.1.card) :
    IsCardLtPred6 ρ I < IsCardLtPred6 ρ I' := by
  simp only [IsCardLtPred6, ite_eq_right hI, ite_eq_right hI']
  have h1 := (Fintype.equivFin (CardStruct74 m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (CardStruct74 m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  omega

private theorem card_le_lem_906 {m : ℕ} (ρ : (Fin r →₀ ℕ) → ℕ)
    {I I' : CardStruct74 m (r * k)} (hI : ¬CoreArithmeticNs3010 I.1) (hI' : ¬CoreArithmeticNs3010 I'.1)
    (h : IsCardLtPred6 ρ I < IsCardLtPred6 ρ I') :
    I.1.card ≤ I'.1.card :=
  not_lt.1 fun hc => absurd h (not_lt.2 (matrix_linear_lt_of_card_lem ρ hI' hI hc).le)

private theorem inj_prop_lem_4 {m : ℕ} {ρ : (Fin r →₀ ℕ) → ℕ}
    (hρ : Set.InjOn ρ (mvpolyPolyIdealDef_196 r m)) :
    Function.Injective (IsCardLtPred6 (k := k) (m := m) ρ) := by
  intro I I' h
  by_cases hI : CoreArithmeticNs3010 I.1 <;> by_cases hI' : CoreArithmeticNs3010 I'.1
  · simp only [IsCardLtPred6, ite_eq_left hI, ite_eq_left hI'] at h
    have := hρ (mvpoly_poly_mem_lem_154 I) (mvpoly_poly_mem_lem_154 I') (by omega)
    exact Subtype.ext (hI.symm.trans ((congrArg IsCardLtPred8 this).trans hI'))
  · have := card_lt_lem_20 ρ hI'
    have := card_le_lem_302 ρ hI
    omega
  · have := card_lt_lem_20 ρ hI
    have := card_le_lem_302 ρ hI'
    omega
  · rcases lt_trichotomy I.1.card I'.1.card with hc | hc | hc
    · exact absurd h (matrix_linear_lt_of_card_lem ρ hI hI' hc).ne
    · simp only [IsCardLtPred6, ite_eq_right hI, ite_eq_right hI', hc] at h
      exact (Fintype.equivFin _).injective (Fin.ext (by omega))
    · exact absurd h (matrix_linear_lt_of_card_lem ρ hI' hI hc).ne'

private theorem matrix_linear_eq_lem_4188 (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (IsCoreArithmeticIffPred2 J) (if J = a then x else 0) = if J = a then monomial (IsCoreArithmeticIffPred2 a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def matrixLinearDef_1588 (N : ℤ) (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then N else 0) - (if J = I₀ then N else 0)

private theorem matrix_linear_eq_zero_lem_1176 (N : ℤ) {I I₀ : Finset (Fin (r * k))}
    (h : IsCoreArithmeticIffPred2 I₀ = IsCoreArithmeticIffPred2 I) :
    MatrixLinearNs508 (matrixLinearDef_1588 N I I₀) = 0 := by
  simp only [MatrixLinearNs508, matrixLinearDef_1588, map_sub, sum_sub_distrib, matrix_linear_eq_lem_4188, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem matrix_linear_eq_lem_9762 {F : Type} [Field F] (s : Fin r → 𝓞 F) (N : ℤ)
    (I I₀ I' : Finset (Fin (r * k))) :
    polynomialRingsDef_338 s (matrixLinearDef_1588 N I I₀) I' =
      N * absProdMatrixDef (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        N * absProdMatrixDef (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [polynomialRingsDef_338, matrixLinearDef_1588, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem matrix_linear_eq_lem_11676 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) :
    absProdMatrixDef x I I = 1 := by
  simp [absProdMatrixDef]

private theorem matrix_linear_eq_zero_lem_1688 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    {I J : Finset (Fin n)} (h : ¬I ⊆ J) : absProdMatrixDef x I J = 0 := by
  simp [absProdMatrixDef, h]

private def IsMvpolyPolySuppLePred28 (P : MvPolynomial (Fin r) ℤ) : Finset (Fin (r * k)) → ℤ :=
  fun J => ∑ α ∈ P.support, if J = IsCardLtPred8 α then P.coeff α else 0

private theorem matrix_linear_prop_of_mvpoly_poly_lem_82 {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) :
    MatrixLinearNs508 (IsMvpolyPolySuppLePred28 (k := k) P) = P := by
  simp only [MatrixLinearNs508, IsMvpolyPolySuppLePred28, map_sum, matrix_linear_eq_lem_4188]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]
  conv_rhs => rw [← support_sum_monomial_coeff P]
  exact sum_congr rfl fun α hα => by rw [polynomial_rings_prop_lem_1084 (hP α hα)]

private theorem matrix_linear_prop_of_mvpoly_poly_lem_258 {P : MvPolynomial (Fin r) ℤ}
    (hP : ∀ α ∈ P.support, ∀ i, α i ≤ k) {ℓ B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B) :
    PolynomialRingsNs1378 ℓ (IsMvpolyPolySuppLePred28 (k := k) P) B := by
  intro J
  by_cases h : ∃ α ∈ P.support, J = IsCardLtPred8 α
  · obtain ⟨α, hα, rfl⟩ := h
    have zmodDef_48 : IsMvpolyPolySuppLePred28 (k := k) P (IsCardLtPred8 α) = P.coeff α := by
      rw [IsMvpolyPolySuppLePred28, sum_eq_single α]
      · simp
      · intro β hβ coeff_ne_zero_of_val_lem
        rw [ite_eq_right]
        intro heq
        apply coeff_ne_zero_of_val_lem
        rw [← polynomial_rings_prop_lem_1084 (k := k) (hP β hβ), ← heq, polynomial_rings_prop_lem_1084 (hP α hα)]
      · intro hα'
        exact absurd hα hα'
    rw [zmodDef_48, matrix_linear_prop_lem_546 (hP α hα)]
    exact hle α
  · have zmodDef_48 : IsMvpolyPolySuppLePred28 (k := k) P J = 0 :=
      sum_eq_zero fun α hα => ite_eq_right fun h' => h ⟨α, hα, h'⟩
    rw [zmodDef_48, Int.cast_zero, abs_zero, zero_mul]
    exact hB

section WittSubspaceWeightsNs4
variable {F : Type} [Field F]

private theorem coeff_eq_of_mvpoly_poly_lem_98 {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : value_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {I : CardStruct74 m (r * k)} (hI : CoreArithmeticNs3010 I.1) :
    matrixDef_302 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixMvpolyPolyDef_6 m Φ) I c =
      (aeval Φ (mvpolyPolyMvpolyDef_258 s (MatrixLinearNs508 c))).coeff (IsCoreArithmeticIffPred2 I.1) := by
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_128 s hΦ c hc (by rw [card_deg_prod_mem_lem]; exact I.2.2)]
  unfold matrixDef_302 matrixMvpolyPolyDef_6
  simp only [hI, ite_true]
  rfl

private theorem matrix_linear_eq_of_mvpoly_poly_lem_520 {m : ℕ} (s : Fin r → 𝓞 F)
    (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (c : Finset (Fin (r * k)) → ℤ)
    {I : CardStruct74 m (r * k)} (hI : ¬CoreArithmeticNs3010 I.1) :
    matrixDef_302 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixMvpolyPolyDef_6 m Φ) I c =
      polynomialRingsDef_338 s c I.1 := by
  unfold matrixDef_302 matrixMvpolyPolyDef_6
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

end WittSubspaceWeightsNs4

theorem matrix_linear_eq_lem_10358 : WittSubspaceStruct246 := by
  intro F _ _ r m k k' s ℓ H E hm hk' hℓ hH ⟨MatrixLinearNs1980⟩
  obtain ⟨G, hG⟩ := MatrixLinearNs1980.inv
  have hΦ : ∀ i, constantCoeff (MatrixLinearNs1980.Φ i) = 0 := fun i => (hG.1 i).1
  have h_ne_zero_hyp_280 : 0 ≤ H := (mul_nonneg hℓ (Nat.cast_nonneg m)).trans hH
  have hbound : ∀ I : CardStruct74 m (r * k), ∀ i, IsCoreArithmeticIffPred2 I.1 i ≤ k :=
    fun I => matrix_linear_le_lem_1414 hm (mvpoly_poly_mem_lem_154 I)
  have hwt : ∀ I : CardStruct74 m (r * k), ℓ * I.1.card ≤ H := fun I =>
    (mul_le_mul_of_nonneg_left (by exact_mod_cast I.2.2.le) hℓ).trans hH
  refine ⟨{
    g := matrixMvpolyPolyDef_6 m MatrixLinearNs1980.Φ
    unit := matrix_linear_prop_of_mvpoly_poly_lem_262 hm hG
    adapted := ?_
    rank := IsCardLtPred6 MatrixLinearNs1980.rank
    rank_inj := inj_prop_lem_4 MatrixLinearNs1980.rank_inj
    step := fun I => if CoreArithmeticNs3010 I.1 then MatrixLinearNs1980.step (IsCoreArithmeticIffPred2 I.1) else 1
    core_arithmetic_ne_lem_160 := ?_
    wt := fun I => if CoreArithmeticNs3010 I.1 then MatrixLinearNs1980.wt (IsCoreArithmeticIffPred2 I.1) else ℓ * I.1.card
    core_arithmetic_le_lem_4040 := ?_
    shift := ?_
    total := ?_ }⟩
  · intro I I' h
    unfold matrixMvpolyPolyDef_6 at h
    split_ifs at h with hI h'
    · by_contra hc
      push Not at hc
      exact h (polynomial_rings_eq_zero_of_mvpoly_poly_lem_248 hΦ (by rw [card_deg_prod_mem_lem, card_deg_prod_mem_lem]; exact hc))
    · rw [h']
    · exact absurd rfl h
  · intro I
    split_ifs
    · exact MatrixLinearNs1980.core_arithmetic_ne_lem_160 _
    · refine ⟨one_ne_zero, ?_⟩
      have : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
      rw [this]
      exact Real.one_le_exp h_ne_zero_hyp_280
  · intro I
    split_ifs
    · exact MatrixLinearNs1980.core_arithmetic_le_lem_4040 _ (mvpoly_poly_mem_lem_154 I)
    · rw [abs_of_nonneg (mul_nonneg hℓ (Nat.cast_nonneg _))]
      exact hwt I
  · intro I N
    by_cases hI : CoreArithmeticNs3010 I.1
    · obtain ⟨P, hP, matrix_linear_eq_lem_10524, witt_subspace_eq_zero_lem_174, hle⟩ := MatrixLinearNs1980.shift (IsCoreArithmeticIffPred2 I.1) (mvpoly_poly_mem_lem_154 I) N
      have h_mem_hyp_1110 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i =>
        (degreeOf_le_iff.1 (hle.1 i) α hα).trans hk'
      have hdiag := matrix_linear_prop_of_mvpoly_poly_lem_82 h_mem_hyp_1110
      have zmodDef_48 : value_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (IsMvpolyPolySuppLePred28 P) = 0 := by
        rw [polynomial_rings_eq_lem_2568, hdiag]
        exact RingHom.mem_ker.1 hP
      refine ⟨IsMvpolyPolySuppLePred28 P, zmodDef_48, ?_, ?_, ?_⟩
      · rw [coeff_eq_of_mvpoly_poly_lem_98 s hΦ _ zmodDef_48 hI, hdiag, matrix_linear_eq_lem_10524]
        simp only [hI, ite_true]
      · intro I' hlt
        by_cases hI' : CoreArithmeticNs3010 I'.1
        · rw [coeff_eq_of_mvpoly_poly_lem_98 s hΦ _ zmodDef_48 hI', hdiag]
          refine witt_subspace_eq_zero_lem_174 _ (mvpoly_poly_mem_lem_154 I') ?_
          simp only [IsCardLtPred6, hI, hI', ite_true] at hlt
          omega
        · exact absurd hlt (not_lt.2 ((card_lt_lem_20 _ hI').le.trans (card_le_lem_302 _ hI)))
      · refine matrix_linear_prop_of_mvpoly_poly_lem_258 h_mem_hyp_1110 (by positivity) fun μ => ?_
        simp only [hI, ite_true]
        exact hle.2 μ
    · have h_step_hyp_8866 : IsCoreArithmeticIffPred2 (IsCardLtPred8 (k := k) (IsCoreArithmeticIffPred2 I.1)) = IsCoreArithmeticIffPred2 I.1 :=
        polynomial_rings_prop_lem_1084 (hbound I)
      have coeff_ne_zero_of_val_lem : I.1 ≠ IsCardLtPred8 (IsCoreArithmeticIffPred2 I.1) := fun h => hI h.symm
      have hcard : (IsCardLtPred8 (k := k) (IsCoreArithmeticIffPred2 I.1)).card = I.1.card := by
        rw [← card_deg_prod_mem_lem, h_step_hyp_8866, card_deg_prod_mem_lem]
      have h_step_hyp_62542 : CoreArithmeticNs3010 (IsCardLtPred8 (k := k) (IsCoreArithmeticIffPred2 I.1)) := by
        unfold CoreArithmeticNs3010
        rw [h_step_hyp_8866]
      have zmodDef_48 : value_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (matrixLinearDef_1588 N I.1 (IsCardLtPred8 (IsCoreArithmeticIffPred2 I.1))) = 0 := by
        rw [polynomial_rings_eq_lem_2568, matrix_linear_eq_zero_lem_1176 N h_step_hyp_8866, map_zero]
      refine ⟨matrixLinearDef_1588 N I.1 (IsCardLtPred8 (IsCoreArithmeticIffPred2 I.1)), zmodDef_48, ?_, ?_, ?_⟩
      · rw [matrix_linear_eq_of_mvpoly_poly_lem_520 s MatrixLinearNs1980.Φ _ hI, matrix_linear_eq_lem_9762, matrix_linear_eq_lem_11676,
          matrix_linear_eq_zero_lem_1688 _ (fun hs => coeff_ne_zero_of_val_lem (eq_of_subset_of_card_le hs hcard.le))]
        simp [hI]
      · intro I' hlt
        by_cases hI' : CoreArithmeticNs3010 I'.1
        · rw [coeff_eq_of_mvpoly_poly_lem_98 s hΦ _ zmodDef_48 hI', matrix_linear_eq_zero_lem_1176 N h_step_hyp_8866]
          simp [mvpolyPolyMvpolyDef_258]
        · have hc := card_le_lem_906 MatrixLinearNs1980.rank hI hI' hlt
          rw [matrix_linear_eq_of_mvpoly_poly_lem_520 s MatrixLinearNs1980.Φ _ hI', matrix_linear_eq_lem_9762, matrix_linear_eq_zero_lem_1688,
            matrix_linear_eq_zero_lem_1688, mul_zero, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ h_step_hyp_62542)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        simp only [matrixLinearDef_1588, hI, ite_false]
        have hB : 0 ≤ |(N : ℝ)| * Real.exp (ℓ * I.1.card) := by positivity
        by_cases h1 : J = I.1
        · subst h1
          rw [ite_eq_left rfl, ite_eq_right coeff_ne_zero_of_val_lem, sub_zero]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · by_cases h2 : J = IsCardLtPred8 (IsCoreArithmeticIffPred2 I.1)
          · subst h2
            rw [ite_eq_right h1, ite_eq_left rfl, zero_sub, Int.cast_neg, abs_neg, hcard]
            exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [ite_eq_right h1, ite_eq_right h2, sub_zero, Int.cast_zero, abs_zero, zero_mul]
            positivity
  · rw [← Fintype.sum_subtype_add_sum_subtype (fun I : CardStruct74 m (r * k) => CoreArithmeticNs3010 I.1)]
    have hoff : ∑ I : {I : CardStruct74 m (r * k) // ¬CoreArithmeticNs3010 I.1},
        ((m : ℝ) - I.1.1.card) *
          ((if CoreArithmeticNs3010 I.1.1 then MatrixLinearNs1980.wt (IsCoreArithmeticIffPred2 I.1.1) else ℓ * I.1.1.card) -
            ℓ * I.1.1.card) = 0 :=
      sum_eq_zero fun I _ => by simp [I.2]
    rw [hoff, add_zero, ← (matrixLinearDef_1030 hm).symm.sum_comp]
    refine le_of_eq_of_le ?_ MatrixLinearNs1980.total
    rw [← sum_coe_sort (mvpolyPolyIdealDef_196 r m)]
    refine sum_congr rfl fun μ _ => ?_
    have hμ := matrix_linear_le_lem_1414 hm μ.2
    simp [matrixLinearDef_1030, matrix_linear_prop_lem_1708 hμ, polynomial_rings_prop_lem_1084 hμ, matrix_linear_prop_lem_546 hμ]

theorem matrix_linear_eq_lem_3636 : WittSubspaceStruct246 := matrix_linear_eq_lem_10358

end Arithmetic2.AllDegreesForm
