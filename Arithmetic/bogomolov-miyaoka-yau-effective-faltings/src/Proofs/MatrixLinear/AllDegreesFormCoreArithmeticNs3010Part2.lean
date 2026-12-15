import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIdealPart2
import Proofs.PolynomialRings.PolynomialRingsNs322CoreArithmeticLePart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial Finset PolynomialRingsNs322

variable {r k : ℕ}

private def CoreArithmeticNs3010 (I : Finset (Fin (r * k))) : Prop := IsCardLtPred8 (k := k) (IsCoreArithmeticIffPred2 I) = I

private instance : DecidablePred (CoreArithmeticNs3010 (r := r) (k := k)) := fun _ => decEq _ _

private theorem CoreArithmeticNs3010.eq {I I' : Finset (Fin (r * k))} (hI : CoreArithmeticNs3010 I) (hI' : CoreArithmeticNs3010 I')
    (h : IsCoreArithmeticIffPred2 I = IsCoreArithmeticIffPred2 I') : I = I' :=
  hI.symm.trans ((congrArg (IsCardLtPred8 (k := k)) h).trans hI')

private theorem matrix_linear_le_lem_2236 {m : ℕ} (hm : m ≤ k) (I : CardStruct74 m (r * k)) (i : Fin r) :
    IsCoreArithmeticIffPred2 I.1 i ≤ k := by
  have h1 := Finsupp.le_degree i (IsCoreArithmeticIffPred2 I.1)
  rw [card_deg_prod_mem_lem] at h1
  have := I.2.2
  omega

private theorem matrix_linear_prop_lem_546 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    (IsCardLtPred8 (k := k) μ).card = μ.degree := by
  rw [← card_deg_prod_mem_lem, polynomial_rings_prop_lem_1084 hμ]

private def matrixMvpolyPolyDef_6 {R : Type} [CommRing R] (m : ℕ) :
    Matrix (CardStruct74 m (r * k)) (CardStruct74 m (r * k)) R := fun I I' =>
  if CoreArithmeticNs3010 I.1 then (if IsCoreArithmeticIffPred2 I'.1 = IsCoreArithmeticIffPred2 I.1 then 1 else 0) else if I' = I then 1 else 0

private theorem matrix_linear_prop_lem_2002 {R : Type} [CommRing R] (m : ℕ) :
    (matrixMvpolyPolyDef_6 (R := R) (r := r) (k := k) m).det = 1 := by
  have hz : ∀ I : CardStruct74 m (r * k), ¬CoreArithmeticNs3010 I.1 → ∀ I' : CardStruct74 m (r * k), CoreArithmeticNs3010 I'.1 →
      matrixMvpolyPolyDef_6 (R := R) m I I' = 0 := by
    intro I hI I' hI'
    unfold matrixMvpolyPolyDef_6
    rw [if_neg hI, if_neg]
    rintro rfl
    exact hI hI'
  rw [Matrix.twoBlockTriangular_det _ (fun I => CoreArithmeticNs3010 I.1) hz]
  have h1 : Matrix.toSquareBlockProp (matrixMvpolyPolyDef_6 (R := R) (r := r) (k := k) m)
      (fun I => CoreArithmeticNs3010 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold matrixMvpolyPolyDef_6
    rw [if_pos I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (Subtype.ext (CoreArithmeticNs3010.eq I.2 I'.2 ht.symm)))
  have h2 : Matrix.toSquareBlockProp (matrixMvpolyPolyDef_6 (R := R) (r := r) (k := k) m)
      (fun I => ¬CoreArithmeticNs3010 I.1) = 1 := by
    ext I I'
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply]
    unfold matrixMvpolyPolyDef_6
    rw [if_neg I.2]
    by_cases h : I = I'
    · subst h
      simp
    · rw [if_neg h, if_neg fun h' => h (Subtype.ext h'.symm)]
  rw [h1, h2, Matrix.det_one, Matrix.det_one, mul_one]

private def cardDef_48 (m : ℕ) (I : CardStruct74 m (r * k)) : ℕ :=
  (if CoreArithmeticNs3010 I.1 then m else 0) + I.1.card

private def IsCardLtPred6 (m : ℕ) (I : CardStruct74 m (r * k)) : ℕ :=
  (Fintype.equivFin (CardStruct74 m (r * k)) I : ℕ) + Fintype.card (CardStruct74 m (r * k)) * cardDef_48 m I

private theorem matrix_linear_lt_lem_202 {m : ℕ} {I I' : CardStruct74 m (r * k)}
    (h : cardDef_48 m I < cardDef_48 m I') : IsCardLtPred6 m I < IsCardLtPred6 m I' := by
  have h1 := (Fintype.equivFin (CardStruct74 m (r * k)) I).2
  have h2 := Nat.mul_le_mul_left (Fintype.card (CardStruct74 m (r * k))) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h2
  unfold IsCardLtPred6
  omega

private theorem matrix_linear_le_lem_114 {m : ℕ} {I I' : CardStruct74 m (r * k)}
    (h : IsCardLtPred6 m I < IsCardLtPred6 m I') : cardDef_48 m I ≤ cardDef_48 m I' :=
  not_lt.1 fun hc => absurd h (not_lt.2 (matrix_linear_lt_lem_202 hc).le)

private theorem inj_prop_lem_4 {m : ℕ} :
    Function.Injective (IsCardLtPred6 (r := r) (k := k) m) := by
  have hN : ∀ I : CardStruct74 m (r * k), IsCardLtPred6 m I % Fintype.card (CardStruct74 m (r * k)) =
      (Fintype.equivFin (CardStruct74 m (r * k)) I : ℕ) := fun I => by
    rw [IsCardLtPred6, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fintype.equivFin _ I).2]
  intro I I' h
  exact (Fintype.equivFin _).injective (Fin.ext (by rw [← hN, ← hN, h]))

private theorem card_lt_lem_32 {m : ℕ} {I : CardStruct74 m (r * k)} (hI : ¬CoreArithmeticNs3010 I.1) :
    IsCardLtPred6 m I < Fintype.card (CardStruct74 m (r * k)) * m := by
  have h1 := (Fintype.equivFin (CardStruct74 m (r * k)) I).2
  have h2 : Fintype.card (CardStruct74 m (r * k)) * (I.1.card + 1) ≤
      Fintype.card (CardStruct74 m (r * k)) * m := Nat.mul_le_mul_left _ I.2.2
  rw [mul_add, mul_one] at h2
  unfold IsCardLtPred6 cardDef_48
  rw [if_neg hI, zero_add]
  omega

private theorem card_le_lem_1052 {m : ℕ} {I : CardStruct74 m (r * k)} (hI : CoreArithmeticNs3010 I.1) :
    Fintype.card (CardStruct74 m (r * k)) * m ≤ IsCardLtPred6 m I := by
  have h := Nat.mul_le_mul_left (Fintype.card (CardStruct74 m (r * k))) (Nat.le_add_right m I.1.card)
  unfold IsCardLtPred6 cardDef_48
  rw [if_pos hI]
  omega

private theorem card_le_lem_1182 {m : ℕ} {I I' : CardStruct74 m (r * k)} (hI : CoreArithmeticNs3010 I.1)
    (h : IsCardLtPred6 m I < IsCardLtPred6 m I') : CoreArithmeticNs3010 I'.1 ∧ I.1.card ≤ I'.1.card := by
  have hl := matrix_linear_le_lem_114 h
  unfold cardDef_48 at hl
  rw [if_pos hI] at hl
  by_cases hI' : CoreArithmeticNs3010 I'.1
  · rw [if_pos hI'] at hl
    exact ⟨hI', by omega⟩
  · rw [if_neg hI'] at hl
    have := I'.2.2
    omega

private theorem card_le_lem_906 {m : ℕ} {I I' : CardStruct74 m (r * k)} (hI : ¬CoreArithmeticNs3010 I.1)
    (hI' : ¬CoreArithmeticNs3010 I'.1) (h : IsCardLtPred6 m I < IsCardLtPred6 m I') : I.1.card ≤ I'.1.card := by
  have hl := matrix_linear_le_lem_114 h
  unfold cardDef_48 at hl
  rwa [if_neg hI, if_neg hI', zero_add, zero_add] at hl

private theorem matrix_linear_eq_lem_4188 (J a : Finset (Fin (r * k))) (x : ℤ) :
    monomial (IsCoreArithmeticIffPred2 J) (if J = a then x else 0) = if J = a then monomial (IsCoreArithmeticIffPred2 a) x else 0 := by
  split_ifs with h
  · rw [h]
  · exact map_zero _

private def matrixLinearDef_1588 (I I₀ : Finset (Fin (r * k))) : Finset (Fin (r * k)) → ℤ :=
  fun J => (if J = I then 1 else 0) - (if J = I₀ then 1 else 0)

private theorem matrix_linear_eq_zero_lem_1176 {I I₀ : Finset (Fin (r * k))} (h : IsCoreArithmeticIffPred2 I₀ = IsCoreArithmeticIffPred2 I) :
    MatrixLinearNs508 (matrixLinearDef_1588 I I₀) = 0 := by
  simp only [MatrixLinearNs508, matrixLinearDef_1588, map_sub, sum_sub_distrib, matrix_linear_eq_lem_4188, sum_ite_eq',
    mem_univ, ite_true, h, sub_self]

private theorem matrix_linear_eq_lem_9762 {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I₀ I' : Finset (Fin (r * k))) :
    polynomialRingsDef_338 s (matrixLinearDef_1588 I I₀) I' =
      absProdMatrixDef (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I -
        absProdMatrixDef (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I₀ := by
  simp only [polynomialRingsDef_338, matrixLinearDef_1588, Int.cast_sub, sub_mul, sum_sub_distrib]
  congr 1 <;> simp [apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem matrix_linear_eq_lem_4498 {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (I I' : Finset (Fin (r * k))) :
    polynomialRingsDef_338 s (fun J => if J = I then 1 else 0) I' =
      absProdMatrixDef (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I' I := by
  simp [polynomialRingsDef_338, apply_ite (Int.cast : ℤ → 𝓞 F)]

private theorem matrix_linear_eq_lem_11676 {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R)
    (I : Finset (Fin n)) : absProdMatrixDef x I I = 1 := by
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

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1186 {F : Type} [Field F] (s : Fin r → 𝓞 F)
    (P : MvPolynomial (Fin r) ℤ) : constantCoeff (mvpolyPolyMvpolyDef_258 s P) = aeval s P := by
  unfold mvpolyPolyMvpolyDef_258
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

section WittSubspaceWeightsNs4
variable {F : Type} [Field F]

private theorem matrix_linear_eq_of_sum_lem_34 {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : CardStruct74 m (r * k)} (hI : CoreArithmeticNs3010 I.1) :
    matrixDef_302 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixMvpolyPolyDef_6 m) I c =
      ∑ I' : CardStruct74 m (r * k), if IsCoreArithmeticIffPred2 I'.1 = IsCoreArithmeticIffPred2 I.1 then polynomialRingsDef_338 s c I'.1 else 0 := by
  unfold matrixDef_302 matrixMvpolyPolyDef_6
  simp only [hI, ite_true, ite_mul, one_mul, zero_mul]
  rfl

private theorem coeff_eq_of_mvpoly_poly_lem_98 {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : CardStruct74 m (r * k)} (hI : CoreArithmeticNs3010 I.1) :
    matrixDef_302 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixMvpolyPolyDef_6 m) I c =
      (mvpolyPolyMvpolyDef_258 s (MatrixLinearNs508 c)).coeff (IsCoreArithmeticIffPred2 I.1) := by
  rw [matrix_linear_eq_of_sum_lem_34 s c hI, sum_eq_lem_1174, coeff_sum]
  simp only [coeff_monomial]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I' : Finset (Fin (r * k)) => 1 ≤ I'.card ∧ I'.card < m)]
  have hz : ∑ I' : {I' : Finset (Fin (r * k)) // ¬(1 ≤ I'.card ∧ I'.card < m)},
      (if IsCoreArithmeticIffPred2 I'.1 = IsCoreArithmeticIffPred2 I.1 then polynomialRingsDef_338 s c I'.1 else 0) = 0 := by
    refine sum_eq_zero fun I' _ => if_neg fun h => I'.2 ?_
    have h1 := card_deg_prod_mem_lem (k := k) I'.1
    rw [h, card_deg_prod_mem_lem] at h1
    rw [← h1]
    exact I.2
  rw [hz, add_zero]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_520 {m : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ)
    {I : CardStruct74 m (r * k)} (hI : ¬CoreArithmeticNs3010 I.1) :
    matrixDef_302 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixMvpolyPolyDef_6 m) I c =
      polynomialRingsDef_338 s c I.1 := by
  unfold matrixDef_302 matrixMvpolyPolyDef_6
  simp only [hI, ite_false, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

private theorem matrix_linear_eq_of_card_lem_20 {m : ℕ} (s : Fin r → 𝓞 F) {I I' : CardStruct74 m (r * k)}
    (hI : CoreArithmeticNs3010 I.1) (hI' : CoreArithmeticNs3010 I'.1) (hc : I.1.card ≤ I'.1.card) :
    matrixDef_302 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) (matrixMvpolyPolyDef_6 m) I'
      (fun J => if J = I.1 then 1 else 0) = if I' = I then 1 else 0 := by
  rw [matrix_linear_eq_of_sum_lem_34 s _ hI', sum_eq_single I]
  · simp only [matrix_linear_eq_lem_4498, matrix_linear_eq_lem_11676]
    by_cases h : I' = I
    · rw [if_pos h, if_pos (congrArg (fun I : CardStruct74 m (r * k) => IsCoreArithmeticIffPred2 I.1) h).symm]
    · rw [if_neg h, if_neg]
      intro ht
      exact h (Subtype.ext (CoreArithmeticNs3010.eq hI' hI ht.symm))
  · intro b _ hb
    by_cases ht : IsCoreArithmeticIffPred2 b.1 = IsCoreArithmeticIffPred2 I'.1
    swap
    · rw [if_neg ht]
    rw [if_pos ht, matrix_linear_eq_lem_4498, matrix_linear_eq_zero_lem_1688]
    intro hs
    have h1 := card_deg_prod_mem_lem (k := k) b.1
    rw [ht, card_deg_prod_mem_lem] at h1
    exact hb (Subtype.ext (eq_of_subset_of_card_le hs (hc.trans h1.le)))
  · intro h
    exact absurd (mem_univ I) h

end WittSubspaceWeightsNs4

theorem matrix_linear_eq_lem_10358 : WittSubspaceStruct246 := by
  intro F _ _ r m k s ℓ H T hm artin_galois_eq_lem_782 matrix_linear_exists_of_mvpoly_poly_lem_80
  refine ⟨{
    g := matrixMvpolyPolyDef_6 m
    unit := by rw [matrix_linear_prop_lem_2002]; exact isUnit_one
    adapted := ?_
    rank := IsCardLtPred6 m
    rank_inj := inj_prop_lem_4
    cut := Fintype.card (CardStruct74 m (r * k)) * m
    shift := ?_
    flat := ?_ }⟩
  · intro I I' h
    unfold matrixMvpolyPolyDef_6 at h
    by_cases hI : CoreArithmeticNs3010 I.1
    · rw [if_pos hI] at h
      by_cases ht : IsCoreArithmeticIffPred2 I'.1 = IsCoreArithmeticIffPred2 I.1
      · rw [← card_deg_prod_mem_lem (k := k) I'.1, ht, card_deg_prod_mem_lem]
      · exact absurd (if_neg ht) h
    · rw [if_neg hI] at h
      by_cases he : I' = I
      · rw [he]
      · exact absurd (if_neg he) h
  · intro I
    by_cases hI : CoreArithmeticNs3010 I.1
    · refine ⟨fun J => if J = I.1 then 1 else 0,
        fun h => absurd h (not_lt.2 (card_le_lem_1052 hI)), ?_, ?_, ?_⟩
      · rw [matrix_linear_eq_of_card_lem_20 s hI hI le_rfl, if_pos rfl]
      · intro I' hlt
        obtain ⟨hI', hc⟩ := card_le_lem_1182 hI hlt
        rw [matrix_linear_eq_of_card_lem_20 s hI hI' hc, if_neg]
        rintro rfl
        exact lt_irrefl _ hlt
      · intro J
        dsimp only
        by_cases matrix_eq_zero_lem_168 : J = I.1
        · rw [if_pos matrix_eq_zero_lem_168, if_pos (congrArg Finset.card matrix_eq_zero_lem_168)]
          simp
        · rw [if_neg matrix_eq_zero_lem_168, abs_zero]
          split_ifs <;> norm_num
    · have h_step_hyp_8866 : IsCoreArithmeticIffPred2 (IsCardLtPred8 (k := k) (IsCoreArithmeticIffPred2 I.1)) = IsCoreArithmeticIffPred2 I.1 :=
        polynomial_rings_prop_lem_1084 (matrix_linear_le_lem_2236 artin_galois_eq_lem_782 I)
      have coeff_ne_zero_of_val_lem : I.1 ≠ IsCardLtPred8 (IsCoreArithmeticIffPred2 I.1) := fun h => hI h.symm
      have hcard : (IsCardLtPred8 (k := k) (IsCoreArithmeticIffPred2 I.1)).card = I.1.card := by
        rw [← card_deg_prod_mem_lem, h_step_hyp_8866, card_deg_prod_mem_lem]
      have h_step_hyp_62542 : CoreArithmeticNs3010 (IsCardLtPred8 (k := k) (IsCoreArithmeticIffPred2 I.1)) := by
        unfold CoreArithmeticNs3010
        rw [h_step_hyp_8866]
      have zmodDef_48 : value_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1)
          (matrixLinearDef_1588 I.1 (IsCardLtPred8 (IsCoreArithmeticIffPred2 I.1))) = 0 := by
        rw [polynomial_rings_eq_lem_2568, matrix_linear_eq_zero_lem_1176 h_step_hyp_8866, map_zero]
      refine ⟨matrixLinearDef_1588 I.1 (IsCardLtPred8 (IsCoreArithmeticIffPred2 I.1)), fun _ => zmodDef_48, ?_, ?_, ?_⟩
      · rw [matrix_linear_eq_of_mvpoly_poly_lem_520 s _ hI, matrix_linear_eq_lem_9762, matrix_linear_eq_lem_11676,
          matrix_linear_eq_zero_lem_1688 _ (fun hs => coeff_ne_zero_of_val_lem (eq_of_subset_of_card_le hs hcard.le)), sub_zero]
      · intro I' hlt
        by_cases hI' : CoreArithmeticNs3010 I'.1
        · rw [coeff_eq_of_mvpoly_poly_lem_98 s _ hI', matrix_linear_eq_zero_lem_1176 h_step_hyp_8866]
          simp [mvpolyPolyMvpolyDef_258]
        · have hc := card_le_lem_906 hI hI' hlt
          rw [matrix_linear_eq_of_mvpoly_poly_lem_520 s _ hI', matrix_linear_eq_lem_9762, matrix_linear_eq_zero_lem_1688,
            matrix_linear_eq_zero_lem_1688, sub_zero]
          · intro hs
            exact hI' ((eq_of_subset_of_card_le hs (hcard.le.trans hc)) ▸ h_step_hyp_62542)
          · intro hs
            have : I' = I := Subtype.ext (eq_of_subset_of_card_le hs hc)
            subst this
            exact lt_irrefl _ hlt
      · intro J
        by_cases h1 : J = I.1
        · subst h1
          rw [matrixLinearDef_1588, if_pos rfl, if_neg coeff_ne_zero_of_val_lem, if_pos rfl]
          norm_num
        · by_cases h2 : J = IsCardLtPred8 (IsCoreArithmeticIffPred2 I.1)
          · subst h2
            rw [matrixLinearDef_1588, if_neg h1, if_pos rfl, if_pos hcard]
            norm_num
          · rw [matrixLinearDef_1588, if_neg h1, if_neg h2, sub_self, abs_zero]
            split_ifs <;> norm_num
  · intro x hx
    obtain ⟨P, hP, hle⟩ := matrix_linear_exists_of_mvpoly_poly_lem_80 x hx
    have h_mem_hyp_1110 : ∀ α ∈ P.support, ∀ i, α i ≤ k := fun α hα i => degreeOf_le_iff.1 (hle.1 i) α hα
    have hdiag := matrix_linear_prop_of_mvpoly_poly_lem_82 h_mem_hyp_1110
    have hB : 0 ≤ Real.exp T * house (x : F) + Real.exp H :=
      add_nonneg (mul_nonneg (Real.exp_pos _).le (house_nonneg _)) (Real.exp_pos _).le
    refine ⟨IsMvpolyPolySuppLePred28 P, ?_, ?_, matrix_linear_prop_of_mvpoly_poly_lem_258 h_mem_hyp_1110 hB hle.2⟩
    · rw [polynomial_rings_eq_lem_2568, hdiag, ← polynomial_rings_eq_of_mvpoly_poly_lem_1186, constantCoeff_eq,
        hP 0 (by rw [(Finsupp.degree_eq_zero_iff 0).2 rfl]; exact hm), coeff_zero_C]
    · intro I h_eq_hyp_4572
      have hI : CoreArithmeticNs3010 I.1 := by
        by_contra h
        exact absurd h_eq_hyp_4572 (not_le.2 (card_lt_lem_32 h))
      rw [coeff_eq_of_mvpoly_poly_lem_98 s _ hI, hdiag, hP _ (by rw [card_deg_prod_mem_lem]; exact I.2.2), coeff_C, if_neg]
      intro h
      have h2 := card_deg_prod_mem_lem (k := k) I.1
      rw [← h, (Finsupp.degree_eq_zero_iff 0).2 rfl] at h2
      have := I.2.1
      omega

theorem matrix_linear_eq_lem_3636 : WittSubspaceStruct246 := matrix_linear_eq_lem_10358

end Arithmetic2.AllDegreesForm
