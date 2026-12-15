module
public import Proofs.PolynomialRings.PolynomialRingsSizedNsSizedPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm.PolynomialRingsNs728
open MvPolynomial Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 Arithmetic2.V.SharpForm.PolynomialRingsSizedNs
open Fintype (card)

theorem mvpoly_poly_supp_le_lem_46 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P + Q) ≤ mvpolyPolySuppDef_48 P + mvpolyPolySuppDef_48 Q := by
  classical
  unfold mvpolyPolySuppDef_48
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [show (P + Q).coeff a = P.coeff a + Q.coeff a from by simp]
      exact Int.natAbs_add_le _ _

theorem mvpoly_poly_matrix_le_lem_12 {σ : Type} (i : σ) : mvpolyPolySuppDef_48 (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold mvpolyPolySuppDef_48
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

theorem mvpoly_poly_supp_le_lem_90 {σ : Type} (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (-P) = mvpolyPolySuppDef_48 P := by
  unfold mvpolyPolySuppDef_48
  rw [MvPolynomial.support_neg]
  simp only [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem mvpoly_poly_supp_le_lem_158 {σ : Type} (i j : σ) : mvpolyPolySuppDef_48 (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold mvpolyPolySuppDef_48
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  simp [MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]

theorem mvpoly_poly_sum_le_lem_4 {ι : Type} [Fintype ι] : mvpolyPolySuppDef_48 (∑ i, X i : MvPolynomial ι ℤ) ≤ card ι := by
  classical
  have key : ∀ s : Finset ι, mvpolyPolySuppDef_48 (∑ i ∈ s, X i : MvPolynomial ι ℤ) ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [mvpolyPolySuppDef_48]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      have := mvpoly_poly_supp_le_lem_46 (X i) (∑ i ∈ s, X i)
      rw [mvpoly_poly_matrix_le_lem_12] at this
      omega
  simpa using key Finset.univ

theorem abelian_heights_le_lem_18 (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)

theorem convex_measure_le_lem_1580 {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (IsPolyCoeffNatDegLePred6 : P.totalDegree ≤ b)
    (hnorm : mvpolyPolySuppDef_48 P ≤ b) : ConvexMeasurePermNs X b P :=
  ⟨IsPolyCoeffNatDegLePred6, hnorm.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX b))⟩

theorem core_arithmetic_le_lem_6308 {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b') (hP : ConvexMeasurePermNs X b P) :
    ConvexMeasurePermNs X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

variable {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ}

theorem matrix_linear_prop_lem_1478 {L' k k' : ℕ} (h : 𝒢.SchemesCurvesNs180 a X L k) (hL : L ≤ L') (hk : L' + sumDef_256 a k' ≤ L + sumDef_256 a k) :
    𝒢.SchemesCurvesNs180 a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (core_arithmetic_le_lem_6308 (by have := h.2.2.1; omega) (polynomial_rings_le_lem_1326 hk) hs)⟩

variable [CharZero F]

theorem matrix_linear_le_of_mvpoly_poly_lem_52 (hR : MvpolyPolySumStruct8) (hs : 𝒢.s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) {ι : Type} [Fintype ι]
    (hι : card ι ≤ a) (t : ι → 𝒢.K) (ht : ∀ i, 𝒢.MatrixLinearNs2330 X L (t i)) : 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) (∑ i, t i) := by
  classical
  have h := (hR F 𝒢 a X L).2.2.2.1 ι t (∑ i, MvPolynomial.X i) hs h_lt_hyp_154 hX (hι.trans (Nat.lt_two_pow_self).le) ht
    (convex_measure_le_lem_1580 hX ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by
      rw [MvPolynomial.totalDegree_X]; have := polynomial_rings_le_lem_734 L; omega))
      (mvpoly_poly_sum_le_lem_4.trans (hι.trans (h_lt_hyp_154.trans (abelian_heights_le_lem_18 L)))))
  simpa [map_sum, MvPolynomial.aeval_X] using h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_352 (hR : MvpolyPolySumStruct8) (hs : 𝒢.s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a)
    (P : MvPolynomial (Fin 2) ℤ) (IsPolyCoeffNatDegLePred6 : P.totalDegree ≤ 2) (hnorm : mvpolyPolySuppDef_48 P ≤ 2) {x y : 𝒢.K} (hx : 𝒢.MatrixLinearNs2330 X L x)
    (hy : 𝒢.MatrixLinearNs2330 X L y) : 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) (aeval ![x, y] P) :=
  (hR F 𝒢 a X L).2.2.2.1 (Fin 2) ![x, y] P hs h_lt_hyp_154 hX
    (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ha) (fun l => by fin_cases l <;> assumption)
    (convex_measure_le_lem_1580 hX (IsPolyCoeffNatDegLePred6.trans (polynomial_rings_le_lem_734 L)) (hnorm.trans (polynomial_rings_le_lem_734 L)))

theorem matrix_linear_prop_lem_1814 (hR : MvpolyPolySumStruct8) (hs : 𝒢.s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.MatrixLinearNs2330 X L x) (hy : 𝒢.MatrixLinearNs2330 X L y) : 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) (x - y) := by
  have h := polynomial_rings_prop_of_mvpoly_poly_lem_352 hR hs h_lt_hyp_154 hX ha (MvPolynomial.X 0 + -MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_neg]))
    ((mvpoly_poly_supp_le_lem_46 _ _).trans (by simp [mvpoly_poly_matrix_le_lem_12, mvpoly_poly_supp_le_lem_90])) hx hy
  simpa [sub_eq_add_neg] using h

theorem matrix_linear_prop_lem_2382 (hR : MvpolyPolySumStruct8) (hs : 𝒢.s ≤ a) (h_lt_hyp_154 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.MatrixLinearNs2330 X L x) (hy : 𝒢.MatrixLinearNs2330 X L y) : 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) (x * y) := by
  have h := polynomial_rings_prop_of_mvpoly_poly_lem_352 hR hs h_lt_hyp_154 hX ha (MvPolynomial.X 0 * MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])) (by rw [mvpoly_poly_supp_le_lem_158]; omega)
    hx hy
  simpa using h

end Arithmetic2.V.SharpForm.PolynomialRingsNs728
