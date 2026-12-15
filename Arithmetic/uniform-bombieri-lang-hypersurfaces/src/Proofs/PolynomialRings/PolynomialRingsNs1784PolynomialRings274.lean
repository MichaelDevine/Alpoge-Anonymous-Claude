module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784
open AbcStatement MvPolynomial Arithmetic2.V.EffectiveForm

def polynomialRingsDef_274 (M : ℕ) : Fin 2 × Fin (M + 1) × Fin (M + 1) ≃ Fin (2 * (M + 1) ^ 2) :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

def IsMvpolyPolySuppLePred18 (P : Pair) (l : Fin (2 * (P.M + 1) ^ 2)) : P.K :=
  ((((polynomialRingsDef_274 P.M).symm l).1 : ℕ) : P.K) +
    P.x ((polynomialRingsDef_274 P.M).symm l).2.2 / P.x ((polynomialRingsDef_274 P.M).symm l).2.1

private theorem supp_coeff_le_of_mvpoly_poly_lem_50 {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs
      ≤ ∑ a ∈ p.support ∪ q.support, ((p + q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ p.support ∪ q.support, ((p.coeff a).natAbs + (q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (p.coeff a) (q.coeff a)
    _ = ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ h => by
            rw [notMem_support_iff.mp h, Int.natAbs_zero],
          ← Finset.sum_subset Finset.subset_union_right fun a _ h => by
            rw [notMem_support_iff.mp h, Int.natAbs_zero]]

private theorem mvpoly_poly_supp_mem_lem_22 {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  simp [support_X]

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    Bounded2 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [mvpoly_poly_supp_mem_lem_22]; exact Nat.one_le_two_pow⟩

private theorem mvpoly_poly_prop_lem_218 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i j : σ) :
    Bounded2 g (X i + X j : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans ?_, (supp_coeff_le_of_mvpoly_poly_lem_50 _ _).trans ?_⟩
  · rw [totalDegree_X, totalDegree_X, max_self]; exact hg
  · rw [mvpoly_poly_supp_mem_lem_22, mvpoly_poly_supp_mem_lem_22]
    calc 1 + 1 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg

theorem polynomial_rings_eq_lem_1768 (P : Pair) (b i : Fin (P.M + 1)) :
    IsMvpolyPolySuppLePred18 P (polynomialRingsDef_274 P.M (0, b, i)) = P.x i / P.x b := by
  simp [IsMvpolyPolySuppLePred18]

theorem polynomial_rings_eq_lem_3642 (P : Pair) (b i : Fin (P.M + 1)) :
    IsMvpolyPolySuppLePred18 P (polynomialRingsDef_274 P.M (1, b, i)) = 1 + P.x i / P.x b := by
  simp [IsMvpolyPolySuppLePred18]

theorem polynomial_rings_prop_lem_1680 (P : Pair) (l : Fin (2 * (P.M + 1) ^ 2)) :
    QuotOfSize (2 * (P.M + 1) ^ 2) P.x (IsMvpolyPolySuppLePred18 P l) := by
  have hg : 1 ≤ 2 * (P.M + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  obtain ⟨⟨e, b, i⟩, rfl⟩ := (polynomialRingsDef_274 P.M).surjective l
  have hb : aeval P.x (X b : MvPolynomial (Fin (P.M + 1)) ℤ) ≠ 0 := by rw [aeval_X]; exact P.x_ne b
  rcases (by fin_cases e <;> simp : e = 0 ∨ e = 1) with rfl | rfl
  · refine ⟨X i, X b, mvpoly_poly_inj_le_lem_8 hg i, mvpoly_poly_inj_le_lem_8 hg b, hb, ?_⟩
    rw [polynomial_rings_eq_lem_1768, aeval_X, aeval_X, mul_div_cancel₀ _ (P.x_ne b)]
  · refine ⟨X b + X i, X b, mvpoly_poly_prop_lem_218 hg b i, mvpoly_poly_inj_le_lem_8 hg b, hb, ?_⟩
    rw [polynomial_rings_eq_lem_3642, map_add, aeval_X, aeval_X, mul_add, mul_one, mul_div_cancel₀ _ (P.x_ne b)]

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784
