import Proofs.AbelianHeights.AbelianHeightsNs284AbelianHeights194

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
open MvPolynomial

namespace PolynomialRingsNs580

variable {F σ : Type} [Field F] (v : AbsoluteValue F ℝ)

def mvpolyPolySuppDef_64 (p : MvPolynomial σ F) : ℝ := ∑ μ ∈ p.support, v (p.coeff μ)

theorem coeff_sum_mem_of_mvpoly_poly_lem_74 (p : MvPolynomial σ F) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    mvpolyPolySuppDef_64 v p = ∑ μ ∈ S, v (p.coeff μ) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, map_zero]

theorem mvpoly_poly_norm_le_lem_2 (p : MvPolynomial σ F) : 0 ≤ mvpolyPolySuppDef_64 v p :=
  Finset.sum_nonneg fun _ _ => v.nonneg _

theorem supp_coeff_le_of_mvpoly_poly_lem_12 (p : MvPolynomial σ F) (γ : σ →₀ ℕ) : v (p.coeff γ) ≤ mvpolyPolySuppDef_64 v p := by
  by_cases hγ : γ ∈ p.support
  · exact Finset.single_le_sum (f := fun μ => v (p.coeff μ)) (fun _ _ => v.nonneg _) hγ
  · rw [notMem_support_iff.mp hγ, map_zero]
    exact mvpoly_poly_norm_le_lem_2 v p

theorem polynomial_rings_le_of_mvpoly_poly_lem_108 (p q : MvPolynomial σ F) : mvpolyPolySuppDef_64 v (p + q) ≤ mvpolyPolySuppDef_64 v p + mvpolyPolySuppDef_64 v q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 v (p + q) support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_74 v p Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_74 v q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact v.add_le _ _

theorem polynomial_rings_eq_of_mvpoly_poly_lem_178 (a : σ →₀ ℕ) (c : F) (q : MvPolynomial σ F) :
    mvpolyPolySuppDef_64 v (monomial a c * q) = v c * mvpolyPolySuppDef_64 v q := by
  classical
  have hsub : (monomial a c * q).support ⊆ q.support.image (a + ·) := by
    intro μ hμ
    rw [mem_support_iff, coeff_monomial_mul'] at hμ
    split_ifs at hμ with hle
    · refine Finset.mem_image.mpr ⟨μ - a, mem_support_iff.mpr (right_ne_zero_of_mul hμ), ?_⟩
      exact add_tsub_cancel_of_le hle
    · exact absurd rfl hμ
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 v _ hsub, Finset.sum_image fun x _ y _ h => add_left_cancel h, mvpolyPolySuppDef_64,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial_mul, map_mul]

theorem supp_coeff_le_of_mvpoly_poly_lem_2 (p q : MvPolynomial σ F) : mvpolyPolySuppDef_64 v (p * q) ≤ mvpolyPolySuppDef_64 v p * mvpolyPolySuppDef_64 v q := by
  conv_lhs => rw [p.as_sum, Finset.sum_mul]
  refine (Finset.le_sum_of_subadditive (mvpolyPolySuppDef_64 v) (by simp [mvpolyPolySuppDef_64]) (polynomial_rings_le_of_mvpoly_poly_lem_108 v) _ _).trans ?_
  rw [mvpolyPolySuppDef_64, Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun μ _ => polynomial_rings_eq_of_mvpoly_poly_lem_178 v μ _ q)

theorem mvpoly_poly_sum_le_lem_14 : mvpolyPolySuppDef_64 v (1 : MvPolynomial σ F) = 1 := by
  classical
  rw [← C_1, mvpolyPolySuppDef_64, support_C]
  simp

theorem mvpoly_poly_coeff_eq_lem_120 (j : σ) (k : ℕ) : mvpolyPolySuppDef_64 v ((X j : MvPolynomial σ F) ^ k) = 1 := by
  rw [X_pow_eq_monomial, ← mul_one (monomial _ _), polynomial_rings_eq_of_mvpoly_poly_lem_178, mvpoly_poly_sum_le_lem_14, map_one, one_mul]

theorem mvpoly_poly_abs_le_lem_6 (p : MvPolynomial σ F) (k : ℕ) : mvpolyPolySuppDef_64 v (p ^ k) ≤ mvpolyPolySuppDef_64 v p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mvpoly_poly_sum_le_lem_14]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supp_coeff_le_of_mvpoly_poly_lem_2 v _ _).trans (mul_le_mul_of_nonneg_right ih (mvpoly_poly_norm_le_lem_2 v p))

theorem prod_le_of_mvpoly_poly_lem_2 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ F) :
    mvpolyPolySuppDef_64 v (∏ i ∈ s, g i) ≤ ∏ i ∈ s, mvpolyPolySuppDef_64 v (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, mvpoly_poly_sum_le_lem_14]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (supp_coeff_le_of_mvpoly_poly_lem_2 v _ _).trans (mul_le_mul_of_nonneg_left ih (mvpoly_poly_norm_le_lem_2 v _))

theorem card_supp_le_of_mvpoly_poly_lem_30 {r n : ℕ} (p : MvPolynomial (Fin r) F) (hp : p.totalDegree ≤ n) :
    p.support.card ≤ (n + 1) ^ r := by
  classical
  have h := Finset.card_le_card_of_injOn (s := p.support) (t := Fintype.piFinset fun _ : Fin r => Finset.range (n + 1))
    (fun μ : Fin r →₀ ℕ => (μ : Fin r → ℕ)) (fun μ hμ => ?_) (fun μ _ ν _ h => DFunLike.coe_injective h)
  · rwa [Fintype.card_piFinset_const, Finset.card_range] at h
  · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    refine ((Finsupp.le_degree i μ).trans ?_).trans hp
    exact le_of_eq_of_le rfl (le_totalDegree hμ)

theorem polynomial_rings_le_of_mvpoly_poly_lem_172 {r n : ℕ} (p : MvPolynomial (Fin r) F) (A : ℝ) (hA : 0 ≤ A) (hp : p.totalDegree ≤ n)
    (hc : ∀ γ, v (p.coeff γ) ≤ A) : mvpolyPolySuppDef_64 v p ≤ (n + 1) ^ r * A := by
  refine (Finset.sum_le_card_nsmul _ _ A fun μ _ => hc μ).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_supp_le_of_mvpoly_poly_lem_30 p hp) hA

end PolynomialRingsNs580

open PolynomialRingsNs580 in
theorem matrixLinearDef_276 : PolynomialRingsNs580 := by
  intro F _ v r n f j A hA IsPolyCoeffNatDegLePred6 hc γ col
  set B : ℝ := (n + 1) ^ r * A
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])) hA
  have hsum : ∑ i, (col.1 i : ℕ) ≤ r * abelianHeightsDef_194 r n := by
    refine (Finset.sum_le_card_nsmul _ _ (abelianHeightsDef_194 r n) fun i _ => Nat.lt_succ_iff.mp (col.1 i).is_lt).trans ?_
    simp
  refine (supp_coeff_le_of_mvpoly_poly_lem_12 v _ _).trans ?_
  refine (supp_coeff_le_of_mvpoly_poly_lem_2 v _ _).trans ?_
  rw [mvpoly_poly_coeff_eq_lem_120, mul_one]
  refine (prod_le_of_mvpoly_poly_lem_2 v _ _).trans ?_
  calc ∏ i, mvpolyPolySuppDef_64 v (f i ^ (col.1 i : ℕ)) ≤ ∏ i, B ^ (col.1 i : ℕ) :=
        Finset.prod_le_prod₀ (fun i _ => mvpoly_poly_norm_le_lem_2 v _) fun i _ =>
          (mvpoly_poly_abs_le_lem_6 v _ _).trans (pow_le_pow_left₀ (mvpoly_poly_norm_le_lem_2 v _)
            (polynomial_rings_le_of_mvpoly_poly_lem_172 v _ A (by linarith) (IsPolyCoeffNatDegLePred6 i) (hc i)) _)
    _ = B ^ ∑ i, (col.1 i : ℕ) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ (r * abelianHeightsDef_194 r n) := pow_le_pow_right₀ hB hsum

end Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
