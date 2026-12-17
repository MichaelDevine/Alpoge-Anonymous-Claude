import Proofs.NumberField.NumberFieldMvpolyPoly93

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs3282
open MvPolynomial

namespace AuxNs1841

variable {F σ : Type} [Field F] (v : AbsoluteValue F ℝ)

def coeffSumDef_11 (p : MvPolynomial σ F) : ℝ := ∑ μ ∈ p.support, v (p.coeff μ)

theorem coeff_sum_eq_of_finset_lem_12 (p : MvPolynomial σ F) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    coeffSumDef_11 v p = ∑ μ ∈ S, v (p.coeff μ) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, map_zero]

theorem aux_le_lem_2965 (p : MvPolynomial σ F) : 0 ≤ coeffSumDef_11 v p :=
  Finset.sum_nonneg fun _ _ => v.nonneg _

theorem coeff_le_of_mvpoly_lem_8 (p : MvPolynomial σ F) (γ : σ →₀ ℕ) : v (p.coeff γ) ≤ coeffSumDef_11 v p := by
  by_cases hγ : γ ∈ p.support
  · exact Finset.single_le_sum (f := fun μ => v (p.coeff μ)) (fun _ _ => v.nonneg _) hγ
  · rw [notMem_support_iff.mp hγ, map_zero]
    exact aux_le_lem_2965 v p

theorem le_of_mvpoly_lem_113 (p q : MvPolynomial σ F) : coeffSumDef_11 v (p + q) ≤ coeffSumDef_11 v p + coeffSumDef_11 v q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_12 v (p + q) support_add,
    coeff_sum_eq_of_finset_lem_12 v p Finset.subset_union_left,
    coeff_sum_eq_of_finset_lem_12 v q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact v.add_le _ _

theorem eq_of_mvpoly_lem_39 (a : σ →₀ ℕ) (c : F) (q : MvPolynomial σ F) :
    coeffSumDef_11 v (monomial a c * q) = v c * coeffSumDef_11 v q := by
  classical
  have hsub : (monomial a c * q).support ⊆ q.support.image (a + ·) := by
    intro μ hμ
    rw [mem_support_iff, coeff_monomial_mul'] at hμ
    split_ifs at hμ with hle
    · refine Finset.mem_image.mpr ⟨μ - a, mem_support_iff.mpr (right_ne_zero_of_mul hμ), ?_⟩
      exact add_tsub_cancel_of_le hle
    · exact absurd rfl hμ
  rw [coeff_sum_eq_of_finset_lem_12 v _ hsub, Finset.sum_image fun x _ y _ h => add_left_cancel h, coeffSumDef_11,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial_mul, map_mul]

theorem le_of_mvpoly_lem_7 (p q : MvPolynomial σ F) : coeffSumDef_11 v (p * q) ≤ coeffSumDef_11 v p * coeffSumDef_11 v q := by
  conv_lhs => rw [p.as_sum, Finset.sum_mul]
  refine (Finset.le_sum_of_subadditive (coeffSumDef_11 v) (by simp [coeffSumDef_11]) (le_of_mvpoly_lem_113 v) _ _).trans ?_
  rw [coeffSumDef_11, Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun μ _ => eq_of_mvpoly_lem_39 v μ _ q)

theorem mvpoly_eq_lem_197 : coeffSumDef_11 v (1 : MvPolynomial σ F) = 1 := by
  classical
  rw [← C_1, coeffSumDef_11, support_C]
  simp

theorem mvpoly_eq_lem_116 (j : σ) (k : ℕ) : coeffSumDef_11 v ((X j : MvPolynomial σ F) ^ k) = 1 := by
  rw [X_pow_eq_monomial, ← mul_one (monomial _ _), eq_of_mvpoly_lem_39, mvpoly_eq_lem_197, map_one, one_mul]

theorem le_of_mvpoly_lem_47 (p : MvPolynomial σ F) (k : ℕ) : coeffSumDef_11 v (p ^ k) ≤ coeffSumDef_11 v p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mvpoly_eq_lem_197]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (le_of_mvpoly_lem_7 v _ _).trans (mul_le_mul_of_nonneg_right ih (aux_le_lem_2965 v p))

theorem prod_le_of_mvpoly_finset_lem_2 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ F) :
    coeffSumDef_11 v (∏ i ∈ s, g i) ≤ ∏ i ∈ s, coeffSumDef_11 v (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, mvpoly_eq_lem_197]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (le_of_mvpoly_lem_7 v _ _).trans (mul_le_mul_of_nonneg_left ih (aux_le_lem_2965 v _))

theorem aux_le_lem_8643 {r n : ℕ} (p : MvPolynomial (Fin r) F) (hp : p.totalDegree ≤ n) :
    p.support.card ≤ (n + 1) ^ r := by
  classical
  have h := Finset.card_le_card_of_injOn (s := p.support) (t := Fintype.piFinset fun _ : Fin r => Finset.range (n + 1))
    (fun μ : Fin r →₀ ℕ => (μ : Fin r → ℕ)) (fun μ hμ => ?_) (fun μ _ ν _ h => DFunLike.coe_injective h)
  · rwa [Fintype.card_piFinset_const, Finset.card_range] at h
  · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    refine ((Finsupp.le_degree i μ).trans ?_).trans hp
    exact le_of_eq_of_le rfl (le_totalDegree hμ)

theorem le_of_mvpoly_coeff_lem_12 {r n : ℕ} (p : MvPolynomial (Fin r) F) (A : ℝ) (hA : 0 ≤ A) (hp : p.totalDegree ≤ n)
    (hc : ∀ γ, v (p.coeff γ) ≤ A) : coeffSumDef_11 v p ≤ (n + 1) ^ r * A := by
  refine (Finset.sum_le_card_nsmul _ _ A fun μ _ => hc μ).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast aux_le_lem_8643 p hp) hA

end AuxNs1841

open AuxNs1841 in
theorem aux_decl_545 : AuxNs1841 := by
  intro F _ v r n f j A hA aux_sym_8921 hc γ col
  set B : ℝ := (n + 1) ^ r * A
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])) hA
  have hsum : ∑ i, (col.1 i : ℕ) ≤ r * auxDef_2815 r n := by
    refine (Finset.sum_le_card_nsmul _ _ (auxDef_2815 r n) fun i _ => Nat.lt_succ_iff.mp (col.1 i).is_lt).trans ?_
    simp
  refine (coeff_le_of_mvpoly_lem_8 v _ _).trans ?_
  refine (le_of_mvpoly_lem_7 v _ _).trans ?_
  rw [mvpoly_eq_lem_116, mul_one]
  refine (prod_le_of_mvpoly_finset_lem_2 v _ _).trans ?_
  calc ∏ i, coeffSumDef_11 v (f i ^ (col.1 i : ℕ)) ≤ ∏ i, B ^ (col.1 i : ℕ) :=
        Finset.prod_le_prod₀ (fun i _ => aux_le_lem_2965 v _) fun i _ =>
          (le_of_mvpoly_lem_47 v _ _).trans (pow_le_pow_left₀ (aux_le_lem_2965 v _)
            (le_of_mvpoly_coeff_lem_12 v _ A (by linarith) (aux_sym_8921 i) (hc i)) _)
    _ = B ^ ∑ i, (col.1 i : ℕ) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ (r * auxDef_2815 r n) := pow_le_pow_right₀ hB hsum

end aux_sym_5167.AuxNs409.AuxNs3282
