import Proofs.General.AuxLemmas118
import Proofs.General.CardLe7

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028

variable {A : AuxStruct6} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private lemma sum_eq_lem_545 (S : AuxNs218 A n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
      n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [↓reduceIte]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

private lemma sum_le_lem_118 (S : AuxNs218 A n) (c : σ × Fin n → ℝ) :
    aux_decl_973 S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.fld_2906
  have step : aux_decl_973 S c c ≤
      ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold aux_decl_973
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold aux_decl_156
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have h_step_2978 : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
        mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 h_step_2978 ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right h_step_2978 hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => sum_eq_lem_545 S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma sum_le_of_nnreal_lem_18 (S : AuxNs218 A n) (a b : σ × Fin n → ℝ≥0) :
    aux_sym_1573 S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
  have key := sum_le_lem_118 S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.fld_2906; positivity
  unfold aux_sym_1573
  by_cases h0 : 0 ≤ aux_decl_973 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

private lemma sum_le_of_nnreal_lem_5 (S : AuxNs218 A n) (a : σ × Fin n → ℝ≥0) :
    aux_sym_1573 S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := S.fld_2906
  have hsum : ∑ α, (∑ j, |(a (α, j) : ℝ) - ((0 : σ × Fin n → ℝ≥0) (α, j) : ℝ)|) ^ 2 ≤
      (∑ x, (a x : ℝ)) ^ 2 := by
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => by positivity
  have hsq : aux_sym_1573 S a 0 ^ 2 ≤ (√(n * S.κ) * ∑ x, (a x : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (sum_le_of_nnreal_lem_18 S a 0).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 hsq

private lemma eq_zero_of_nnreal_lem_63 (S : AuxNs218 A n) (a : σ × Fin n → ℝ≥0) : aux_sym_1573 S a a = 0 := by
  simp [aux_sym_1573, aux_decl_973]

theorem aux_lem_6783 : auxDef_10429 := fun S _ _ _ a b =>
  ⟨sum_le_of_nnreal_lem_18 S a b, sum_le_of_nnreal_lem_5 S a, eq_zero_of_nnreal_lem_63 S a⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887
