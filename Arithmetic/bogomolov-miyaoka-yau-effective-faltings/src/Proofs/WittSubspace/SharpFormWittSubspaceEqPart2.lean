module
public import Proofs.WittSubspace.SharpFormWittSubspaceNs514

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Arithmetic2.V.MatrixLinearNs1664
open Fintype (card)

namespace WittSubspaceNs1152

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

theorem witt_subspace_eq_of_matrix_lem_74 (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (c : κ → ℚ) (b : κ) :
    (c ᵥ* abelianHeightsDef_496 x V I) b = (c ᵥ* V) (I b) / x (I b) := by
  simp [abelianHeightsDef_496, vecMul, dotProduct, Finset.sum_div, mul_div_assoc]

theorem sum_eq_of_matrix_det_lem_12 (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (h : (abelianHeightsDef_496 x V I).det ≠ 0) (c : κ → ℚ)
    (l : ι) : (c ᵥ* V) l / x l = ∑ b, (c ᵥ* abelianHeightsDef_496 x V I) b * (((abelianHeightsDef_496 x V I)⁻¹ * V) b l / x l) := by
  have e : (c ᵥ* abelianHeightsDef_496 x V I) ᵥ* ((abelianHeightsDef_496 x V I)⁻¹ * V) = c ᵥ* V := by
    rw [vecMul_vecMul, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  rw [← e]
  simp [vecMul, dotProduct, Finset.sum_div, mul_div_assoc]

theorem sum_eq_lem_488 (L : Matrix κ κ ℚ) (h : L.det ≠ 0) (c θ : κ → ℚ) :
    c ⬝ᵥ θ = ∑ b, (c ᵥ* L) b * (θ ᵥ* (Lᵀ)⁻¹) b := by
  have e : θ ᵥ* (Lᵀ)⁻¹ = L⁻¹ *ᵥ θ := by rw [← transpose_nonsing_inv, vecMul_transpose]
  rw [e]
  change c ⬝ᵥ θ = (c ᵥ* L) ⬝ᵥ (L⁻¹ *ᵥ θ)
  rw [← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

theorem matrix_eq_lem_78 (L e : Matrix κ κ ℚ) (a b : κ) : (Lᵀ * e) a b = ((fun k => e k b) ᵥ* L) a := by
  simp [mul_apply, vecMul, dotProduct, mul_comm]

theorem padic_norm_prime_le_of_matrix_lem (e : Matrix κ κ ℚ) (V : Matrix κ ι ℚ) (b : κ) : (eᵀ * V) b = (fun k => e k b) ᵥ* V := by
  ext l
  simp [mul_apply, vecMul, dotProduct]

theorem padic_norm_sum_le_of_prime_lem_2 (q : Nat.Primes) (y z : κ → ℚ) (hy : ∀ b, padicNorm q (y b) ≤ 1)
    (hz : ∀ b, padicNorm q (z b) ≤ 1) : padicNorm q (∑ b, y b * z b) ≤ 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  refine padicNorm.sum_le' (fun b _ => ?_) zero_le_one
  rw [padicNorm.mul]
  exact (mul_le_mul (hy b) (hz b) (padicNorm.nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem card_abs_sum_le_lem_22 (y z : κ → ℚ) {R S : ℝ} (hR : 0 ≤ R) (hy : ∀ b, |(y b : ℝ)| ≤ R) (hz : ∀ b, |(z b : ℝ)| ≤ S) :
    |((∑ b, y b * z b : ℚ) : ℝ)| ≤ card κ * (R * S) := by
  push_cast
  calc |∑ b, (y b : ℝ) * z b| ≤ ∑ b, |(y b : ℝ) * z b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : κ, R * S := Finset.sum_le_sum fun b _ => by
        rw [abs_mul]; exact mul_le_mul (hy b) (hz b) (abs_nonneg _) hR
    _ = card κ * (R * S) := by simp [Finset.card_univ]

theorem padic_norm_prime_iff_lem (q : Nat.Primes) (z : ℚ) : padicNormAbsPrimeDef (some q) z = (padicNorm q z : ℝ) := rfl

theorem padic_norm_abs_iff_of_prime_lem_2 (q : Nat.Primes) (z : ℚ) : padicNormAbsPrimeDef (some q) z ≤ 1 ↔ padicNorm q z ≤ 1 := by
  rw [padic_norm_prime_iff_lem, ← Rat.cast_one, Rat.cast_le]

theorem lin_indep_matrix_det_ne_zero_lem (z : ℚ) : padicNormAbsPrimeDef none z = |(z : ℝ)| := rfl

theorem lin_indep_prop_of_matrix_lem_8 {V : Matrix κ ι ℚ} [Fintype ι] [DecidableEq ι] (hV : LinearIndependent ℚ V.row)
    {M : Matrix ι ι ℚ} (hM : M.det ≠ 0) : LinearIndependent ℚ (V * M).row := by
  have hinj : Function.Injective fun v : ι → ℚ => v ᵥ* M :=
    vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM))
  have e : (V * M).row = vecMulLinear M ∘ V.row := by
    funext a l
    change (V * M) a l = (V a ᵥ* M) l
    simp [mul_apply, vecMul, dotProduct]
  rw [e]
  exact hV.map' (vecMulLinear M) (LinearMap.ker_eq_bot.mpr hinj)

theorem witt_subspace_le_lem_742 : (card κ : ℝ) ≤ 2 ^ card κ := by exact_mod_cast Nat.lt_two_pow_self.le

end WittSubspaceNs1152

open WittSubspaceNs1152 in
theorem witt_subspace_eq_lem_192 : WittSubspaceNs1152 := by
  intro card_le_lem_860 short h_step_hyp_41418 matrix_linear_mem_of_val_lem_10 ι κ _ _ _ x V ε hx hV hε
  classical
  obtain ⟨⟨M, h_finite_hyp_34, hM⟩, -⟩ := h_step_hyp_41418 ι x hx
  have matrix_linear_eq_lem_8968 : ∀ w (z : ℚ), MatrixLinearNs12.norm_iff_lem w z = padicNormAbsPrimeDef w z := card_le_lem_860.1
  choose I hI h_le_hyp_2164 using fun q : Nat.Primes => matrix_linear_mem_of_val_lem_10 ℚ ι κ (MatrixLinearNs12.norm_iff_lem (some q)) (fun _ => (1 : ℚ))
    (V * M (some q)) (fun _ => one_ne_zero) (lin_indep_prop_of_matrix_lem_8 hV (hM (some q)).1)
  obtain ⟨I₀, hI₀, h_step_hyp_14850⟩ := matrix_linear_mem_of_val_lem_10 ℚ ι κ (MatrixLinearNs12.norm_iff_lem none) x V hx hV
  set L : Nat.Primes → Matrix κ κ ℚ := fun q => abelianHeightsDef_496 (fun _ => (1 : ℚ)) (V * M (some q)) (I q) with hL
  set L₀ := abelianHeightsDef_496 x V I₀ with h_lt_hyp_1648
  have hball : ∀ (q : Nat.Primes) (c : κ → ℚ), WittSubspaceNs514 (some q) 1 x (c ᵥ* V) ↔ ∀ b, padicNorm q ((c ᵥ* L q) b) ≤ 1 := by
    intro q c
    rw [(hM (some q)).2 (c ᵥ* V)]
    simp only [padic_norm_abs_iff_of_prime_lem_2, vecMul_vecMul]
    constructor
    · intro h b
      rw [hL, witt_subspace_eq_of_matrix_lem_74, div_one]
      exact h _
    · intro h l
      rw [← div_one ((c ᵥ* (V * M (some q))) l), sum_eq_of_matrix_det_lem_12 _ _ _ (hI q)]
      refine padic_norm_sum_le_of_prime_lem_2 q _ _ h fun b => ?_
      have := h_le_hyp_2164 q b l
      rwa [matrix_linear_eq_lem_8968, padic_norm_abs_iff_of_prime_lem_2] at this
  have hfin : (Set.range fun q => (L q)ᵀ).Finite :=
    ((h_finite_hyp_34.prod (Set.finite_univ (α := κ → ι))).image
      fun p => (abelianHeightsDef_496 (fun _ => (1 : ℚ)) (V * p.1) p.2)ᵀ).subset (by
        rintro _ ⟨q, rfl⟩
        exact ⟨(M (some q), I q), ⟨⟨some q, rfl⟩, trivial⟩, rfl⟩)
  have hε' : 0 < ε / 2 ^ card κ := by positivity
  rcases short κ (fun q => (L q)ᵀ) L₀ᵀ (ε / 2 ^ card κ) hfin (fun q => by simpa using hI q) (by simpa using hI₀) hε'
    with ⟨θ, h_ne_zero_hyp_2022, h_step_hyp_56556, h_norm_le_hyp_48⟩ | ⟨e, he0, heq, matrix_linear_eq_lem_4016⟩
  · left
    refine ⟨θ, h_ne_zero_hyp_2022, fun w c hc => ?_⟩
    rcases w with _ | q
    · rw [sum_eq_lem_488 L₀ hI₀, lin_indep_matrix_det_ne_zero_lem]
      have hc' : ∀ b, |((c ᵥ* L₀) b : ℝ)| ≤ 1 := fun b => by
        rw [h_lt_hyp_1648, witt_subspace_eq_of_matrix_lem_74]
        exact hc (I₀ b)
      refine (card_abs_sum_le_lem_22 _ _ zero_le_one hc' h_norm_le_hyp_48).trans ?_
      calc (card κ : ℝ) * (1 * (ε / 2 ^ card κ)) ≤ 2 ^ card κ * (ε / 2 ^ card κ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right witt_subspace_le_lem_742 hε'.le
        _ = ε := by field_simp
    · show padicNormAbsPrimeDef (some q) (c ⬝ᵥ θ) ≤ 1
      rw [sum_eq_lem_488 (L q) (hI q), padic_norm_abs_iff_of_prime_lem_2]
      exact padic_norm_sum_le_of_prime_lem_2 q _ _ ((hball q c).1 hc) (h_step_hyp_56556 q)
  · right
    refine ⟨eᵀ, by simpa using he0, fun w b => ?_⟩
    rw [padic_norm_prime_le_of_matrix_lem]
    rcases w with _ | q
    · intro l
      rw [lin_indep_matrix_det_ne_zero_lem, sum_eq_of_matrix_det_lem_12 x V I₀ hI₀]
      have hc' : ∀ k, |(((fun k' => e k' b) ᵥ* L₀) k : ℝ)| ≤ 3 ^ card κ / (ε / 2 ^ card κ) := fun k => by
        rw [← matrix_eq_lem_78]; exact matrix_linear_eq_lem_4016 k b
      have hT : ∀ k, |(((L₀⁻¹ * V) k l / x l : ℚ) : ℝ)| ≤ 1 := fun k => by
        have := h_step_hyp_14850 k l
        rwa [matrix_linear_eq_lem_8968, lin_indep_matrix_det_ne_zero_lem] at this
      refine (card_abs_sum_le_lem_22 _ _ (by positivity) hc' hT).trans ?_
      have h12 : (12 : ℝ) ^ card κ = 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc (card κ : ℝ) * (3 ^ card κ / (ε / 2 ^ card κ) * 1)
          = card κ * (3 ^ card κ * 2 ^ card κ) / ε := by field_simp
        _ ≤ 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) / ε := by
            gcongr; exact witt_subspace_le_lem_742
        _ = 12 ^ card κ / ε := by rw [h12]
    · show WittSubspaceNs514 (some q) 1 x _
      rw [hball]
      intro k
      rw [← matrix_eq_lem_78]
      exact heq q k b

end Arithmetic2.V.SharpForm
