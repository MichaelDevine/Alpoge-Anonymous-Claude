import Mathlib
import Proofs.PolynomialRings.MatrixLinearNs2372PolynomialRingsExists
import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs1298NormExistsSubmodule
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {g : ℕ}

private lemma abs_le_of_matrix_sum_lem {y : Matrix (Fin g) (Fin g) ℝ} {c : ℝ} (hc : 0 < c) (hy : y.PosDef)
    (h : ∀ m : Fin g → ℝ, c * ∑ i, m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m) (i j : Fin g) : |y⁻¹ i j| ≤ 1 / c := by
  have hu : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det y).mp hy.isUnit
  set w : Fin g → ℝ := fun k => y⁻¹ k j with hw
  have hyw : y *ᵥ w = Pi.single j 1 := by
    ext k
    have := congrFun (congrFun (Matrix.mul_nonsing_inv y hu) k) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Matrix.mulVec, dotProduct, hw, this, Pi.single_apply]
  have hq : w ⬝ᵥ y *ᵥ w = w j := by rw [hyw, dotProduct_single, mul_one]
  have hN := h w
  rw [hq] at hN
  set N := ∑ k, w k ^ 2 with h_step_hyp_57466
  have hk : ∀ k, w k ^ 2 ≤ N := fun k =>
    Finset.single_le_sum (f := fun k => w k ^ 2) (fun k _ => sq_nonneg (w k)) (Finset.mem_univ k)
  have val_fld_4070 : 0 ≤ N := Finset.sum_nonneg fun k _ => sq_nonneg (w k)
  have h1 : c ^ 2 * N ≤ 1 := by
    rcases eq_or_lt_of_le val_fld_4070 with h0 | hpos
    · rw [← h0]; norm_num
    · have hsq : (c * N) ^ 2 ≤ N :=
        (pow_le_pow_left₀ (by positivity) hN 2).trans (hk j)
      have : c ^ 2 * N * N ≤ 1 * N := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  have h2 : (c * |w i|) ^ 2 ≤ 1 := by
    rw [mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left (hk i) (sq_nonneg c)).trans h1
  have h3 : c * |w i| ≤ 1 := by nlinarith [abs_nonneg (w i), hc]
  show |w i| ≤ 1 / c
  rw [le_div_iff₀ hc]
  linarith [mul_comm c |w i|]

private lemma abs_le_of_matrix_lem_14 {A B : Matrix (Fin g) (Fin g) ℝ} {α β : ℝ}
    (hA : ∀ i j, |A i j| ≤ α) (hB : ∀ i j, |B i j| ≤ β) (i j : Fin g) :
    |(A * B) i j| ≤ g * (α * β) := by
  rw [Matrix.mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin g, α * β := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = g * (α * β) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma norm_le_lem_594 (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 c τ → ‖artinGaloisDef_132 τ + witt_subspace_exists_lem_2 (τ.map im)‖ ≤ K := by
  set β : ℝ := 1 / 2 + 1 / c ^ 2 with hβ
  have h_ne_zero_hyp_1696 : 0 ≤ β := by positivity
  refine ⟨β + g * β ^ 2 + g ^ 2 * β ^ 3, fun τ hτ => ?_⟩
  obtain ⟨hs, hdiag, -, hq, core_arithmetic_eq_of_has_deriv_lem_2⟩ := hτ
  have hxb : ∀ i j, |(τ.map re) i j| ≤ β := fun i j => by
    have h1 := core_arithmetic_eq_of_has_deriv_lem_2 i j
    have h2 : 0 ≤ 1 / c ^ 2 := by positivity
    simp only [Matrix.map_apply]
    linarith
  have hyb : ∀ i j, |(τ.map im)⁻¹ i j| ≤ β := fun i j => by
    have h := abs_le_of_matrix_sum_lem (c := c ^ 2) (by positivity) hs.2 (fun m => by
      have h1 : c * ∑ i, m i ^ 2 ≤ ∑ i, (τ i i).im * m i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
      calc c ^ 2 * ∑ i, m i ^ 2 = c * (c * ∑ i, m i ^ 2) := by ring
        _ ≤ c * ∑ i, (τ i i).im * m i ^ 2 := mul_le_mul_of_nonneg_left h1 hc.le
        _ ≤ _ := hq m) i j
    have : (0 : ℝ) ≤ 1 / 2 := by norm_num
    linarith
  have h_eq_hyp_8270 : artinGaloisDef_132 τ + witt_subspace_exists_lem_2 (τ.map im) = fromBlocks (τ.map re * (τ.map im)⁻¹)
      (-(τ.map re * (τ.map im)⁻¹ * τ.map re)) (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) := by
    simp only [artinGaloisDef_132, witt_subspace_exists_lem_2, fromBlocks_add]
    congr 1 <;> abel
  have hxy := abs_le_of_matrix_lem_14 hxb hyb
  have hyx := abs_le_of_matrix_lem_14 hyb hxb
  have h_eq_hyp_842 := abs_le_of_matrix_lem_14 hxy hxb
  have e2 : 0 ≤ (g : ℝ) * β ^ 2 := by positivity
  have matrix_linear_eq_lem_9940 : 0 ≤ (g : ℝ) ^ 2 * β ^ 3 := by positivity
  rw [h_eq_hyp_8270, Matrix.norm_le_iff (by positivity)]
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Real.norm_eq_abs, Matrix.neg_apply, abs_neg]
  · linarith [hxy i j, show (g : ℝ) * (β * β) = g * β ^ 2 by ring]
  · linarith [h_eq_hyp_842 i j, show (g : ℝ) * (g * (β * β) * β) = g ^ 2 * β ^ 3 by ring]
  · linarith [hyb i j]
  · linarith [hyx i j, show (g : ℝ) * (β * β) = g * β ^ 2 by ring]

private lemma norm_abs_le_of_matrix_lem_6 (A : Matrix (Fin g) (Fin g) ℝ) (w m : Fin g → ℝ) {κ : ℝ}
    (h₁ : ∀ i j, |A i j| ≤ κ * w i) (h₂ : ∀ i j, |A i j| ≤ κ * w j) :
    |m ⬝ᵥ A *ᵥ m| ≤ κ * g * ∑ i, w i * m i ^ 2 := by
  have h_abs_hyp_36 : ∀ i j, |m i * (A i j * m j)| ≤ κ / 2 * (w i * m i ^ 2) + κ / 2 * (w j * m j ^ 2) := by
    intro i j
    rw [abs_mul, abs_mul]
    have h2 : 2 * (|m i| * |m j|) ≤ m i ^ 2 + m j ^ 2 := by
      nlinarith [sq_nonneg (|m i| - |m j|), sq_abs (m i), sq_abs (m j)]
    have hA := abs_nonneg (A i j)
    have e1 := mul_le_mul_of_nonneg_left h2 hA
    have e2 := mul_le_mul_of_nonneg_right (h₁ i j) (sq_nonneg (m i))
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right (h₂ i j) (sq_nonneg (m j))
    nlinarith
  calc |m ⬝ᵥ A *ᵥ m| = |∑ i, ∑ j, m i * (A i j * m j)| := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, |m i * (A i j * m j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (κ / 2 * (w i * m i ^ 2) + κ / 2 * (w j * m j ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h_abs_hyp_36 i j
    _ = κ * g * ∑ i, w i * m i ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring


private lemma matrix_prop_of_abs_lem {c δ η b : ℝ} {τ : ArtinGaloisNs1088 g} {S : Matrix (Fin g) (Fin g) ℝ}
    {I : Finset (Fin g)} (hc : 0 < c) (hc1 : c ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (h_le_hyp_9148 : δ * g ≤ c / 4) (hη : 0 ≤ η) (h_le_hyp_6070 : η ≤ 1 / 4) (h_step_hyp_25232 : η * (2 * g) ≤ c ^ 2 / 2)
    (hτ : CombinatoricsGraphNs10 c τ) (hI : ∀ i ∈ I, b ≤ (τ i i).im)
    (hS : S.IsSymm) (hSI : ∀ i j, i ∉ I ∨ j ∉ I → S i j = 0)
    (h_step_hyp_3070 : ∀ i ∈ I, ∀ j ∈ I, |S i j - (τ i j).im| ≤ δ * b) (z : ℂ) (hz : -η ≤ z.im) :
    ∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧
      CombinatoricsGraphNs10 (c / 8) (τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ)) := by
  obtain ⟨⟨hsym, -⟩, hdiag, hoff, h_step_hyp_34564, -⟩ := hτ
  set t := z.im with ht
  let B : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => -round ((τ i j).re + z.re * S i j)
  have hB : B.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp [B, hsym.apply i j, hS.apply i j]
  refine ⟨B, hB, ?_⟩
  set τ' := τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ) with hτ'
  have core_arithmetic_eq_of_has_deriv_lem : ∀ i j, (τ' i j).im = (τ i j).im + t * S i j := by
    intro i j; simp [τ', B, ht]
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ i j, (τ' i j).re = (τ i j).re + z.re * S i j - round ((τ i j).re + z.re * S i j) := by
    intro i j; simp [τ', B]; ring
  have h_step_hyp_37800 : τ'.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp [τ', B, hsym.apply i j, hS.apply i j]
  have hy0 : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (hdiag i)
  have h_step_hyp_35918 : ∀ i, (1 - δ) * (if i ∈ I then (τ i i).im else 0) ≤ S i i ∧
      S i i ≤ (1 + δ) * (if i ∈ I then (τ i i).im else 0) := by
    intro i
    by_cases hi : i ∈ I
    · have h1 := abs_le.mp (h_step_hyp_3070 i hi i hi)
      have h2 := mul_le_mul_of_nonneg_left (hI i hi) hδ
      simp only [hi, ite_true]
      constructor <;> nlinarith [h1.1, h1.2]
    · simp [hi, hSI i i (Or.inl hi)]
  have h_le_hyp_13996 : ∀ i, 0 ≤ S i i := fun i => by
    have := (h_step_hyp_35918 i).1
    have : 0 ≤ (1 - δ) * (if i ∈ I then (τ i i).im else 0) :=
      mul_nonneg (by linarith) (by split_ifs <;> simp [hy0])
    linarith
  have h_mem_hyp_1054 : ∀ i j, c * |S i j| ≤ 2 * (τ i i).im := by
    intro i j
    by_cases hij : i ∈ I ∧ j ∈ I
    · have h1 : |S i j| ≤ |(τ i j).im| + δ * b := by
        have := h_step_hyp_3070 i hij.1 j hij.2
        calc |S i j| = |(S i j - (τ i j).im) + (τ i j).im| := by ring_nf
          _ ≤ |S i j - (τ i j).im| + |(τ i j).im| := abs_add_le _ _
          _ ≤ _ := by linarith
      have h2 := mul_le_mul_of_nonneg_left (hI i hij.1) hδ
      have h3 := hoff i j
      have h4 : c * (δ * b) ≤ (τ i i).im := by
        have : c * δ ≤ 1 := by nlinarith
        have hb : 0 ≤ δ * b := by
          by_cases hb : 0 ≤ b
          · positivity
          · nlinarith [abs_nonneg (S i j - (τ i j).im), h_step_hyp_3070 i hij.1 j hij.2]
        nlinarith [hy0 i]
      nlinarith
    · rw [not_and_or] at hij
      rw [hSI i j hij, abs_zero, mul_zero]
      linarith [hy0 i]
  have h_step_hyp_36732 : ∀ i, (τ i i).im / 2 ≤ (τ' i i).im := by
    intro i
    rw [core_arithmetic_eq_of_has_deriv_lem]
    have h1 := (h_step_hyp_35918 i).2
    have h2 : S i i ≤ (5 / 4) * (τ i i).im := by
      by_cases hi : i ∈ I
      · simp only [hi, ite_true] at h1; nlinarith [hy0 i]
      · simp only [hi, ite_false, mul_zero] at h1; linarith [hy0 i]
    nlinarith [mul_le_mul_of_nonneg_right (show -(1 / 4 : ℝ) ≤ t by linarith) (h_le_hyp_13996 i), hy0 i]
  have h_lt_hyp_1972 : ∀ i, c / 8 ≤ (τ' i i).im := fun i => by linarith [h_step_hyp_36732 i, hdiag i]
  have h_eq_hyp_8270 : τ'.map im = τ.map im + t • S := by
    ext i j; simp [core_arithmetic_eq_of_has_deriv_lem]
  have hq : ∀ m : Fin g → ℝ, c / 8 * ∑ i, (τ' i i).im * m i ^ 2 ≤ m ⬝ᵥ τ'.map im *ᵥ m := by
    intro m
    set w : Fin g → ℝ := fun i => if i ∈ I then (τ i i).im else 0 with hw
    set ideal_iff_lem_78 : Fin g → ℝ := fun i => if i ∈ I then m i else 0 with h_ne_zero_hyp_884
    set Q := ∑ i, (τ i i).im * m i ^ 2 with hQ
    set h_sum_eq_hyp_12 := ∑ i, w i * m i ^ 2 with h_lt_hyp_1592
    set D := ∑ i, S i i * m i ^ 2 with hD
    let Y : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun i j => if i ∈ I ∧ j ∈ I then (τ i j).im else 0
    have hw0 : ∀ i, 0 ≤ w i := fun i => by simp only [hw]; split_ifs <;> simp [hy0]
    have hwy : ∀ i, w i ≤ (τ i i).im := fun i => by simp only [hw]; split_ifs <;> simp [hy0]
    have h_le_hyp_5440 : 0 ≤ h_sum_eq_hyp_12 := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _)
    have h_le_hyp_6034 : h_sum_eq_hyp_12 ≤ Q := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hwy i) (sq_nonneg _)
    have h_le_hyp_12514 : (1 - δ) * h_sum_eq_hyp_12 ≤ D := by
      rw [h_lt_hyp_1592, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h_step_hyp_35918 i).1 (sq_nonneg _)
    have h_le_hyp_1440 : D ≤ (1 + δ) * h_sum_eq_hyp_12 := by
      rw [h_lt_hyp_1592, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h_step_hyp_35918 i).2 (sq_nonneg _)
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (h_le_hyp_13996 i) (sq_nonneg _)
    have h_sum_hyp_12 : ∑ i, (τ' i i).im * m i ^ 2 = Q + t * D := by
      simp only [core_arithmetic_eq_of_has_deriv_lem, hQ, hD, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have hsplit : m ⬝ᵥ τ'.map im *ᵥ m = m ⬝ᵥ τ.map im *ᵥ m + t * (m ⬝ᵥ S *ᵥ m) := by
      rw [h_eq_hyp_8270, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h_sum_eq_hyp_14 : m ⬝ᵥ S *ᵥ m = ideal_iff_lem_78 ⬝ᵥ τ.map im *ᵥ ideal_iff_lem_78 + m ⬝ᵥ (S - Y) *ᵥ m := by
      have : m ⬝ᵥ Y *ᵥ m = ideal_iff_lem_78 ⬝ᵥ τ.map im *ᵥ ideal_iff_lem_78 := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [Y, h_ne_zero_hyp_884, hi, hj]
      rw [← this, sub_mulVec, dotProduct_sub]; ring
    have hyI : c * h_sum_eq_hyp_12 ≤ ideal_iff_lem_78 ⬝ᵥ τ.map im *ᵥ ideal_iff_lem_78 := by
      have := h_step_hyp_34564 ideal_iff_lem_78
      have e : ∑ i, (τ i i).im * ideal_iff_lem_78 i ^ 2 = h_sum_eq_hyp_12 := Finset.sum_congr rfl fun i _ => by
        by_cases hi : i ∈ I <;> simp [hw, h_ne_zero_hyp_884, hi]
      rwa [e] at this
    have hE : |m ⬝ᵥ (S - Y) *ᵥ m| ≤ δ * g * h_sum_eq_hyp_12 := by
      have h_abs_hyp_6 : ∀ i j, |(S - Y) i j| ≤ δ * w i ∧ |(S - Y) i j| ≤ δ * w j := by
        intro i j
        by_cases hij : i ∈ I ∧ j ∈ I
        · have h1 := h_step_hyp_3070 i hij.1 j hij.2
          have zmodDef_270 : (S - Y) i j = S i j - (τ i j).im := by simp [Y, hij.1, hij.2]
          have h_step_hyp_43544 : w i = (τ i i).im := by simp [hw, hij.1]
          have h_step_hyp_46986 : w j = (τ j j).im := by simp [hw, hij.2]
          rw [zmodDef_270, h_step_hyp_43544, h_step_hyp_46986]
          exact ⟨h1.trans (mul_le_mul_of_nonneg_left (hI i hij.1) hδ),
            h1.trans (mul_le_mul_of_nonneg_left (hI j hij.2) hδ)⟩
        · have h0 := hSI i j (not_and_or.mp hij)
          have zmodDef_270 : (S - Y) i j = 0 := by simp [Y, hij, h0]
          rw [zmodDef_270, abs_zero]
          exact ⟨mul_nonneg hδ (hw0 i), mul_nonneg hδ (hw0 j)⟩
      exact norm_abs_le_of_matrix_lem_6 (S - Y) w m (fun i j => (h_abs_hyp_6 i j).1) (fun i j => (h_abs_hyp_6 i j).2)
    have h_ideal_hyp_96 : |m ⬝ᵥ S *ᵥ m| ≤ 2 / c * g * Q := by
      have h1 : ∀ i j, |S i j| ≤ 2 / c * (τ i i).im := fun i j => by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith [h_mem_hyp_1054 i j]
      refine norm_abs_le_of_matrix_lem_6 S (fun i => (τ i i).im) m h1 fun i j => ?_
      rw [← hS.apply i j]; exact h1 j i
    have hy := h_step_hyp_34564 m
    rw [h_sum_hyp_12, hsplit]
    have h_ne_zero_hyp_604 : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_nonneg (hy0 i) (sq_nonneg _)
    have h_le_hyp_10000 : δ * g * h_sum_eq_hyp_12 ≤ c / 4 * h_sum_eq_hyp_12 := mul_le_mul_of_nonneg_right h_le_hyp_9148 h_le_hyp_5440
    rcases le_or_gt 0 t with h0 | h0
    · have h_le_hyp_3290 : 3 * c / 4 * h_sum_eq_hyp_12 ≤ m ⬝ᵥ S *ᵥ m := by
        rw [h_sum_eq_hyp_14]; linarith [neg_abs_le (m ⬝ᵥ (S - Y) *ᵥ m)]
      have e1 := mul_le_mul_of_nonneg_left h_le_hyp_3290 h0
      have e2 := mul_le_mul_of_nonneg_left h_le_hyp_1440 h0
      have matrix_linear_eq_lem_9940 : 0 ≤ t * h_sum_eq_hyp_12 := mul_nonneg h0 h_le_hyp_5440
      have f1 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ c / 8 by positivity)
      have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ1 matrix_linear_eq_lem_9940) hc.le
      have linear_recurrence_eq_lem_228 : 0 ≤ c * Q := mul_nonneg hc.le h_ne_zero_hyp_604
      have linear_recurrence_eq_lem_836 : 0 ≤ c * (t * h_sum_eq_hyp_12) := mul_nonneg hc.le matrix_linear_eq_lem_9940
      nlinarith
    · have e1 : -(η * |m ⬝ᵥ S *ᵥ m|) ≤ t * (m ⬝ᵥ S *ᵥ m) := by
        have : |t| ≤ η := by rw [abs_of_neg h0]; linarith
        have := mul_le_mul_of_nonneg_right this (abs_nonneg (m ⬝ᵥ S *ᵥ m))
        rw [← abs_mul] at this
        linarith [neg_abs_le (t * (m ⬝ᵥ S *ᵥ m))]
      have e2 : η * |m ⬝ᵥ S *ᵥ m| ≤ c / 2 * Q := by
        calc η * |m ⬝ᵥ S *ᵥ m| ≤ η * (2 / c * g * Q) := mul_le_mul_of_nonneg_left h_ideal_hyp_96 hη
          _ = (η * (2 * g)) / c * Q := by ring
          _ ≤ (c ^ 2 / 2) / c * Q := by gcongr
          _ = c / 2 * Q := by field_simp
      have matrix_linear_eq_lem_9940 : t * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le hD0
      nlinarith
  refine ⟨⟨h_step_hyp_37800, ?_⟩, h_lt_hyp_1972, ?_, hq, ?_⟩
  ·
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
    · refine Matrix.IsHermitian.ext fun i j => ?_
      simp [core_arithmetic_eq_of_has_deriv_lem, hsym.apply i j, hS.apply i j]
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      have hpos : 0 < ∑ i, (τ' i i).im * x i ^ 2 :=
        Finset.sum_pos' (fun i _ => mul_nonneg (by linarith [h_lt_hyp_1972 i]) (sq_nonneg _))
          ⟨k, Finset.mem_univ _, mul_pos (by linarith [h_lt_hyp_1972 k])
            (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk)))⟩
      have := hq x
      simp only [star_trivial]
      nlinarith
  · intro i j
    rw [core_arithmetic_eq_of_has_deriv_lem i j, core_arithmetic_eq_of_has_deriv_lem i i]
    by_cases hi : i ∈ I
    · have h_eq_hyp_5712 := (h_step_hyp_35918 i).1
      simp only [hi, ite_true] at h_eq_hyp_5712
      have habs : |(τ i j).im + t * S i j| ≤ |(τ i j).im| + |t| * |S i j| := by
        rw [← abs_mul]; exact abs_add_le _ _
      have h1 := mul_le_mul_of_nonneg_left (h_mem_hyp_1054 i j) (abs_nonneg t)
      have h2 := hoff i j
      have h3 : c / 8 * |(τ i j).im + t * S i j| ≤ (τ i i).im / 8 + |t| * (τ i i).im / 4 := by
        nlinarith [abs_nonneg (S i j)]
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at h3
        have f1 := mul_le_mul_of_nonneg_left h_eq_hyp_5712 h0
        have f2 := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg h0 (hy0 i))
        nlinarith [hy0 i, mul_nonneg h0 (hy0 i)]
      · rw [abs_of_neg h0] at h3
        have := h_step_hyp_36732 i
        rw [core_arithmetic_eq_of_has_deriv_lem] at this
        nlinarith [hy0 i]
    · rw [hSI i j (Or.inl hi), hSI i i (Or.inl hi), mul_zero, add_zero, add_zero]
      have := hoff i j
      nlinarith [abs_nonneg (τ i j).im]
  · intro i j
    rw [core_arithmetic_eq_of_has_deriv_lem_2]
    have := abs_sub_round ((τ i j).re + z.re * S i j)
    exact this

private lemma abs_sum_le_of_matrix_lem_20 (d : Fin g → ℝ) {R₀ C : ℝ} (hR₀ : 0 < R₀) (hC : 1 < C) :
    ∃ j ≤ g, ∀ i, d i < R₀ * C ^ j ∨ R₀ * C ^ (j + 1) ≤ d i := by
  by_contra h
  push Not at h
  choose f hf using fun j : Fin (g + 1) => h j (Nat.lt_succ_iff.mp j.isLt)
  have coeff_ne_zero_of_val_lem : ∀ j k : Fin (g + 1), j < k → f j ≠ f k := by
    intro j k hjk hfe
    have h1 := (hf j).2
    have h2 := (hf k).1
    rw [hfe] at h1
    have : R₀ * C ^ ((j : ℕ) + 1) ≤ R₀ * C ^ (k : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC.le (Nat.succ_le_of_lt hjk)) hR₀.le
    linarith
  have hinj : Function.Injective f := by
    intro j k hjk
    by_contra h_lt_hyp_428
    rcases lt_or_gt_of_ne h_lt_hyp_428 with hlt | hlt
    · exact coeff_ne_zero_of_val_lem j k hlt hjk
    · exact coeff_ne_zero_of_val_lem k j hlt hjk.symm
  have := Fintype.card_le_of_injective f hinj
  simp at this

private lemma matrix_norm_abs_le_lem_6 (S : Matrix (Fin g) (Fin g) ℝ) : ‖witt_subspace_exists_lem_2 S‖ ≤ ‖S‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).2 fun i j => ?_
  rcases i with i | i <;> rcases j with j | j
  · simp [witt_subspace_exists_lem_2]
  · exact Matrix.norm_entry_le_entrywise_sup_norm S
  · simp [witt_subspace_exists_lem_2]
  · simp [witt_subspace_exists_lem_2]

private def matrixDef_592 (I : Finset (Fin g)) (τ : ArtinGaloisNs1088 g) : Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun i j => if i ∈ I ∧ j ∈ I then (τ i j).im else 0

private lemma matrix_linear_prop_lem_686 {c : ℝ} {τ : ArtinGaloisNs1088 g} (I : Finset (Fin g)) (hτ : CombinatoricsGraphNs10 c τ) :
    (matrixDef_592 I τ).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [matrixDef_592, Matrix.of_apply, hτ.1.1.apply i j, and_comm]

private lemma matrix_linear_eq_zero_lem_300 {I : Finset (Fin g)} {τ : ArtinGaloisNs1088 g} (i j : Fin g) (h : i ∉ I ∨ j ∉ I) :
    matrixDef_592 I τ i j = 0 := by
  simp only [matrixDef_592, Matrix.of_apply]
  split_ifs with h'
  · tauto
  · rfl

private lemma norm_le_lem_298 {c a : ℝ} {τ : ArtinGaloisNs1088 g} {I : Finset (Fin g)} (hc : 0 < c)
    (ha : 0 ≤ a) (hτ : CombinatoricsGraphNs10 c τ) (h_step_hyp_47216 : ∀ i ∉ I, (τ i i).im < a) :
    ‖τ.map im - matrixDef_592 I τ‖ ≤ a / c := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j => ?_
  rw [Real.norm_eq_abs, le_div_iff₀ hc]
  simp only [matrixDef_592, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h
  · simp only [sub_self, abs_zero, zero_mul]
    exact ha
  · rw [sub_zero]
    rcases not_and_or.1 h with hi | hj
    · have h1 := hτ.2.2.1 i j
      have h2 := h_step_hyp_47216 i hi
      linarith [mul_comm c |(τ i j).im|]
    · have h1 := hτ.2.2.1 j i
      have h2 := h_step_hyp_47216 j hj
      rw [show (τ j i).im = (τ i j).im by rw [hτ.1.1.apply i j]] at h1
      linarith [mul_comm c |(τ i j).im|]

private lemma matrix_linear_le_of_matrix_abs_lem_10 {δ a b : ℝ} {τ : ArtinGaloisNs1088 g} {S : Matrix (Fin g) (Fin g) ℝ}
    {I : Finset (Fin g)} {i₁ : Fin g} (prop_fld_1244 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (ha : 0 ≤ a)
    (h_le_hyp_2466 : g * a ≤ b) (hI : ∀ i ∈ I, b ≤ (τ i i).im)
    (h_step_hyp_47216 : ∀ i ∉ I, (τ i i).im < a) (hi₁ : i₁ ∈ I) (hSI : ∀ i j, i ∉ I ∨ j ∉ I → S i j = 0)
    (h_step_hyp_3070 : ∀ i ∈ I, ∀ j ∈ I, |S i j - (τ i j).im| ≤ δ * b) :
    3 * sumDef_590 τ ≤ 8 * S.trace := by
  have polynomial_rings_eq_lem_496 : 0 ≤ b := le_trans (mul_nonneg (Nat.cast_nonneg g) ha) h_le_hyp_2466
  set w : Fin g → ℝ := fun i => if i ∈ I then (τ i i).im else 0 with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    simp only [hw]
    split_ifs with hi
    · linarith [hI i hi]
    · rfl
  have h_step_hyp_35918 : ∀ i, (1 - δ) * w i ≤ S i i := fun i => by
    by_cases hi : i ∈ I
    · have h1 := h_step_hyp_3070 i hi i hi
      have h2 := mul_le_mul_of_nonneg_left (hI i hi) prop_fld_1244
      simp only [hw, hi, ↓reduceIte]
      rw [abs_le] at h1
      linarith
    · rw [hSI i i (Or.inl hi)]
      simp [hw, hi]
  have h_step_hyp_50282 : ∀ i, (τ i i).im ≤ w i + a := fun i => by
    by_cases hi : i ∈ I
    · simp only [hw, hi, ↓reduceIte]
      linarith
    · simp only [hw, hi, ↓reduceIte]
      linarith [h_step_hyp_47216 i hi]
  have h_sum_le_hyp_114 : b ≤ ∑ i, w i := by
    have := Finset.single_le_sum (fun i _ => hw0 i) (Finset.mem_univ i₁)
    simp only [hw, hi₁, ↓reduceIte] at this
    linarith [hI i₁ hi₁]
  have h1 : sumDef_590 τ ≤ ∑ i, (w i + a) := Finset.sum_le_sum fun i _ => h_step_hyp_50282 i
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ _i : Fin g, a = g * a := by simp
  have h3 : (1 - δ) * ∑ i, w i ≤ ∑ i, S i i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h_step_hyp_35918 i
  have h4 : S.trace = ∑ i, S i i := rfl
  have h_step_hyp_14074 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw0 i
  have h5 := mul_le_mul_of_nonneg_right hδ1 h_step_hyp_14074
  linarith

theorem matrix_linear_le_lem_1694 (g : ℕ) (c : ℝ) (hc : 0 < c) : ConvexMeasureNs108 g c (c / 8) (c ^ 2 / (4 * (g + 1))) := by
  have hg0 : (0 : ℝ) ≤ g := by positivity
  intro U J₀
  obtain ⟨K₀, hK₀⟩ := norm_le_lem_594 (g := g) c hc
  obtain ⟨MatrixLinearFramesNs, h_step_hyp_3404, h_step_hyp_49010⟩ := MatrixLinearNs1298.matrix_norm_eq_zero_of_submodule_lem U
  set δ : ℝ := c / (4 * (g + 1)) with h_step_hyp_59250
  have prop_fld_1244 : 0 < δ := by positivity
  set K₁ : ℝ := |K₀| + ‖J₀‖ with hK₁
  have h_le_hyp_7756 : 0 ≤ K₁ := by positivity
  set R₀ : ℝ := c * K₁ + 1 with h_step_hyp_13840
  have hR₀ : 0 < R₀ := by positivity
  have h_le_hyp_12968 : 0 ≤ 2 * MatrixLinearFramesNs / (c * δ) := by positivity
  set C : ℝ := 2 * MatrixLinearFramesNs / (c * δ) + g + 2 with h_step_hyp_33144
  have val_fld_5610 : 1 < C := by linarith only [h_le_hyp_12968, hg0, h_step_hyp_33144]
  have h_mem_hyp_1704 : (g : ℝ) ≤ C := by linarith only [h_le_hyp_12968, h_step_hyp_33144]
  have h_mem_hyp_3756 : 2 * MatrixLinearFramesNs / c ≤ δ * C := by
    have e : δ * (2 * MatrixLinearFramesNs / (c * δ)) = 2 * MatrixLinearFramesNs / c := by field_simp
    have h1 : 0 ≤ δ * g := by positivity
    rw [h_step_hyp_33144, mul_add, mul_add, e]
    linarith only [h1, prop_fld_1244]
  refine ⟨g * R₀ * C ^ (g + 1) + 1, ?_⟩
  intro τ hτ hU hR
  have hpos : 0 < sumDef_590 τ := lt_of_lt_of_le (by positivity) hR
  obtain ⟨i₀⟩ : Nonempty (Fin g) := by
    by_contra coeff_ne_zero_of_val_lem
    rw [not_nonempty_iff] at coeff_ne_zero_of_val_lem
    simp [sumDef_590] at hpos
  have hc1 : c ≤ 1 := by
    have h2 := hτ.2.2.1 i₀ i₀
    have h1 := hτ.2.1 i₀
    rw [abs_of_pos (by linarith)] at h2
    exact le_of_mul_le_mul_right (by linarith : c * (τ i₀ i₀).im ≤ 1 * (τ i₀ i₀).im) (by linarith)
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_max_image Finset.univ (fun i => (τ i i).im)
    ⟨i₀, Finset.mem_univ _⟩
  have matrix_linear_mem_lem_1702 : sumDef_590 τ ≤ g * (τ i₁ i₁).im := by
    calc sumDef_590 τ = ∑ i, (τ i i).im := rfl
      _ ≤ ∑ _i : Fin g, (τ i₁ i₁).im := Finset.sum_le_sum fun i _ => hi₁ i (Finset.mem_univ _)
      _ = g * (τ i₁ i₁).im := by simp
  have h_eq_hyp_6070 : R₀ * C ^ (g + 1) ≤ (τ i₁ i₁).im := by
    have h1 : (g : ℝ) * (R₀ * C ^ (g + 1)) < g * (τ i₁ i₁).im := by
      have : (g : ℝ) * R₀ * C ^ (g + 1) = g * (R₀ * C ^ (g + 1)) := by ring
      linarith only [this, hR, matrix_linear_mem_lem_1702]
    exact (lt_of_mul_lt_mul_left h1 hg0).le
  obtain ⟨j, h_mem_hyp_4124, val_fld_2332⟩ := abs_sum_le_of_matrix_lem_20 (fun i => (τ i i).im) hR₀ val_fld_5610
  have ha0 : R₀ ≤ R₀ * C ^ j := le_mul_of_one_le_right hR₀.le (one_le_pow₀ val_fld_5610.le)
  have hba : R₀ * C ^ (j + 1) = C * (R₀ * C ^ j) := by rw [pow_succ]; ring
  have h_le_hyp_2466 : (g : ℝ) * (R₀ * C ^ j) ≤ R₀ * C ^ (j + 1) := by
    rw [hba]; exact mul_le_mul_of_nonneg_right h_mem_hyp_1704 (by positivity)
  have hb1 : R₀ * C ^ (j + 1) ≤ (τ i₁ i₁).im :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5610.le (by omega)) hR₀.le) h_eq_hyp_6070
  have ha : 0 ≤ R₀ * C ^ j := hR₀.le.trans ha0
  set a : ℝ := R₀ * C ^ j with h_step_hyp_44200
  set b : ℝ := R₀ * C ^ (j + 1) with h_step_hyp_54758
  set I : Finset (Fin g) := Finset.univ.filter fun i => b ≤ (τ i i).im with h_step_hyp_26416
  have hI : ∀ i ∈ I, b ≤ (τ i i).im := fun i hi => (Finset.mem_filter.1 hi).2
  have h_step_hyp_47216 : ∀ i ∉ I, (τ i i).im < a := fun i hi => by
    rcases val_fld_2332 i with h | h
    · exact h
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩) hi
  have h_mem_hyp_2214 : i₁ ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ i₁, hb1⟩
  have hu : J₀ - artinGaloisDef_132 τ ∈ U := by simpa using U.neg_mem hU
  obtain ⟨S, h_mem_hyp_4196, hSI, hSU, hSn⟩ :=
    h_step_hyp_49010 I (matrixDef_592 I τ) (matrix_linear_prop_lem_686 I hτ) matrix_linear_eq_zero_lem_300 (J₀ - artinGaloisDef_132 τ) hu
  have hsplit : witt_subspace_exists_lem_2 (matrixDef_592 I τ) - (J₀ - artinGaloisDef_132 τ) =
      (artinGaloisDef_132 τ + witt_subspace_exists_lem_2 (τ.map im)) - J₀ - witt_subspace_exists_lem_2 (τ.map im - matrixDef_592 I τ) := by
    ext i k
    rcases i with i | i <;> rcases k with k | k <;> simp [witt_subspace_exists_lem_2]
    ring
  have hdist : ‖witt_subspace_exists_lem_2 (matrixDef_592 I τ) - (J₀ - artinGaloisDef_132 τ)‖ ≤ 2 * a / c := by
    rw [hsplit]
    have h1 := norm_sub_le (artinGaloisDef_132 τ + witt_subspace_exists_lem_2 (τ.map im) - J₀) (witt_subspace_exists_lem_2 (τ.map im - matrixDef_592 I τ))
    have h2 := norm_sub_le (artinGaloisDef_132 τ + witt_subspace_exists_lem_2 (τ.map im)) J₀
    have h3 := hK₀ τ hτ
    have h4 := matrix_norm_abs_le_lem_6 (τ.map im - matrixDef_592 I τ)
    have h5 := norm_le_lem_298 hc ha hτ h_step_hyp_47216
    have core_arithmetic_eq_lem_23628 : K₁ ≤ a / c := by
      rw [le_div_iff₀ hc]
      linarith only [ha0, h_step_hyp_13840, mul_comm K₁ c]
    have h7 : 2 * a / c = a / c + a / c := by ring
    linarith only [h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, le_abs_self K₀, hK₁]
  have h_mem_hyp_274 : ‖matrixDef_592 I τ - S‖ ≤ δ * b := by
    have h1 := mul_le_mul_of_nonneg_left hdist h_step_hyp_3404
    have h2 : MatrixLinearFramesNs * (2 * a / c) = 2 * MatrixLinearFramesNs / c * a := by ring
    have h3 := mul_le_mul_of_nonneg_right h_mem_hyp_3756 ha
    have h4 : δ * C * a = δ * b := by rw [hba]; ring
    linarith only [hSn, h1, h2, h3, h4]
  have h_step_hyp_3070 : ∀ i ∈ I, ∀ k ∈ I, |S i k - (τ i k).im| ≤ δ * b := fun i hi k hk => by
    have := Matrix.norm_entry_le_entrywise_sup_norm (matrixDef_592 I τ - S) (i := i) (j := k)
    rw [Real.norm_eq_abs, Matrix.sub_apply, abs_sub_comm] at this
    simpa [matrixDef_592, hi, hk] using this.trans h_mem_hyp_274
  have hδ1 : δ ≤ 1 / 4 := by
    rw [h_step_hyp_59250, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hc1, hg0]
  have h_le_hyp_9148 : δ * g ≤ c / 4 := by
    rw [h_step_hyp_59250, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc, hg0]
  have h_le_hyp_6070 : c ^ 2 / (4 * (g + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc1, hc, hg0]
  have h_step_hyp_25232 : c ^ 2 / (4 * (g + 1)) * (2 * g) ≤ c ^ 2 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [sq_nonneg c, hg0]
  have h_eq_hyp_2534 := matrix_linear_le_of_matrix_abs_lem_10 prop_fld_1244.le hδ1 ha h_le_hyp_2466 hI h_step_hyp_47216 h_mem_hyp_2214 hSI h_step_hyp_3070
  refine ⟨S, hSU, ?_, fun z hz => matrix_prop_of_abs_lem hc hc1 prop_fld_1244.le hδ1 h_le_hyp_9148 (by positivity) h_le_hyp_6070 h_step_hyp_25232 hτ
    hI h_mem_hyp_4196 hSI h_step_hyp_3070 z hz⟩
  have h1 := mul_le_mul_of_nonneg_right h_le_hyp_6070 hpos.le
  linarith only [h1, h_eq_hyp_2534, hpos]

theorem abs_eq_lem_650 : IsPolynomialRingsExistsPred150 := fun g c hc R₀ hR _ hcR => ⟨_, _, CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (CoreArithmeticNs1418.core_arithmetic_eq_zero_lem_878 hR (by repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)),
  by positivity, by linarith, by positivity, matrix_linear_le_lem_1694 g c hc⟩

end MatrixLinearNs2372

