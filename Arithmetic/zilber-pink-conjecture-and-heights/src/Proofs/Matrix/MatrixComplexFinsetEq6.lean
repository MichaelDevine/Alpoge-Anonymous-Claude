import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTrace7
import Proofs.Matrix.MatrixDetEuclideanLe
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix Complex

variable {g : ℕ}

private lemma aux_eq_lem_11466 (τ : aux_sym_3628 g) :
    aux_sym_9137 τ = fromBlocks (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) (-(τ.map re * (τ.map im)⁻¹))
      (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re) := by
  simp only [aux_sym_9137, aux_sym_822, J, fromBlocks_multiply, fromBlocks_neg]
  congr 1 <;> noncomm_ring

private lemma aux_eq_lem_6053 (τ : aux_sym_3628 g) :
    aux_sym_822 τ + aux_sym_209 (τ.map im) = fromBlocks (τ.map re * (τ.map im)⁻¹)
      (-(τ.map re * (τ.map im)⁻¹ * τ.map re)) (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) := by
  simp only [aux_sym_822, aux_sym_209, fromBlocks_add, add_zero]
  congr 1
  abel

private lemma le_of_matrix_lem_42 {A B : Matrix (Fin g) (Fin g) ℝ} {i j : Fin g} {α β : ℝ}
    (hA : ∀ k, |A i k| ≤ α) (hB : ∀ k, |B k j| ≤ β) : |(A * B) i j| ≤ g * (α * β) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin g, α * β := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul (hA k) (hB k) (abs_nonneg _) ((abs_nonneg _).trans (hA k))
    _ = g * (α * β) := by simp

private lemma eq_of_matrix_lem_112 {S : Matrix (Fin g) (Fin g) ℝ} (hS : S.IsSymm)
    (u v : Fin g → ℝ) : u ⬝ᵥ S *ᵥ v = (S *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq]

private lemma of_matrix_lem_182 {x y W : Matrix (Fin g) (Fin g) ℝ} (hx : x.IsSymm) (hW : W.IsSymm)
    (a b : Fin g → ℝ) :
    Sum.elim a b ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ Sum.elim a b =
      (a - x *ᵥ b) ⬝ᵥ W *ᵥ (a - x *ᵥ b) + b ⬝ᵥ y *ᵥ b := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  have h1 : a ⬝ᵥ W *ᵥ (x *ᵥ b) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := by
    rw [eq_of_matrix_lem_112 hW, dotProduct_comm]
  have h2 : b ⬝ᵥ x *ᵥ (W *ᵥ a) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := eq_of_matrix_lem_112 hx _ _
  have h3 : b ⬝ᵥ x *ᵥ (W *ᵥ (x *ᵥ b)) = (x *ᵥ b) ⬝ᵥ W *ᵥ (x *ᵥ b) :=
    eq_of_matrix_lem_112 hx _ _
  simp only [add_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_sub, dotProduct_add, dotProduct_neg,
    sub_dotProduct, dotProduct_sub]
  rw [h1, h2, h3]
  ring

private def auxDef_12513 (g : ℕ) (c c₁ : ℝ) : ℝ :=
  (c₁⁻¹ + g * c₁⁻¹ + g * c₁⁻¹ * c⁻¹ ^ 2 + c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) +
    (c₁⁻¹ * c⁻¹ + g * c₁⁻¹ * c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹) + 2 * c₁⁻¹ + (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹

private lemma aux_le_lem_7481 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) :
    0 < auxDef_12513 g c c₁ ∧ c₁⁻¹ ≤ auxDef_12513 g c c₁ ∧ g * c₁⁻¹ ≤ auxDef_12513 g c c₁ ∧
      g * c₁⁻¹ * c⁻¹ ^ 2 ≤ auxDef_12513 g c c₁ ∧ c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 ≤ auxDef_12513 g c c₁ ∧
      c₁⁻¹ * c⁻¹ ≤ auxDef_12513 g c c₁ ∧ g * c₁⁻¹ * c⁻¹ ≤ auxDef_12513 g c c₁ ∧
      g ^ 2 * c₁⁻¹ * c⁻¹ ≤ auxDef_12513 g c c₁ ∧ 2 * c₁⁻¹ ≤ auxDef_12513 g c c₁ ∧
      (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ ≤ auxDef_12513 g c c₁ := by
  have hu := inv_pos.2 hc₁
  have aux_sym_6589 := inv_pos.2 hc
  have t0 : 0 ≤ (g : ℝ) * c₁⁻¹ := by positivity
  have t1 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have t2 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have aux_sym_9222 : 0 ≤ c₁⁻¹ * c⁻¹ := by positivity
  have aux_sym_8421 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  have aux_sym_9739 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
  have aux_sym_7625 : 0 ≤ ((g : ℝ) ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ := by positivity
  unfold auxDef_12513
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma aux_lem_5868 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (h_step_32537 : ∀ i j, c * |y i j| ≤ d i) (h_step_41384 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) :
    (∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹) ∧ (∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹) ∧
      (∀ i j, |y i j| ≤ c⁻¹ * d i) ∧ (∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹))) ∧
      (∀ i j, |(W * x) i j| ≤ g * (c₁⁻¹ * (d i)⁻¹ * (1 / 2))) ∧
      ∀ i j, |(x * W * x) i j| ≤ g * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) := by
  have h_step_3643 : ∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹ := fun i k => by
    calc |W i k| = c₁⁻¹ * (c₁ * |W i k|) := by rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      _ ≤ c₁⁻¹ * (d i)⁻¹ := mul_le_mul_of_nonneg_left (h_step_41384 i k) (inv_pos.2 hc₁).le
  have h_step_10841 : ∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹ := fun k l =>
    (h_step_3643 k l).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd k)) (inv_pos.2 hc₁).le)
  have hxW : ∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹)) := fun i j =>
    le_of_matrix_lem_42 (fun k => hx i k) (fun k => h_step_10841 k j)
  refine ⟨h_step_3643, h_step_10841, fun i j => ?_, hxW, fun i j => le_of_matrix_lem_42 (fun k => h_step_3643 i k)
    (fun k => hx k j), fun i j => le_of_matrix_lem_42 (fun k => hxW i k) (fun k => hx k j)⟩
  calc |y i j| = c⁻¹ * (c * |y i j|) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * d i := mul_le_mul_of_nonneg_left (h_step_32537 i j) (inv_pos.2 hc).le

private lemma aux_le_lem_35 {R X K w : ℝ} (hR : 0 < R) (hw : 0 ≤ w) (h : X ≤ K * w)
    (hK : K ≤ R) : R⁻¹ * X ≤ w := by
  calc R⁻¹ * X ≤ R⁻¹ * (K * w) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hR.le)
    _ = (R⁻¹ * K) * w := by ring
    _ ≤ 1 * w := mul_le_mul_of_nonneg_right (by rw [inv_mul_le_iff₀ hR, mul_one]; exact hK) hw
    _ = w := one_mul w

private lemma le_of_matrix_lem_203 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (h_step_32537 : ∀ i j, c * |y i j| ≤ d i) (h_step_41384 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (auxDef_12513 g c c₁)⁻¹ * |fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) p q| ≤
      Sum.elim (fun i => (d i)⁻¹) d p := by
  obtain ⟨h_step_12408, -, h_step_2433, h_step_49090, h_step_47396, -⟩ := aux_le_lem_7481 (g := g) hc hc₁
  obtain ⟨h_step_3643, -, h_step_28499, hxW, hWx, h_step_12699⟩ := aux_lem_5868 hc hc₁ hx hd h_step_32537 h_step_41384
  have aux_sym_6653 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have h_step_35170 : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have hu := inv_pos.2 hc₁
  have aux_sym_6589 := inv_pos.2 hc
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply, Matrix.add_apply, abs_neg]
  · exact aux_le_lem_35 h_step_12408 (inv_pos.2 (aux_sym_6653 i)).le (h_step_3643 i j) (aux_le_lem_7481 hc hc₁).2.1
  · refine aux_le_lem_35 h_step_12408 (inv_pos.2 (aux_sym_6653 i)).le ((hWx i j).trans ?_) h_step_2433
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * (d i)⁻¹ := by have := aux_sym_6653 i; positivity
    have h' : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    linarith
  · refine aux_le_lem_35 h_step_12408 (aux_sym_6653 i).le ((hxW i j).trans ?_) h_step_49090
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (h_step_35170 i) h
    have h' : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith
  · refine aux_le_lem_35 h_step_12408 (aux_sym_6653 i).le ((abs_add_le _ _).trans ?_) h_step_47396
    have h : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (h_step_35170 i) h
    have h' : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    have h3 : (c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) * d i = c⁻¹ * d i + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith [h_step_28499 i j, h_step_12699 i j]

private lemma le_of_matrix_lem_133 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (h_step_32537 : ∀ i j, c * |y i j| ≤ d i) (h_step_41384 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (auxDef_12513 g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨h_step_12408, -, -, -, -, h_step_45356, h_step_30505, h_step_46763, -⟩ := aux_le_lem_7481 (g := g) hc hc₁
  obtain ⟨-, h_step_10841, -, hxW, hWx, h_step_12699⟩ := aux_lem_5868 hc hc₁ hx hd h_step_32537 h_step_41384
  have key : ∀ X, X ≤ auxDef_12513 g c c₁ → (auxDef_12513 g c c₁)⁻¹ * X ≤ 1 := fun X h => by
    rw [inv_mul_le_iff₀ h_step_12408, mul_one]; exact h
  have hu := inv_pos.2 hc₁
  have aux_sym_6589 := inv_pos.2 hc
  have h0 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.neg_apply, abs_neg]
  · have h : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((hxW i j).trans (by linarith))
  · have h1 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((h_step_12699 i j).trans (by linarith))
  · exact key _ ((h_step_10841 i j).trans h_step_45356)
  · have aux_sym_6653 : 0 < d i := hc.trans_le (hd i)
    have h1 := mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd i)) (by positivity : (0 : ℝ) ≤ g * c₁⁻¹)
    have h : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    exact key _ ((hWx i j).trans (by linarith))

private lemma sum_le_of_matrix_lem_22 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hWs : W.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2)
    (hd : ∀ i, c ≤ d i) (h_step_32917 : ∀ m : Fin g → ℝ, c * ∑ i, d i * m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m)
    (h_step_53224 : ∀ m : Fin g → ℝ, c₁ * ∑ i, (d i)⁻¹ * m i ^ 2 ≤ m ⬝ᵥ W *ᵥ m) (m : Fin g ⊕ Fin g → ℝ) :
    (auxDef_12513 g c c₁)⁻¹ * ∑ p, Sum.elim (fun i => (d i)⁻¹) d p * m p ^ 2 ≤
      m ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ m := by
  obtain ⟨h_step_12408, -, -, -, -, -, -, -, h_step_56185, h_step_13434⟩ := aux_le_lem_7481 (g := g) hc hc₁
  obtain ⟨a, b, rfl⟩ : ∃ a b, m = Sum.elim a b := ⟨m ∘ Sum.inl, m ∘ Sum.inr, by ext (i | i) <;> rfl⟩
  rw [of_matrix_lem_182 hxs hWs, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have aux_sym_10642 := inv_pos.2 hc
  have aux_sym_6653 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have h_step_37899 : ∀ i, (d i)⁻¹ ≤ c⁻¹ := fun i => inv_anti₀ hc (hd i)
  have h_step_35170 : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have h_step_10076 := h_step_53224 (a - x *ᵥ b)
  have hyb := h_step_32917 b
  generalize he : a - x *ᵥ b = e at h_step_10076 ⊢
  generalize h_step_35753 : ∑ i, (d i)⁻¹ * e i ^ 2 = aux_sym_4141 at h_step_10076
  generalize h_step_43592 : ∑ i, d i * b i ^ 2 = aux_sym_5898 at hyb ⊢
  have h_step_3805 : 0 ≤ aux_sym_4141 := h_step_35753 ▸ Finset.sum_nonneg fun i _ => mul_nonneg (inv_pos.2 (aux_sym_6653 i)).le (sq_nonneg _)
  have h_step_39920 : 0 ≤ aux_sym_5898 := h_step_43592 ▸ Finset.sum_nonneg fun i _ => mul_nonneg (aux_sym_6653 i).le (sq_nonneg _)
  have h_step_51704 : ∑ k, b k ^ 2 ≤ c⁻¹ * aux_sym_5898 := by
    rw [← h_step_43592, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := mul_le_mul_of_nonneg_right (h_step_35170 k) (sq_nonneg (b k))
    have h' : c⁻¹ * d k * b k ^ 2 = c⁻¹ * (d k * b k ^ 2) := by ring
    linarith
  have hxb : ∀ i, (x *ᵥ b) i ^ 2 ≤ g / 4 * (c⁻¹ * aux_sym_5898) := fun i => by
    have hx2 : ∑ k, x i k ^ 2 ≤ g / 4 := by
      calc ∑ k, x i k ^ 2 ≤ ∑ _k : Fin g, (1 / 4 : ℝ) := Finset.sum_le_sum fun k _ => by
            rw [← sq_abs]; nlinarith [hx i k, abs_nonneg (x i k)]
        _ = g / 4 := by simp; ring
    calc (x *ᵥ b) i ^ 2 = (∑ k, x i k * b k) ^ 2 := rfl
      _ ≤ (∑ k, x i k ^ 2) * ∑ k, b k ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ g / 4 * (c⁻¹ * aux_sym_5898) :=
        mul_le_mul hx2 h_step_51704 (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
  have h_step_49188 : ∑ i, (d i)⁻¹ * a i ^ 2 ≤ 2 * aux_sym_4141 + g ^ 2 * c⁻¹ ^ 2 / 2 * aux_sym_5898 := by
    calc ∑ i, (d i)⁻¹ * a i ^ 2 ≤ ∑ i, (2 * ((d i)⁻¹ * e i ^ 2) + g * c⁻¹ ^ 2 / 2 * aux_sym_5898) :=
          Finset.sum_le_sum fun i _ => by
            have hae : a i = e i + (x *ᵥ b) i := by rw [← he]; simp
            have hdi := inv_pos.2 (aux_sym_6653 i)
            have h1 : a i ^ 2 ≤ 2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2 := by
              rw [hae]; nlinarith [sq_nonneg (e i - (x *ᵥ b) i)]
            have h2 : (d i)⁻¹ * (x *ᵥ b) i ^ 2 ≤ c⁻¹ * (g / 4 * (c⁻¹ * aux_sym_5898)) :=
              mul_le_mul (h_step_37899 i) (hxb i) (sq_nonneg _) aux_sym_10642.le
            have h3 := mul_le_mul_of_nonneg_left h1 hdi.le
            have h4 : (d i)⁻¹ * (2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2) =
                2 * ((d i)⁻¹ * e i ^ 2) + 2 * ((d i)⁻¹ * (x *ᵥ b) i ^ 2) := by ring
            have h5 : c⁻¹ * (g / 4 * (c⁻¹ * aux_sym_5898)) = 1 / 2 * (g * c⁻¹ ^ 2 / 2 * aux_sym_5898) := by ring
            linarith
      _ = 2 * aux_sym_4141 + g * (g * c⁻¹ ^ 2 / 2 * aux_sym_5898) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, h_step_35753, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * aux_sym_4141 + g ^ 2 * c⁻¹ ^ 2 / 2 * aux_sym_5898 := by ring
  have hR1 : (auxDef_12513 g c c₁)⁻¹ * 2 ≤ c₁ := by
    calc (auxDef_12513 g c c₁)⁻¹ * 2 = c₁ * ((auxDef_12513 g c c₁)⁻¹ * (2 * c₁⁻¹)) := by
          field_simp
      _ ≤ c₁ * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ h_step_12408, mul_one]; exact h_step_56185) hc₁.le
      _ = c₁ := mul_one c₁
  have h_step_2433 : (auxDef_12513 g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) ≤ c := by
    calc (auxDef_12513 g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) =
          c * ((auxDef_12513 g c c₁)⁻¹ * ((g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹)) := by
          field_simp
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ h_step_12408, mul_one]; exact h_step_13434) hc.le
      _ = c := mul_one c
  have hr : 0 ≤ (auxDef_12513 g c c₁)⁻¹ := inv_nonneg.2 h_step_12408.le
  generalize (auxDef_12513 g c c₁)⁻¹ = r at hR1 h_step_2433 hr ⊢
  calc r * (∑ i, (d i)⁻¹ * a i ^ 2 + aux_sym_5898) ≤ r * (2 * aux_sym_4141 + g ^ 2 * c⁻¹ ^ 2 / 2 * aux_sym_5898 + aux_sym_5898) :=
        mul_le_mul_of_nonneg_left (add_le_add h_step_49188 le_rfl) hr
    _ = r * 2 * aux_sym_4141 + r * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * aux_sym_5898 := by ring
    _ ≤ c₁ * aux_sym_4141 + c * aux_sym_5898 :=
        add_le_add (mul_le_mul_of_nonneg_right hR1 h_step_3805) (mul_le_mul_of_nonneg_right h_step_2433 h_step_39920)
    _ ≤ e ⬝ᵥ W *ᵥ e + b ⬝ᵥ y *ᵥ b := add_le_add h_step_10076 hyb

private lemma of_matrix_lem_382 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hy : aux_sym_7418 c y d) (hW : aux_sym_7418 c₁ W fun i => (d i)⁻¹) :
    aux_sym_7418 (auxDef_12513 g c c₁)⁻¹ (fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x))
             (Sum.elim (fun i => (d i)⁻¹) d) ∧
      ∀ p q, (auxDef_12513 g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨aux_sym_3988, -, h_step_32537, h_step_32917⟩ := hy
  obtain ⟨hWs, -, h_step_41384, h_step_53224⟩ := hW
  have aux_sym_6653 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  refine ⟨⟨?_, ?_, le_of_matrix_lem_203 hc hc₁ hx hd h_step_32537 h_step_41384,
    sum_le_of_matrix_lem_22 hc hc₁ hxs hWs hx hd h_step_32917 h_step_53224⟩, le_of_matrix_lem_133 hc hc₁ hx hd h_step_32537 h_step_41384⟩
  · refine IsSymm.fromBlocks hWs ?_ ?_
    · rw [transpose_neg, transpose_mul, hxs.eq, hWs.eq]
    · simp only [IsSymm, transpose_add, transpose_mul, hxs.eq, hWs.eq, aux_sym_3988.eq, Matrix.mul_assoc]
  · rintro (i | i)
    · exact inv_pos.2 (aux_sym_6653 i)
    · exact aux_sym_6653 i

private lemma aux_lem_5461 (h1 : matrixCardDef_2) : auxDef_3717 := by
  intro g c hc R₀ hR hκ hcR
  obtain ⟨c₁, aux_sym_8407, hc₁, hS1⟩ := h1 (Fin g) c hc R₀ hR (by simpa using hκ) hcR
  refine ⟨(auxDef_12513 g c c₁)⁻¹, aux_sym_3620.aux_decl_526 (k := 1) hR (by rw [inv_inv, auxDef_12513]; have := aux_sym_3620.aux_sym_8093 1 hκ; have := aux_sym_3620.aux_le_lem_179 1 hcR; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373), inv_pos.2 (aux_le_lem_7481 hc hc₁).1, fun τ hτ => ?_⟩
  obtain ⟨⟨h_step_52148, -⟩, hd, h_step_1308, aux_sym_8976, aux_sym_8919⟩ := hτ
  have hy : aux_sym_7418 c (τ.map im) fun i => (τ i i).im :=
    ⟨h_step_52148.map _, fun i => hc.trans_le (hd i), fun i j => h_step_1308 i j, fun m => aux_sym_8976 m⟩
  have hW := (hS1 _ _ hy).2
  rw [aux_eq_lem_11466, aux_eq_lem_6053]
  exact of_matrix_lem_382 hc hc₁ (h_step_52148.map _) aux_sym_8919 hd hy hW

theorem aux_lem_20946 : auxDef_3717 :=
  aux_lem_5461 aux_lem_13454

end aux_sym_9078

