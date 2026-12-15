import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494
import Proofs.TensorLiouville.MatrixLinearNs2372MatrixLinearLe
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex

variable {g : ℕ}

private lemma combinatorics_graph_eq_lem_4322 (τ : ArtinGaloisNs1088 g) :
    matrixMatrixDef_250 τ = fromBlocks (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) (-(τ.map re * (τ.map im)⁻¹))
      (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re) := by
  simp only [matrixMatrixDef_250, artinGaloisDef_132, J, fromBlocks_multiply, fromBlocks_neg]
  congr 1 <;> noncomm_ring

private lemma combinatorics_graph_eq_lem_2220 (τ : ArtinGaloisNs1088 g) :
    artinGaloisDef_132 τ + witt_subspace_exists_lem_2 (τ.map im) = fromBlocks (τ.map re * (τ.map im)⁻¹)
      (-(τ.map re * (τ.map im)⁻¹ * τ.map re)) (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) := by
  simp only [artinGaloisDef_132, witt_subspace_exists_lem_2, fromBlocks_add, add_zero]
  congr 1
  abel

private lemma abs_le_of_matrix_lem_14 {A B : Matrix (Fin g) (Fin g) ℝ} {i j : Fin g} {α β : ℝ}
    (hA : ∀ k, |A i k| ≤ α) (hB : ∀ k, |B k j| ≤ β) : |(A * B) i j| ≤ g * (α * β) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin g, α * β := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul (hA k) (hB k) (abs_nonneg _) ((abs_nonneg _).trans (hA k))
    _ = g * (α * β) := by simp

private lemma combinatorics_graph_eq_of_matrix_lem_14 {S : Matrix (Fin g) (Fin g) ℝ} (hS : S.IsSymm)
    (u v : Fin g → ℝ) : u ⬝ᵥ S *ᵥ v = (S *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq]

private lemma combinatorics_graph_eq_of_matrix_lem_56 {x y W : Matrix (Fin g) (Fin g) ℝ} (hx : x.IsSymm) (hW : W.IsSymm)
    (a b : Fin g → ℝ) :
    Sum.elim a b ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ Sum.elim a b =
      (a - x *ᵥ b) ⬝ᵥ W *ᵥ (a - x *ᵥ b) + b ⬝ᵥ y *ᵥ b := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  have h1 : a ⬝ᵥ W *ᵥ (x *ᵥ b) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := by
    rw [combinatorics_graph_eq_of_matrix_lem_14 hW, dotProduct_comm]
  have h2 : b ⬝ᵥ x *ᵥ (W *ᵥ a) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := combinatorics_graph_eq_of_matrix_lem_14 hx _ _
  have h3 : b ⬝ᵥ x *ᵥ (W *ᵥ (x *ᵥ b)) = (x *ᵥ b) ⬝ᵥ W *ᵥ (x *ᵥ b) :=
    combinatorics_graph_eq_of_matrix_lem_14 hx _ _
  simp only [add_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_sub, dotProduct_add, dotProduct_neg,
    sub_dotProduct, dotProduct_sub]
  rw [h1, h2, h3]
  ring

private def IsCombinatoricsGraphLePred78 (g : ℕ) (c c₁ : ℝ) : ℝ :=
  (c₁⁻¹ + g * c₁⁻¹ + g * c₁⁻¹ * c⁻¹ ^ 2 + c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) +
    (c₁⁻¹ * c⁻¹ + g * c₁⁻¹ * c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹) + 2 * c₁⁻¹ + (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹

private lemma combinatorics_graph_le_lem_2186 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) :
    0 < IsCombinatoricsGraphLePred78 g c c₁ ∧ c₁⁻¹ ≤ IsCombinatoricsGraphLePred78 g c c₁ ∧ g * c₁⁻¹ ≤ IsCombinatoricsGraphLePred78 g c c₁ ∧
      g * c₁⁻¹ * c⁻¹ ^ 2 ≤ IsCombinatoricsGraphLePred78 g c c₁ ∧ c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 ≤ IsCombinatoricsGraphLePred78 g c c₁ ∧
      c₁⁻¹ * c⁻¹ ≤ IsCombinatoricsGraphLePred78 g c c₁ ∧ g * c₁⁻¹ * c⁻¹ ≤ IsCombinatoricsGraphLePred78 g c c₁ ∧
      g ^ 2 * c₁⁻¹ * c⁻¹ ≤ IsCombinatoricsGraphLePred78 g c c₁ ∧ 2 * c₁⁻¹ ≤ IsCombinatoricsGraphLePred78 g c c₁ ∧
      (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ ≤ IsCombinatoricsGraphLePred78 g c c₁ := by
  have hu := inv_pos.2 hc₁
  have core_arithmetic_eq_lem_15176 := inv_pos.2 hc
  have t0 : 0 ≤ (g : ℝ) * c₁⁻¹ := by positivity
  have t1 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have t2 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have matrix_linear_le_lem_2088 : 0 ≤ c₁⁻¹ * c⁻¹ := by positivity
  have matrix_linear_lt_lem_352 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  have matrix_linear_eq_lem_12402 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
  have matrix_linear_prop_lem_1706 : 0 ≤ ((g : ℝ) ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ := by positivity
  unfold IsCombinatoricsGraphLePred78
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma abs_le_of_matrix_lem_10 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (h_abs_le_hyp_158 : ∀ i j, c * |y i j| ≤ d i) (h_abs_le_hyp_194 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) :
    (∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹) ∧ (∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹) ∧
      (∀ i j, |y i j| ≤ c⁻¹ * d i) ∧ (∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹))) ∧
      (∀ i j, |(W * x) i j| ≤ g * (c₁⁻¹ * (d i)⁻¹ * (1 / 2))) ∧
      ∀ i j, |(x * W * x) i j| ≤ g * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) := by
  have h_abs_le_hyp_28 : ∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹ := fun i k => by
    calc |W i k| = c₁⁻¹ * (c₁ * |W i k|) := by rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      _ ≤ c₁⁻¹ * (d i)⁻¹ := mul_le_mul_of_nonneg_left (h_abs_le_hyp_194 i k) (inv_pos.2 hc₁).le
  have h_abs_le_hyp_68 : ∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹ := fun k l =>
    (h_abs_le_hyp_28 k l).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd k)) (inv_pos.2 hc₁).le)
  have hxW : ∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹)) := fun i j =>
    abs_le_of_matrix_lem_14 (fun k => hx i k) (fun k => h_abs_le_hyp_68 k j)
  refine ⟨h_abs_le_hyp_28, h_abs_le_hyp_68, fun i j => ?_, hxW, fun i j => abs_le_of_matrix_lem_14 (fun k => h_abs_le_hyp_28 i k)
    (fun k => hx k j), fun i j => abs_le_of_matrix_lem_14 (fun k => hxW i k) (fun k => hx k j)⟩
  calc |y i j| = c⁻¹ * (c * |y i j|) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * d i := mul_le_mul_of_nonneg_left (h_abs_le_hyp_158 i j) (inv_pos.2 hc).le

private lemma combinatorics_graph_le_lem_6 {R X K w : ℝ} (hR : 0 < R) (hw : 0 ≤ w) (h : X ≤ K * w)
    (hK : K ≤ R) : R⁻¹ * X ≤ w := by
  calc R⁻¹ * X ≤ R⁻¹ * (K * w) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hR.le)
    _ = (R⁻¹ * K) * w := by ring
    _ ≤ 1 * w := mul_le_mul_of_nonneg_right (by rw [inv_mul_le_iff₀ hR, mul_one]; exact hK) hw
    _ = w := one_mul w

private lemma abs_le_of_matrix_lem_48 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (h_abs_le_hyp_158 : ∀ i j, c * |y i j| ≤ d i) (h_abs_le_hyp_194 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (IsCombinatoricsGraphLePred78 g c c₁)⁻¹ * |fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) p q| ≤
      Sum.elim (fun i => (d i)⁻¹) d p := by
  obtain ⟨h_step_hyp_14068, -, h_le_hyp_668, h_le_hyp_13582, h_step_hyp_53540, -⟩ := combinatorics_graph_le_lem_2186 (g := g) hc hc₁
  obtain ⟨h_abs_le_hyp_28, -, h_step_hyp_32328, hxW, hWx, h_step_hyp_14408⟩ := abs_le_of_matrix_lem_10 hc hc₁ hx hd h_abs_le_hyp_158 h_abs_le_hyp_194
  have core_arithmetic_exists_lem_828 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have h_eq_hyp_6104 : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have hu := inv_pos.2 hc₁
  have core_arithmetic_eq_lem_15176 := inv_pos.2 hc
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply, Matrix.add_apply, abs_neg]
  · exact combinatorics_graph_le_lem_6 h_step_hyp_14068 (inv_pos.2 (core_arithmetic_exists_lem_828 i)).le (h_abs_le_hyp_28 i j) (combinatorics_graph_le_lem_2186 hc hc₁).2.1
  · refine combinatorics_graph_le_lem_6 h_step_hyp_14068 (inv_pos.2 (core_arithmetic_exists_lem_828 i)).le ((hWx i j).trans ?_) h_le_hyp_668
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * (d i)⁻¹ := by have := core_arithmetic_exists_lem_828 i; positivity
    have h' : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    linarith
  · refine combinatorics_graph_le_lem_6 h_step_hyp_14068 (core_arithmetic_exists_lem_828 i).le ((hxW i j).trans ?_) h_le_hyp_13582
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (h_eq_hyp_6104 i) h
    have h' : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith
  · refine combinatorics_graph_le_lem_6 h_step_hyp_14068 (core_arithmetic_exists_lem_828 i).le ((abs_add_le _ _).trans ?_) h_step_hyp_53540
    have h : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (h_eq_hyp_6104 i) h
    have h' : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    have h3 : (c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) * d i = c⁻¹ * d i + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith [h_step_hyp_32328 i j, h_step_hyp_14408 i j]

private lemma abs_le_of_matrix_lem_32 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (h_abs_le_hyp_158 : ∀ i j, c * |y i j| ≤ d i) (h_abs_le_hyp_194 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (IsCombinatoricsGraphLePred78 g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨h_step_hyp_14068, -, -, -, -, h_step_hyp_51218, h_eq_hyp_5282, h_step_hyp_52822, -⟩ := combinatorics_graph_le_lem_2186 (g := g) hc hc₁
  obtain ⟨-, h_abs_le_hyp_68, -, hxW, hWx, h_step_hyp_14408⟩ := abs_le_of_matrix_lem_10 hc hc₁ hx hd h_abs_le_hyp_158 h_abs_le_hyp_194
  have key : ∀ X, X ≤ IsCombinatoricsGraphLePred78 g c c₁ → (IsCombinatoricsGraphLePred78 g c c₁)⁻¹ * X ≤ 1 := fun X h => by
    rw [inv_mul_le_iff₀ h_step_hyp_14068, mul_one]; exact h
  have hu := inv_pos.2 hc₁
  have core_arithmetic_eq_lem_15176 := inv_pos.2 hc
  have h0 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.neg_apply, abs_neg]
  · have h : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((hxW i j).trans (by linarith))
  · have h1 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((h_step_hyp_14408 i j).trans (by linarith))
  · exact key _ ((h_abs_le_hyp_68 i j).trans h_step_hyp_51218)
  · have core_arithmetic_exists_lem_828 : 0 < d i := hc.trans_le (hd i)
    have h1 := mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd i)) (by positivity : (0 : ℝ) ≤ g * c₁⁻¹)
    have h : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    exact key _ ((hWx i j).trans (by linarith))

private lemma sum_le_of_matrix_abs_lem_10 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hWs : W.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2)
    (hd : ∀ i, c ≤ d i) (h_step_hyp_37282 : ∀ m : Fin g → ℝ, c * ∑ i, d i * m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m)
    (h_coeff_deg_lt_hyp : ∀ m : Fin g → ℝ, c₁ * ∑ i, (d i)⁻¹ * m i ^ 2 ≤ m ⬝ᵥ W *ᵥ m) (m : Fin g ⊕ Fin g → ℝ) :
    (IsCombinatoricsGraphLePred78 g c c₁)⁻¹ * ∑ p, Sum.elim (fun i => (d i)⁻¹) d p * m p ^ 2 ≤
      m ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ m := by
  obtain ⟨h_step_hyp_14068, -, -, -, -, -, -, -, h_le_hyp_15456, h_step_hyp_15210⟩ := combinatorics_graph_le_lem_2186 (g := g) hc hc₁
  obtain ⟨a, b, rfl⟩ : ∃ a b, m = Sum.elim a b := ⟨m ∘ Sum.inl, m ∘ Sum.inr, by ext (i | i) <;> rfl⟩
  rw [combinatorics_graph_eq_of_matrix_lem_56 hxs hWs, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have abs_sum_le_lem_246 := inv_pos.2 hc
  have core_arithmetic_exists_lem_828 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have h_step_hyp_42908 : ∀ i, (d i)⁻¹ ≤ c⁻¹ := fun i => inv_anti₀ hc (hd i)
  have h_eq_hyp_6104 : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have h_eq_hyp_1750 := h_coeff_deg_lt_hyp (a - x *ᵥ b)
  have hyb := h_step_hyp_37282 b
  generalize he : a - x *ᵥ b = e at h_eq_hyp_1750 ⊢
  generalize h_sum_hyp_216 : ∑ i, (d i)⁻¹ * e i ^ 2 = IsMatrixExistsPred86 at h_eq_hyp_1750
  generalize h_nat_deg_hyp_62 : ∑ i, d i * b i ^ 2 = MatrixLinearNs1520 at hyb ⊢
  have h_le_hyp_1050 : 0 ≤ IsMatrixExistsPred86 := h_sum_hyp_216 ▸ Finset.sum_nonneg fun i _ => mul_nonneg (inv_pos.2 (core_arithmetic_exists_lem_828 i)).le (sq_nonneg _)
  have h_le_hyp_11150 : 0 ≤ MatrixLinearNs1520 := h_nat_deg_hyp_62 ▸ Finset.sum_nonneg fun i _ => mul_nonneg (core_arithmetic_exists_lem_828 i).le (sq_nonneg _)
  have h_ne_zero_hyp_1932 : ∑ k, b k ^ 2 ≤ c⁻¹ * MatrixLinearNs1520 := by
    rw [← h_nat_deg_hyp_62, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := mul_le_mul_of_nonneg_right (h_eq_hyp_6104 k) (sq_nonneg (b k))
    have h' : c⁻¹ * d k * b k ^ 2 = c⁻¹ * (d k * b k ^ 2) := by ring
    linarith
  have hxb : ∀ i, (x *ᵥ b) i ^ 2 ≤ g / 4 * (c⁻¹ * MatrixLinearNs1520) := fun i => by
    have hx2 : ∑ k, x i k ^ 2 ≤ g / 4 := by
      calc ∑ k, x i k ^ 2 ≤ ∑ _k : Fin g, (1 / 4 : ℝ) := Finset.sum_le_sum fun k _ => by
            rw [← sq_abs]; nlinarith [hx i k, abs_nonneg (x i k)]
        _ = g / 4 := by simp; ring
    calc (x *ᵥ b) i ^ 2 = (∑ k, x i k * b k) ^ 2 := rfl
      _ ≤ (∑ k, x i k ^ 2) * ∑ k, b k ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ g / 4 * (c⁻¹ * MatrixLinearNs1520) :=
        mul_le_mul hx2 h_ne_zero_hyp_1932 (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
  have h_sum_hyp_320 : ∑ i, (d i)⁻¹ * a i ^ 2 ≤ 2 * IsMatrixExistsPred86 + g ^ 2 * c⁻¹ ^ 2 / 2 * MatrixLinearNs1520 := by
    calc ∑ i, (d i)⁻¹ * a i ^ 2 ≤ ∑ i, (2 * ((d i)⁻¹ * e i ^ 2) + g * c⁻¹ ^ 2 / 2 * MatrixLinearNs1520) :=
          Finset.sum_le_sum fun i _ => by
            have hae : a i = e i + (x *ᵥ b) i := by rw [← he]; simp
            have hdi := inv_pos.2 (core_arithmetic_exists_lem_828 i)
            have h1 : a i ^ 2 ≤ 2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2 := by
              rw [hae]; nlinarith [sq_nonneg (e i - (x *ᵥ b) i)]
            have h2 : (d i)⁻¹ * (x *ᵥ b) i ^ 2 ≤ c⁻¹ * (g / 4 * (c⁻¹ * MatrixLinearNs1520)) :=
              mul_le_mul (h_step_hyp_42908 i) (hxb i) (sq_nonneg _) abs_sum_le_lem_246.le
            have h3 := mul_le_mul_of_nonneg_left h1 hdi.le
            have h4 : (d i)⁻¹ * (2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2) =
                2 * ((d i)⁻¹ * e i ^ 2) + 2 * ((d i)⁻¹ * (x *ᵥ b) i ^ 2) := by ring
            have h5 : c⁻¹ * (g / 4 * (c⁻¹ * MatrixLinearNs1520)) = 1 / 2 * (g * c⁻¹ ^ 2 / 2 * MatrixLinearNs1520) := by ring
            linarith
      _ = 2 * IsMatrixExistsPred86 + g * (g * c⁻¹ ^ 2 / 2 * MatrixLinearNs1520) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, h_sum_hyp_216, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * IsMatrixExistsPred86 + g ^ 2 * c⁻¹ ^ 2 / 2 * MatrixLinearNs1520 := by ring
  have hR1 : (IsCombinatoricsGraphLePred78 g c c₁)⁻¹ * 2 ≤ c₁ := by
    calc (IsCombinatoricsGraphLePred78 g c c₁)⁻¹ * 2 = c₁ * ((IsCombinatoricsGraphLePred78 g c c₁)⁻¹ * (2 * c₁⁻¹)) := by
          field_simp
      _ ≤ c₁ * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ h_step_hyp_14068, mul_one]; exact h_le_hyp_15456) hc₁.le
      _ = c₁ := mul_one c₁
  have h_le_hyp_668 : (IsCombinatoricsGraphLePred78 g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) ≤ c := by
    calc (IsCombinatoricsGraphLePred78 g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) =
          c * ((IsCombinatoricsGraphLePred78 g c c₁)⁻¹ * ((g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹)) := by
          field_simp
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ h_step_hyp_14068, mul_one]; exact h_step_hyp_15210) hc.le
      _ = c := mul_one c
  have hr : 0 ≤ (IsCombinatoricsGraphLePred78 g c c₁)⁻¹ := inv_nonneg.2 h_step_hyp_14068.le
  generalize (IsCombinatoricsGraphLePred78 g c c₁)⁻¹ = r at hR1 h_le_hyp_668 hr ⊢
  calc r * (∑ i, (d i)⁻¹ * a i ^ 2 + MatrixLinearNs1520) ≤ r * (2 * IsMatrixExistsPred86 + g ^ 2 * c⁻¹ ^ 2 / 2 * MatrixLinearNs1520 + MatrixLinearNs1520) :=
        mul_le_mul_of_nonneg_left (add_le_add h_sum_hyp_320 le_rfl) hr
    _ = r * 2 * IsMatrixExistsPred86 + r * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * MatrixLinearNs1520 := by ring
    _ ≤ c₁ * IsMatrixExistsPred86 + c * MatrixLinearNs1520 :=
        add_le_add (mul_le_mul_of_nonneg_right hR1 h_le_hyp_1050) (mul_le_mul_of_nonneg_right h_le_hyp_668 h_le_hyp_11150)
    _ ≤ e ⬝ᵥ W *ᵥ e + b ⬝ᵥ y *ᵥ b := add_le_add h_eq_hyp_1750 hyb

private lemma abs_le_of_matrix_lem_46 {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hy : ConvexMeasureNs1494 c y d) (hW : ConvexMeasureNs1494 c₁ W fun i => (d i)⁻¹) :
    ConvexMeasureNs1494 (IsCombinatoricsGraphLePred78 g c c₁)⁻¹ (fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x))
             (Sum.elim (fun i => (d i)⁻¹) d) ∧
      ∀ p q, (IsCombinatoricsGraphLePred78 g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨core_arithmetic_eq_lem_9086, -, h_abs_le_hyp_158, h_step_hyp_37282⟩ := hy
  obtain ⟨hWs, -, h_abs_le_hyp_194, h_coeff_deg_lt_hyp⟩ := hW
  have core_arithmetic_exists_lem_828 : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  refine ⟨⟨?_, ?_, abs_le_of_matrix_lem_48 hc hc₁ hx hd h_abs_le_hyp_158 h_abs_le_hyp_194,
    sum_le_of_matrix_abs_lem_10 hc hc₁ hxs hWs hx hd h_step_hyp_37282 h_coeff_deg_lt_hyp⟩, abs_le_of_matrix_lem_32 hc hc₁ hx hd h_abs_le_hyp_158 h_abs_le_hyp_194⟩
  · refine IsSymm.fromBlocks hWs ?_ ?_
    · rw [transpose_neg, transpose_mul, hxs.eq, hWs.eq]
    · simp only [IsSymm, transpose_add, transpose_mul, hxs.eq, hWs.eq, core_arithmetic_eq_lem_9086.eq, Matrix.mul_assoc]
  · rintro (i | i)
    · exact inv_pos.2 (core_arithmetic_exists_lem_828 i)
    · exact core_arithmetic_exists_lem_828 i

private lemma combinatorics_graph_eq_lem_918 (h1 : MatrixCardStruct6) : IsAbsExistsPred98 := by
  intro g c hc R₀ hR hκ hcR
  obtain ⟨c₁, mvpoly_poly_eq_lem_1986, hc₁, hS1⟩ := h1 (Fin g) c hc R₀ hR (by simpa using hκ) hcR
  refine ⟨(IsCombinatoricsGraphLePred78 g c c₁)⁻¹, CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 1) hR (by rw [inv_inv, IsCombinatoricsGraphLePred78]; have := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hκ; have := CoreArithmeticNs1418.core_arithmetic_le_lem_154 1 hcR; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14), inv_pos.2 (combinatorics_graph_le_lem_2186 hc hc₁).1, fun τ hτ => ?_⟩
  obtain ⟨⟨h_mem_hyp_4058, -⟩, hd, h_step_hyp_1538, polynomial_rings_le_of_mvpoly_poly_lem_152, core_arithmetic_eq_of_has_deriv_lem_2⟩ := hτ
  have hy : ConvexMeasureNs1494 c (τ.map im) fun i => (τ i i).im :=
    ⟨h_mem_hyp_4058.map _, fun i => hc.trans_le (hd i), fun i j => h_step_hyp_1538 i j, fun m => polynomial_rings_le_of_mvpoly_poly_lem_152 m⟩
  have hW := (hS1 _ _ hy).2
  rw [combinatorics_graph_eq_lem_4322, combinatorics_graph_eq_lem_2220]
  exact abs_le_of_matrix_lem_46 hc hc₁ (h_mem_hyp_4058.map _) core_arithmetic_eq_of_has_deriv_lem_2 hd hy hW

theorem combinatorics_graph_eq_lem_3918 : IsAbsExistsPred98 :=
  combinatorics_graph_eq_lem_918 tensor_liouville_eq_lem_382

end MatrixLinearNs2372

