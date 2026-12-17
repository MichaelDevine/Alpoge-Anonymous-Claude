import Proofs.Scheme.SchemeDerivationMvpoly
import Proofs.MvPolynomial.MvpolyMatrixComplex93

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_2962
open Matrix Complex aux_sym_9078

variable {g r : ℕ}

theorem aux_lem_30589 (M : ℕ) (k : aux_sym_3063 g r M) : complexNormExpDef_11 M fun T => co M T k := by
  let a : Fin g → ℚ := fun j => -(((k.2 (.inr j) : ℕ) : ℚ) / M)
  let b : Fin g → ℚ := fun j => ((k.2 (.inl j) : ℕ) : ℚ) / M
  refine ⟨fun j => ((k.2 (.inr j) : ℕ) : ℤ), fun j => k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0,
    fun n => ex ((∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) : ℂ), fun j => ?_, fun n => ?_,
    fun T => tsum_congr fun n => ?_⟩
  · rcases k with ⟨_ | p, c⟩
    · exact Or.inl rfl
    · simp only [Option.elim]
      split_ifs <;> simp
  · dsimp only
    generalize (∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) = x
    rw [ex, Complex.norm_exp]
    simp
  · have key : ∀ u u' : Fin (g + r) → ℂ, u = u' → ∀ x y z : ℂ, x - y = z →
        ex (u ⬝ᵥ T *ᵥ u / 2 + x - y) = ex z * exp (2 * Real.pi * I * (u' ⬝ᵥ T *ᵥ u' / 2)) := by
      rintro u _ rfl x y _ rfl
      rw [ex, ex, ← Complex.exp_add]
      congr 1
      ring
    refine key _ _ (funext fun j => ?_) _ _ _ ?_
    · induction j using Fin.addCases with
      | left i => simp [aux_sym_10153, sub_eq_add_neg]
      | right j =>
        rcases k with ⟨_ | p, c⟩
        · simp [aux_sym_10153]
        · simp only [aux_sym_10153, Fin.addCases_right, Sum.elim_inr, Option.elim]
          split_ifs <;> simp
    · simp [a, b, dotProduct, Fin.sum_univ_add]

theorem aux_lem_10968 {c : ℝ} {T : aux_sym_3628 (g + r)} (h : auxDef_12497 c T) : AuxNs2769 c (1 + g * (1 + g) + g) T := by
  obtain ⟨h0, ⟨h1, h2, h3, h4, h5⟩, aux_sym_10106, h7⟩ := h
  have aux_sym_6713 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have g1 : (0 : ℝ) ≤ g * (1 + g) := by positivity
  have hV : ∀ a j, |(((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im) a j| ≤ 1 := fun a j => by
    simpa [aux_sym_4028] using aux_sym_10106 (.inr a) j
  have aux_sym_10448 : ∀ (x y : Fin g → ℝ) (B : ℝ), (∀ a, |x a| ≤ 1) → (∀ a, |y a| ≤ B) → |∑ a, x a * y a| ≤ g * B := by
    intro x y B hx hy
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => (abs_mul (x a) (y a)).le.trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hx a)).trans (hy a))
  have hz : ∀ a j, |(aux_sym_5578 T a j).re| ≤ 1 + g := fun a j => by
    have aux_sym_8407 : |(aux_sym_5578 T a j).re - ∑ b, (aux_sym_358 T a b).re * (((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im) b j| ≤ 1 :=
      aux_sym_10106 (.inl a) j
    have aux_sym_6691 := abs_le.1 (aux_sym_10448 _ _ 1 (fun b => (h5 a b).trans (by norm_num)) fun b => hV b j)
    rw [abs_le] at aux_sym_8407 ⊢
    constructor <;> linarith [aux_sym_8407.1, aux_sym_8407.2, aux_sym_6691.1, aux_sym_6691.2]
  refine ⟨h0.1, fun a b => ?_, h2, h3, h4, _, hV, fun a j => ?_⟩
  · induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b => exact (h5 a b).trans (by linarith)
      | right j => exact (hz a j).trans (by linarith)
    | right i =>
      induction b using Fin.addCases with
      | left b =>
        rw [h0.1.apply]
        exact (hz b i).trans (by linarith)
      | right j =>
        have e : (aux_sym_9323 T i j).re = (T (Fin.natAdd g i) (Fin.natAdd g j)).re +
            2⁻¹ * (∑ a, aux_sym_4028 T (.inr a) i * (aux_sym_5578 T a j).re + ∑ a, aux_sym_4028 T (.inr a) j * (aux_sym_5578 T a i).re) := by
          simp [aux_sym_9323, aux_sym_267, Matrix.mul_apply, toRows₂, mul_comm, mul_add]
        have aux_sym_8407 := abs_le.1 (h7 i j)
        have aux_sym_6691 := abs_le.1 (aux_sym_10448 _ _ _ (fun a => aux_sym_10106 (.inr a) i) fun a => hz a j)
        have aux_sym_5404 := abs_le.1 (aux_sym_10448 _ _ _ (fun a => aux_sym_10106 (.inr a) j) fun a => hz a i)
        rw [abs_le]
        constructor <;> linarith [aux_sym_8407.1, aux_sym_8407.2, aux_sym_6691.1, aux_sym_6691.2, aux_sym_5404.1, aux_sym_5404.2]
  · have := mul_nonsing_inv_cancel_left ((aux_sym_358 T).map im) ((aux_sym_5578 T).map im)
      ((isUnit_iff_isUnit_det _).1 h1.2.isUnit)
    exact (congrFun (congrFun this a) j).symm

theorem aux_lem_16880 (h0 : aux_sym_9078.AuxNs20.mvpolyComplexAnalyticDef_3) (hch : aux_sym_9078.AuxNs20.auxDef_11963) (ha : aux_sym_9078.AuxNs20.complexNormDef_34) : mvpolyComplexDistDef_5 := by
  intro g r M δ c ε ι L κ β _ _ _ _ hM hc hε
  obtain ⟨C, hC⟩ := of_complex_lem_773 h0 hch ha M hM δ ι L κ β (co M) (aux_lem_30589 M) hε hc
    (show (0 : ℝ) ≤ 1 + g * (1 + g) + g by positivity)
  refine ⟨C, fun X S v f R hX h1 h2 hS hA hcard => ?_⟩
  obtain ⟨p, hp, p', hp', hG⟩ := hC X S v f R hX h1 h2 (fun p hp => ⟨aux_lem_10968 (hS p hp).1, (hS p hp).2⟩) hA hcard
  obtain ⟨T, d, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩ := aux_lem_10816 hG (show 0 < c * c / (g + 1) by positivity)
  refine ⟨p, hp, p', hp', T, d, ⟨fun q => a1 q.1 q.2, fun t ht => ⟨(a7 t ht).1, (a7 t ht).1.submatrix _, ?_⟩⟩,
    a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, fun t ht => (a7 t ht).2.2⟩
  obtain ⟨-, aux_sym_6691, -, aux_sym_9087, -⟩ := (hS p hp).1.2.1
  refine aux_sym_9078.AuxNs20.complex_of_matrix_norm_lem (τ := aux_sym_358 p) (mul_pos hc hc) (fun m => le_trans ?_ (aux_sym_9087 m))
    ((a7 t ht).1.submatrix _) fun a b => (a7 t ht).2.1 _ _
  rw [mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (aux_sym_6691 a) (sq_nonneg _)) hc.le

end aux_sym_2832.aux_sym_2962
