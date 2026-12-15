module
public import Proofs.MatrixLinear.CorollariesZmodLtDet
public import Proofs.MatrixLinear.CorollariesNormNeZeroPart2
public import Proofs.MatrixLinear.CorollariesDiscrEq40
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticMemPart5

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : primeDef_196 p}
  {F : matrixZmodDef_32 p → matrixZmodDef_32 p → ℍ → ℂ} {ψ : matrixZmodDef_32 p}

private lemma det_zmod_eq_lem_2 (g : SL(2, ℤ)) (ψ : matrixZmodDef_32 p) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = ψ.det := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  rw [Matrix.det_mul, h, one_mul]

private lemma CoreArithmeticNs3226.zmod_eq_of_det_lem (H : CoreArithmeticNs3226 t N₀ m₀ c F) (hψ : ψ.det = t)
    (g : SL(2, ℤ)) : sumDef_356 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ = sumDef_356 c ψ m₀ := by
  unfold sumDef_356
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using h

private lemma matrix_linear_eq_lem_10016 (c : primeDef_196 p) (ψ : matrixZmodDef_32 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    combinatoricsGraphDef_172 c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-sumZmodDef 0 c ψ m₀) * combinatoricsGraphDef_58 c ψ m₀ τ₁ τ₂ *
      Complex.exp (-sumZmodDef_18 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (sumZmodDef_18 0 c ψ τ₁)
  rw [combinatoricsGraphDef_172, combinatoricsGraphDef_58, Complex.exp_add, Complex.exp_neg]
  field_simp

private lemma CoreArithmeticNs3226.core_arithmetic_eq_lem_25356 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) :
    discrDef_4 c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ combinatoricsGraphDef_222 c ψ m₀ N₀ *
      (combinatoricsGraphDef_58 c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * discrDef_8 1 ψ τ₂ /
        ModularForm.discriminant τ₂) ^ N₀ / (ModularForm.discriminant τ₁ ^ 2) ^ N₀ /
        (discrMatrixDef τ₁ - discrMatrixDef τ₂) ^ sumDef_356 c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀)) := by
  have hU := H.discr_eq_of_det_lem ht hψ 0 τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hΔ₁ := ModularForm.discriminant_ne_zero τ₁
  have h_ne_zero_hyp_408 := ModularForm.discriminant_ne_zero τ₂
  have hE : (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 :=
    zpow_ne_zero _ (div_ne_zero hΔ₁ (pow_ne_zero _ hT))
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) = E at hU hE ⊢
  have he := Complex.exp_ne_zero (sumZmodDef_18 0 c ψ τ₁)
  have hP : (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) =
      ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0)) ^ N₀ := by
    split_ifs <;> simp [pow_mul]
  have h_le_hyp_12202 : Complex.exp (24 * sumZmodDef_18 0 c ψ τ₁) = Complex.exp (sumZmodDef_18 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hM : qParam p τ₁ ^ combinatoricsGraphDef_222 c ψ m₀ N₀ =
      qParam p τ₁ ^ (N₀ * (combinatoricsGraphDef_224 ψ + p)) / (qParam p τ₁ ^ sumZmodDef 0 c ψ m₀) ^ 24 := by
    have hn : (N₀ : ℤ) * ((combinatoricsGraphDef_224 ψ : ℤ) + p) = ((N₀ * (combinatoricsGraphDef_224 ψ + p) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [combinatoricsGraphDef_222, zpow_sub₀ hT, hn, zpow_natCast,
      show (24 : ℤ) * sumZmodDef 0 c ψ m₀ = sumZmodDef 0 c ψ m₀ * ((24 : ℕ) : ℤ) by
        push_cast
        ring,
      _root_.zpow_mul, zpow_natCast]
  have hn : qParam p τ₁ ^ (N₀ * (combinatoricsGraphDef_224 ψ + p)) =
      (discrDef_8 0 ψ τ₁ * ModularForm.discriminant τ₁) ^ N₀ * E /
        Complex.exp (sumZmodDef_18 0 c ψ τ₁) ^ 24 := by
    rw [← hU, h_le_hyp_12202]
    field_simp
  have hA : qParam p τ₁ ^ sumZmodDef 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [discrDef_4, matrix_linear_eq_lem_10016, hP, hM, hn, _root_.zpow_neg, Complex.exp_neg]
  generalize (discrMatrixDef τ₁ - discrMatrixDef τ₂) ^ sumDef_356 c ψ m₀ = J
  generalize qParam p τ₁ ^ sumZmodDef 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  have key : ModularForm.discriminant τ₁ ^ (N₀ * 2) * (ModularForm.discriminant τ₁)⁻¹ ^ N₀ =
      ModularForm.discriminant τ₁ ^ N₀ := by
    rw [pow_mul', ← mul_pow, sq, mul_assoc, mul_inv_cancel₀ hΔ₁, mul_one]
  field_simp
  linear_combination ((p : ℂ) ^ ((if ψ 1 0 = 0 then 12 else 0) * N₀) * combinatoricsGraphDef_58 c ψ m₀ τ₁ τ₂ ^ 24 *
    discrDef_8 0 ψ τ₁ ^ N₀ * discrDef_8 1 ψ τ₂ ^ N₀ * (ModularForm.discriminant τ₂)⁻¹ ^ N₀ * K) * key

theorem CoreArithmeticNs3226.zmod_lt_of_det_lem_4 (H : CoreArithmeticNs3226 t N₀ m₀ c F) (ht : t ≠ 0)
    (hψ : ψ.det = t) (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      discrDef_4 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) =
        qParam p τ₁ ^ (combinatoricsGraphDef_222 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          combinatoricsGraphDef_222 c ψ m₀ N₀) * discrDef_4 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.zmod_lt_of_det_lem hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := (det_zmod_eq_lem_2 g ψ).trans hψ
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have h0 : c (g.1.map ((↑) : ℤ → ZMod p) * ψ) 0 0 = c ψ 0 0 := by
    simpa using (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 0 0
  rw [H.core_arithmetic_eq_lem_25356 ht hψ', H.core_arithmetic_eq_lem_25356 ht hψ, h0, hY τ₁ hτ₁,
    discr_zmod_eq_zero_of_det_lem (hψ ▸ ht) g τ₂, core_arithmetic_mem_lem_484, H.zmod_eq_of_det_lem hψ g, ← mul_assoc,
    ← zpow_add₀ hT, sub_add_cancel]

end Corollaries
