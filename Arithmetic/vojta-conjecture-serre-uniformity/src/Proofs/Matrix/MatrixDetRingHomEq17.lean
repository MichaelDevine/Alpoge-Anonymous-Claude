module
public import Proofs.Matrix.MatrixDetZmodLt
public import Proofs.Polynomial.PolyMatrixDetLt4
public import Proofs.Matrix.MatrixDetSubgroup5
public import Proofs.Topology.ComplexFilterEq3

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : matrixZmodDef_42 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : matrixZmodDef_42 p}

private lemma zmod_lem_11 (g : SL(2, ℤ)) (ψ : matrixZmodDef_42 p) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = ψ.det := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  rw [Matrix.det_mul, h, one_mul]

private lemma AuxNs5506.zmod_eq_lem_35 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.det = t)
    (g : SL(2, ℤ)) : finsetSumDef_80 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ = finsetSumDef_80 c ψ m₀ := by
  unfold finsetSumDef_80
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using h

private lemma complex_exp_eq_lem_29 (c : auxDef_10244 p) (ψ : matrixZmodDef_42 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    complexExpDef_6 c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-zmodFinsetSumDef 0 c ψ m₀) * complexExpDef_4 c ψ m₀ τ₁ τ₂ *
      Complex.exp (-zmodComplexLogDef_2 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (zmodComplexLogDef_2 0 c ψ τ₁)
  rw [complexExpDef_6, complexExpDef_4, Complex.exp_add, Complex.exp_neg]
  field_simp

private lemma AuxNs5506.aux_lem_32888 (H : AuxNs5506 t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) :
    complexDef_141 c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ auxDef_4210 c ψ m₀ N₀ *
      (complexExpDef_4 c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * complexDef_332 1 ψ τ₂ /
        ModularForm.discriminant τ₂) ^ N₀ / (ModularForm.discriminant τ₁ ^ 2) ^ N₀ /
        (aux_sym_10519 τ₁ - aux_sym_10519 τ₂) ^ finsetSumDef_80 c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀)) := by
  have hU := H.complex_exp_lem_7 ht hψ 0 τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hΔ₁ := ModularForm.discriminant_ne_zero τ₁
  have h_step_12010 := ModularForm.discriminant_ne_zero τ₂
  have hE : (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 :=
    zpow_ne_zero _ (div_ne_zero hΔ₁ (pow_ne_zero _ hT))
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) = E at hU hE ⊢
  have he := Complex.exp_ne_zero (zmodComplexLogDef_2 0 c ψ τ₁)
  have hP : (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) =
      ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0)) ^ N₀ := by
    split_ifs <;> simp [pow_mul]
  have h_step_43846 : Complex.exp (24 * zmodComplexLogDef_2 0 c ψ τ₁) = Complex.exp (zmodComplexLogDef_2 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hM : qParam p τ₁ ^ auxDef_4210 c ψ m₀ N₀ =
      qParam p τ₁ ^ (N₀ * (auxDef_4245 ψ + p)) / (qParam p τ₁ ^ zmodFinsetSumDef 0 c ψ m₀) ^ 24 := by
    have hn : (N₀ : ℤ) * ((auxDef_4245 ψ : ℤ) + p) = ((N₀ * (auxDef_4245 ψ + p) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [auxDef_4210, zpow_sub₀ hT, hn, zpow_natCast,
      show (24 : ℤ) * zmodFinsetSumDef 0 c ψ m₀ = zmodFinsetSumDef 0 c ψ m₀ * ((24 : ℕ) : ℤ) by
        push_cast
        ring,
      _root_.zpow_mul, zpow_natCast]
  have hn : qParam p τ₁ ^ (N₀ * (auxDef_4245 ψ + p)) =
      (complexDef_332 0 ψ τ₁ * ModularForm.discriminant τ₁) ^ N₀ * E /
        Complex.exp (zmodComplexLogDef_2 0 c ψ τ₁) ^ 24 := by
    rw [← hU, h_step_43846]
    field_simp
  have hA : qParam p τ₁ ^ zmodFinsetSumDef 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [complexDef_141, complex_exp_eq_lem_29, hP, hM, hn, _root_.zpow_neg, Complex.exp_neg]
  generalize (aux_sym_10519 τ₁ - aux_sym_10519 τ₂) ^ finsetSumDef_80 c ψ m₀ = J
  generalize qParam p τ₁ ^ zmodFinsetSumDef 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  have key : ModularForm.discriminant τ₁ ^ (N₀ * 2) * (ModularForm.discriminant τ₁)⁻¹ ^ N₀ =
      ModularForm.discriminant τ₁ ^ N₀ := by
    rw [pow_mul', ← mul_pow, sq, mul_assoc, mul_inv_cancel₀ hΔ₁, mul_one]
  field_simp
  linear_combination ((p : ℂ) ^ ((if ψ 1 0 = 0 then 12 else 0) * N₀) * complexExpDef_4 c ψ m₀ τ₁ τ₂ ^ 24 *
    complexDef_332 0 ψ τ₁ ^ N₀ * complexDef_332 1 ψ τ₂ ^ N₀ * (ModularForm.discriminant τ₂)⁻¹ ^ N₀ * K) * key

theorem AuxNs5506.zmod_lt_lem_7 (H : AuxNs5506 t N₀ m₀ c F) (ht : t ≠ 0)
    (hψ : ψ.det = t) (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      complexDef_141 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) =
        qParam p τ₁ ^ (auxDef_4210 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          auxDef_4210 c ψ m₀ N₀) * complexDef_141 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.zmod_lt_lem_2 hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := (zmod_lem_11 g ψ).trans hψ
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have h0 : c (g.1.map ((↑) : ℤ → ZMod p) * ψ) 0 0 = c ψ 0 0 := by
    simpa using (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 0 0
  rw [H.aux_lem_32888 ht hψ', H.aux_lem_32888 ht hψ, h0, hY τ₁ hτ₁,
    zmod_complex_eq_zero_of_det_lem (hψ ▸ ht) g τ₂, aux_eq_lem_5892, H.zmod_eq_lem_35 hψ g, ← mul_assoc,
    ← zpow_add₀ hT, sub_add_cancel]

end AuxNs3019
