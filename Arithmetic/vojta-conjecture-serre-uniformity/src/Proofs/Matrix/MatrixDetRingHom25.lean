module

public import Proofs.Matrix.MatrixDetZmodLt3
public import Proofs.PowerSeries.PowerSeriesMatrixDetEq2
public import Proofs.Matrix.MatrixDetSubgroup5
public import Proofs.Topology.ComplexFilterEq3

@[expose] public section

namespace AuxNs3512.E
open AuxNs3019 hiding auxDef_10244 AuxNs5506 auxDef_3239 zmodComplexFinsetDef_3 zmodComplexLogDef zmodComplexLogDef_2 zmodFinsetSumDef complexExpDef_6 complexExpDef_4
  finsetSumDef_80 complexDef_141 auxDef_4210 auxDef_5660 zmodFinsetProdDef_2 zmodComplexSumDef_6 auxDef_5051 aux_sym_1679 AuxNs4997

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p}

theorem AuxStruct7.AuxStruct101.aux_sym_120 (hψ : ψ.AuxStruct101 t) (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p) * ψ).AuxStruct101 t := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  exact hψ.left (h ▸ one_ne_zero)

private lemma AuxNs5506.zmod_eq_lem_35 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t)
    (g : SL(2, ℤ)) : finsetSumDef_80 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ = finsetSumDef_80 c ψ m₀ := by
  unfold finsetSumDef_80
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using h

private lemma complex_exp_eq_lem_29 (c : auxDef_10244 p) (ψ : AuxStruct7 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    complexExpDef_6 c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-zmodFinsetSumDef 0 c ψ m₀) * complexExpDef_4 c ψ m₀ τ₁ τ₂ *
      Complex.exp (-zmodComplexLogDef_2 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (zmodComplexLogDef_2 0 c ψ τ₁)
  rw [complexExpDef_6, complexExpDef_4, Complex.exp_add, Complex.exp_neg]
  field_simp

theorem AuxNs5506.aux_lem_32888 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) (τ₁ τ₂ : ℍ) :
    complexDef_141 c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ auxDef_4210 c ψ m₀ N₀ *
      (complexExpDef_4 c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (12 * aux_sym_2745 0 c ψ none) * complexDef_146 1 c ψ N₀ τ₂) *
        ((p : ℂ) ^ (12 * ext 0 ψ N₀ none) * zmodComplexOptionDef (ext 0 ψ N₀) τ₁) / (aux_sym_10519 τ₁ - aux_sym_10519 τ₂) ^ finsetSumDef_80 c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ c ψ 0 0) := by
  have hU := H.complex_exp_lem_7 hψ τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hE := zpow_ne_zero (c ψ 0 0) (div_ne_zero (ModularForm.discriminant_ne_zero τ₁) (pow_ne_zero p hT))
  have he := Complex.exp_ne_zero (zmodComplexLogDef_2 0 c ψ τ₁)
  have h_step_43846 : Complex.exp (24 * zmodComplexLogDef_2 0 c ψ τ₁) = Complex.exp (zmodComplexLogDef_2 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hA : qParam p τ₁ ^ zmodFinsetSumDef 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [complexDef_141, complex_exp_eq_lem_29, auxDef_4210, zpow_sub₀ hT, mul_comm (24 : ℤ), _root_.zpow_mul, zpow_ofNat,
    _root_.zpow_neg, Complex.exp_neg, complexDef_146, eq_of_zmod_option_lem_3, ← (div_eq_iff hE).2 hU, h_step_43846]
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ c ψ 0 0 = E at hE ⊢
  generalize (aux_sym_10519 τ₁ - aux_sym_10519 τ₂) ^ finsetSumDef_80 c ψ m₀ = J
  generalize qParam p τ₁ ^ zmodFinsetSumDef 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  field_simp

theorem AuxNs5506.zmod_lt_lem_7 (H : AuxNs5506 t N₀ m₀ c F) (_ht : t ≠ 0)
    (hψ : ψ.AuxStruct101 t) (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      complexDef_141 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) =
        qParam p τ₁ ^ (auxDef_4210 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          auxDef_4210 c ψ m₀ N₀) * complexDef_141 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.zmod_lt_lem_2 hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).AuxStruct101 t := hψ.aux_sym_120 g
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have h0 : c (g.1.map ((↑) : ℤ → ZMod p) * ψ) 0 0 = c ψ 0 0 := by
    simpa using (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 0 0
  rw [H.aux_lem_32888 hψ', H.aux_lem_32888 hψ, h0, hY τ₁ hτ₁,
    H.zmod_complex_lem_15 hψ g τ₂, aux_eq_lem_1455 (g := g.1.map ((↑) : ℤ → ZMod p)) (by simp [AuxNs3512.H.aux_sym_615]), aux_eq_lem_5892, H.zmod_eq_lem_35 hψ g, ← mul_assoc (qParam p τ₁ ^ (_ : ℤ)),
    ← zpow_add₀ hT, sub_add_cancel]

end AuxNs3512.E
