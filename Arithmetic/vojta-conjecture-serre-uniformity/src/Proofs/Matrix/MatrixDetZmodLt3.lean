module

public import Proofs.Matrix.MatrixDetZmod10

@[expose] public section

namespace AuxNs3512.E
open AuxNs3019 hiding auxDef_10244 AuxNs5506 auxDef_3239 zmodComplexFinsetDef_3 zmodComplexLogDef zmodComplexLogDef_2 zmodFinsetSumDef complexExpDef_6 complexExpDef_4
  finsetSumDef_80 complexDef_141 auxDef_4210 auxDef_5660 zmodFinsetProdDef_2 zmodComplexSumDef_6 auxDef_5051 aux_sym_1679 AuxNs4997

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p}

theorem AuxNs5506.zmod_lt_lem_2 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t)
    (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      complexExpDef_4 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ τ₁ (g • τ₂) = complexExpDef_4 c ψ m₀ τ₁ τ₂ := by
  obtain ⟨h, -, h_step_25479, aux_sym_5417⟩ := H.zmod_complex_lt_lem
  have aux_sym_6395 : (g.1.map ((↑) : ℤ → ZMod p) * ψ).AuxStruct101 t := by
    refine hψ.left ?_
    have h1 : (g.1.map ((↑) : ℤ → ZMod p)).det = ((g.1.det : ℤ) : ZMod p) :=
      ((Int.castRingHom (ZMod p)).map_det g.1).symm
    rw [h1, g.2, Int.cast_one]; exact one_ne_zero
  obtain ⟨Y₁, h_step_1081⟩ := aux_sym_5417 ψ hψ τ₂
  obtain ⟨Y₂, h_step_2773⟩ := aux_sym_5417 _ aux_sym_6395 (g • τ₂)
  refine ⟨max Y₁ Y₂, fun τ₁ hτ₁ => ?_⟩
  rw [(h_step_2773 τ₁ (lt_of_le_of_lt (le_max_right _ _) hτ₁)).2,
    (h_step_1081 τ₁ (lt_of_le_of_lt (le_max_left _ _) hτ₁)).2]
  simp only [h_step_25479 ψ hψ g]

end AuxNs3512.E
