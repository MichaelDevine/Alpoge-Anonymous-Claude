module
public import Proofs.Matrix.MatrixDetRingHomEq19
public import Proofs.Matrix.MatrixDetZmodLe8
public import Proofs.Matrix.MatrixDetZmodEq16
public import Proofs.Matrix.MatrixDetSubmoduleLe9

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

theorem aux_lem_16762 (hF : matrixZmodPrimeDef_12) (aux_sym_5952 : complexDef_569) (hO : complexDef_539) (hSt : cardDef_88)
    (hI : complexDistExpDef) (hL : matrixZmodPrimeDef_15)
    (hH : complexLogSumDef_2) (hD : expLogFinsetDef_3) (hS : normLogDef_3) : zmodPrimeDef_22 := by
  intro p _ t N₀ m₀ c F hp ht H
  obtain ⟨A, r, b, β, n, m, R, h⟩ := H.aux_exists_lem_550 hF hp ht
  exact ⟨N₀ / 50000, A, r, b, β, n, m, R,
    { pos := h.pos
      pole := h.pole
      expansion := h.expansion
      fld_647 := h.fld_647
      level := h.level
      tensor := h.tensor
      twist := h.twist
      aux_sym_7223 := h.aux_sym_7223
      aux_sym_554 := h.aux_sym_554
      order := fun ψ τ₁ τ₂ s hψ hs => h.order ψ τ₁ τ₂ s hψ hs
      ne_zero := fun ψ τ₁ τ₂ hψ hX => h.aux_sym_356 hF aux_sym_5952 hO hSt H ht ψ τ₁ τ₂ hψ hX
      size := fun ψ τ₁ τ₂ hψ => h.size aux_sym_5952 hI hL hH hD hS H hp ht ψ τ₁ τ₂ hψ }⟩

end AuxNs3019
