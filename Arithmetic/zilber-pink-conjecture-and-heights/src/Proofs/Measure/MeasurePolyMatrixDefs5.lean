module

public import Proofs.Measure.MeasureIntegralPoly7

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

structure AuxStruct29 (M : aux_sym_3844.{0} K) (k : ℕ) where
  g : Fin k → Matrix (Fin 2) (Fin 2) K
  det : ∀ v, (g v).det ≠ 0
  aux_sym_6434 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0
  z : Fin k → M.F
  R : Fin k → ℕ
  int : ∀ v, AuxNs2652 (z v) (R v)

namespace AuxStruct29
variable {k : ℕ} (D : AuxStruct29 M k)
def aux_sym_5734 : ℕ := ∑ v, D.R v
def aux_sym_378 (v : Fin k) (p : K × K) : K := D.g v 0 0 * p.1 + D.g v 0 1 * p.2
def aux_sym_10349 (p : K × K) : Prop := p ≠ 0 ∧ ∀ v, D.aux_sym_378 v p ≠ 0
def aux_decl_973 (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v, (aux_sym_3244 fun j : Fin e => (D.z v).step (D.R v - j)).map (matrixDef_277 (D.g v) e)
def aux_decl_813 (e e' : ℕ) : M.Sub (Fin e') := ⨆ i : Fin (e' - e + 1), (D.aux_decl_973 e).map (polyMatrixCoeffDef_3 (X ^ (i : ℕ)) e e')
def aux_sym_6066 : K[X] := ∏ v, polyMatrixDef_9 (D.g v) 0 ^ (2 * D.R v)
def aux_sym_10797 (e : ℕ) : AuxStruct302 M := fun e' =>
  (D.aux_decl_813 (min e (2 * D.aux_sym_5734 + 1)) (e' + 2 * D.aux_sym_5734)).aux_sym_254 (polyMatrixCoeffDef_3 D.aux_sym_6066 e' (e' + 2 * D.aux_sym_5734))
def aux_sym_7793 (e : ℕ) : ℝ := aux_sym_3844.aux_sym_6360 (D.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (D.aux_decl_973 (e - 1))
def aux_sym_204 (a : ℝ) : ℕ := ((D.aux_sym_5734 : ℤ) - ⌈a⌉ + 1).toNat

def sumDef_209 (𝔟 : AuxNs4727 M) : ℝ := ∑ v, 𝔟.matrixDef_241 (D.g v) (D.z v) (D.R v) - 𝔟.aux_sym_92
def AuxNs6552 (c : AuxStruct209 M) : ℝ := ∑ v, c.matrixDef_241 (D.g v) (D.z v) (D.R v) - c.aux_sym_92
end AuxStruct29
end aux_sym_10033
end aux_sym_4249
