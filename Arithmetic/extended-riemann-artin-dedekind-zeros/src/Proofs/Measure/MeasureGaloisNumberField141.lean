module
public import Proofs.Measure.MeasureGaloisNumberField148
public import Proofs.Measure.MeasureGaloisNumberFieldEq25

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L) {k : ℕ}

def aux_sym_8738 (k b : ℕ) : ℕ := 2 * k * b

def aux_sym_3447 {h : AuxStruct6 L} (E : h.AuxNs4061 k) (v : Fin k) : (𝓞 L)[X] := aux_sym_10033.polyMatrixDef_9 (E.aux_sym_9587 v) 0

def auxDef_8857 {h : AuxStruct6 L} (E : h.AuxNs4061 k) (v : Fin k) : (𝓞 L)[X] := aux_sym_10033.polyMatrixDef_9 (E.aux_sym_9587 v) 1

def aux_sym_3665 {h : AuxStruct6 L} (E : h.AuxNs4061 k) : (𝓞 L)[X] := ∏ v, aux_sym_3447 E v

def auxDef_426 (F : (𝓞 L)[X]) (d : ℕ) (p : L × L) : L :=
  ∑ i ∈ Finset.range (d + 1), ((F.coeff i : 𝓞 L) : L) * p.1 ^ i * p.2 ^ (d - i)

def auxDef_3260 {h : AuxStruct6 L} (E : h.AuxNs4061 k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  AuxStruct26.Sub.map (aux_sym_10033.matrixDef_277 (E.g v) e) (aux_sym_10033.aux_sym_3244 fun i : Fin e => (z v).step ((a : ℝ) - (i : ℝ)))

def aux_decl_228 (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin k × Fin (2 * b)) :=
  aux_sym_10033.aux_sym_3244 fun p : Fin k × Fin (2 * b) => (z p.1).step ((b : ℝ) - (p.2 : ℝ))

def aux_decl_19 {h : AuxStruct6 L} (E : h.AuxNs4061 k) (b : ℕ) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) (𝓞 L) :=
  fun p j => (aux_sym_10033.polyMatrixDef_9 (E.aux_sym_9587 p.1)⁻¹ 0 ^ (j : ℕ) * aux_sym_10033.polyMatrixDef_9 (E.aux_sym_9587 p.1)⁻¹ 1 ^ (aux_sym_8738 k b - 1 - j)).coeff p.2

def aux_decl_11 {h : AuxStruct6 L} (E : h.AuxNs4061 k) (b : ℕ) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) (𝓞 L) :=
  fun r p => (aux_sym_3447 E p.1 ^ (p.2 : ℕ) * auxDef_8857 E p.1 ^ (2 * b - 1 - p.2) *
    ∏ v' ∈ Finset.univ.erase p.1, aux_sym_3447 E v' ^ (2 * b)).coeff r

def aux_sym_1749 {h : AuxStruct6 L} (E : h.AuxNs4061 k) (b : ℕ) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) (𝓞 L) :=
  fun r m => (aux_sym_3665 E ^ ((aux_sym_8738 k b - 1 - m) / k) * X ^ (m : ℕ)).coeff r

def aux_sym_9676 (E : h.AuxNs4061 k) (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin (aux_sym_8738 k b)) :=
  AuxStruct26.Sub.aux_sym_254 (toF (aux_decl_19 E b)) (aux_decl_228 h z b)

def auxDef_7742 (E : h.AuxNs4061 k) (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin (aux_sym_8738 k b)) :=
  AuxStruct26.Sub.aux_sym_254 (toF (aux_sym_1749 E b)) (aux_sym_9676 h E z b)

def aux_decl_102 (E : h.AuxNs4061 k) (z : Fin k → h.W.M.F) (b : ℕ) : ℝ :=
  h.auxDef_6549 (auxDef_7742 h E z b) - h.auxDef_6549 (aux_decl_228 h z b)

def nnrealDef_59 (z : Fin k → h.W.M.F) (b : ℕ) : Fin k → h.W.M.F := fun v => (z v).aux_decl_133 (b : ℝ≥0)

end aux_sym_10207.AuxNs214.aux_sym_7961
