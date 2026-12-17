import Proofs.Valuation.ValuationDerivationMatrixDefs2
import Proofs.IntermediateField.IntermediateFieldValuationDerivation53

noncomputable section
namespace aux_sym_5167.aux_sym_4461
open Classical aux_sym_5167.AuxNs3564

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure aux_sym_9970 (a : Fin 4 → F) : Prop where
  eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8
  ne : ∀ i, a i ≠ 0
  off : a 0 ^ 8 ≠ a 1 ^ 8 ∧ a 0 ^ 8 ≠ a 2 ^ 8 ∧ a 0 ^ 8 + a 3 ^ 8 ≠ 0
  aux_sym_8187 : ∀ i j, i ≠ j → aux_sym_68 D a i j ≠ 0

def aux_sym_425 (ζ : F) (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 0, a 2, a 1, a 3], ![a 0, ζ * a 3, a 2, ζ * a 1]] i
def aux_sym_389 (s : Bool) (a : Fin 4 → F) : Fin 4 → F := if s then aux_sym_648 a else a
def aux_sym_634 (k : Fin 4) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 1, a 0, a 3, a 2], aux_sym_648 a, ![a 3, a 2, a 1, a 0]] k
def aux_sym_246 (a : Fin 4 → F) : F := a 0 ^ 8 - a 1 ^ 8
def lam (a : Fin 4 → F) : F := aux_sym_68 D a 3 1 / (a 1 * a 3)
def aux_sym_1755 (a : Fin 4 → F) : F := lam D a ^ 2 * aux_sym_246 a / (2 * a 1 ^ 4 * a 3 ^ 4)

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
def aux_sym_3 (k : Fin 4) : F := 4 * aux_sym_14 D a (δ ∘ a) k
def aux_sym_2142 : F := aux_sym_246 a * lam D a * symbol D δ (aux_sym_246 a / a 3 ^ 8) (a 1 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)
def aux_decl_519 : F := (aux_sym_3 D δ a 0 ^ 2 + a 1 * a 2 * aux_sym_68 D a 1 3 * aux_sym_68 D a 2 3) / a 0 ^ 7
def auxDef_6083 : F := (a 0 ^ 7 * aux_sym_3 D δ a 2 ^ 2 +
  aux_sym_68 D a 1 3 * (a 2 ^ 8 * a 3 * aux_sym_68 D a 0 1 + aux_sym_246 a * a 0 * aux_sym_68 D a 1 3)) / a 2 ^ 14

def aux_sym : Γ := max (w (a 0)) (w (a 1)) / aux_sym_4 w a
def aux_sym_5 : Γ := w (aux_sym_246 a) / aux_sym_4 w a ^ 8
def aux_sym_2030 : Γ := w (aux_sym_68 D a 0 1) / aux_sym_4 w a ^ 2
def aux_sym_6281 (k : Fin 4) : Γ := w (aux_sym_3 D δ a k) / aux_sym_4 w a ^ 3
def aux_sym_9735 : Γ := Finset.univ.sup (aux_sym_6281 D w δ a)
def aux_sym_644 : Prop := if aux_sym w a < 1 then aux_sym_2030 D w a < aux_sym w a * aux_sym_2 D w a ∧ aux_sym_6281 D w δ a 2 < aux_sym w a * aux_sym_2 D w a
  else aux_sym w (aux_sym_648 a) = 1 ∧ aux_sym_5 w a < 1 ∧ aux_sym_6 D w a < aux_sym_2 D w a ∧ aux_sym_9735 D w δ a < aux_sym_2 D w a
def aux_sym_7 : Γ := aux_sym_2 D w a ^ 4 * aux_sym_5 w a ^ 2 / (aux_sym w a ^ 4 * max (aux_sym_5 w a) (w 4 * aux_sym w a ^ 8))
def aux_sym_2658 : Γ := max (max ((aux_sym_6 D w a * aux_sym_2 D w a) ^ 2) (aux_sym_7 D w a))
  (if aux_sym_5 w a < aux_sym w a ^ 8 then w (aux_sym_2142 D δ a) ^ 2 else 0)
def aux_sym_8363 : Γ := aux_sym_4 w a * if w (a 0) = aux_sym_4 w a then w (aux_decl_519 D δ a)
  else if w (a 2) = aux_sym_4 w a then w (auxDef_6083 D δ a) else w (auxDef_6083 D δ ![a 0, a 2, a 1, a 3])
def finsetDef_69 : Γ := Finset.univ.sup fun k => aux_sym_8363 D w δ (aux_sym_634 k a)
def auxDef_5415 : Γ := if aux_sym_2658 D w δ a ≤ (w 2 * (aux_sym w a * aux_sym_2 D w a) ^ 2) ^ 2 then aux_sym_6 D w a * aux_sym_2 D w a
  else finsetDef_69 D w δ a
def auxDef_189 : Γ := aux_sym_2 D w a / aux_sym_43 w a
def aux_sym_7087 : Prop := aux_sym_5 w a < w 4 * aux_sym_43 w a ^ 8
def auxDef_71 (X : Γ) : Prop := ∃ s, aux_sym_644 D w δ (aux_sym_389 s a) ∧ aux_sym_2658 D w δ (aux_sym_389 s a) = X ^ 2 ∧
  auxDef_5415 D w δ (aux_sym_389 s a) ≤ w 2 * X
def aux_sym_142 (X : Γ) : Prop := auxDef_71 D w δ a X ∧ (aux_sym_5 w a = aux_sym_43 w a ^ 8 ∨ w (aux_sym_2142 D δ a) = X)

variable (ζ : F)
def aux_sym_78 (q : Fin 3 × Bool) : Fin 4 → F := aux_sym_389 q.2 (aux_sym_425 ζ q.1 a)
def aux_sym_5675 : Γ := if h : ∃ q, aux_sym_644 D w δ (aux_sym_78 a ζ q) then aux_sym_2658 D w δ (aux_sym_78 a ζ h.choose)
  else if h : ∃ q, aux_sym w (aux_sym_78 a ζ q) < 1 then
    max (aux_sym_2030 D w (aux_sym_78 a ζ h.choose) * aux_sym_2 D w a) (aux_sym_6281 D w δ (aux_sym_78 a ζ h.choose) 2 ^ 2) ^ 2
  else max (aux_sym_2 D w a) (aux_sym_9735 D w δ a) ^ 4
def aux_sym_261 : Γ := if h : ∃ q, aux_sym_644 D w δ (aux_sym_78 a ζ q) then auxDef_5415 D w δ (aux_sym_78 a ζ h.choose)
  else if h : ∃ q, aux_sym w (aux_sym_78 a ζ q) < 1 then finsetDef_69 D w δ (aux_sym_78 a ζ h.choose) else finsetDef_69 D w δ a
def AuxStruct21 (X : Γ) : Prop := (¬ ∃ q, aux_sym_644 D w δ (aux_sym_78 a ζ q)) ∧ aux_sym_5675 D w δ a ζ = X ^ 2 ∧ aux_sym_261 D w δ a ζ ≤ w 2 * X

def aux_sym_363 : Set F := {g | ∃ i j, g = a i ∨ g = a i ^ 8 + a j ^ 8 ∨ g = a i ^ 8 - a j ^ 8 ∨ g = aux_sym_68 D a i j}
def aux_sym_1281 : List F := 2 :: List.ofFn a ++ (List.finRange 4).flatMap (fun i => List.ofFn (aux_sym_68 D a i)) ++
  (List.finRange 3).flatMap fun i => (List.finRange 4).flatMap fun k =>
    let b := aux_sym_634 k (aux_sym_425 ζ i a)
    [aux_sym_246 b, aux_sym_2142 D δ b, aux_decl_519 D δ b, auxDef_6083 D δ b, auxDef_6083 D δ ![b 0, b 2, b 1, b 3]] ++ List.ofFn (aux_sym_3 D δ b)
def aux_sym_10853 : Set F := auxDef_1897 200 (aux_sym_1281 D δ a ζ)

end aux_sym_5167.aux_sym_4461
