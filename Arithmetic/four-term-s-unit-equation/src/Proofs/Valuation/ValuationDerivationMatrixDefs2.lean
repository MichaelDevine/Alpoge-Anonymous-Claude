import Proofs.Valuation.ValuationDerivationPoly4

noncomputable section
namespace aux_sym_5167.AuxNs3564
open Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure aux_sym_9970 (a : Fin 4 → F) : Prop where
  eq : ∑ i, a i ^ 7 = 0
  ne : ∀ i, a i ≠ 0
  off : ∀ i j, i ≠ j → a i ^ 7 + a j ^ 7 ≠ 0
  aux_sym_8187 : ∃ i j, a i * D (a j) - a j * D (a i) ≠ 0

def aux_sym_68 (a : Fin 4 → F) (i j : Fin 4) : F := a i * D (a j) - a j * D (a i)
def aux_sym_14 (a b : Fin 4 → F) (k : Fin 4) : F :=
  (Matrix.of fun (i j : Fin 3) => ![a (k.succAbove i), D (a (k.succAbove i)), b (k.succAbove i)] j).det
def symbol (δ : F → F) (g h : F) : F := (δ g * D h - δ h * D g) / (g * h)
def auxDef_5214 (a : Fin 4 → F) : F := a 2 ^ 7 + a 3 ^ 7
def auxDef_8457 (δ : F → F) (a : Fin 4 → F) : F :=
  auxDef_5214 a * symbol D δ (auxDef_5214 a / a 3 ^ 7) (a 1 / a 3) / (7 * a 1 ^ 5 * a 3 ^ 5)
def auxDef_3146 (a : Fin 4 → F) : F := aux_sym_68 D a 2 3 ^ 5 * (aux_sym_68 D a 1 2 ^ 7 + aux_sym_68 D a 1 3 ^ 7) / a 1 ^ 24
def aux_sym_7863 (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F := a ∘ Equiv.swap 1 i.succ
def aux_sym_648 (a : Fin 4 → F) : Fin 4 → F := ![a 2, a 3, a 0, a 1]

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)

def aux_sym_4 : Γ := Finset.univ.sup fun i => w (a i)
def aux_sym_2 : Γ := (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) / aux_sym_4 w a ^ 2
def aux_sym_6 : Γ := max (w (aux_sym_68 D a 0 1)) (w (aux_sym_68 D a 2 3)) / aux_sym_4 w a ^ 2
def aux_sym_43 : Γ := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / aux_sym_4 w a
def aux_sym_5035 : Γ := (Finset.univ.sup fun k => w (aux_sym_14 D a (δ ∘ a) k)) / aux_sym_4 w a ^ 3
def aux_sym_6248 : Γ :=
  if w (a 0 + a 1) < w (a 1) ∧ w (a 2 + a 3) < w (a 3) then w (auxDef_8457 D δ a) * aux_sym_4 w a ^ 3
  else w (aux_sym_14 D a (δ ∘ a) (if max (w (a 0)) (w (a 1)) < aux_sym_4 w a then 2 else 0)) / aux_sym_4 w a ^ 3
def aux_sym_5278 : Γ := max (max ((aux_sym_2 D w a * aux_sym_6 D w a) ^ 12)
    ((w (auxDef_5214 a) / aux_sym_4 w a ^ 7 * aux_sym_2 D w a ^ 2) ^ 12 / aux_sym_43 w a ^ 59))
  (max (aux_sym_43 w a ^ 11 * aux_sym_2 D w a ^ 10 * aux_sym_6248 D w δ a ^ 14) (aux_sym_43 w a * aux_sym_6248 D w δ a ^ 24))
def aux_sym_5734 : Γ :=
  if h : ∃ i, aux_sym_6 D w (aux_sym_7863 i a) < aux_sym_2 D w a then aux_sym_5278 D w δ (aux_sym_7863 h.choose a)
  else max (aux_sym_2 D w a) (aux_sym_5035 D w δ a) ^ 24
def aux_sym_5381 : Γ := ((∏ i, aux_sym_6 D w (aux_sym_7863 i a)) / aux_sym_2 D w a) ^ 12

def aux_sym_363 : Set F := {g | (∃ i, g = a i) ∨ ∃ i j, g = a i + a j ∨ g = a i ^ 7 + a j ^ 7 ∨ g = aux_sym_68 D a i j}
def aux_sym_1281 : List F := List.ofFn a ++ List.ofFn (aux_sym_14 D a (δ ∘ a)) ++
  (List.finRange 4).flatMap (fun i => List.ofFn (aux_sym_68 D a i) ++ List.ofFn fun j => a i + a j) ++
  (List.finRange 3).flatMap fun i =>
    [auxDef_5214 (aux_sym_7863 i a), auxDef_8457 D δ (aux_sym_7863 i a), auxDef_3146 D (aux_sym_7863 i a), auxDef_3146 D (aux_sym_648 (aux_sym_7863 i a))]
def aux_sym_10853 : Set F := auxDef_1897 400 (aux_sym_1281 D δ a)

def aux_sym_6828 {R : Type} [CommRing R] (U V W : R) : Fin 6 → Fin 4 → R :=
  ![![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + U*W, 0, 0],
    ![6*U*W + 6*V*W + 5*W^2, 0, 2*U^2 + U*V + U*W, 0],
    ![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + 6*V*W + 5*W^2, U*V + 2*V^2 + V*W, 0],
    ![5*U^2 + 6*U*V + 2*U*W + 4*V^2 + 6*V*W + 3*W^2, 3*U*V, U^2 + 4*U*V, U],
    ![2*U*V + 5*V^2 + 6*V*W, 6*U^2 + 5*V^2 + 2*V*W + 3*W^2, 4*U*V + V^2, V],
    ![6*U*V + 2*U*W + 5*V^2 + 5*V*W + 5*W^2, 2*U^2 + U*V + 2*V*W + 5*W^2,
      6*U^2 + 5*U*V + 6*V^2 + 5*W^2, W]]
def sig (k : Fin 4) (i : Fin 6) : F :=
  let u := 4 * (a 0 + a 1); let v := 4 * (a 0 + a 2); let t := 4 * (a 0 + a 3)
  let m := aux_sym_6828 (u^2) (v^2) (t^2) i
  let x := 4 * u * m 0; let y := 4 * v * m 1; let z := 4 * t * m 2; let s := 3 * u * v * t * m 3
  aux_sym_14 D a (![x+y+z+s, x-y-z+s, -x+y-z+s, -x-y+z+s] + (4 * (m 0 + m 1 + m 2)) • (δ ∘ a)) k / a k ^ 6
def aux_decl_68 {R : Type} [CommRing R] (s : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![s 0 + 3*s 2 + s 4, 5*s 0 + 4*s 1 + 6*s 3, 3*s 0;
     4*s 1 + 6*s 2 + s 5, 3*s 1, 2*s 1 + 6*s 3;
     4*s 0 + 3*s 2, 2*s 0 + 6*s 1 + 4*s 2 + s 5, 6*s 0 + 2*s 2 + 6*s 4]
def auxDef_138 : Prop := ∀ k, w (a k) = aux_sym_4 w a → ∀ i j,
  w ((aux_decl_68 (sig D δ a k)).adjugate i j) < (aux_sym_2 D w a * aux_sym_4 w a) ^ 2

end aux_sym_5167.AuxNs3564
