import Proofs.Valuation.ValuationDerivationMatrixDefs2

noncomputable section
namespace aux_sym_5167.aux_sym_6426
open Classical aux_sym_5167.AuxNs3564

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)

def auxDef_7003 (t : F) : Prop := t ≠ 0 ∧ (∀ a b, w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2)) ∧
  ∀ g, ∃ a b, w (g - a ^ 2 - t * b ^ 2) ≤ w 2 * w g

structure AuxStruct248 : Prop where
  bound : ∀ g, w (q g) ≤ w g ^ 2
  add : ∀ g h, w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
    w 2 * max (w g) (w h) ^ 2
  mul : ∀ g h, w (q (g * h) - g ^ 2 * q h - h ^ 2 * q g - ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤
    w 2 * (w g * w h) ^ 2

def aux_sym_165 (g : F) : F := D g / g
def aux_sym_4775 (g h : F) : F := symbol D δ g h / 2
def aux_sym_198 (g h : F) : F :=
  aux_sym_4775 D δ g h ^ 2 + q g / g ^ 2 * aux_sym_165 D h ^ 2 + q h / h ^ 2 * aux_sym_165 D g ^ 2 + aux_sym_165 D g * aux_sym_165 D h
def size (g h : F) : Γ := max (w (aux_sym_4775 D δ g h)) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D h)))
def aux_sym_260 : F := aux_sym_198 D δ q (-u 1 / u 3) (-u 2 / u 3)
def aux_sym_1012 : F := let b := (u 0 + u 1) / u 3; let U := -u 1 / u 3
  (b ^ 2 * aux_sym_198 D δ q U b + b * aux_sym_165 D U * (aux_sym_165 D b - aux_sym_165 D U)) / (1 + b) ^ 2
def aux_sym_9676 : F := aux_sym_165 D (u 0 / u 1) + aux_sym_165 D (u 2 / u 3)

structure aux_sym_9970 : Prop where
  eq : ∑ i, u i = 0
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  aux_sym_8187 : ∃ i j, D (u i / u j) ≠ 0

def pp (i j : Fin 4) : Γ := w (u i * u j * aux_sym_165 D (u i / u j) ^ 7) / aux_sym_4 w u ^ 2
def aux_sym_2 : Γ := Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
def aux_sym_6 : Γ := max (pp D w u 0 1) (pp D w u 2 3)
def aux_sym_7353 : Γ := w ((∏ i, u i) * aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3) ^ 7) / aux_sym_4 w u ^ 4
def aux_sym_8883 : F := (u 0 + u 1) * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / (u 1 * u 3)
def aux_sym_7087 : Prop := aux_sym_6 D w u < aux_sym_2 D w u ∧ w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3)
def aux_sym_6248 : Γ := if aux_sym_7087 D w u then w ((∏ i, u i) * aux_sym_8883 D δ u ^ 7) * aux_sym_4 w u ^ 3
  else if w (u 0) = aux_sym_4 w u then aux_sym_7353 D w δ u else aux_sym_7353 D w δ (aux_sym_648 u)
def aux_sym_5278 : Γ := max (max ((aux_sym_2 D w u * aux_sym_6 D w u) ^ 7)
    (((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7))
  (max ((aux_sym_43 w u * aux_sym_2 D w u) ^ 6 * aux_sym_6248 D w δ u ^ 8) (aux_sym_6248 D w δ u ^ 14))
def auxDef_5698 : Prop := ∃ i, aux_sym_6 D w (aux_sym_7863 i u) < aux_sym_2 D w u
def aux_sym_5734 : Γ := if h : auxDef_5698 D w u then aux_sym_5278 D w δ (aux_sym_7863 h.choose u)
  else max (aux_sym_2 D w u) (Finset.univ.sup fun k => aux_sym_7353 D w δ (u ∘ Equiv.swap 0 k)) ^ 14

def auxDef_4460 (E : F) : Prop := (aux_sym_7087 D w u ∧ E = aux_sym_1012 D δ q u / u 0) ∨ ((∀ i, ¬ aux_sym_7087 D w (aux_sym_7863 i u)) ∧
  ((w (u 0) = aux_sym_4 w u ∧ E = aux_sym_260 D δ q u / u 0) ∨ (w (u 0) < aux_sym_4 w u ∧ w (u 2) = aux_sym_4 w u ∧ w (u 3) = aux_sym_4 w u ∧
    E = u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2)))
def aux_sym_344 (E : F) : Γ := w ((∏ i, u i) ^ 2 * E ^ 7 / u 0) ^ 7
def AuxNs1402 : Prop := ∀ (σ : Equiv.Perm (Fin 4)) E, auxDef_4460 D w δ q (u ∘ σ) E → aux_sym_344 w (u ∘ σ) E < aux_sym_5734 D w δ u
def auxDef_11970 : Prop := ∀ i j, w (u i + u j) < aux_sym_4 w u

def aux_sym_363 : Set F := {g | (∃ i, g = u i) ∨ ∃ i j, g = u i + u j}
def aux_sym_1281 : List F := 2 :: List.ofFn u ++
  (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++ List.ofFn (fun j => aux_sym_165 D (u i / u j)) ++
    (List.finRange 4).flatMap fun j => List.ofFn fun k => aux_sym_4775 D δ (u i / u k) (u j / u k)) ++
  List.ofFn fun i => aux_sym_8883 D δ (aux_sym_7863 i u)
def aux_sym_10853 : Set F := auxDef_1897 400 (aux_sym_1281 D δ u)

def aux_sym_8261 (k : Fin 4) : Γ := if h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ auxDef_4460 D w δ q (u ∘ c.1) c.2
  then aux_sym_344 w (u ∘ h.choose.1) h.choose.2 else 0
def listDef : List F := [aux_sym_1012 D δ q u, aux_sym_260 D δ q u,
  u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2,
  u 0 * aux_sym_165 D (u 0 / u 3) ^ 7 - u 1 * aux_sym_165 D (u 1 / u 3) ^ 7]
def finsetDef_285 : Set F := auxDef_1897 400 (aux_sym_1281 D δ u ++
  (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => listDef D δ q (u ∘ σ))
def aux_sym_61 (i : Fin 4) : ℤ := aux_sym_9748 (w (u i)) - aux_sym_9748 (aux_sym_4 w u)

end aux_sym_5167.aux_sym_6426
