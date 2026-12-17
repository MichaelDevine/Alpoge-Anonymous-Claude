import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section
namespace aux_sym_5167.aux_sym_6426
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Equiv

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
def lam : F := aux_sym_165 D (u 1 / u 3)
def aux_sym_6470 : F := aux_sym_165 D (u 0 / u 1) / lam D u
def aux_sym_8124 : F := aux_sym_4775 D δ (u 0 / u 1) (u 1 / u 3) / lam D u
def aux_sym_364 (c : F) : F := aux_sym_6470 D u + D (aux_sym_6470 D u) / lam D u + c * aux_sym_6470 D u ^ 2
def aux_sym_3429 (c : F) : F := δ (aux_sym_6470 D u) - δ (u 1 / u 3) / (u 1 / u 3) * D (aux_sym_6470 D u) / lam D u + c * aux_sym_6470 D u * 2 * aux_sym_8124 D δ u
def aux_decl_357 : F := aux_sym_14 D u (fun i => D (D (u i))) 0
def aux_sym_9590 : Fin 4 → F := u ∘ (if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) ∘
  (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))
def aux_sym_6603 : Γ := w (u 0 * u 1 * u 3 * aux_sym_364 D u (if w (u 0) < w (u 1) then 1 / 7 else 1) ^ 4 / u 2 ^ 3)
def aux_sym_9215 : Γ := w (u 0 * u 1 * aux_sym_3429 D δ u (if w (u 0) < w (u 1) then 1 / 7 else 0) ^ 4) / aux_sym_4 w u ^ 2
def aux_sym_5578 : Γ := if w (u 2) = w (u 3) then aux_sym_6603 D w (aux_sym_9590 w u) else aux_sym_6603 D w (aux_sym_648 (aux_sym_9590 w u))
def aux_sym_7712 : Γ := aux_sym_9215 D w δ (aux_sym_9590 w u)
def aux_sym_6666 : Γ := max (aux_sym_7712 D w δ u) (aux_sym_7712 D w δ (aux_sym_648 u))
def AuxNs6656 (Θ : Γ) : Prop := w (u 3) = aux_sym_4 w u → Θ ≤ w (u 1 / u 3) ∧
  w ((u 0 + u 1) / u 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
  w (u 0 / u 1 * aux_sym_6470 D u ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (u 1 / u 3) ^ 3) (Θ ^ 7) ∧
  w ((u 0 / u 1) ^ 2 * aux_sym_8124 D δ u ^ 14) ≤ max (w 2 ^ 7) (w (u 0 / u 1) ^ 2) ∧
  if w (u 0 + u 1) < w (u 1) then w (u 1 * aux_sym_8883 D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3) else w (u 1 / u 3) = Θ
def One (L Θ : Γ) : Prop := w (lam D (aux_sym_9590 w u)) = L ∧ w (u 0 + u 1) < aux_sym_4 w u ∧
  AuxNs6656 D w δ (aux_sym_9590 w u) Θ ∧ AuxNs6656 D w δ (aux_sym_648 (aux_sym_9590 w u)) Θ
def aux_sym_3174 : Set F := aux_sym_363 u ∪ {g | (∃ i j, g = aux_sym_165 D (u i / u j)) ∨ g = aux_decl_357 D u ^ 4 ∨ g = (∏ i, u i) ^ 3}
def finsetDef_2 : Set F := auxDef_1897 100 (aux_sym_1281 D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
  aux_sym_8124 D δ (u ∘ σ) :: aux_sym_8883 D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c => [aux_sym_364 D (u ∘ σ) c, aux_sym_3429 D δ (u ∘ σ) c])
variable (K) in
def valuationDef_24 (r : ℤ) (v : Valuation F Γ) : Prop := aux_sym_9762 K v ∧ (∃ t, aux_sym_9748 (v t) ≠ 0) ∧
  ∃ (n : Fin 4 → ℚ) (σ : Perm (Fin 4)), (∀ i, n i ≠ 0 ∧ v (u i - n i) < 1) ∧
    r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 0)) ∧ r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 1))
variable {D} (S : aux_sym_348 2 K F D)
def auxDef_8484 (L Θ : Γ) : Prop := L ≠ 0 ∧ aux_sym_9748 L = 0 ∧ Θ ≠ 0 ∧ aux_sym_9748 Θ = 0 ∧ Θ ≤ S.aux_sym_6643 2 ∧ One D S.aux_sym_6643 S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def auxDef_7717 (Θ : Γ) : Prop := aux_sym_5578 D S.aux_sym_6643 u ≤ S.aux_sym_6643 8 ^ 4 * Θ ^ 2 ∧ ∀ d, aux_sym_5578 D (S.w d) u ≤ S.aux_sym_6643 8 ^ 4 * Θ ^ 2
def auxDef_10785 (Θ : Γ) : Prop := S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ aux_sym_6666 D S.aux_sym_6643 S.δ0 u ∧ ∀ d, aux_sym_6666 D (S.w d) (S.δ d) u ≤ aux_sym_6666 D S.aux_sym_6643 S.δ0 u
end

def AuxNs2334.mono {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T T' : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T) (h : ∀ δ q, T' δ q ⊆ T δ q) : AuxNs2334 D B T' :=
  { C with
    kinds := fun x d => (C.kinds x d).imp_right (Or.imp_right fun ⟨v, a, b, c, e, f⟩ =>
      ⟨v, a, b, c, e, fun g hg => f g (h _ _ hg)⟩)
    edge := fun e e' he => have ⟨a, b, l, c, f⟩ := C.edge e e' he
      ⟨a, b, l, c, fun g hg => f g (h _ _ hg)⟩
    marks := fun v aux_sym_6589 hb => have ⟨x, d, a, b⟩ := C.marks v aux_sym_6589 hb
      ⟨x, d, fun g hg => a g (h _ _ hg), b⟩ }

def sumDef_83 : Prop := aux_sym_8690 fun {K _} _ _ _ D u => aux_decl_37 D → auxDef_7250 D → auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, valuationDef_24 K u 1 v → ∀ v', aux_sym_9762 K v' → (∃ t, aux_sym_9748 (v' t) = 1) → ∑ i, aux_sym_61 v' u i ∣ 8 ∨ ∀ i, aux_sym_61 v' u i = 0
def auxDef_10977 : Prop := aux_sym_8690 fun {K _} _ _ _ D u => auxDef_7250 D → auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ valuationDef_24 K u 7 v

def auxDef_2306 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    aux_sym_348 2 K F D → Γ → Prop) : Prop :=
  aux_sym_8690 fun {K F} _ _ _ D u => ∀ (S : aux_sym_348 2 K F D) L Θ, auxDef_8484 u S L Θ → P u S Θ
def auxDef_5874 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type}, (Fin 4 → F) →
    (V → aux_sym_348 2 K F D) → Γ → Prop) : Prop :=
  aux_sym_8690 fun {K _} _ _ _ D u => auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, aux_sym_3174 D u ⊆ B →
    ∀ (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) L Θ, (∀ x, auxDef_8484 u (C.S x) L Θ) → P u C.S Θ

def auxDef_3171 : Prop := auxDef_8836 fun {_ _} _ _ _ {D} u {_} C => AuxNs618 u C ∅ ∧ ∀ x d k,
  aux_sym_8261 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * aux_sym_5734 D ((C.S x).w d) ((C.S x).δ d) u
def auxDef_604 : Prop := auxDef_8836 fun {_ _} _ _ _ {_} u {_} C => ∀ x d, aux_sym_43 ((C.S x).w d) u ≤ (C.S x).w d 2 →
  ∃ L Θ, ∀ y, auxDef_8484 u (C.S y) L Θ
def auxDef_9969 : Prop := auxDef_2306 fun {_ _} _ _ _ {D} u S Θ =>
  (∀ d, aux_sym_6360 (max (aux_sym_5578 D (S.w d) u) (S.aux_sym_6643 8 ^ 4 * Θ ^ 2)) = aux_sym_6360 (max (aux_sym_5578 D S.aux_sym_6643 u) (S.aux_sym_6643 8 ^ 4 * Θ ^ 2))) ∧
  (S.aux_sym_6643 8 ^ 4 * Θ ^ 2 < aux_sym_5578 D S.aux_sym_6643 u → (∀ d, aux_sym_5578 D (S.w d) u ≤ aux_sym_5578 D S.aux_sym_6643 u) → ∀ d, aux_sym_5578 D (S.w d) u = aux_sym_5578 D S.aux_sym_6643 u)
def auxDef_10568 : Prop := auxDef_2306 fun {_ _} _ _ _ {D} u S Θ => auxDef_7717 u S Θ → (AuxNs3684 u S → S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ aux_sym_6666 D S.aux_sym_6643 S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ aux_sym_9748 Y = 0 ∧ Y < max (aux_sym_6666 D S.aux_sym_6643 S.δ0 u) (S.aux_sym_6643 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, aux_sym_648 u],
    aux_sym_6360 (max (aux_sym_7712 D (S.w d) (S.δ d) b) Y) = aux_sym_6360 (max (aux_sym_7712 D S.aux_sym_6643 S.δ0 b) Y)
def auxDef_13485 : Prop := auxDef_2306 fun {_ _} _ _ _ {D} u S Θ => auxDef_7717 u S Θ → auxDef_10785 u S Θ → ¬ AuxNs3684 u S → ∀ b ∈ [u, aux_sym_648 u],
  aux_sym_7712 D S.aux_sym_6643 S.δ0 b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u → ∀ d, aux_sym_7712 D (S.w d) (S.δ d) b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u
def auxDef_8361 : Prop := auxDef_2306 fun {_ _} _ _ _ {D} u S Θ => auxDef_7717 u S Θ → auxDef_10785 u S Θ → AuxNs3684 u S →
  ∃ b ∈ [u, aux_sym_648 u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ aux_sym_7712 D (S.w d) (S.δ d) b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u
def auxDef_7764 : Prop := auxDef_2306 fun {K _} _ _ _ {D} u S _ => auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  valuationDef_23 S q (finsetDef_2 D (S.δ d) u) d → 0 ≤ aux_sym_9748 (aux_sym_5578 D (S.w d) u) ∧ ∀ b ∈ [aux_sym_9590 (S.w d) u, aux_sym_648 (aux_sym_9590 (S.w d) u)],
    aux_sym_9748 (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ aux_sym_9748 (aux_sym_9215 D (S.w d) (S.δ d) b) ∧
    (8 ∣ aux_sym_9748 (S.w d (b 0 / b 1)) → 0 ≤ aux_sym_9748 (S.w d (b 0 / b 1 * aux_sym_6470 D b ^ 8)) ∧
      0 ≤ aux_sym_9748 (S.w d (b 0 / b 1 * aux_sym_8124 D (S.δ d) b ^ 8))) ∧ (aux_sym_9748 (S.w d (b 0 / b 1)) ≠ 0 →
    (aux_sym_9215 D (S.w d) (S.δ d) b ≠ 0 → aux_sym_9748 (aux_sym_9215 D (S.w d) (S.δ d) b) = 0 → aux_sym_9748 (S.w d (b 0 / b 1)) = 8 ∧
      aux_sym_9215 D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (aux_sym_6470 D b * aux_sym_8124 D (S.δ d) b / 4) ^ 4 / b 3 ^ 2) ∧
      aux_sym_5578 D (S.w d) u = S.w d (b 0 * b 1 * (aux_sym_6470 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
    (aux_sym_5578 D (S.w d) u ≠ 0 → aux_sym_9748 (aux_sym_5578 D (S.w d) u) = 0 → aux_sym_9748 (S.w d (b 0 / b 1)) = 8 ∧
      aux_sym_5578 D (S.w d) u = S.w d (b 0 * b 1 * (aux_sym_6470 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)))
def prodDef_9 : Prop := auxDef_5874 fun {_ _} _ _ _ {D _} u S Θ => (∀ x, auxDef_7717 u (S x) Θ) ∨
  (aux_decl_357 D u ≠ 0 ∧ D (aux_decl_357 D u ^ 4 / (∏ i, u i) ^ 3) = 0 ∧ ∀ x, (S x).aux_sym_6643 2 ^ 7 < Θ)
def auxDef_5068 : Prop := auxDef_5874 fun u S Θ => ¬ ∀ x, auxDef_7717 u (S x) Θ
def AuxNs20 : Prop := aux_sym_8690 fun {K _} _ _ _ D u => aux_decl_37 D → auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e) → aux_decl_357 D u ≠ 0 →
  D (aux_decl_357 D u ^ 4 / (∏ i, u i) ^ 3) = 0 → ∀ v, aux_sym_9762 K v → (∃ t, aux_sym_9748 (v t) = 1) →
    ∑ i, aux_sym_61 v u i ∣ 8 ∨ ∀ i, aux_sym_61 v u i = 0

def auxDef_3129 : Prop := AuxNs5531 → auxDef_2556 → auxDef_9359 → auxDef_6203 → auxDef_3560 → auxDef_4361 → auxDef_3171
def auxDef_2896 : Prop := AuxNs1678 → auxDef_3171 → auxDef_604
def auxDef_9419 : Prop := auxDef_9969 → auxDef_7764 → prodDef_9
def auxDef_12799 : Prop := auxDef_10568 → auxDef_13485 → auxDef_8361 → auxDef_7764 → auxDef_5068
def auxDef_12851 : Prop := auxDef_604 → prodDef_9 → auxDef_5068 → AuxNs20 → sumDef_83 ∧ auxDef_10977

end aux_sym_5167.aux_sym_6426
