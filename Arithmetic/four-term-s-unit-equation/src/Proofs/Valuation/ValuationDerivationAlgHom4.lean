import Proofs.Valuation.ValuationDerivationFinset5
import Proofs.Complex.AlgHomComplex8

noncomputable section
namespace aux_sym_5167.AuxNs1603
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426

def algHomComplexSumDef : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (u : Fin 4 → L), AuxNs699 ℂ L → aux_sym_2928 ℂ L ≤ 1 →
  ∑ i, u i = 0 → (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∃ i j, Transcendental ℂ (u i / u j)) →
  auxDef_14074 ℂ u (fun _ e => e = 0 ∨ 7 ≤ e) → AuxNs1900.auxDef_8992 fun i => algebraMap L (AlgebraicClosure L) (u i)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (S : aux_sym_348 2 K F D)
def valuationDef_6 (q : F → F) (T : Set F) (d : S.Dir) (v : Valuation F Γ) : Prop := aux_sym_9762 K v ∧ (∃ t, aux_sym_9748 (v t) = 1) ∧
  (∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (v g) → 0 ≤ aux_sym_9748 (v (D g))) ∧ -1 ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g)) ∧
  (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧ ∀ g ∈ T, aux_sym_9748 (S.w d g) = aux_sym_9748 (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)
def AuxNs124 {B : Set F} {T : (F → F) → (F → F) → Set F} (C : AuxNs2334 D B T) : Prop :=
  (∃ l : K → K, ∀ x d c, (C.S x).δ d (algebraMap K F c) = algebraMap K F (l c)) ∧
  ∀ v, aux_sym_9762 K v → (∃ g ∈ B, aux_sym_9748 (v g) ≠ 0) → ∃ x d v', (∀ g, v g ≤ 1 ↔ v' g ≤ 1) ∧
    valuationDef_6 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v'
variable (D) in
def auxDef_10070 : Prop := ∀ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite → (∀ δ q, (T δ q).Finite) →
  ∃ C : AuxNs2334 D B T, AuxNs124 C
def auxDef_8484 (L Θ : Γ) : Prop := L ≠ 0 ∧ aux_sym_9748 L = 0 ∧ Θ ≠ 0 ∧ aux_sym_9748 Θ = 0 ∧ Θ < 1 ∧ One D S.aux_sym_6643 S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def aux_decl_789 (L Θ : Γ) : Prop := aux_sym_43 S.aux_sym_6643 u = 1 → S.aux_sym_6643 (aux_sym_9676 D u) ^ 7 ≤ S.aux_sym_6643 2 ^ 7 * Θ ^ 4 * L ^ 7
def auxDef_7717 (Θ : Γ) : Prop := aux_sym_5578 D S.aux_sym_6643 u ≤ S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ∧ ∀ d, aux_sym_5578 D (S.w d) u ≤ S.aux_sym_6643 2 ^ 4 * Θ ^ 2
def auxDef_657 (Θ : Γ) (d : S.Dir) : Prop := ∀ b ∈ [aux_sym_9590 (S.w d) u, aux_sym_648 (aux_sym_9590 (S.w d) u)],
  aux_sym_9748 (S.w d (b 0 / b 1)) = 8 → S.w d (b 0 * b 1 * (aux_sym_6470 D b ^ 2 / 8) ^ 4 / b 3 ^ 2) ≤ S.aux_sym_6643 8 ^ 4 * Θ ^ 2
end

def auxDef_2306 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    aux_sym_348 2 K F D → Γ → Prop) : Prop :=
  aux_sym_8690 fun {K F} _ _ _ D u => ∀ (S : aux_sym_348 2 K F D) L Θ, auxDef_8484 u S L Θ → P u S Θ

def auxDef_9172 : Prop := aux_sym_8690 fun {K F} _ _ _ D u => aux_decl_37 D → AuxNs699 K F → auxDef_10070 D →
  auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e) → auxDef_14074 K u fun _ e => e = 0 ∨ e = 8
def auxDef_10553 : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : AuxStruct20 l D), A.AuxNs3805 → aux_decl_37 D → auxDef_10070 D
def auxDef_12548 : Prop := aux_sym_57 fun p _ F _ _ D => p = 2 → aux_decl_37 D ∧ AuxNs699 (PadicAlgCl p) F ∧ auxDef_10070 D
def auxDef_604 : Prop := auxDef_8836 fun {_ _} _ _ _ {D} u {_} C => ∀ x, aux_sym_6426.aux_sym_6 D (C.S x).aux_sym_6643 u < aux_sym_6426.aux_sym_2 D (C.S x).aux_sym_6643 u →
  ∃ L Θ, ∀ y, auxDef_8484 u (C.S y) L Θ ∧ aux_decl_789 u (C.S y) L Θ
def auxDef_10568 : Prop := auxDef_2306 fun {_ _} _ _ _ {D} u S Θ => auxDef_7717 u S Θ → (AuxNs3684 u S → S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ aux_sym_6666 D S.aux_sym_6643 S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ aux_sym_9748 Y = 0 ∧ Y < max (aux_sym_6666 D S.aux_sym_6643 S.δ0 u) (S.aux_sym_6643 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, aux_sym_648 u],
    aux_sym_6360 (max (aux_sym_7712 D (S.w d) (S.δ d) b) Y) = aux_sym_6360 (max (aux_sym_7712 D S.aux_sym_6643 S.δ0 b) Y)
def auxDef_13485 : Prop := auxDef_2306 fun {_ _} _ _ _ {D} u S Θ => auxDef_7717 u S Θ → auxDef_10785 u S Θ → ¬ AuxNs3684 u S → ∀ b ∈ [u, aux_sym_648 u],
  aux_sym_7712 D S.aux_sym_6643 S.δ0 b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u → ∀ d, aux_sym_7712 D (S.w d) (S.δ d) b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u
def auxDef_8361 : Prop := auxDef_2306 fun {_ _} _ _ _ {D} u S Θ => auxDef_7717 u S Θ → auxDef_10785 u S Θ → AuxNs3684 u S →
  ∃ b ∈ [u, aux_sym_648 u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ aux_sym_7712 D (S.w d) (S.δ d) b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u
def auxDef_13461 : Prop := auxDef_2306 fun {K _} _ _ _ {D} u S _ => auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  valuationDef_23 S q (finsetDef_2 D (S.δ d) u) d → ∀ b ∈ [aux_sym_9590 (S.w d) u, aux_sym_648 (aux_sym_9590 (S.w d) u)],
    aux_sym_9748 (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ aux_sym_9748 (aux_sym_9215 D (S.w d) (S.δ d) b) ∧
    (8 ∣ aux_sym_9748 (S.w d (b 0 / b 1)) → 0 ≤ aux_sym_9748 (S.w d (b 0 / b 1 * aux_sym_6470 D b ^ 8)) ∧
      0 ≤ aux_sym_9748 (S.w d (b 0 / b 1 * aux_sym_8124 D (S.δ d) b ^ 8))) ∧ (aux_sym_9748 (S.w d (b 0 / b 1)) ≠ 0 →
    aux_sym_9215 D (S.w d) (S.δ d) b ≠ 0 → aux_sym_9748 (aux_sym_9215 D (S.w d) (S.δ d) b) = 0 → aux_sym_9748 (S.w d (b 0 / b 1)) = 8 ∧
      aux_sym_9215 D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (aux_sym_6470 D b * aux_sym_8124 D (S.δ d) b / 4) ^ 4 / b 3 ^ 2))
def auxDef_5068 : Prop := aux_sym_8690 fun {K _} _ _ _ D u => auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, aux_sym_3174 D u ⊆ B →
  ∀ (C : AuxNs2334 D B fun δ _ => finsetDef_2 D δ u) L Θ, ¬ ∀ x, auxDef_8484 u (C.S x) L Θ ∧ auxDef_7717 u (C.S x) Θ ∧
    ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ auxDef_657 u (C.S x) Θ d
def aux_sym_280 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), AuxNs699 K F → aux_decl_37 D → (∀ i, u i ≠ 0) → u 0 = 1 →
  auxDef_14074 K u (fun _ e => 8 ∣ e) → aux_sym_9762 K v → (∃ t, aux_sym_9748 (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), AuxNs699 K L ∧ aux_sym_2928 K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ aux_decl_252 K L, ∀ g, j g ∈ O ↔ v g ≤ 1

def auxDef_7326 : Prop := auxDef_11376 → AuxNs3808 → AuxNs67 → auxDef_10553
def auxDef_3487 : Prop := primeNormDef_2 → AuxNs400 → auxDef_3301 → normDef_33 → normDef_30 → auxDef_10553 → auxDef_12548
def auxDef_2896 : Prop := AuxNs1678 → auxDef_3171 → auxDef_604
def auxDef_12799 : Prop := auxDef_10568 → auxDef_13485 → auxDef_8361 → auxDef_13461 → auxDef_5068
def auxDef_9366 : Prop := AuxNs1678 → auxDef_3171 → auxDef_604 → auxDef_13461 → auxDef_5068 → auxDef_9172
def auxDef_336 : Prop := auxDef_860 → auxDef_3405 → auxDef_12548 → auxDef_9172 → aux_sym_280 → AuxNs1900.auxDef_10016 → algHomComplexSumDef

end aux_sym_5167.AuxNs1603
