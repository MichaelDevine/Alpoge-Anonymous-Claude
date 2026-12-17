import Proofs.Valuation.ValuationDerivationAlgHom5

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def derivationAlgHomDef_20 (D : Derivation K F F) (b : Fin 4 → F) (aux_sym_5270 : K) (i j : Fin 4) : F :=
  aux_sym_68 D b j i / (b i * b j * algebraMap K F aux_sym_5270)

def valuationDerivationAlgHomDef_3 (D : Derivation K F F) (b : Fin 4 → F) (aux_sym_5270 c : K) (w : Valuation F Γ) : Prop :=
  ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → w (b i) = max (w (b 0)) (w (b 1)) →
    w (b j) = max (w (b 2)) (w (b 3)) → w (derivationAlgHomDef_20 D b aux_sym_5270 i j - algebraMap K F c) < 1

def derivationAlgHomComplexDef_2 {D : Derivation K F F} {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) : Prop :=
  ∀ e e', C.Edge e e' → ∀ g ∈ T ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
    (C.S e.1).w e.2 (g - algebraMap K F c) < 1 → (C.S e'.1).w e'.2 (g - algebraMap K F c) < 1
end

def AuxNs6628.derivationAlgHomComplexDef_6 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : K) (B : Set F)
  (C : Complex 2 K F D B fun δ => aux_sym_4461.aux_sym_10853 D δ a (algebraMap K F ζ)) (X L : Γ) (i : Fin 3),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → aux_decl_37 D → AuxNs699 K F → aux_sym_4461.aux_sym_9970 D a → aux_sym_4461.auxDef_1794 K a →
  aux_sym_4461.aux_sym_363 D a ⊆ B → Core C → (∀ x, norm_aux K (C.S x).aux_sym_6643) → aux_sym_4461.AuxNs297 → aux_sym_4461.Choice → aux_sym_4461.auxDef_34 →
  (∀ x, aux_sym_4461.Flat (C.S x) (aux_sym_4461.aux_sym_425 (algebraMap K F ζ) i a) X ∧
    aux_sym_4461.auxDef_11277 (C.S x) (aux_sym_4461.aux_sym_425 (algebraMap K F ζ) i a) L) → (∀ x, (C.S x).aux_sym_6643 2 * L ^ 2 ≤ X) →
  AuxNs3832 K fun j => aux_sym_4461.aux_sym_425 (algebraMap K F ζ) i a j / aux_sym_4461.aux_sym_425 (algebraMap K F ζ) i a 3

def AuxNs6628.AuxNs339 : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (B : Set F)
  (T : (F → F) → Set F) (C : Complex 2 K F D B T) (Θ : Type) (A : C.V → Θ → Prop)
  (P : (Σ x, (C.S x).Dir) → Θ → Prop) (R : Θ → Θ → Prop), Equivalence R →
  (∀ x θ θ', A x θ → R θ θ' → A x θ') → (∀ x, ∃ θ, A x θ ∧ ∀ d, P ⟨x, d⟩ θ) →
  (∀ e e' θ θ', C.Edge e e' → P e θ → P e' θ' → R θ θ') → ∃ θ, ∀ x, A x θ

def AuxNs6628.derivationComplexNormDef : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (b : Fin 4 → F) (aux_sym_5270 c c' : K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, b i ≠ 0) → derivationAlgHomComplexDef_2 C → (∀ x, norm_aux K (C.S x).aux_sym_6643) →
  (∀ δ i j, derivationAlgHomDef_20 D b aux_sym_5270 i j ∈ T δ) → (∀ δ i j, b i / b j ∈ T δ) → ‖c‖ ≤ 1 → ‖c'‖ ≤ 1 → C.Edge e e' →
  valuationDerivationAlgHomDef_3 D b aux_sym_5270 c ((C.S e.1).w e.2) → valuationDerivationAlgHomDef_3 D b aux_sym_5270 c' ((C.S e'.1).w e'.2) → ‖c - c'‖ < 1

def AuxNs6628.derivationAlgHomComplexDef : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (a : Fin 4 → F) (aux_sym_5270 : K) (aux_sym_5344 aux_sym_6362 : Fin 4 → K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, a i ≠ 0) → derivationAlgHomComplexDef_2 C → (∀ x, norm_aux K (C.S x).aux_sym_6643) →
  (∀ δ i j, la D a i j / algebraMap K F aux_sym_5270 ∈ T δ) → (∀ δ i j, a i / a j ∈ T δ) →
  (∀ i, ‖aux_sym_5344 i‖ ≤ 1) → (∀ i, ‖aux_sym_6362 i‖ ≤ 1) → aux_sym_5344 3 = 0 → aux_sym_6362 3 = 0 → aux_sym_5344 0 = aux_sym_5344 1 + aux_sym_5344 2 → aux_sym_6362 0 = aux_sym_6362 1 + aux_sym_6362 2 →
  (∀ q : Fin 4 × Fin 4, q.1 ≠ q.2 → max ((C.S e'.1).w e'.2 (a q.1)) ((C.S e'.1).w e'.2 (a q.2)) =
    aux_sym_4 ((C.S e'.1).w e'.2) a) → C.Edge e e' →
  valuationDerivationAlgHomDef D a aux_sym_5270 aux_sym_5344 ((C.S e.1).w e.2) → valuationDerivationAlgHomDef D a aux_sym_5270 aux_sym_6362 ((C.S e'.1).w e'.2) → ∀ i, ‖aux_sym_5344 i - aux_sym_6362 i‖ < 1

end aux_sym_5167.AuxNs1900
