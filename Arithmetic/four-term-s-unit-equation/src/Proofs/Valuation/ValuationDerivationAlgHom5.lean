import Proofs.Valuation.ValuationLe

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def la (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := aux_sym_68 D a i j / (a i * a j)

def valuationDerivationAlgHomDef (D : Derivation K F F) (a : Fin 4 → F) (aux_sym_5270 : K) (aux_sym_5344 : Fin 4 → K) (w : Valuation F Γ) : Prop :=
  ∀ i j, w (a i) = aux_sym_4 w a → w (a j) = aux_sym_4 w a →
    w (la D a i j / algebraMap K F aux_sym_5270 - algebraMap K F (aux_sym_5344 j - aux_sym_5344 i)) < 1
end

def AuxNs6628.AuxNs49 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ), w 2 < 1 → aux_sym_4461.aux_sym_9970 D b → aux_sym_4461.aux_sym w b < 1 →
  (aux_sym_4461.aux_sym w b * aux_sym_2 D w b) ^ 2 ≤ X → aux_sym_4461.aux_sym_2030 D w b * aux_sym_2 D w b ≤ X → aux_sym_4461.finsetDef_69 D w δ b < X →
  aux_sym_4461.aux_sym_6281 D w δ b 2 ^ 2 < X ∧ aux_sym_4461.aux_sym_2030 D w b * aux_sym_2 D w b < X

def AuxNs6628.aux_sym_918 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 → aux_sym_4461.aux_sym_9970 D a →
  aux_sym_4461.AuxStruct21 D w δ a ζ X → (∀ q, ¬ aux_sym_4461.aux_sym w (aux_sym_4461.aux_sym_78 a ζ q) < 1) ∧ aux_sym_2 D w a ^ 2 ≤ X

def AuxNs6628.aux_sym_3199 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 → aux_sym_4461.aux_sym_9970 D a →
  aux_sym_4461.AuxStruct21 D w δ a ζ X → (∀ i, w (a i) = aux_sym_4 w a) →
  aux_sym_4461.aux_sym_9735 D w δ a ≤ aux_sym_2 D w a ∧ aux_sym_2 D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X

def AuxNs6628.aux_sym_8606 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : aux_sym_348 2 K F D) (G : Finset F), (0 : F) ∉ G → Nonempty S.Dir →
  ∃ d, ∀ g ∈ G, aux_sym_9748 (S.w d g) = 0

def AuxNs6628.derivationAlgHomNormDef_2 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (aux_sym_5270 : K),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → aux_sym_4461.aux_sym_9970 D a → aux_sym_4461.auxDef_1794 K a → norm_aux K S.aux_sym_6643 → Nonempty S.Dir →
  (∀ d, aux_sym_4461.AuxStruct21 D (S.w d) (S.δ d) a (algebraMap K F ζ) X) → S.aux_sym_6643 (algebraMap K F aux_sym_5270) ^ 2 = X →
  ∃ aux_sym_5344 : Fin 4 → K, aux_sym_5344 3 = 0 ∧ aux_sym_5344 0 = aux_sym_5344 1 + aux_sym_5344 2 ∧ (∀ i, ‖aux_sym_5344 i‖ ≤ 1) ∧
    valuationDerivationAlgHomDef D a aux_sym_5270 aux_sym_5344 S.aux_sym_6643 ∧ ∀ d, valuationDerivationAlgHomDef D a aux_sym_5270 aux_sym_5344 (S.w d)

def AuxNs6628.derivationAlgHomNormDef_3 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (aux_sym_5270 : K)
  (aux_sym_5344 : Fin 4 → K), ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → aux_sym_4461.aux_sym_9970 D a → aux_sym_4461.auxDef_1794 K a → norm_aux K S.aux_sym_6643 →
  Nonempty S.Dir → (∀ d, aux_sym_4461.AuxStruct21 D (S.w d) (S.δ d) a (algebraMap K F ζ) X) →
  S.aux_sym_6643 (algebraMap K F aux_sym_5270) ^ 2 = X → aux_sym_5344 3 = 0 → aux_sym_5344 0 = aux_sym_5344 1 + aux_sym_5344 2 → (∀ i, ‖aux_sym_5344 i‖ ≤ 1) →
  valuationDerivationAlgHomDef D a aux_sym_5270 aux_sym_5344 S.aux_sym_6643 → (∀ d, valuationDerivationAlgHomDef D a aux_sym_5270 aux_sym_5344 (S.w d)) →
  (∃ w ∈ AuxNs417 K (a 1 / a 3), S.aux_sym_6643.IsEquiv w) →
  ‖aux_sym_5344 1‖ = 1 ∧ (∀ i, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a) ∧
  (∀ i j, S.aux_sym_6643 (aux_sym_68 D a i j / a 3 ^ 2) ≤ S.aux_sym_6643 (algebraMap K F (aux_sym_5270 * aux_sym_5344 1))) ∧
  S.aux_sym_6643 (aux_sym_68 D a 2 0 / (a 3 ^ 2 * algebraMap K F (aux_sym_5270 * aux_sym_5344 1)) - a 0 / a 3 * (a 2 / a 3)) < 1 ∧
  ∀ v : K, v ^ 8 = aux_sym_5344 2 / aux_sym_5344 1 → ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧
    S.aux_sym_6643 (a 2 / a 3 - 1 - algebraMap K F v * (1 + a 1 / a 3)) < 1 ∧
    S.aux_sym_6643 (a 0 / a 3 - a 1 / a 3 - algebraMap K F v * (1 + a 1 / a 3)) < 1

end aux_sym_5167.AuxNs1900
