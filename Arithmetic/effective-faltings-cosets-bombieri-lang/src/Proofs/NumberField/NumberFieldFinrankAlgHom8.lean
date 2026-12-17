module
public import Proofs.MvPolynomial.MvpolyEuclideanDist
public import Proofs.NumberField.NumberFieldMvpolyPoly86
public import Proofs.NumberField.NumberFieldMvpolyPoly89

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField Module aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3904

def AuxNs2880 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (p q : Finset F), AuxNs3331 g F →
    p.Nonempty → q.Nonempty → (0 : F) ∉ p → (0 : F) ∉ q → p.card ≤ g → q.card ≤ g →
    (∀ a ∈ p, ht a ≤ g) → (∀ a ∈ q, ht a ≤ g) → ∀ z ∉ p, ∀ w ∉ q, aux_sym_6190 (G g) ![z, w] ∨
      ((p.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht z +
        ((q.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht w ≤ aux_decl_781 p q z w + G g

open scoped Classical in
def numberFieldFinsetSumDef_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F), 1 ≤ M → M ≤ g →
    Function.Injective p → Function.Injective q → (∀ i, ht (p i) ≤ g) → (∀ i, ht (q i) ≤ g) →
      ∀ z w : F, (∀ i, z ≠ p i) → (∀ i, w ≠ q i) → (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
        aux_decl_781 (Finset.univ.image p) (Finset.univ.image q) z w ≤
          ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + G g

def auxDef_9246 : Prop := ∀ G G', Lift G G' → numberFieldFinsetCardDef_2 → numberFieldFinsetSumDef_2 G'

def numberFieldAlgHomDef_5 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    AuxNs3331 g F → Function.Injective p → (∀ i, p i ≠ 0) → (∀ i, ht (p i) ≤ g) → ∀ z : F,
      (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) →
        aux_sym_6190 (G g) ![z, τ z] ∨ ht z ≤ G g

def auxDef_1452 : Prop :=
  ∀ G G', Lift G G' → AuxNs2880 G → numberFieldFinsetSumDef_2 G → numberFieldAlgHomDef_5 G'

def numberFieldFinrankAlgHomDef_17 (G : ℕ → ℕ) : Prop :=
  ∀ (g c : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (j : F), finrank ℚ F = 2 →
    j ^ 2 = -1 → τ j = -j → c ≤ g → ∀ x y : ℚ,
      aux_sym_6190 g ![(x : F) + c + j * y, (x : F) + c - j * y] → aux_sym_6190 (G g) ![x, y]

def auxDef_12387 : Prop :=
  ∀ G G', Lift G G' → numberFieldDef_94 → numberFieldMvpolyDef_3 G → mvpolyCoeffEvalDef_3 G →
    numberFieldFinrankAlgHomDef_17 G'

def auxDef_6655 : Prop :=
  ∀ G G', Lift G G' → numberFieldDef_94 → numberFieldAlgHomDef_5 G → numberFieldFinrankAlgHomDef_17 G →
    AuxNs2494 G'

def auxDef_8579 : Prop :=
  ∀ B, AuxNs2494 B → AuxNs5135 B ∧ AuxNs6078 (B 1)

end AuxNs3019.AuxNs1893
