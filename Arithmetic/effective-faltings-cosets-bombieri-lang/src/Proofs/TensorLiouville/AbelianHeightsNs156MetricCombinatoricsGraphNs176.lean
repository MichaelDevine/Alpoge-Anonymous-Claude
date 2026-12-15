module
public import Proofs.AbelianHeights.AbelianHeightsNs156FieldAbelianHeightsField
public import Proofs.TensorLiouville.MatrixLinearNs1572PrimeSpectrumIdeal

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open AbcStatement Arithmetic2.V.EffectiveForm MatrixLinearNs1572

section Metric

variable {α : Type} [PseudoMetricSpace α]

def CombinatoricsGraphNs176 {n : ℕ} (g : ℕ) (S : Set α) (p : Fin n → α) : Prop :=
  Function.Injective p ∧ (∀ i, p i ∈ S) ∧ ∀ i j, AbelianHeightsFieldNs g (p i) (p j)

def TensorLiouvilleNs52 {n : ℕ} (b : ℕ) (T : Set α) (p : Fin n → α) : Prop :=
  ∀ z ∈ T, ∀ i, AbelianHeightsFieldNs b z (p i)

def IsEuclidInjMemPred (n g b : ℕ) (S Γ : Set α) : Prop :=
  ∀ (u : Fin n → α) (w : Fin 5 → α), CombinatoricsGraphNs176 g (S ∩ Γ) u → Function.Injective w →
    (∀ j, w j ∈ S \ Γ) → TensorLiouvilleNs52 g (Set.range w) u → TensorLiouvilleNs52 b (S ∩ Γ) u

end Metric

def IsEuclidEuclidExistsPred (Γ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = euclidAbsDef a b c) ∨
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def IsEuclidPropPred (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p : Fin 20 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsEuclidExistsPred S ∧ CombinatoricsGraphNs176 g S p ∧ ¬ Collinear ℝ {p 0, p 1, p 2}

def CoreArithmeticFieldNs8 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))), IsEuclidExistsPred S → ∀ a b c : ℝ,
    (a ≠ 0 ∨ b ≠ 0) → IsEuclidInjMemPred 2 g (B g) S (euclidAbsDef a b c)

def CoreArithmeticFieldNs4 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))), IsEuclidExistsPred S →
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
      IsEuclidInjMemPred 3 g (B g) S (Metric.sphere c r)

def CoreArithmeticFieldNs14 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    IsEuclidPropPred g S p → TensorLiouvilleNs52 (B g) S p ∨ ∃ Γ, IsEuclidEuclidExistsPred Γ ∧
      (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧ TensorLiouvilleNs52 (B g) (S \ Γ) p

def CoreArithmeticFieldNs38 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    IsEuclidPropPred g S p → (∃ Γ, IsEuclidEuclidExistsPred Γ ∧ (S \ Γ).encard ≤ 4) ∨ TensorLiouvilleNs52 (B g) S p

def CoreArithmeticFieldNs34 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    IsEuclidPropPred g S p →
      (∃ Γ, IsEuclidEuclidExistsPred Γ ∧ (S \ Γ).encard ≤ 4 ∧ TensorLiouvilleNs52 (B g) (S \ Γ) p) ∨
        TensorLiouvilleNs52 (B g) S p

def CoreArithmeticFieldNs18 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    IsEuclidPropPred g S p → (∃ Γ, IsEuclidEuclidExistsPred Γ ∧ (S \ Γ).encard ≤ 4) ∨ S.encard ≤ B g

def CoreArithmeticFieldNs28 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    IsEuclidPropPred g S p → ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ B g ∧
      ∀ z ∈ S, MvPolynomial.eval (fun i => z i) P = 0

def CoreArithmeticFieldNs26 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    IsEuclidPropPred g S p → ∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ →
      ∃ y, Metric.ball y (ρ / (B g + 1)) ⊆ Metric.ball x ρ \ S

def CoreArithmeticFieldNs12 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Fin 4 → ℚ × ℚ), Function.Injective P →
    (∀ i, AbelianHeightsFieldNs6 g (P i).1 ∧ AbelianHeightsFieldNs6 g (P i).2) → ∀ x y : ℚ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = t ^ 2) → Exceptional (B g) ![x, y]

def CoreArithmeticFieldNs30 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Fin 4 → ℚ × ℚ), Function.Injective P → IsTensorLiouvilleExistsPred20 P →
    (∀ i, AbelianHeightsFieldNs6 g (P i).1 ∧ AbelianHeightsFieldNs6 g (P i).2) → ∀ x y : ℝ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = (t : ℝ) ^ 2) →
        Exceptional (B g) ![x, y]

def CoreArithmeticFieldNs44 (b : ℕ) : Prop :=
  ∀ x y : ℝ, (∃ t : ℚ, x ^ 2 + y ^ 2 = (t : ℝ) ^ 2) →
    (∃ t : ℚ, (x - 1) ^ 2 + y ^ 2 = (t : ℝ) ^ 2) → (∃ t : ℚ, x ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) →
      (∃ t : ℚ, (x - 1) ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) → Exceptional b ![x, y]

def sumDef_630 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := core_arithmetic_le_lem_1038 (IsAbsExistsPred38 A) 12

end Corollaries.AbelianHeightsNs156
