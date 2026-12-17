module
public import Proofs.NumberField.NumberFieldMvpolyPoly81
public import Proofs.NumberField.NumberFieldMvpolyPoly82

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3904

section Metric

variable {α : Type} [PseudoMetricSpace α]

def AuxNs1289 {n : ℕ} (g : ℕ) (S : Set α) (p : Fin n → α) : Prop :=
  Function.Injective p ∧ (∀ i, p i ∈ S) ∧ ∀ i j, AuxNs654 g (p i) (p j)

def AuxNs1615 {n : ℕ} (b : ℕ) (T : Set α) (p : Fin n → α) : Prop :=
  ∀ z ∈ T, ∀ i, AuxNs654 b z (p i)

def auxDef_7439 (n g b : ℕ) (S Γ : Set α) : Prop :=
  ∀ (u : Fin n → α) (w : Fin 5 → α), AuxNs1289 g (S ∩ Γ) u → Function.Injective w →
    (∀ j, w j ∈ S \ Γ) → AuxNs1615 g (Set.range w) u → AuxNs1615 b (S ∩ Γ) u

end Metric

def euclideanDistDef_2 (Γ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = euclideanDef_2 a b c) ∨
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def euclideanDef_5 (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p : Fin 20 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  euclideanDistDef_3 S ∧ AuxNs1289 g S p ∧ ¬ Collinear ℝ {p 0, p 1, p 2}

def AuxNs2116 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))), euclideanDistDef_3 S → ∀ a b c : ℝ,
    (a ≠ 0 ∨ b ≠ 0) → auxDef_7439 2 g (B g) S (euclideanDef_2 a b c)

def AuxNs1776 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))), euclideanDistDef_3 S →
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
      auxDef_7439 3 g (B g) S (Metric.sphere c r)

def AuxNs2573 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    euclideanDef_5 g S p → AuxNs1615 (B g) S p ∨ ∃ Γ, euclideanDistDef_2 Γ ∧
      (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧ AuxNs1615 (B g) (S \ Γ) p

def AuxNs5266 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    euclideanDef_5 g S p → (∃ Γ, euclideanDistDef_2 Γ ∧ (S \ Γ).encard ≤ 4) ∨ AuxNs1615 (B g) S p

def AuxNs5214 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    euclideanDef_5 g S p →
      (∃ Γ, euclideanDistDef_2 Γ ∧ (S \ Γ).encard ≤ 4 ∧ AuxNs1615 (B g) (S \ Γ) p) ∨
        AuxNs1615 (B g) S p

def AuxNs3415 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    euclideanDef_5 g S p → (∃ Γ, euclideanDistDef_2 Γ ∧ (S \ Γ).encard ≤ 4) ∨ S.encard ≤ B g

def AuxNs5092 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    euclideanDef_5 g S p → ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ B g ∧
      ∀ z ∈ S, MvPolynomial.eval (fun i => z i) P = 0

def AuxNs4697 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    euclideanDef_5 g S p → ∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ →
      ∃ y, Metric.ball y (ρ / (B g + 1)) ⊆ Metric.ball x ρ \ S

def AuxNs2494 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Fin 4 → ℚ × ℚ), Function.Injective P →
    (∀ i, AuxNs4904 g (P i).1 ∧ AuxNs4904 g (P i).2) → ∀ x y : ℚ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = t ^ 2) → aux_sym_6190 (B g) ![x, y]

def AuxNs5135 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Fin 4 → ℚ × ℚ), Function.Injective P → auxDef_4662 P →
    (∀ i, AuxNs4904 g (P i).1 ∧ AuxNs4904 g (P i).2) → ∀ x y : ℝ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = (t : ℝ) ^ 2) →
        aux_sym_6190 (B g) ![x, y]

def AuxNs6078 (b : ℕ) : Prop :=
  ∀ x y : ℝ, (∃ t : ℚ, x ^ 2 + y ^ 2 = (t : ℝ) ^ 2) →
    (∃ t : ℚ, (x - 1) ^ 2 + y ^ 2 = (t : ℝ) ^ 2) → (∃ t : ℚ, x ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) →
      (∃ t : ℚ, (x - 1) ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) → aux_sym_6190 b ![x, y]

def aux_sym_10775 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := aux_sym_1745 (auxDef_780 A) 12

end AuxNs3019.AuxNs1893
