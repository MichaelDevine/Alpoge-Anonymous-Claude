module
public import Proofs.MvPolynomial.MvpolyLogSum
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs66
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 aux_sym_5167.AuxNs6785.AuxNs100

def mvpolyPolyAevalDef_8 {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → Polynomial ℚ, (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧
    ∀ F ∈ I, aeval p F = 0

def AuxNs5628 (V : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, aeval (fun i => (x i : ℚ)) F = 0) ∧ ¬ mvpolyPolyAevalDef_8 I x) →
      (T.card : ℝ) ≤ V n * X ^ (1 / (n + 1) : ℝ)

variable {Z : Type} {r s : ℕ}

def auxDef_7928 (ρ : Fin s → MvPolynomial (Z ⊕ (Fin r ⊕ Fin s)) ℤ) (z : Z → ℚ) (H : MvPolynomial (Fin r) ℚ) :
    Set (MvPolynomial (Fin (r + s)) ℚ) :=
  insert (rename (fun a => finSumFinEquiv (.inl a)) H)
    (Set.range fun i => rename finSumFinEquiv (aeval (Sum.elim (fun j => C (z j)) X) (ρ i)))

def aux_sym_6064 (G : ℕ → ℕ) (g : ℕ) (z : Z → ℚ) [Fintype Z] (m : ℕ) (X : ℝ) : ℝ :=
  (1 / (g + 1) : ℝ) * (∑ j, Height.logHeight₁ (z j) + m * Real.log X) + G (g + 1)

def finsetCardDef_9 : Prop := ∀ (G V : ℕ → ℕ), auxDef_1089 G → AuxNs5628 V → ∀ (g r s : ℕ) (Z : Type) [Fintype Z]
  (ρ : Fin s → MvPolynomial (Z ⊕ (Fin r ⊕ Fin s)) ℤ) (z : Z → ℚ) (X : ℝ) (T : Finset (Fin r ⊕ Fin s → ℤ)),
    Fintype.card (Z ⊕ (Fin r ⊕ Fin s)) ≤ g → (∀ i, aux_sym_388 g (ρ i)) → 1 ≤ X →
    (∀ x ∈ T, ∀ l, |(x l : ℝ)| ≤ X) → (∀ x ∈ T, ∃ v, auxDef_11051 ρ z (fun l => (x l : ℚ)) v) →
    (∀ x ∈ T, ∀ v, auxDef_11051 ρ z (fun l => (x l : ℚ)) v → ∃ (I : Fin r → Fin r ⊕ Fin s)
      (b : Nat.Primes → Fin r → Fin r ⊕ Fin s), matrixDetDef_2 (fun l => (x l : ℚ)) v I ≠ 0 ∧
        (∀ q, matrixDetDef_2 (fun l => (x l : ℚ)) v (b q) ≠ 0) ∧
        aux_sym_6064 G g z (r + s) X < logSumDef_15 z (fun l => (x l : ℚ)) v I b) →
    (∀ H : MvPolynomial (Fin r) ℚ, H ≠ 0 → H.totalDegree ≤ G g →
      ringKrullDim (MvPolynomial (Fin (r + s)) ℚ ⧸ Ideal.span (auxDef_7928 ρ z H)) ≤ 1 ∧
      ∀ x ∈ T, eval (fun a => (x (.inl a) : ℚ)) H = 0 →
        ¬ mvpolyPolyAevalDef_8 (auxDef_7928 ρ z H) fun m => x (finSumFinEquiv.symm m)) →
      (T.card : ℝ) ≤ V (G g + g) * X ^ (1 / (G g + g + 1) : ℝ)

def AuxNs908 : Prop := auxDef_2337 → finsetCardDef_9

end aux_sym_5167.AuxNs6785.AuxNs66
