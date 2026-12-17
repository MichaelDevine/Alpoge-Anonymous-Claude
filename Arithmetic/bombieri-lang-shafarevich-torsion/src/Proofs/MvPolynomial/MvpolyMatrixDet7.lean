module
public import Proofs.NumberField.NumberFieldMvpolyPoly39

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2236

open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype

def aux_sym_14 {N : ℕ} {μ : Type} (rel : μ → MvPolynomial (Fin N) ℤ) (B : Finset (Fin N)) (e : B → μ) :
    MvPolynomial (Fin N) ℤ :=
  (Matrix.of fun i j : B => pderiv (j : Fin N) (rel (e i))).det

def mvpolyCoeffDef_10 : Prop := AuxNs5786 → ∀ (K : Type) [Field K] [CharZero K] (N n : ℕ) (z : Fin N → K)
  (b : Fin (n + 2) → Fin N) (rel : ℕ → MvPolynomial (Fin N) ℤ) (Δ : MvPolynomial (Fin (n + 2)) ℤ),
  AlgebraicIndependent ℚ (z ∘ b) → (∀ k, IsIntegral (AuxNs2876.subalgebraDef_35 (z ∘ b)) (z k)) →
  IsIntegrallyClosed (AuxNs2876.subalgebraDef_35 z) →
  RingHom.ker (aeval (R := ℚ) z) = Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) →
  Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0 →
    ∃ r : MvPolynomial (Fin (n + 1)) ℚ, r ≠ 0 ∧ rename (b ∘ Fin.succ) r ∈
      Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪
        {map (Int.castRingHom ℚ) (rename b Δ)} ∪
        {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (aux_sym_14 rel B e)})

def mvpolyIdealCardDef_2 : Prop := ∀ G, aux_sym_8606 G → AuxNs2876.AuxNs403 G → ∀ (g N m : ℕ) (κ : Type) [Fintype κ]
  (f : κ → MvPolynomial (Fin N) ℤ) (b : Fin m → Fin N), N + m + card κ ≤ g → (∀ j, aux_sym_388 g (f j)) →
  (∃ r : MvPolynomial (Fin m) ℚ, r ≠ 0 ∧ rename b r ∈ AuxNs2876.mvpolyIdealDef_4 ℚ f) →
    ∃ r : MvPolynomial (Fin m) ℤ, r ≠ 0 ∧ aux_sym_388 (G^[9] g) r ∧ rename b r ∈ Ideal.span (Set.range f)

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2236
