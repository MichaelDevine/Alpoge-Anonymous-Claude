module
public import Proofs.PolynomialRings.MatrixLinearNs2836MvpolyPolyPred44

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs882

open MvPolynomial Arithmetic2.V.EffectiveForm Fintype

def mvpolyPolyMvpolyDef {N : ℕ} {μ : Type} (rel : μ → MvPolynomial (Fin N) ℤ) (B : Finset (Fin N)) (e : B → μ) :
    MvPolynomial (Fin N) ℤ :=
  (Matrix.of fun i j : B => pderiv (j : Fin N) (rel (e i))).det

def IsMvpolyPolyEqPred78 : Prop := MatrixLinearNs2424 → ∀ (K : Type) [Field K] [CharZero K] (N n : ℕ) (z : Fin N → K)
  (b : Fin (n + 2) → Fin N) (rel : ℕ → MvPolynomial (Fin N) ℤ) (Δ : MvPolynomial (Fin (n + 2)) ℤ),
  AlgebraicIndependent ℚ (z ∘ b) → (∀ k, IsIntegral (ArtinGaloisNs1256.matrixLinearDef_1596 (z ∘ b)) (z k)) →
  IsIntegrallyClosed (ArtinGaloisNs1256.matrixLinearDef_1596 z) →
  RingHom.ker (aeval (R := ℚ) z) = Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) →
  Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0 →
    ∃ r : MvPolynomial (Fin (n + 1)) ℚ, r ≠ 0 ∧ rename (b ∘ Fin.succ) r ∈
      Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪
        {map (Int.castRingHom ℚ) (rename b Δ)} ∪
        {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (mvpolyPolyMvpolyDef rel B e)})

def IsMvpolyPolyIdealExistsPred24 : Prop := ∀ G, CoreArithmeticNs3170 G → ArtinGaloisNs1256.PolynomialRingsNs100 G → ∀ (g N m : ℕ) (κ : Type) [Fintype κ]
  (f : κ → MvPolynomial (Fin N) ℤ) (b : Fin m → Fin N), N + m + card κ ≤ g → (∀ j, Bounded2 g (f j)) →
  (∃ r : MvPolynomial (Fin m) ℚ, r ≠ 0 ∧ rename b r ∈ ArtinGaloisNs1256.mvpolyPolyIdealDef_16 ℚ f) →
    ∃ r : MvPolynomial (Fin m) ℤ, r ≠ 0 ∧ Bounded2 (G^[9] g) r ∧ rename b r ∈ Ideal.span (Set.range f)

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs882
