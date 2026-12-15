module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

def PolynomialRingsNs930 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K),
  (AlgOfSize g y a → AlgOfSize g y (-a) ∧ AlgOfSize (2 * g) y a⁻¹) ∧ (∀ i, AlgOfSize 1 y (y i)) ∧
    ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (g + 1) y (m : K)

def IsMvpolyPolyExistsPred262 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (a : E.K), AlgOfSize g E.y a →
  ∃ (c : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), Bounded2 g c ∧ aeval E.y c ≠ 0 ∧ W.Monic ∧
    PolynomialRingsNs1488 (g * g) W ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y c * a) = 0

def MvpolyPolyMatrixStruct34 : Prop := ∀ {τ ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial τ ℤ)) (s : ℕ),
  (∀ i j, Bounded2 s (M i j)) → PolynomialRingsNs1488 ((Fintype.card ι + s + 1) ^ 2) M.charpoly

def LinearRecurrenceNs88 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ))
  (α β : K), V.Monic → W.Monic → PolynomialRingsNs1488 n V → PolynomialRingsNs1488 n W → V.eval₂ (aeval y).toRingHom α = 0 →
    W.eval₂ (aeval y).toRingHom β = 0 → ∃ (N : ℕ) (S P : Matrix (Fin N) (Fin N) (MvPolynomial τ ℤ)), N ≤ n ^ 2 ∧
      (∀ i j, Bounded2 (2 * n) (S i j) ∧ Bounded2 (2 * n) (P i j)) ∧
      S.charpoly.eval₂ (aeval y).toRingHom (α + β) = 0 ∧ P.charpoly.eval₂ (aeval y).toRingHom (α * β) = 0

def PolynomialRingsNs1306 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (s : ℕ) (c : MvPolynomial τ ℤ)
  (W : Polynomial (MvPolynomial τ ℤ)) (x : K), Bounded2 s c → aeval y c ≠ 0 → W.Monic → PolynomialRingsNs1488 s W →
    W.eval₂ (aeval y).toRingHom (aeval y c * x) = 0 → AlgOfSize ((s + 2) ^ 2) y x

def IsLinearRecurrenceEqPred100 : Prop :=
  PolynomialRingsNs930 → IsMvpolyPolyExistsPred262 → MvpolyPolyMatrixStruct34 → LinearRecurrenceNs88 → PolynomialRingsNs1306 → IsArtinGaloisEqPred1264

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
