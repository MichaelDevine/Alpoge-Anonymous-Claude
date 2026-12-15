module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

def MvpolyPolyTotDegStruct26 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] (P : MvPolynomial σ F) (D : ℕ),
  P ≠ 0 → P.totalDegree ≤ D → ∃ n : σ → ℕ, (∀ i, n i ≤ D) ∧ eval (fun i => (n i : F)) P ≠ 0

def MvpolyPolyTotDegStruct40 : Prop := ∀ (k K σ : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] (t : K)
  (z : σ → K) (P : MvPolynomial (Option σ) k) (D : ℕ), P ≠ 0 → P.totalDegree ≤ D →
    aeval (fun o : Option σ => o.elim t z) P = 0 →
      ∃ n : σ → ℕ, (∀ i, n i ≤ D) ∧ IsIntegral (Algebra.adjoin k (Set.range fun i => z i - (n i : K) * t)) t

def IsPolynomialRingsEqPred562 : Prop := MvpolyPolyTotDegStruct26 → MvpolyPolyTotDegStruct40

variable (G : ℕ → ℕ)

def IsPolynomialRingsExistsPred412 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K) (j : ι), E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g z → ¬ AlgebraicIndependent (gen c) z →
    ∃ n : ι → ℕ, (∀ i, n i ≤ G g ∧ AlgOfSize (G g) E.y (z i - (n i : E.K) * z j)) ∧
      IsIntegral (Algebra.adjoin (gen c) (Set.range fun i : {i // i ≠ j} => z i - (n i : E.K) * z j)) (z j)

def IsPolynomialRingsEqPred1294 : Prop :=
  ∀ G G', Lift G G' → CoreArithmeticNs1630 G → ArtinGaloisNs148 G → MvpolyPolyTotDegStruct40 → IsPolynomialRingsExistsPred412 G'

def PolynomialRingsNs772 : Prop := ∀ (F : ℕ → ℕ), Monotone F → (∀ b, b ≤ F b) → ∀ E : ArtinGaloisNs758,
  (∀ (b : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (j : ι), E.ConvexMeasureNs1988 b c → E.ConvexMeasureNs1988 b z →
    ¬ AlgebraicIndependent (gen c) z → ∃ n : ι → ℕ, (∀ i, n i ≤ F b ∧ AlgOfSize (F b) E.y (z i - (n i : E.K) * z j)) ∧
      IsIntegral (Algebra.adjoin (gen c) (Set.range fun i : {i // i ≠ j} => z i - (n i : E.K) * z j)) (z j)) →
  ∀ (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K), E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g z →
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.ConvexMeasureNs1988 (F^[Fintype.card ι] g) (fun k => ∑ i, ℓ k i * z i) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
      ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def IsPolynomialRingsEqPred1194 : Prop :=
  MvpolyPolyTotDegStruct26 → IsPolynomialRingsEqPred562 → IsPolynomialRingsEqPred1294 → PolynomialRingsNs772 → IsArtinGaloisEqPred1960

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
