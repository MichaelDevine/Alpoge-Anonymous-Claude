module
public import Proofs.PolynomialRings.PolynomialRingsNs70CutOutIn

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.Core
open AbcStatement NumberField Height MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

def MvpolyPolyStruct388 : Prop := ∀ (U T F : Type) [Field F] (c : U → F) (H : MvPolynomial (U ⊕ T) ℤ), H ≠ 0 →
  aeval (Sum.elim (fun j => C (c j)) X) H ≠ (0 : MvPolynomial T F) ∨
    ∃ h : MvPolynomial U ℤ, h ≠ 0 ∧ (∀ g, Bounded2 g H → Bounded2 g h) ∧ aeval c h = 0

def IsMvpolyPolyCardExistsPred2 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : MatrixLinearStateNs σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.PolynomialRingsNs10 g → S.ArtinGaloisNs1958 c t →
  ∀ H : MvPolynomial (S.U ⊕ S.T) ℤ, Bounded2 g H → aeval (S.ncard_supp_eq_zero_of_lin_indep_lem c t) H = 0 →
    aeval (Sum.elim (fun j : S.U => C (c j)) X) H ≠ (0 : MvPolynomial S.T F) →
    ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G g) ∧ S'.ArtinGaloisNs1958 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧ S'.T.card < S.T.card

def IsMvpolyPolyCardExistsPred36 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : MatrixLinearStateNs σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.PolynomialRingsNs10 g → S.ArtinGaloisNs1958 c t →
  ∀ h : MvPolynomial S.U ℤ, h ≠ 0 → Bounded2 g h → aeval (fun j : S.U => c j) h = 0 →
    ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G g) ∧ S'.ArtinGaloisNs1958 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧ S'.T = S.T ∧
      S'.U.card < S.U.card

def IsCardExistsPred10 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : MatrixLinearStateNs σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.PolynomialRingsNs10 g → S.ArtinGaloisNs1958 c t →
  ∀ r : ℝ, (IsMvpolyPolyExistsPred246 g r fun i : S.T => t i) → ∃ (S' : MatrixLinearStateNs σ) (c' : S'.γ → F), S'.PolynomialRingsNs10 (G g) ∧ S'.ArtinGaloisNs1958 c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def IsPolynomialRingsEqPred1180 : Prop := PolynomialRingsNs70.CutOutInWeight → ∀ G G', Lift G G' → IsMvpolyPolyCardExistsPred2 G'
def IsPolynomialRingsEqPred240 : Prop := PolynomialRingsNs70.CutOutInWeight → ∀ G G', Lift G G' → IsMvpolyPolyCardExistsPred36 G'
def PolynomialRingsNs2056 : Prop := PolynomialRingsNs70.CutOutInWeight → ∀ G G', Lift G G' → IsCardExistsPred10 G'

end Arithmetic2.Variants.PolynomialRingsNs966.Core
