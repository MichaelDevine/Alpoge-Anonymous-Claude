import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170Part3

section

noncomputable section
namespace Arithmetic2.V.EffectiveForm
open MvPolynomial

structure ArtinGaloisNs758 : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Type
  [fintype : Fintype τ]
  y : τ → K
  indep : AlgebraicIndependent ℚ y

attribute [instance] ArtinGaloisNs758.field ArtinGaloisNs758.charZero ArtinGaloisNs758.fintype

def ArtinGaloisNs758.ConvexMeasureNs1988 (E : ArtinGaloisNs758) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) : Prop :=
  Fintype.card E.τ ≤ g ∧ Fintype.card ι ≤ g ∧ ∀ l, AlgOfSize g E.y (w l)

abbrev gen {ι K : Type} [Field K] [CharZero K] (w : ι → K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)

namespace PolynomialRingsNs10
variable (G : ℕ → ℕ)

def CoreArithmeticNs1630 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (a b : E.K), AlgOfSize g E.y a → AlgOfSize g E.y b →
  AlgOfSize (G g) E.y (a + b) ∧ AlgOfSize (G g) E.y (a * b) ∧ AlgOfSize (G g) E.y (-a) ∧
      AlgOfSize (G g) E.y a⁻¹ ∧
    (∀ i, AlgOfSize (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) E.y (m : E.K)

def WittSubspaceNs60 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, AlgOfSize g E.y (w l)) → QuotOfSize g w x →
      AlgOfSize (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g →
      (∀ i j, AlgOfSize g E.y (M i j)) →
    AlgOfSize (G g) E.y M.det

def WittSubspaceStruct6 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.ConvexMeasureNs1988 g z →
  ¬ AlgebraicIndependent ℚ z → Exceptional (G g) z

def ArtinGaloisNs148 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K),
  E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ,
      Bounded2 (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def MatrixLinearNs724 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι]
    (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ AlgOfSize g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧
      AlgOfSize g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def Quot : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.ConvexMeasureNs1988 g w →
  AlgOfSize g E.y x → x ∈ gen w → QuotOfSize (G g) w x

def Span : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K) (x : E.K),
  E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g z → AlgOfSize g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ AlgOfSize (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def ConvexMeasureNs18 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (x : E.K), AlgOfSize g E.y x → ∃ P :
    MvPolynomial (Option E.τ) ℤ,
  Bounded2 (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def IsArtinGaloisEqPred4 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K),
    E.ConvexMeasureNs1988 g (fun i => D (E.y i)) →
  AlgOfSize g E.y x → AlgOfSize (G g) E.y (D x)

def IsMvpolyPolyExistsPred : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι)
    (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, AlgOfSize g E.y (w l)) → Bounded2 g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧
      Bounded2 (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def ArtinGaloisNs90 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, Bounded2 g (ρ i)) →
      IsMvpolyPolyPropPred238 T ρ x →
    ∀ l, AlgOfSize (G g) (fun t : T => x t) (x l)

def Integral : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K)
  (x : E.K), E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g z → AlgOfSize g E.y x →
      IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, AlgOfSize (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def CoreArithmeticNs148 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (w : ι → E.K),
  E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, AlgOfSize (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l,
        w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def CoreArithmeticNs134 : Prop := CoreArithmeticNs1630 G ∧ WittSubspaceNs60 G ∧ WittSubspaceStruct6 G ∧ ArtinGaloisNs148 G ∧ Quot G ∧ Span G ∧
    ConvexMeasureNs18 G ∧ IsArtinGaloisEqPred4 G ∧
  IsMvpolyPolyExistsPred G ∧ ArtinGaloisNs90 G ∧ Integral G ∧ CoreArithmeticNs148 G

end PolynomialRingsNs10
end Arithmetic2.V.EffectiveForm
