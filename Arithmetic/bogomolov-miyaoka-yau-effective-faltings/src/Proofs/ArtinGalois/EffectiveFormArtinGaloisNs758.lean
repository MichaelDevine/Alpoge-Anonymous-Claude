module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

@[expose] public section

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
  AlgOfSize (G g) E.y (a + b) ∧ AlgOfSize (G g) E.y (a * b) ∧ AlgOfSize (G g) E.y (-a) ∧ AlgOfSize (G g) E.y a⁻¹ ∧
    (∀ i, AlgOfSize (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) E.y (m : E.K)

def WittSubspaceNs60 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, AlgOfSize g E.y (w l)) → QuotOfSize g w x → AlgOfSize (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g → (∀ i j, AlgOfSize g E.y (M i j)) →
    AlgOfSize (G g) E.y M.det

def Count2 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.ConvexMeasureNs1988 g z →
  Fintype.card E.τ < Fintype.card ι → Exceptional (G g) z

def WittSubspaceStruct6 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.ConvexMeasureNs1988 g z →
  ¬ AlgebraicIndependent ℚ z → Exceptional (G g) z

def ArtinGaloisNs148 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def CoreArithmeticNs2974 : Prop := ∀ (g : ℕ) (τ : Type) [Fintype τ] (W : Polynomial (MvPolynomial τ ℤ)) (q : MvPolynomial τ ℤ),
  Fintype.card τ ≤ g → W.Monic → PolynomialRingsNs1488 g W → W.eval q = 0 → Bounded2 (G g) q

def ArtinGaloisNs1836 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (x : E.K), Fintype.card E.τ ≤ g → x ∈ gen E.y → AlgOfSize g E.y x →
  QuotOfSize (G g) E.y x

def MatrixLinearNs724 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι] (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ AlgOfSize g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧ AlgOfSize g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def IsSubmoduleSumExistsPred : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (L : IntermediateField ℚ E.K) (ι : Type) [Fintype ι] (z : ι → E.K)
  (x : E.K), (∀ i, E.y i ∈ L) → E.ConvexMeasureNs1988 g z → AlgOfSize g E.y x → x ∈ Submodule.span L (Set.range z) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize (G g) E.y (c j)) ∧ x = ∑ j, c j * z j

def Quot : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.ConvexMeasureNs1988 g w →
  AlgOfSize g E.y x → x ∈ gen w → QuotOfSize (G g) w x

def Span : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K),
  E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g z → AlgOfSize g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ AlgOfSize (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def ConvexMeasureNs18 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (x : E.K), AlgOfSize g E.y x → ∃ P : MvPolynomial (Option E.τ) ℤ,
  Bounded2 (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def IsArtinGaloisEqPred4 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K), E.ConvexMeasureNs1988 g (fun i => D (E.y i)) →
  AlgOfSize g E.y x → AlgOfSize (G g) E.y (D x)

def IsMvpolyPolyExistsPred : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι) (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, AlgOfSize g E.y (w l)) → Bounded2 g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧ Bounded2 (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def IsMvpolyPolyCardLePred22 : Prop := ∀ (g : ℕ) (ι : Type) [Fintype ι] (f : Option ι → MvPolynomial ι ℤ), Fintype.card ι ≤ g →
  (∀ o, Bounded2 g (f o)) → Exceptional (G g) f

def IsMvpolyPolyPrimeExistsPred54 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (h : MvPolynomial ι ℤ) (g : ℕ), IsMvpolyPolyPropPred238 T ρ x →
  Exceptional g (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) →
    AlgOfSize g (fun t : T => x t) (aeval x h)

def ArtinGaloisNs90 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, Bounded2 g (ρ i)) → IsMvpolyPolyPropPred238 T ρ x →
    ∀ l, AlgOfSize (G g) (fun t : T => x t) (x l)

def PolynomialRingsNs292 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.ConvexMeasureNs1988 (G g) (fun k => ∑ i, ℓ k i * z i) ∧
    AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def MvpolyPolyCoeffStruct20 : Prop := ∀ (κ K ι : Type) [Field κ] [Field K] [Algebra κ K] [Finite ι] (z : ι → K) (x : K) (g : ℕ)
  (P : MvPolynomial (Option ι) κ), AlgebraicIndependent κ z → IsIntegral (Algebra.adjoin κ (Set.range z)) x → P ≠ 0 →
  P.totalDegree ≤ g → aeval (fun o : Option ι => o.elim x z) P = 0 →
    ∃ W : Polynomial (MvPolynomial ι κ), W.Monic ∧ W.natDegree ≤ g ∧ (∀ k, (W.coeff k).totalDegree ≤ g) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def Integral : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K)
  (x : E.K), E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g z → AlgOfSize g E.y x → IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, AlgOfSize (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def CoreArithmeticNs148 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (w : ι → E.K),
  E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, AlgOfSize (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def CoreArithmeticNs134 : Prop := CoreArithmeticNs1630 G ∧ WittSubspaceNs60 G ∧ WittSubspaceStruct6 G ∧ ArtinGaloisNs148 G ∧ Quot G ∧ Span G ∧ ConvexMeasureNs18 G ∧ IsArtinGaloisEqPred4 G ∧
  IsMvpolyPolyExistsPred G ∧ ArtinGaloisNs90 G ∧ Integral G ∧ CoreArithmeticNs148 G

def IsArtinGaloisEqPred1264 : Prop := ∀ G G', Lift G G' → CoreArithmeticNs1630 G'
def IsArtinGaloisEqPred2130 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → CoreArithmeticNs1630 G → WittSubspaceNs60 G'
def IsArtinGaloisEqPred1396 : Prop := ∀ G G', Lift G G' → Count2 G'
def PolynomialRingsSimpleNs2 : Prop := ∀ G G', Lift G G' → CoreArithmeticNs1630 G → Count2 G → WittSubspaceStruct6 G'
def IsArtinGaloisEqPred316 : Prop := ∀ G G', Lift G G' → WittSubspaceStruct6 G → ArtinGaloisNs148 G'
def IsArtinGaloisEqPred1354 : Prop := ∀ G G', Lift G G' → CoreArithmeticNs2974 G'
def IsArtinGaloisEqPred1146 : Prop := ∀ G G', Lift G G' → CoreArithmeticNs2974 G → ArtinGaloisNs1836 G'
def IsArtinGaloisEqPred1724 : Prop := ∀ G G', Lift G G' → CoreArithmeticNs1630 G → WittSubspaceNs60 G → MatrixLinearNs724 G'
def IsArtinGaloisEqPred1190 : Prop := ∀ G G', Lift G G' → CoreArithmeticNs1630 G → MatrixLinearNs724 G → IsSubmoduleSumExistsPred G'
def IsArtinGaloisEqPred1382 : Prop := ∀ G G', Lift G G' → WittSubspaceNs60 G → WittSubspaceStruct6 G → ArtinGaloisNs1836 G → IsSubmoduleSumExistsPred G → Quot G'
def IsPolynomialRingsEqPred952 : Prop := ∀ G G', Lift G G' → CoreArithmeticNs1630 G → WittSubspaceNs60 G → WittSubspaceStruct6 G → MatrixLinearNs724 G → IsSubmoduleSumExistsPred G → Quot G → Span G'
def IsArtinGaloisEqPred906 : Prop := ∀ G G', Lift G G' → ConvexMeasureNs18 G'
def IsArtinGaloisEqPred1222 : Prop := ∀ G G', Lift G G' → CoreArithmeticNs1630 G → WittSubspaceNs60 G → ConvexMeasureNs18 G → IsArtinGaloisEqPred4 G'
def IsArtinGaloisEqPred198 : Prop := ∀ G G', Lift G G' → WittSubspaceNs60 G → IsMvpolyPolyExistsPred G'
def IsArtinGaloisEqPred314 : Prop := ∀ G G', Lift G G' → Count2 G → IsMvpolyPolyCardLePred22 G'
def IsArtinGaloisEqPred990 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyPrimeExistsPred54 → IsMvpolyPolyCardLePred22 G → ArtinGaloisNs90 G'
def IsArtinGaloisEqPred1960 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → CoreArithmeticNs1630 G → ArtinGaloisNs148 G → PolynomialRingsNs292 G'
def IsArtinGaloisEqPred2224 : Prop := ∀ G G', Lift G G' → MvpolyPolyCoeffStruct20 → WittSubspaceNs60 G → ArtinGaloisNs148 G → Span G →
  PolynomialRingsNs292 G → Integral G'
def IsArtinGaloisEqPred1636 : Prop := ∀ G G', Lift G G' → WittSubspaceNs60 G → ArtinGaloisNs148 G → CoreArithmeticNs148 G'

def IsArtinGaloisEqPred2006 : Prop := IsArtinGaloisEqPred1264 → IsArtinGaloisEqPred2130 → IsArtinGaloisEqPred1396 → PolynomialRingsSimpleNs2 → IsArtinGaloisEqPred316 → IsArtinGaloisEqPred1354 → IsArtinGaloisEqPred1146 →
  IsArtinGaloisEqPred1724 → IsArtinGaloisEqPred1190 → IsArtinGaloisEqPred1382 → IsPolynomialRingsEqPred952 → IsArtinGaloisEqPred906 → IsArtinGaloisEqPred1222 → IsArtinGaloisEqPred198 → IsArtinGaloisEqPred314 → IsMvpolyPolyPrimeExistsPred54 → IsArtinGaloisEqPred990 →
  IsArtinGaloisEqPred1960 → MvpolyPolyCoeffStruct20 → IsArtinGaloisEqPred2224 → IsArtinGaloisEqPred1636 → ∀ G G', CoreArithmeticNs78 3 G G' → CoreArithmeticNs134 G'

end PolynomialRingsNs10
end Arithmetic2.V.EffectiveForm
