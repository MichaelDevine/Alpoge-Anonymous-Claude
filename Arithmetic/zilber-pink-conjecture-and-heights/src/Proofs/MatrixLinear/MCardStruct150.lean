import Proofs.PolynomialRings.PureShimuraBoundsArtinGaloisNs818
import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.CoreArithmetic.PolynomialRingsNs1196PolynomialRingsChain
import Proofs.CoreArithmetic.MatrixLinearNs228CoreArithmeticNs4008

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832 Matrix MvPolynomial
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 WittSubspaceNs24 matrixMatrixDef_106 mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 ArtinGaloisNs1938 ArtinGaloisNs2378 ZetaLSeriesNs44 CoprimeValStruct)

def CardStruct150 (b : ℕ) : CoreArithmeticNs2402 := .adjoin ℚ {z | PolynomialRingsNs410 b z}
def IsAbsLtPred38 (b : ℕ) (P : ∀ p, CoreArithmeticNs226 p → Prop) : Prop := Ab b fun p V => ∀ h, P p ⟨V, h⟩
def ComplexAnalyticNs18 (b : ℕ) (P : ∀ p, CoreArithmeticNs226 p → Prop) : Prop := IsAbsLtPred38 b fun p v => ConvexMeasureNs1308 (CardStruct150 b) v.V p → P p v
section
variable {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644) (R : ℕ)
def polynomial_rings_eq_lem_4492 (x : T.X) : m.κ → ℂ := fun i => T.ev x (m.z i)
def IsMultiplicativeSpectrumPoint (f : T.R) : Prop := ∃ P : MvPolynomial m.κ AlgebraicNumbers, PolynomialRingsNs8 R P ∧ f = aeval m.z P
def PolynomialRingsNs90 (f : T.R) : Prop := ∃ Q : Polynomial T.R, Q.Monic ∧ Q.natDegree ≤ R ∧ (∀ i, IsMultiplicativeSpectrumPoint m R (Q.coeff i)) ∧ Q.eval f = 0
def MatrixLinearNs14 : Prop := ContainsSpecialLinear R ∧ Fintype.card m.κ ≤ R ∧ m.e ≤ R ∧ T.n ≤ R ∧ T.k ≤ R ∧ IsArtinGaloisEqPred1512 R (· ∈ Set.range (polynomial_rings_eq_lem_4492 m))
def ArtinGaloisNs2070 : Prop := MatrixLinearNs14 m R ∧ ∀ I, IsMultiplicativeSpectrumPoint m R (m.J I)
def CombinatoricsGraphNs270 (x : T.X) : Prop := IsArtinGaloisEqPred1018 ℂ R (polynomial_rings_eq_lem_4492 m x)
def PolynomialRingsNs1066 (m' : T.MatrixLinearNs1644) (g : T.G) : Prop := ∀ j, PolynomialRingsNs90 m R (T.ρ g⁻¹ (m'.z j))
def GeneralPosition (ξ : T.X) : Prop := Function.Injective (T.ev ξ)
def CoreArithmeticNs428 {T₀ : CombinatoricsGraphNs618} (m₀ : T₀.MatrixLinearNs1644) (L : MatrixLinearNs2280 T₀ T) : Prop := L.N ≤ R ∧ ∀ a i, PolynomialRingsNs90 m R (L.lam a (m₀.z i))
end
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def MatrixLinearStruct70 (P : ∀ T : CombinatoricsGraphNs618, T.MatrixLinearNs1644 → ℕ → Prop) : Prop := ∀ T m R, MatrixLinearNs14 m R → P T m R
def IsPolynomialRingsEqPred724 (P : ∀ T : CombinatoricsGraphNs618, T.MatrixLinearNs1644 → ℕ → Prop) : Prop := ∀ T m R, ArtinGaloisNs2070 m R → P T m R

def IsMatrixLinearEqPred1538 : Prop := K.ArtinGaloisNs2186 ℂ fun α β _ _ R => ∀ (a : α) (b : β) (c : ℂ), ArtinGaloisNs2632 ℂ R a b → ArtinGaloisNs2632 ℂ R (a, b) c → ArtinGaloisNs2632 ℂ (F R) a c
def IsPolynomialRingsExistsPred : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (A : Matrix μ ν (MvPolynomial σ AlgebraicNumbers)), ContainsSpecialLinear R → Fintype.card σ ≤ R →
  Fintype.card ν ≤ R → (∀ i j, PolynomialRingsNs8 R (A i j)) → Ab (F R) fun _ V => ∀ L, CardStruct150 R ≤ L → ∀ x, (∀ i a, ((A *ᵥ x) i).coeff a ∈ V.comap (algebraMap AlgebraicNumbers ℂ) ∧
    (((A *ᵥ x) i).coeff a).1 ∈ L) → ∃ y, A *ᵥ y = A *ᵥ x ∧ ∀ j a, ((y j).coeff a).1 ∈ V ∧ ((y j).coeff a).1 ∈ L
def IsPolynomialRingsExistsPred142 : Prop := MatrixLinearStruct70 fun T m R => (RingHom.ker (aeval m.z : MvPolynomial m.κ AlgebraicNumbers →ₐ[AlgebraicNumbers] T.R) = .span {P | PolynomialRingsNs8 (F R) P ∧ aeval m.z P = 0}) ∧
  (∃ ξ : T.X, GeneralPosition ξ) ∧ (∃ x, CombinatoricsGraphNs270 m (F R) x) ∧ ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (s : m.κ → ℤ), (∀ i, |s i| ≤ F R ∧ ∀ b, |π b i| ≤ F R) ∧
    let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
    AlgebraicIndependent AlgebraicNumbers x ∧ ∀ i, IsIntegral (Algebra.adjoin AlgebraicNumbers (Set.range x)) (m.z i) ∧ ∃ D ∈ Algebra.adjoin AlgebraicNumbers (Set.range x), D ≠ 0 ∧
      D * m.z i ∈ Algebra.adjoin AlgebraicNumbers (insert (∑ i, s i • m.z i) (Set.range x))
def IsMatrixLinearExistsPred330 : Prop := MatrixLinearStruct70 fun T m R => ∀ f, (∀ ξ, GeneralPosition ξ → ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (T.ev ξ f) → PolynomialRingsNs90 m (F R) f) ∧ (PolynomialRingsNs90 m R f →
  (∀ x, ArtinGaloisNs2632 ℂ (F R) (polynomial_rings_eq_lem_4492 m x) (T.ev x f)) ∧ (Ab R fun _ V => f ∈ m.B V ⊥) ∧ (∀ j ≤ R, T.PolynomialRingsNs64 j f → f ∈ T.polynomial_rings_exists_lem m.Γ → IsMultiplicativeSpectrumPoint m (F R) f) ∧
    ∃ A, MatrixLinearNs832.ConvexMeasureSitesNs m A ∧ f ∈ T.polynomial_rings_exists_lem A ∧ A.relIndex m.Γ ∣ R.factorial)
def IsMatrixExistsPred116 : Prop := MatrixLinearStruct70 fun T m R => ∀ (ι : Type) [Fintype ι] (u : ι → T.R), Fintype.card ι ≤ R → (∀ i, PolynomialRingsNs90 m R (u i)) →
  IsArtinGaloisEqPred1512 (F R) (· ∈ Set.range fun x => (polynomial_rings_eq_lem_4492 m x, fun i => T.ev x (u i)))
def ArtinGaloisNs220 {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644) {ι : Type} (a : ι → T.R) (f : T.R) : Prop :=
  ∃ q ∈ Algebra.adjoin AlgebraicNumbers (Set.range m.z ∪ Set.range a), q ≠ 0 ∧ q * f ∈ Algebra.adjoin AlgebraicNumbers (Set.range m.z ∪ Set.range a)
def ArtinGaloisStruct382 (P : ∀ (T : CombinatoricsGraphNs618) (_ : T.MatrixLinearNs1644) (_ : ℕ) (ι : Type) [Fintype ι], (ι → T.R) → Prop) : Prop := MatrixLinearStruct70 fun T m R =>
  ∀ (ι : Type) [Fintype ι] (a : ι → T.R), Fintype.card ι ≤ R → (∀ i, PolynomialRingsNs90 m R (a i) ∧ ∃ j ≤ R, T.PolynomialRingsNs64 j (a i)) → P T m R ι a
def IsDetCardNormExistsPred : Prop := ArtinGaloisStruct382 fun T m R _ _ a => ∃ s : Finset T.R, s.card ≤ F R ∧ (∀ u ∈ s, ArtinGaloisNs220 m a u ∧ PolynomialRingsNs90 m (F R) u ∧ ∃ j ≤ F R, T.PolynomialRingsNs64 j u) ∧
  ∀ f, ArtinGaloisNs220 m a f → f ∈ Submodule.span (m.A ⊤ ⊤) (s : Set T.R)
def IsAnalyticNormAbsExistsPred : Prop := ArtinGaloisStruct382 fun T m R ι _ a => ∀ (u : ι → T.R), ∀ j ≤ R, a ≠ 0 → (∀ i, T.PolynomialRingsNs64 j (u i) ∧ ArtinGaloisNs220 m a (u i) ∧ ∀ l, u i * a l = u l * a i) →
  (∀ x, ∃ i, T.ev x (u i) ≠ 0) → ∃ c : AlgebraicNumbers, c ≠ 0 ∧ ∀ i, PolynomialRingsNs90 m (F R) (c • u i)
def IsAnalyticDerivExistsPred : Prop := MatrixLinearStruct70 fun T m R => ∀ ξ (e : T.Ω →+* ℂ) (t t' : Fin T.n → T.F), GeneralPosition ξ → (∀ f, e (T.ι f) = T.ev ξ f) →
  ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (fun b => (e (T.φ (t b)), e (T.φ (t' b)))) → ArtinGaloisNs2632 ℂ (F R) (polynomial_rings_eq_lem_4492 m ξ) (e (T.convex_measure_eq_lem_7024 t' / T.convex_measure_eq_lem_7024 t))

def IsArtinGaloisExistsPred296 : Prop := IsPolynomialRingsEqPred724 fun T m R => ∃ π s d D, d ≤ F R ∧ T.PolynomialRingsNs64 d D ∧ ∀ b, F R ≤ b → m.PolynomialRingsNs30 (CardStruct150 b) ∧ Ab (F b) fun p V => m.CoreArithmeticNs3170 V (CardStruct150 b) π s p ∧
  ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), SchemesCurvesNs.ConvexMeasureNs1340 r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧
    ∀ j b, idealDerivDef_2 r j b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.PolynomialRingsNs64 (d + j) a.1 ∧ r D' * b = r a
def IsMatrixLinearEventuallyPred32 : Prop := MatrixLinearStruct70 fun T m R => (∀ m' g, MatrixLinearNs14 m' R → PolynomialRingsNs1066 m R m' g → PolynomialRingsNs1066 m' (F R) m g⁻¹ ∧ (∀ f, PolynomialRingsNs90 m' R f → PolynomialRingsNs90 m (F R) (T.ρ g⁻¹ f)) ∧
  (∀ x, CombinatoricsGraphNs270 m R x → CombinatoricsGraphNs270 m' (F R) (g • x)) ∧ Ab (F R) fun _ V => m.MatrixLinearNs62 V m' g) ∧ (∀ x, CombinatoricsGraphNs270 m R x → Ab R fun _ V => m.ArtinGaloisNs1088 V x) ∧
    (m.IsDiffMatrixExistsPred6 ⊤ → Ab (F R) fun _ V => m.IsDiffMatrixExistsPred6 V)
def MvpolyPolyTotDegStruct32 : Prop := MatrixLinearStruct70 fun T m R => ∀ (ι : Type) [Fintype ι] (f : T.R) (u : ι → T.R), Fintype.card ι ≤ R → PolynomialRingsNs90 m R f → (∀ i, PolynomialRingsNs90 m R (u i)) →
  ∀ P : ℕ → ValuationSubring ℂ → Prop, (P = fun _ V => ∀ x, ∃ i, V.valuation (T.ev x f) ≤ V.valuation (T.ev x (u i))) → IsPrimeValExistsPred4 P → Ab (F R) P
def IsMatrixLinearEqZeroPred14 : Prop := MatrixLinearStruct70 fun T m R => ∀ d ≤ R, ∀ X : Set T.X, (∀ x ∈ X, CombinatoricsGraphNs270 m R x) →
  (∀ f ∈ T.polynomial_rings_exists_lem m.Γ, T.PolynomialRingsNs64 d f → (∀ x ∈ X, T.ev x f = 0) → f = 0) → Ab (F R) fun _ V => IsValLtPred6 m V d X
def IsMatrixLinearIffPred126 : Prop := MatrixLinearStruct70 fun T m R => Ab (F R) fun _ V => ∀ x (k : CoreArithmeticNs2402) (σ : ℂ ≃+* ℂ), m.ArtinGaloisNs1088 V x → m.WittSubspaceNs42 k x →
  (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ a ∈ CardStruct150 (F R), σ a = a) → σ ∘ polynomial_rings_eq_lem_4492 m x = polynomial_rings_eq_lem_4492 m x →
    ∀ f, PolynomialRingsNs90 m R f → σ (T.ev x f) = T.ev x f
def IsMvpolyPolyExistsPred266 : Prop := MatrixLinearStruct70 fun T₁ m₁ R => ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644) (L : MatrixLinearNs2280 T T₁), MatrixLinearNs14 m R → CoreArithmeticNs428 m₁ R m L → Ab (F R) fun _ V =>
  (∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m₁.B V ⊥) ∧ ∀ y, m₁.ArtinGaloisNs1088 V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.ArtinGaloisNs1088 V (t • L.l y)
def IsMatrixDerivMemPred : Prop := MatrixLinearStruct70 fun T m R => ∀ (E : Set T.G) x, (∀ g ∈ E, g⁻¹ ∈ E) → m.Γ ≤ .closure (E ∩ m.Γ) →
  (∀ w : List T.G, (∀ g ∈ w, g ∈ E) → PolynomialRingsNs1066 m (F (R + w.length)) m w.prod) →
  (∀ j, ∀ f ∈ T.polynomial_rings_exists_lem m.Γ, T.PolynomialRingsNs64 j f → (∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0) → f = 0) → ∀ j ≤ R, ∀ f ∈ T.polynomial_rings_exists_lem m.Γ, T.PolynomialRingsNs64 j f →
    (∀ w : List T.G, w.length ≤ artinGaloisDef (IsCombinatoricsGraphLePred60 F) R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → f = 0

structure ArtinGaloisNs846 (R : ℕ) {T : CombinatoricsGraphNs618} {D D' : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (C : D'.LinearRecurrenceNs6) (M : ℕ) (m : T.MatrixLinearNs1644) : Prop where
  sz : ArtinGaloisNs818 D R ∧ ArtinGaloisNs818 D' R ∧ ConvexMeasureSitesNs M R ∧ ArtinGaloisNs2070 m R ∧ ∃ d, ArtinGaloisNs3002 D D' d α
  is : Is o α C M m
  core_arithmetic_eq_lem_2488 : ∀ σ y y' u, (∀ a ∈ CardStruct150 R, σ a = a) → C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) 1 → ∃ Φ, T.CoreArithmeticNs3736 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 N, α * o.mat g = matrixMatrixDef_106 γ.1 * α → g ∈ A) → ∀ x x' v,
      C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α (o.pr x)) (mvpoly_poly_eq_lem_4 α (o.pr x')) v → MatrixLinearNs774 (M * N) (v (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.CombinatoricsGraphNs820 σ Φ A x (s • x')
def IsMatrixExistsPred248 : Prop := ∀ (D : PolynomialRingsNs280) R (l : ℕ) (D' : Fin l → PolynomialRingsNs280) (α : ∀ i, Matrix (Fin (D' i).n) (Fin D.n) ℚ) (M : Fin l → ℕ), 0 < l → l ≤ R → ArtinGaloisNs818 D R →
  (∀ i, (∃ d, ArtinGaloisNs3002 D (D' i) d (α i)) ∧ ArtinGaloisNs818 (D' i) R ∧ ConvexMeasureSitesNs (M i) R) →
    ∃ (T : CombinatoricsGraphNs618) (o : ArtinGaloisNs300 T D), ∀ i, ∃ m, ArtinGaloisNs846 (F R) o (α i) (S.C (D' i)) (M i) m
def IsMatrixLinearEqPred678 : Prop := ∀ R T D D' (o : ArtinGaloisNs300 T D) α M m, ArtinGaloisNs846 R o α (S.C D') M m → (∀ D'' β M' m' g (η : Matrix (Fin (PolynomialRingsNs280.n D'')) (Fin (PolynomialRingsNs280.n D')) ℚ), ArtinGaloisNs846 R o β (S.C D'') M' m' → MatrixLinearNs1734 R η →
  η * α = β * o.mat g → PolynomialRingsNs1066 m (F R) m' g) ∧ ∀ y, D'.CombinatoricsGraphNs366 y → IsArtinGaloisEqPred1018 ℝ R y → ∃ x, mvpoly_poly_eq_lem_4 α (o.pr x) = y ∧ CombinatoricsGraphNs270 m (F R) x
def IsPolynomialRingsPropPred60 (P : ∀ (D : PolynomialRingsNs280) (_ : ℕ) (T : CombinatoricsGraphNs618), ArtinGaloisNs300 T D → T.MatrixLinearNs1644 → ℕ → Prop) : Prop := ∀ D M T o m R, ArtinGaloisNs846 R o 1 (S.C D) M m → P D M T o m R
def PolynomialRingsNs1156 {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} (ρ : SchemesCurvesNs.ArtinGaloisNs2632 D 𝔱) (R : ℕ) : Prop := One D 𝔱 ∧ MatrixLinearNs806.MatrixLinearNs1724 𝔱 R ∧ (∀ i, IsArtinGaloisEqPred1018 ℂ R (ρ.e i)) ∧ MatrixLinearNs1734 R (matrixMatrixDef_106 ρ.ω)
def CoreArithmeticNs1276 (D : PolynomialRingsNs280) (c : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 : MatrixLinearNs1520 D.n) (R : ℕ) : Prop := ArtinGaloisNs818 D R ∧ CoreArithmeticNs3762.ContainsSpecialLinear D c 𝔱 ∧ IsArtinGaloisEqPred1018 ℝ R c ∧ MatrixLinearNs806.MatrixLinearNs1724 𝔱 R
def IsMatrixLinearExistsPred172 : Prop := IsPolynomialRingsPropPred60 S fun D _ T o m R => ∀ D₁ M₁ T₁ (o₁ : ArtinGaloisNs300 T₁ D₁) m₁ α (z : IsPolynomialRingsEqPred490 D.n ℝ), ArtinGaloisNs846 R o₁ 1 (S.C D₁) M₁ m₁ → MatrixLinearNs1734 R α → IsArtinGaloisEqPred1018 ℝ R z →
  Top.SchemesCurvesNs922 D₁ D α z → MatrixLinearNs898 D₁ D α z → ∃ (T' : CombinatoricsGraphNs618) (m' : T'.MatrixLinearNs1644) (e : Ext m₁ m') (L : MatrixLinearNs2280 T T'), T'.IsCompactAbsExistsPred2 ∧ ArtinGaloisNs2070 m' R ∧ CoreArithmeticNs428 m' (F R) m L ∧
    (∀ y, o.pr (L.l y) = submoduleMatrixMatrixDef_2 α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.PolynomialRingsNs64 j f → D₁.ComplexAnalyticNs154 fun y => T'.ev (e.x.symm (o₁.sec y)) f
def IsPrimeEqZeroPred : Prop := ∀ D 𝔱 (ρ : SchemesCurvesNs.ArtinGaloisNs2632 D 𝔱) M r (w : CoreArithmeticNs226 r) (δ : Fin ρ.r → CoreArithmeticNs1920 D.n ℚ) f, One D 𝔱 → 0 < M → 3 ∣ M → r.Prime →
  (∀ σ, WittSubspaceNs24 w 𝔱 M (ρ.e (σ, 1)) (δ σ)) → D.ComplexAnalyticNs154 f →
  (∀ t ∈ Submonoid.closure (Set.range δ), ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, f (mvpoly_poly_eq_lem_4 t (arithmeticAction γ D.y₀)) = 0) → ∀ y ∈ D.X, f y = 0
def IsArtinGaloisExistsPred582 : Prop := IsPolynomialRingsPropPred60 S fun D _ T o m R => ∀ 𝔱 (ρ : SchemesCurvesNs.ArtinGaloisNs2632 D 𝔱), PolynomialRingsNs1156 ρ R → ∃ x, o.pr x = D.y₀ ∧ CombinatoricsGraphNs270 m (F R) x ∧ ∀ d ≤ R, ∀ f ∈ T.polynomial_rings_exists_lem m.Γ,
  T.PolynomialRingsNs64 d f → (∀ g, MatrixLinearNs1734 (F R) (o.mat g) → Commute (o.mat g) (matrixMatrixDef_106 ρ.ω) → T.ev (g • x) f = 0) → f = 0
def IsComplexAnalyticLePred6 : Prop := ∀ D c 𝔱 R, CoreArithmeticNs1276 D c 𝔱 R → ∃ s : Finset (CoreArithmeticNs1920 D.n ℚ), s.card ≤ F R ∧ (∀ a ∈ s, MatrixLinearNs1734 (F R) a ∧ ∃ d, ArtinGaloisNs3002 D D d a) ∧
  IsAbsLtPred38 (F R) fun p v => ∀ (d : ℕ) g, d.Coprime p → ArtinGaloisNs3002 D D d g → ∃ a ∈ s, v.V.valuation (D.pm c * CoreArithmeticNs3762.coeff_deg_sum_mem_lem g⁻¹ * CoreArithmeticNs3762.coeff_deg_sum_mem_lem a * D.pm c +
    (1 - D.pm c) * CoreArithmeticNs3762.coeff_deg_sum_mem_lem g⁻¹ * CoreArithmeticNs3762.coeff_deg_sum_mem_lem a * (1 - D.pm c)).det = 1
def IsPrimeLePred48 : Prop := ∀ D c 𝔱 R r (w : CoreArithmeticNs226 r) m h δ, CoreArithmeticNs1276 D c 𝔱 R → r.Prime → r ≤ R → ArtinGaloisNs3002 D D r δ → WittSubspaceNs24 w 𝔱 m h δ → MatrixLinearNs1734 (F R) δ
def IsSubmoduleLtPred : Prop := ∀ (D : PolynomialRingsNs280) M R, ArtinGaloisNs818 D R → ConvexMeasureSitesNs M R → D.CoreArithmeticNs236 ⊤ D.y₀ → ∀ i, ∃ (s : Finset (matrixLinearDef_768 D.n)) (c : matrixLinearDef_768 D.n → ℚ),
  (∀ γ ∈ s, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M ∧ PolynomialRingsNs410 (F R) (c γ)) ∧ ad D.L ℚ (Pi.single i 1) = ∑ γ ∈ s, c γ • submoduleDef_162 γ
open NumberField in
def IsPolynomialRingsFrequentlyPred : Prop := ∀ R (L : CoreArithmeticNs2402) [NumberField L] [IsTotallyComplex L] (m : ℕ), ContainsSpecialLinear R → L ≤ CardStruct150 R → 0 < m → m ≤ R → ComplexAnalyticNs18 (F R) fun p _ =>
  ∀ w : Ideal (𝓞 L), w.IsMaximal → (p : 𝓞 L) ∈ w → ∃ a, Ideal.span {a} = w ∧ (m : 𝓞 L) ∣ a - 1
def IsFinrankNcardAbsLePred8 : Prop := ∀ D c 𝔱 m R, CoreArithmeticNs1276 D c 𝔱 R → 0 < m → m ≤ R → ComplexAnalyticNs18 (F R) fun _ v => ∀ h, CoreArithmeticNs966 𝔱 h → ∃ δ, WittSubspaceNs24 v 𝔱 m h δ
def CombinatoricsGraphNs520 : Prop := ∀ R, ContainsSpecialLinear R → (IsAbsLtPred38 (F R) fun p v => (∀ a ∈ CardStruct150 R, v.V.valuation a < 1 → a / p ∈ v.V) ∧
  ∀ σ, IsCoeffExistsPred14 v.V 1 σ ∨ (ConvexMeasureNs1308 (CardStruct150 R) v.V p ∧ IsCoeffExistsPred14 v.V p σ) → ∀ a ∈ CardStruct150 R, σ a = a) ∧ ∃ (r : ℕ) (w : CoreArithmeticNs226 r), r.Prime ∧ R < r ∧ r ≤ F R ∧ ConvexMeasureNs1308 (CardStruct150 R) w.V r
def CombinatoricsGraphNs560 : Prop := ∀ (D : PolynomialRingsNs280) c M R, ArtinGaloisNs818 D R → ConvexMeasureSitesNs M R → D.CombinatoricsGraphNs366 c → IsArtinGaloisEqPred1018 ℝ R c → ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ CardStruct150 (F R), σ a = a) →
  σ ((S.C D).ζ 3) = (S.C D).ζ 3 ∧ (∃ u, (S.C D).SchemesCurvesNs244 σ c c u) ∧ ∀ u, (S.C D).SchemesCurvesNs244 σ c c u → MatrixLinearNs774 M (u M) 1
def IsMatrixLinearExistsPred24 : Prop := ∀ (D : PolynomialRingsNs280) q R β, ArtinGaloisNs818 D R → q ≤ R → ArtinGaloisNs3002 D D q β → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearNs1734 (F R) (matrixMatrixDef_106 γ.1 * β)

def IsPrimeExistsPred136 : Prop := ∀ D D' R, ArtinGaloisNs818 D R → ArtinGaloisNs818 D' R → IsAbsLtPred38 (F R) fun p v =>
  (∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs2378 v (S.C D) (3 * M) 0 ∧ ∀ d ∈ IsSumEqZeroPred4 D.n p, ZetaLSeriesNs44 v (S.C D) (S.C D') (3 * M) 0 d) ∧
  (∀ d α y, ArtinGaloisNs3002 D D' d α → IsArtinGaloisExistsPred334 v (S.C D) y → IsArtinGaloisExistsPred334 v (S.C D') (mvpoly_poly_eq_lem_4 α y)) ∧ ∀ y ∈ D.X, D.sd y = 0 → IsArtinGaloisExistsPred334 v (S.C D) y
def IsAbsMemPred40 : Prop := ∀ D c 𝔱 m R, CoreArithmeticNs1276 D c 𝔱 R → 0 < m → m ≤ R → (IsAbsLtPred38 (F R) fun p v => ∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs1938 v (S.C D) M 0) ∧
  ComplexAnalyticNs18 (F R) fun r _ => ComplexAnalyticNs18 (F (R + r)) fun _ v => ∃ δ, CoprimeValStruct v (S.C D) r (3 * m) c 𝔱 δ
open CoreArithmeticNs3762 in
def ArtinGaloisStruct8 (Z : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K N}, ℕ → Set (MatrixDetStruct4 C s K N) → Prop) : Prop := ∀ D c 𝔱 m R, CoreArithmeticNs1276 D c 𝔱 R → 0 < m → m ≤ R →
  ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PureShimura.PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ) (r N₀ : ℕ) (K : CoreArithmeticNs2402) (𝒢 : Set (MatrixDetStruct4 (S.C D) s K N₀)), PolynomialRingsNs1196.IsCoreArithmeticEqPred2142 s H μ ∧ ConvexMeasurePermNs s.L (F R) ∧
    r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ N₀ ≤ F R ∧ K ≤ CardStruct150 (F R) ∧ Z (F R) 𝒢 ∧ CoreArithmeticNs912 (S.C D) s 𝒢 ∧
    ∀ (p : ℕ) [Fact p.Prime], F R < p → ∀ v : CoreArithmeticNs226 p, (∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs1938 v (S.C D) M 0) ∧ (ConvexMeasureNs1308 K v.V p →
      ∃ δ, CoprimeValStruct v (S.C D) r (3 * m) c 𝔱 δ ∧ (CoreArithmeticNs816 v → ∃ 𝒜 Φ, ArtinGaloisStruct174 v (S.C D) s H 𝒜 Φ 𝒢 r (3 * m) c 𝔱 δ))

end PureShimuraBounds.M
