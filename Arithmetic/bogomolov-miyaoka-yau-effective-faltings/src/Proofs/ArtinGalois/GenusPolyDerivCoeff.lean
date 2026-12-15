import Proofs.CoreArithmetic.GenusPolynomialRingsEq

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace Arithmetic2.MilnorWood.Genus
open Cone

def PolyDerivCoeffStruct : Prop := ∀ (K₁ K : Type) [Field K₁] [Field K] [Algebra K₁ K] (V : ValuationSubring K) (y : K)
  (F : Polynomial K₁), IntermediateField.adjoin K₁ {y} = ⊤ → F.Monic → (∀ i, algebraMap K₁ K (F.coeff i) ∈ V) →
  Polynomial.aeval y F = 0 → V.valuation (Polynomial.aeval y F.derivative) = 1 → V.valuation (y - 1) < 1 →
    ∀ h ∈ V, ∃ a : K₁, V.valuation (h - algebraMap K₁ K a) < 1

def PolynomialRingsNs106 : Prop := ∀ (L K : Type) [Field L] [Field K] (O : ValuationSubring L) (g : ℕ) (D : CoreArithmeticNs2430 O g)
  [Algebra (D.map O.subtype).ring K] [IsFractionRing (D.map O.subtype).ring K], D.CoreArithmeticModelNs →
  ∃ (V : ValuationSubring K) (red : V →+* (ResidueField O)⸨X⸩), (∀ h, red h = 0 ↔ V.valuation (h : K) < 1) ∧
    ∀ y : (D.map O.subtype).ring, (algebraMap _ K y ∈ V ↔ ConvexMeasureNs78 O y.1) ∧
      (∀ y₀ ∈ D.ring, y₀.map O.subtype = y.1 → ∃ h : V, (h : K) = algebraMap _ K y ∧ red h = y₀.map (residue O)) ∧
      (y ≠ 0 → ∃ (a : L) (y₀ : O⸨X⸩), y₀ ∈ D.ring ∧ y₀.map (residue O) ≠ 0 ∧ y.1 = a • y₀.map O.subtype)

def IsArtinGaloisLePred : Prop := ∀ (L : Type) [Field L] (O : ValuationSubring L) (g : ℕ) (D : CoreArithmeticNs2430 O g) (D' : CoreArithmeticNs2430 L g)
  (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩), 0 < g → IsUnit (small g : O) → D.CoreArithmeticModelNs → D'.CoreArithmeticModelNs → D'.PolynomialRingsNs74 → (D.map O.subtype).MatrixLinearNs62 D' 1 Φ →
    (∀ p ∈ matrixLinearDef_1268 g, O.valuation (D'.c p.1 p.2) < 1) → (D.map (residue O)).ArtinGaloisNs2700

def ConvexMeasureNs1770 : Prop := ∀ g S₀ Q co cell, 0 < g → ArtinGaloisNs138 g S₀ Q co cell → ∀ (L : Type) [Field L] [CharZero L],
  (∀ C : CoreArithmeticNs2430 L g, C.IsForm S₀ → (Q.IsWittSubspacePropPred52 (C.combinatorics_graph_eq_of_finrank_lem co) ↔ C.CoreArithmeticNs946 fun _ : Unit => 1) ∧
    (∀ S : Subring L, IsUnit (small g : S) → (∀ p, C.combinatorics_graph_eq_of_finrank_lem co p ∈ S) → ∃ C₀ : CoreArithmeticNs2430 S g, C₀.IsForm S₀ ∧ C₀.map S.subtype = C) ∧
    (Q.CombinatoricsGraphNs2 (C.combinatorics_graph_eq_of_finrank_lem co) → ∃ (r : ℕ) (C' : Fin r → CoreArithmeticNs2430 L g), C.IsPolynomialRingsExistsPred114 C')) ∧
  (∀ C C' : CoreArithmeticNs2430 L g, C.CoreArithmeticModelNs → C'.CoreArithmeticModelNs → C.PolynomialRingsNs74 → C'.PolynomialRingsNs74 → C.card_le_of_prime_lem_16 = C'.card_le_of_prime_lem_16 → C.combinatorics_graph_eq_of_finrank_lem co = C'.combinatorics_graph_eq_of_finrank_lem co → C = C') ∧
  ∀ (O : ValuationSubring L) (D : CoreArithmeticNs2430 L g) S, IsUnit (small g : O) → D.CoreArithmeticModelNs → D.PolynomialRingsNs74 → D.card_le_of_prime_lem_16 = cell S →
    (∀ p, D.combinatorics_graph_eq_of_finrank_lem co p ∈ O) → ∃ D₀ : CoreArithmeticNs2430 O g, D₀.CoreArithmeticModelNs ∧ D₀.map O.subtype = D ∧
      ((∃ l, O.valuation (MvPolynomial.aeval (D.combinatorics_graph_eq_of_finrank_lem co) (Q.δ S l)) = 1) ↔ D₀.CoreArithmeticNs946 fun _ : Unit => 1)

def PolynomialRingsStruct76 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C D : CoreArithmeticNs2430 R g), 0 < g → C.CoreArithmeticModelNs →
  (∀ (μ : Rˣ) C' D' S b, C.CoreArithmeticNs2712 μ C' → D.CoreArithmeticNs2712 μ D' → C.CoreArithmeticNs3540 S b D → ∃ b', C'.CoreArithmeticNs3540 S b' D') ∧
  (∀ μ Φ, D.CoreArithmeticModelNs → C.MatrixLinearNs62 D μ Φ → (C.CoreArithmeticNs946 fun _ : Unit => 1) → D.CoreArithmeticNs946 fun _ : Unit => 1) ∧
  ((C.CoreArithmeticNs946 fun _ : Unit => 1) → ∀ (L : Type) [Field L] (ρ : R →+* L), ¬ (C.map ρ).ArtinGaloisNs2700)

def IsArtinGaloisEqPred1136 : Prop := IsPolynomialRingsLtPred120 System.CoreArithmeticNs134

def ArtinGaloisCoreNs2 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (w : FinitePlace F) (O : Subring F), (∀ a, a ∈ O ↔ w a ≤ 1) → ∀ v ∈ MatrixLinearNs110.InjSurjStruct E {w},
  ∃ (O' K' L : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (_ : Field K') (_ : Algebra O' K') (_ : IsFractionRing O' K') (_ : Field L)
    (ρ : O →+* O') (ρ' : F →+* K') (τ : K' →+* L) (ι : E →+* L), (algebraMap O' K').comp ρ = ρ'.comp O.subtype ∧
      τ.comp ρ' = ι.comp (algebraMap F E) ∧ ∀ (a : E) (b : K'), ι a = τ b →
        (v a ≤ 1 ↔ b ∈ (algebraMap O' K').range) ∧ ∃ c : F, v a = v (algebraMap F E c)

def IsFinPlaceIffPred : Prop := ∀ g S₀ Q co cell, 0 < g → ArtinGaloisNs138 g S₀ Q co cell → ∀ (F : Type) [Field F] [NumberField F]
  (C : CoreArithmeticNs2430 F g) (S : Set (FinitePlace F)), C.IsForm S₀ → (∀ w ∉ S, ∃ (O : Subring F) (D : CoreArithmeticNs2430 O g) (μ : Fˣ)
    (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.CoreArithmeticModelNs ∧ D.CoreArithmeticNs946 (fun _ : Unit => 1) ∧ C.MatrixLinearNs62 (D.map O.subtype) μ Ψ) →
    Q.AbsStruct18 (C.combinatorics_graph_eq_of_finrank_lem co) S

def IsContEqPred8 : Prop := ∀ (n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (U : MatrixLinearNs626 X n)
  (V : MatrixLinearNs626 Y 1) (ι : Y → X) (A : TowerConstants X) (ψ θ : X → ℝ), U.IsMvpolyPolyAbsNeZeroPred2 → V.IsMvpolyPolyAbsNeZeroPred2 → ContinuousOn ι V.Ω →
  Set.MapsTo ι V.Ω U.Ω → (∀ i, V.MatrixLinearNs1264 fun y => U.p (ι y) i) → U.ConvexMeasureAlgebraNs ψ → U.ConvexMeasureAlgebraNs θ → U.Le 0 θ → A.MatrixLinearStruct6 U ψ →
  A.IsCoreArithmeticIffPred86 U θ → V.Le (θ ∘ ι) 0 → V.Le (ψ ∘ ι) 0 ∧ V.Le 0 (ψ ∘ ι)

def IsArtinGaloisEqPred696 : Prop := IsArtinGaloisEqPred1136 ∧ IsPolynomialRingsExistsPred390 ∧ IsPolynomialRingsEqPred664 ∧ IsCoreArithmeticEqPred2678

end Arithmetic2.MilnorWood.Genus
