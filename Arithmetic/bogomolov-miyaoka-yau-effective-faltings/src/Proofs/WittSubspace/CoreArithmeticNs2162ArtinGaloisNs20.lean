import Proofs.PolynomialRings.CoreArithmeticNs2162Value2
import Proofs.PolynomialRings.GenusAbelianHeightsNs314
import Proofs.ArtinGalois.GenusPolyDerivCoeff

noncomputable section

open MvPolynomial NumberField IsLocalRing Arithmetic2.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162
open Cone Genus

abbrev SchemesCurvesNs12.ArtinGaloisNs20 {R : Type} [CommRing R] {g n : ℕ} (M : SchemesCurvesNs12 R g n) : Prop := M.CoreArithmeticNs946 fun _ : Unit => 1

def PolynomialRingsNs2298 : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g a : ℕ) (D : CoreArithmeticNs2430 O g) (p : ℕ → K) (y : O⸨X⸩), D.CoreArithmeticModelNs → IsWittSubspacePropPred52 (D.map (algebraMap O K)) p →
  0 < a → y ∈ D.ring → CoreArithmeticEchelonNs2 a y → value_2 p (y.map (algebraMap O K)) ∈ (algebraMap O K).range →
    ∃ p₀, IsWittSubspacePropPred52 D p₀ ∧ algebraMap O K ∘ p₀ = p

def PolynomialRingsNs100 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : CoreArithmeticNs2430 R g) (p : ℕ → R), 0 < g → C.CoreArithmeticModelNs →
  (IsWittSubspacePropPred52 C p ↔ p 0 = 1 ∧ (∀ j ∈ C.card_le_of_prime_lem_16, p j = 0) ∧ (∀ j > 4 * g + 1, p j = p (2 * g) * p (j - 2 * g) -
      ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) * p l) ∧
    ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1, p a * p b = value_2 p (C.f a * C.f b)) ∧
  ∀ (C₀ : CoreArithmeticNs2430 R g) μ Φ p', C₀.CoreArithmeticModelNs → C₀.MatrixLinearNs62 C μ Φ → (∀ j ∈ C.card_le_of_prime_lem_16, p j = 0 ∧ p' j = 0) →
    (∀ l ≤ 4 * g + 1, value_2 p (Φ (C₀.f l)) = value_2 p' (Φ (C₀.f l))) → ∀ j ≤ 4 * g + 1, p j = p' j

def WittSubspaceStruct34 : Prop := ∀ (R : Type) [CommRing R] (g n : ℕ) (M : SchemesCurvesNs12 R g n), 0 < g → M.CoreArithmeticModelNs → M.MatrixLinearNs62 M 1 AlgEquiv.refl ∧
  (∀ μ : Rˣ, ∃ M' Φ, M'.CoreArithmeticModelNs ∧ M.CoreArithmeticNs2712 μ M' ∧ M.MatrixLinearNs62 M' μ Φ ∧ ∀ S, M.IsForm S → M'.IsForm S) ∧
  (∀ μ M' M'', M.CoreArithmeticNs2712 μ M' → M.CoreArithmeticNs2712 μ M'' → M' = M'') ∧
  (∀ D μ Φ, D.CoreArithmeticModelNs → M.MatrixLinearNs62 D μ Φ → D.MatrixLinearNs62 M μ⁻¹ Φ.symm ∧ (M.ArtinGaloisNs20 → D.ArtinGaloisNs20) ∧ (M.ArtinGaloisNs2700 → D.ArtinGaloisNs2700) ∧
    ∀ D' ν Ψ, D'.CoreArithmeticModelNs → D.MatrixLinearNs62 D' ν Ψ → M.MatrixLinearNs62 D' (μ * ν) (Φ.trans Ψ)) ∧
  (∀ μ M' D D' S b, M.CoreArithmeticNs2712 μ M' → D.CoreArithmeticNs2712 μ D' → M.CoreArithmeticNs3540 S b D → ∃ b', M'.CoreArithmeticNs3540 S b' D') ∧
  (IsUnit (small g : R) → ∀ S b C', M.toCoreArithmeticNs2430.CoreArithmeticNs3540 S b C' → ∃! p, M.CoreArithmeticNs3540 S b ⟨C', p⟩) ∧
  ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (M.map ρ).CoreArithmeticModelNs ∧ (∀ S b D, M.CoreArithmeticNs3540 S b D → (M.map ρ).CoreArithmeticNs3540 S (ρ ∘ b) (D.map ρ)) ∧
    ∀ D μ Φ, D.CoreArithmeticModelNs → M.MatrixLinearNs62 D μ Φ → ∃ Φ', (M.map ρ).MatrixLinearNs62 (D.map ρ) (Units.map (ρ : R →* R') μ) Φ'

def WittSubspaceStruct136 : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] (g n : ℕ) (M : SchemesCurvesNs12 K g n) (M' : ι → SchemesCurvesNs12 K g n) (D : SchemesCurvesNs12 O g n) (μ : Kˣ)
  (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), 0 < g → IsUnit (small g : O) → M.CoreArithmeticModelNs → M.IsPolynomialRingsExistsPred114 M' → D.CoreArithmeticModelNs →
  M.MatrixLinearNs62 (D.map (algebraMap O K)) μ Φ → ∃ (a : ι) (D' : SchemesCurvesNs12 O g n) (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩), D'.CoreArithmeticModelNs ∧
    (M' a).CoreArithmeticNs2712 μ (D'.map (algebraMap O K)) ∧ D.MatrixLinearNs62 D' 1 Ψ

def IsMvpolyPolyIffPred32 : Prop := IsInjLtPred fun g {N} S co => ∃ E : Fin (IsPolynomialRingsEqPred900 g) → MvPolynomial (Fin N ⊕ Fin (4 * g + 2)) ℤ,
  (∀ i, Bounded2 (IsPolynomialRingsEqPred900 g) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (C : CoreArithmeticNs2430 L g) (v : Fin (4 * g + 2) → L),
    C.IsForm S → ((∀ i, aeval (Sum.elim (C.combinatorics_graph_eq_of_finrank_lem co) v) (E i) = 0) ↔ ∃ p, IsWittSubspacePropPred52 C p ∧ ∀ j, p j.1 = v j)

def HeightTransfer : Prop := IsInjLtPred fun g {N} S co => ∃ (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin N ⊕ Fin (2 * g)) ℤ),
  small g ^ e ≤ 2 ^ IsPolynomialRingsEqPred900 g ∧ (∀ l j, Bounded2 (IsPolynomialRingsEqPred900 g) (T l j)) ∧ ∀ (L R : Type) [Field L] [CharZero L] [CommRing R]
    (ρ : L →+* R) (C : CoreArithmeticNs2430 L g) (b : Fin (2 * g) → R) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), C.IsForm S → IsCoeffEqZeroPred6 1 Φ →
    Φ ((C.map ρ).polynomial_rings_eq_lem_74 b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∀ l ≤ 4 * g + 1, ∀ j,
      aeval (Sum.elim (ρ ∘ C.combinatorics_graph_eq_of_finrank_lem co) b) (T l j) = small g ^ e * (Φ ((C.map ρ).f l)).coeff (-(j : ℤ))

def IsWittSubspaceEqPred164 (g n : ℕ) : ℕ := ex^[3] (IsPolynomialRingsEqPred900 (g + n))

def IsInjLtPred2 (P : ∀ (g n : ℕ) {N : ℕ}, Finset ℕ → (Fin N → WittSubspaceNs16 n) → Prop) : Prop :=
  ∀ (g n N : ℕ) (S : Finset ℕ) (co : Fin N → WittSubspaceNs16 n), 0 < g → IsCardLePred18 g S → Function.Injective co →
    Set.range co = matrixLinearDef_1230 g n → P g n S co

def IsMvpolyPolyIffPred24 : Prop := IsInjLtPred2 fun g n {N} S co => ∃ E : Fin (IsWittSubspaceEqPred164 g n) → MvPolynomial (Fin N) ℤ,
  (∀ i, Bounded2 (IsWittSubspaceEqPred164 g n) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
    (∀ i, aeval x (E i) = 0) ↔ ∃ M : SchemesCurvesNs12 L g n, M.IsForm S ∧ M.wittSubspaceDef_20 ∘ co = x

def IsMvpolyPolyExistsPred104 : Prop := IsInjLtPred2 fun g n {N} S co => ∃ δ : Fin (IsWittSubspaceEqPred164 g n) → MvPolynomial (Fin N) ℤ,
  (∀ l, Bounded2 (IsWittSubspaceEqPred164 g n) (δ l)) ∧ ∀ (R : Type) [CommRing R] (D : SchemesCurvesNs12 R g n), IsUnit (small g : R) → D.CoreArithmeticModelNs →
    D.PolynomialRingsNs74 → D.card_le_of_prime_lem_16 = S → D.CoreArithmeticNs946 fun l => aeval (D.wittSubspaceDef_20 ∘ co) (δ l)

def IsMvpolyPolyIffPred18 : Prop := IsInjLtPred2 fun g n {N} S₀ co => ∀ S, IsCardLePred18 g S →
  ∃ P : Fin (IsWittSubspaceEqPred164 g n) → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ, (∀ i, Bounded2 (IsWittSubspaceEqPred164 g n) (P i)) ∧
    ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (M : SchemesCurvesNs12 L g n), M.IsForm S₀ →
      ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
        ((∃ D, (M.map ρ).CoreArithmeticNs3540 S b D ∧ D.wittSubspaceDef_20 ∘ co = z) ↔
          ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ M.wittSubspaceDef_20 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
        {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ M.wittSubspaceDef_20 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

def MatrixLinearNs28 : Prop := ∀ g n S₀ Q co cell, 0 < g → ArtinGaloisNs138 g n S₀ Q co cell → ∀ (L : Type) [Field L] [CharZero L],
  (∀ M : SchemesCurvesNs12 L g n, M.IsForm S₀ → (Q.IsWittSubspacePropPred52 (M.wittSubspaceDef_20 ∘ co) ↔ M.ArtinGaloisNs20) ∧
    (∀ S : Subring L, IsUnit (small g : S) → (∀ p, M.wittSubspaceDef_20 (co p) ∈ S) →
      ∃ M₀ : SchemesCurvesNs12 S g n, M₀.IsForm S₀ ∧ M₀.map S.subtype = M) ∧
    (Q.CombinatoricsGraphNs2 (M.wittSubspaceDef_20 ∘ co) → ∃ (r : ℕ) (M' : Fin r → SchemesCurvesNs12 L g n), M.IsPolynomialRingsExistsPred114 M')) ∧
  (∀ M M' : SchemesCurvesNs12 L g n, M.CoreArithmeticModelNs → M'.CoreArithmeticModelNs → M.PolynomialRingsNs74 → M'.PolynomialRingsNs74 → M.card_le_of_prime_lem_16 = M'.card_le_of_prime_lem_16 →
    M.wittSubspaceDef_20 ∘ co = M'.wittSubspaceDef_20 ∘ co → M = M') ∧
  ∀ (O : ValuationSubring L) (D : SchemesCurvesNs12 L g n) S, IsUnit (small g : O) → D.CoreArithmeticModelNs → D.PolynomialRingsNs74 → D.card_le_of_prime_lem_16 = cell S →
    (∀ p, D.wittSubspaceDef_20 (co p) ∈ O) → ∃ D₀ : SchemesCurvesNs12 O g n, D₀.CoreArithmeticModelNs ∧ D₀.map O.subtype = D ∧
      ((∃ l, O.valuation (aeval (D.wittSubspaceDef_20 ∘ co) (Q.δ S l)) = 1) ↔ D₀.ArtinGaloisNs20)

def IsFinPlaceEqPred4 : Prop := IsPolynomialRingsLtPred120 System.CoreArithmeticNs134

def IsValPrimeSpectrumSchemeExistsPred {F : Type} [Field F] [NumberField F] {g n : ℕ} (M : SchemesCurvesNs12 F g n) (w : FinitePlace F) : Prop :=
  ∃ (O : Subring F) (D : SchemesCurvesNs12 O g n) (μ : Fˣ) (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.CoreArithmeticModelNs ∧ D.ArtinGaloisNs20 ∧
    M.MatrixLinearNs62 (D.map O.subtype) μ Ψ

def IsFinPlaceLtPred : Prop := ∀ g n S₀ Q co cell, 0 < g → ArtinGaloisNs138 g n S₀ Q co cell → ∀ (F : Type) [Field F] [NumberField F]
  (M : SchemesCurvesNs12 F g n) (S : Set (FinitePlace F)), M.IsForm S₀ → (∀ w ∉ S, IsValPrimeSpectrumSchemeExistsPred M w) → Q.AbsStruct18 (M.wittSubspaceDef_20 ∘ co) S

def FinPlaceInjStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F),
  0 < g → IsPointedCurve g A → Function.Injective χ → ∃ M : SchemesCurvesNs12 F g n, M.IsForm M.card_le_of_prime_lem_16 ∧ M.ArtinGaloisNs20 ∧
    (∀ w : FinitePlace F, MarkedReduction g χ w.1 → IsValPrimeSpectrumSchemeExistsPred M w) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (D : SchemesCurvesNs12 E g n) Ψ (μ : E) (v : AbsoluteValue E ℝ), D.CoreArithmeticModelNs →
      (M.map (algebraMap F E)).MatrixLinearNs62 D 1 Ψ → μ ≠ 0 → (∀ j ∈ Set.Icc (2 * g) (4 * g),
        (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) → ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v ι μ

structure IsMvpolyPolyDegLtPred4 : Prop where
  witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134
  core_arithmetic_prop_of_finrank_compact_lem : IsContExistsPred10
  sums : MatrixLinearNs110.FinPlaceInjStruct4
  cells : PolynomialRingsNs50.ConvexMeasureNs20
  matrix_linear_le_of_mvpoly_poly_lem_2 : MatrixLinearNs1498
  norm : MvpolyPolySurjStruct4
  IsMvpolyPolyCardExistsPred10 : IsLogExpLePred10
  polynomial_rings_mem_of_has_deriv_deriv_lem : IsMvpolyPolySurjExistsPred
  root : PolynomialRingsStruct398
  point : IsMvpolyPolyIffPred22
  discr : IsMvpolyPolyExistsPred286
  form : IsMvpolyPolyIffPred34
  maximal : IsArtinGaloisLePred
  scale : Genus.PolynomialRingsStruct76
  discr_log_prime_le_lem : ArtinGaloisCoreNs2
  bounded : IsContEqPred8

def IsArtinGaloisEqPred696 : Prop := CoreArithmeticStruct500 ∧ WittSubspaceStruct34 ∧ PolynomialRingsStruct124 ∧ MatrixLinearNs28 ∧ IsWittSubmoduleMatrixLePred ∧ IsFinPlaceEqPred4 ∧ IsPolynomialRingsExistsPred390 ∧
  IsPolynomialRingsEqPred664 ∧ IsPolynomialRingsEqPred1182 ∧ IsPolynomialRingsEqPred756

end Arithmetic2.MilnorWood.CoreArithmeticNs2162
