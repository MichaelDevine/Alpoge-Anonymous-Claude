import Proofs.ArtinGalois.SmoothCurveOver

noncomputable section
namespace Arithmetic2.SmoothCurve
open MilnorWood Module IntermediateField Polynomial TensorProduct KaehlerDifferential IsLocalRing

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def IsChart (B : Subalgebra R K) (z : K) : Prop :=
  IsFractionRing B K ∧ ∃ h : z ∈ B, (aeval (⟨z, h⟩ : B) : R[X] →ₐ[R] B).toRingHom.Etale

structure IsAbsExistsPred288 (𝒜 : Set (Subalgebra R K × K)) : Prop where
  artin_galois_eq_lem_7100 : ∀ c ∈ 𝒜, IsChart c.1 c.2
  cover : ∀ W : ValuationSubring K, Over R W → ∃ c ∈ 𝒜, (c.1 : Set K) ⊆ W
  separated : ∀ W : ValuationSubring K, ∀ c ∈ 𝒜, ∀ c' ∈ 𝒜, (c.1 : Set K) ⊆ W → (c'.1 : Set K) ⊆ W →
    ∀ b ∈ c'.1, ∃ s ∈ c.1, W.valuation s = 1 ∧ s * b ∈ c.1

def Dominates (W : ValuationSubring K) (A : Set K) : Prop := A ⊆ W ∧ ∀ f ∈ A, W.valuation f = 1 → f⁻¹ ∈ A

def MvpolyPolyStruct58 (ψ : K) (A : Subalgebra R K) (t : K) : Prop :=
  t ∈ A ∧ ∀ a ∈ A, (∃ c : R, c ≠ 0 ∧ c • (a * ψ) ∈ A) ↔ ∃ a' ∈ A, a = t * a'

end

structure ArtinGaloisNs80 : Type 1 where
  O : Type
  F : Type
  K : Type
  [ring : CommRing O]
  [domain : IsDomain O]
  [discrete : IsDiscreteValuationRing O]
  [small : Field F]
  [abs_le_lem_2164 : Field K]
  [algebra₁ : Algebra O F]
  [algebra₂ : Algebra F K]
  [val_fld_4412 : Algebra O K]
  [tower : IsScalarTower O F K]
  [fraction : IsFractionRing O F]
  [val_fld_6646 : PerfectField F]
  [val_fld_556 : PerfectField (ResidueField O)]
  function : IsFunctionField F K
  artin_galois_iff_of_mvpoly_poly_lem_72 : Set (Subalgebra O K × K)
  atlas : IsAbsExistsPred288 artin_galois_iff_of_mvpoly_poly_lem_72

attribute [instance] ArtinGaloisNs80.ring ArtinGaloisNs80.domain ArtinGaloisNs80.discrete ArtinGaloisNs80.small ArtinGaloisNs80.abs_le_lem_2164 ArtinGaloisNs80.algebra₁ ArtinGaloisNs80.algebra₂
  ArtinGaloisNs80.val_fld_4412 ArtinGaloisNs80.tower ArtinGaloisNs80.fraction ArtinGaloisNs80.val_fld_6646 ArtinGaloisNs80.val_fld_556

abbrev ArtinGaloisNs80.PolynomialRingsStruct14 (M : ArtinGaloisNs80) : Type := ResidueField M.O

structure CoreArithmeticNs1128 (M : ArtinGaloisNs80) : Type 1 where
  V : ValuationSubring M.K
  L : Type
  [field : Field L]
  [algebra : Algebra M.PolynomialRingsStruct14 L]
  ρ : V →+* L
  combinatorics_graph_eq_lem_462 : Function.Surjective ρ
  base : Over M.O V
  const : ∀ a, ρ ⟨_, base a⟩ = algebraMap M.PolynomialRingsStruct14 L (residue M.O a)
  generic : ∃ c ∈ M.artin_galois_iff_of_mvpoly_poly_lem_72, (c.1 : Set M.K) ⊆ V ∧ ∃ z : V, z.1 = c.2 ∧ Transcendental M.PolynomialRingsStruct14 (ρ z)

attribute [instance] CoreArithmeticNs1128.field CoreArithmeticNs1128.algebra

structure MatrixLinearStruct96 {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) (Q : ValuationSubring Γ.L) (A : Subalgebra M.O M.K) : Prop where
  base : Over M.PolynomialRingsStruct14 Q
  le : (A : Set M.K) ⊆ Γ.V
  image : Γ.ρ '' {f | f.1 ∈ A} = Q
  unit : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) = 1 → f.1⁻¹ ∈ A
  noetherian : IsNoetherianRing A
  tensor_liouville_exists_lem_34 : ∀ f ∈ Γ.V, ∀ a : M.O, a ≠ 0 → a • f ∈ A → f ∈ A
  normal : ∀ f, (∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P → f ∈ P) → ∃ a : M.O, a ≠ 0 ∧ a • f ∈ A
  artin_galois_eq_lem_7100 : ∃ c ∈ M.artin_galois_iff_of_mvpoly_poly_lem_72, c.1 ≤ A ∧ ∀ f ∈ A, ∃ s ∈ c.1, s ≠ 0 ∧ s⁻¹ ∈ A ∧ s * f ∈ c.1

def IsMvpolyPolyNeZeroPred8 {M : ArtinGaloisNs80} (ψ : M.K) (A : Subalgebra M.O M.K) (x : M.K) : Prop :=
  ∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P → ψ ∉ P → ψ * x ∈ P

structure MatrixLinearDefsNs {M : ArtinGaloisNs80} (Γ : CoreArithmeticNs1128 M) (ψ : M.K) : Type where
  A : ValuationSubring Γ.L → Subalgebra M.O M.K
  t : ValuationSubring Γ.L → Γ.V
  S : Finset (ValuationSubring Γ.L)
  germ : ∀ Q, Over M.PolynomialRingsStruct14 Q → MatrixLinearStruct96 Γ Q (A Q) ∧ MvpolyPolyStruct58 ψ (A Q) (t Q).1
  divisor : IsMvpolyPolyMatrixIffPred4 M.PolynomialRingsStruct14 (fun Q => Γ.ρ (t Q)) S

def SchemesCurvesStruct192 : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] [Field K]
  [Algebra R K] (B : Subalgebra R K) (z : K), IsChart B z →
    IsNoetherianRing B ∧ IsIntegrallyClosed B ∧ Algebra.FiniteType R B ∧ Transcendental R z

def IdealStruct20 : Prop := ∀ (k B L : Type) [Field k] [CommRing B] [Algebra k B] [Field L] [Algebra k L] (z : B)
  (χ : B →ₐ[k] L), (aeval z : k[X] →ₐ[k] B).toRingHom.Etale → Transcendental k (χ z) → IsFractionRing χ.range L →
    ArtinGaloisStruct650 χ.range ∧ IsDerivCoeffExistsPred2 k (χ z) ∧ FiniteDimensional k⟮χ z⟯ L ∧
      ∃ e, IsIdempotentElem e ∧ RingHom.ker χ = Ideal.span {e}

def PolynomialRingsNs1204 : Prop := ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (z : B),
  (aeval z : R[X] →ₐ[R] B).toRingHom.Etale → ∃ δ : Derivation R B B, δ z = 1 ∧ ∀ b, D R B b = δ b • D R B z

def IdealStruct : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], ∃ (O' : Type)
  (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O'),
    IsAdicComplete (maximalIdeal O') O' ∧ (maximalIdeal O).map (algebraMap O O') = maximalIdeal O' ∧
      Module.FaithfullyFlat O O' ∧ ∀ (n : ℕ) (y : O'), ∃ x, y - algebraMap O O' x ∈ maximalIdeal O' ^ n

def SchemesCurvesStruct200 (P : ∀ (O F : Type) [CommRing O] [IsLocalRing O] [Field F] [Algebra O F], Prop) : Prop :=
  ∀ (O F : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F], P O F

def Bounded2 : Prop := SchemesCurvesStruct200 fun O F _ _ _ _ => IsAdicComplete (maximalIdeal O) O → ∀ (E : Type) [AddCommGroup E]
  [Module F E] [Module O E] [IsScalarTower O F E] [FiniteDimensional F E] (N : Submodule O E),
  (∀ e : E, (∀ c : F, c • e ∈ N) → e = 0) → N.FG

def WittSubspaceNs1140 : Prop := SchemesCurvesStruct200 fun O F _ _ _ _ => ∀ (E ι : Type) [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] [Finite ι] (C : ι → Subalgebra O E),
  (∀ i (e : E), ∃ a : O, a ≠ 0 ∧ a • e ∈ C i) → (Pairwise fun i j => C i ⊔ C j = ⊤) →
    ∀ e : ι → E, ∃ b, ∀ i, b - e i ∈ C i

def Generate : Prop := SchemesCurvesStruct200 fun O F _ _ _ _ => ∀ (E : Type) [CommRing E] [Algebra F E] [Algebra O E]
  [IsScalarTower O F E] [FiniteDimensional F E] (C : Subalgebra O E), (∀ e : E, ∃ a : O, a ≠ 0 ∧ a • e ∈ C) → C ≠ ⊤ →
    ∃ (Ω : Type) (_ : Field Ω) (χ : E →+* Ω) (w : ValuationSubring Ω), Function.Surjective χ ∧ (∀ e ∈ C, χ e ∈ w) ∧
      ∀ a ∈ maximalIdeal O, w.valuation (χ (algebraMap O E a)) < 1

def SurjValStruct2 : Prop := ∀ (K L : Type) [Field K] [Field L] (V : ValuationSubring K) (ρ : V →+* L)
  (Q : ValuationSubring L), Function.Surjective ρ → (∀ f, ρ f = 0 ↔ V.valuation f.1 < 1) ∧ ∃ W ≤ V,
    ∀ f : V, (f.1 ∈ W ↔ ρ f ∈ Q) ∧ (W.valuation f.1 = 1 ↔ Q.valuation (ρ f) = 1)

def IsSchemesCurvesIffPred22 : Prop := ∀ M : ArtinGaloisNs80, ∀ c ∈ M.artin_galois_iff_of_mvpoly_poly_lem_72, ArtinGaloisStruct650 (Algebra.adjoin M.F (c.1 : Set M.K)) ∧
  IsDerivCoeffExistsPred2 M.F c.2 ∧ ∀ f, f ∈ Algebra.adjoin M.F (c.1 : Set M.K) ↔ ∃ a : M.O, a ≠ 0 ∧ a • f ∈ c.1

def MatrixLinearNs2916 : Prop := ∀ M : ArtinGaloisNs80, Nonempty (CoreArithmeticNs1128 M)

def ArtinGaloisNs1996 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M), IsDiscreteValuationRing Γ.V ∧ IsArtinGaloisExistsPred16 M.PolynomialRingsStruct14 Γ.L ∧
  (∀ f, ∃ a, Γ.V.valuation f = Γ.V.valuation (algebraMap M.F M.K a)) ∧
  (∀ a, algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range) ∧ ∀ c ∈ M.artin_galois_iff_of_mvpoly_poly_lem_72, (c.1 : Set M.K) ⊆ Γ.V →
    (∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1) ∧ ∀ z : Γ.V, z.1 = c.2 → Transcendental M.PolynomialRingsStruct14 (Γ.ρ z)

def IsIdealAbsExistsPred8 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M), ∀ c ∈ M.artin_galois_iff_of_mvpoly_poly_lem_72, (c.1 : Set M.K) ⊆ Γ.V →
  (∃ B : Subalgebra M.PolynomialRingsStruct14 Γ.L, (B : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ c.1} ∧ ArtinGaloisStruct650 B) ∧ ∃ u : Γ.V, u.1 ∈ c.1 ∧
    Γ.ρ u = 1 ∧ ∀ f : Γ.V, f.1 ∈ c.1 → Γ.ρ f = 0 → ∃ a ∈ maximalIdeal M.O, ∃ b ∈ c.1, u.1 * f.1 = a • b

def IsSchemesCurvesExistsPred150 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) (Q : ValuationSubring Γ.L), Over M.PolynomialRingsStruct14 Q → ∃ A, MatrixLinearStruct96 Γ Q A

def IsSchemesCurvesEqPred78 : Prop := ∀ (M : ArtinGaloisNs80) (Γ Γ' : CoreArithmeticNs1128 M) Q Q' A A', MatrixLinearStruct96 Γ Q A → MatrixLinearStruct96 Γ' Q' A' →
  (∀ W, Dominates W (A : Set M.K) → Dominates W (A' : Set M.K) → A = A') ∧ (A = A' → Γ.V = Γ'.V)

def MatrixLinearNs122 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) Q A (ψ : M.K), MatrixLinearStruct96 Γ Q A → Transcendental M.F ψ →
  (∃ t, MvpolyPolyStruct58 ψ A t) ∧ ∀ t, MvpolyPolyStruct58 ψ A t → Γ.V.valuation t = 1 ∧
    (∀ m, ∀ f ∈ Γ.V, f ∈ IsSubmoduleCoeffWittLtPred M.F ψ m → t ^ m * f ∈ A) ∧ ∀ W : ValuationSubring M.K, (A : Set M.K) ⊆ W →
      W.valuation t < 1 → (∀ a ∈ maximalIdeal M.O, W.valuation (algebraMap M.O M.K a) < 1) → Dominates W (A : Set M.K)

def IsSchemesCurvesPropPred92 (P : ∀ (M : ArtinGaloisNs80) (ι : Type) [Fintype ι] (Γ : ι → CoreArithmeticNs1128 M) (_ : ∀ i, ValuationSubring (Γ i).L)
    (_ : ι → Subalgebra M.O M.K) (_ : M.K), Prop) : Prop := ∀ (M : ArtinGaloisNs80) (ι : Type) [Fintype ι] (Γ : ι → CoreArithmeticNs1128 M) Q A ψ,
  (∀ i, MatrixLinearStruct96 (Γ i) (Q i) (A i)) → Function.Injective A → Transcendental M.F ψ → P M ι Γ Q A ψ

def ComplexAnalyticAnalysisNs : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) Q A (ψ : M.K), MatrixLinearStruct96 Γ Q A → Transcendental M.F ψ →
  (∀ b ∈ convex_measure_eq_lem_122 M.F ψ⁻¹, ∃ c : M.O, c ≠ 0 ∧ ∃ a ∈ A, IsMvpolyPolyNeZeroPred8 ψ A (c • b - a)) ∧
    ∀ (a : M.K) (c : M.O) (y : M.F), c ≠ 0 → c • a ∈ A → ∃ b ∈ convex_measure_eq_lem_122 M.F ψ⁻¹, IsMvpolyPolyNeZeroPred8 ψ A (b - a) ∧
      ∀ P : ValuationSubring M.K, Over M.F P → ¬ (A : Set M.K) ⊆ P → ψ ∉ P → ψ * (b - algebraMap M.F M.K y) ∈ P

def CoreArithmeticNs1798 : Prop := ∀ (M : ArtinGaloisNs80) (Γ Γ' : CoreArithmeticNs1128 M) Q Q' A A' (ψ : M.K) (Ω : Type) [Field Ω] (χ : convex_measure_eq_lem_122 M.F ψ⁻¹ →+* Ω)
  (w : ValuationSubring Ω), MatrixLinearStruct96 Γ Q A → MatrixLinearStruct96 Γ' Q' A' → Transcendental M.F ψ → Function.Surjective χ →
  (∀ b, b.1 = ψ⁻¹ → χ b = 0) → (∀ b, ∀ a ∈ maximalIdeal M.O, b.1 = algebraMap M.O M.K a → w.valuation (χ b) < 1) →
  (∀ b, ∀ a ∈ A, IsMvpolyPolyNeZeroPred8 ψ A (b.1 - a) → χ b ∈ w) → (∀ b, ∀ a ∈ A', IsMvpolyPolyNeZeroPred8 ψ A' (b.1 - a) → χ b ∈ w) → A = A'

def IsSchemesCurvesExistsPred68 : Prop := IsSchemesCurvesPropPred92 fun M ι _ _ _ A ψ => ∀ a : ι → M.K, (∀ i, ∃ c : M.O, c ≠ 0 ∧ c • a i ∈ A i) →
  ∃ b ∈ convex_measure_eq_lem_122 M.F ψ⁻¹, ∀ i, ∃ a' ∈ A i, IsMvpolyPolyNeZeroPred8 ψ (A i) (b - a i - a')

def ConvexMeasureNs62 : Prop := IsSchemesCurvesPropPred92 fun M _ _ Γ Q A ψ => ∀ t : ∀ i, (Γ i).V, (∀ i, MvpolyPolyStruct58 ψ (A i) (t i).1) →
  ∑ i, finrankDef_16 M.PolynomialRingsStruct14 (Q i) ((Γ i).ρ (t i)) ≤ finrank M.F⟮ψ⟯ M.K

def CombinatoricsGraphNs40 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) (E : Submodule M.F M.K) (N : Submodule M.O M.K),
  FiniteDimensional M.F E → (∀ f ∈ N, f ∈ E ∧ f ∈ Γ.V) → N.FG

def PolynomialRingsNs18 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) (E : Submodule M.F M.K), FiniteDimensional M.F E →
  ∃ E' : Submodule M.PolynomialRingsStruct14 Γ.L, (E' : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ E} ∧ finrank M.PolynomialRingsStruct14 E' = finrank M.F E

def IsSchemesCurvesEqPred14 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) (ψ : M.K), Transcendental M.F ψ → Nonempty (MatrixLinearDefsNs Γ ψ)

def IsFinrankSumMemPred : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) (ψ : M.K) (Z : MatrixLinearDefsNs Γ ψ), Transcendental M.F ψ →
  ∑ Q ∈ Z.S, finrankDef_16 M.PolynomialRingsStruct14 Q (Γ.ρ (Z.t Q)) = finrank M.F⟮ψ⟯ M.K ∧
    ∀ m, ∀ f : Γ.V, f.1 ∈ IsSubmoduleCoeffWittLtPred M.F ψ m → Γ.ρ f ∈ finrank_submodule_iff_of_ideal_lem M.PolynomialRingsStruct14 (fun Q => Γ.ρ (Z.t Q)) m

def IsSchemesCurvesEqPred112 : Prop := ∀ (M : ArtinGaloisNs80) (Γ Γ' : CoreArithmeticNs1128 M), Γ.V = Γ'.V

def ArtinGaloisCoreNs2 : Prop := SchemesCurvesStruct200 fun O F _ _ _ _ => ∀ h : O[X], h.Monic → Irreducible (h.map (residue O)) →
  Irreducible (h.map (algebraMap O F)) ∧ ∃ (_ : IsDomain (AdjoinRoot h)) (_ : IsDiscreteValuationRing (AdjoinRoot h)),
    (maximalIdeal O).map (AdjoinRoot.of h) = maximalIdeal (AdjoinRoot h) ∧
      (PerfectField (ResidueField O) → PerfectField (ResidueField (AdjoinRoot h)))

def SchemesCurvesStruct108 : Prop := ∀ (R K K' : Type) [CommRing R] [Field K] [Algebra R K] [Field K'] (h : R[X])
  [Algebra (AdjoinRoot h) K'] (i : AdjoinRoot (h.map (algebraMap R K)) ≃+* K') (𝒜 : Set (Subalgebra R K × K)), h.Monic →
  (∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a))) →
  algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _) → IsAbsExistsPred288 𝒜 → IsAbsExistsPred288 ((fun c : Subalgebra R K × K =>
    (Algebra.adjoin (AdjoinRoot h) ((fun f => i (AdjoinRoot.of _ f)) '' c.1), i (AdjoinRoot.of _ c.2))) '' 𝒜)

def ArtinGaloisNs3046 : Prop := ∀ (M : ArtinGaloisNs80) (h : M.O[X]), h.Monic → Irreducible (h.map (residue M.O)) → ∃ (M' : ArtinGaloisNs80)
  (e : AdjoinRoot h ≃+* M'.O) (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K),
    (∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) = i (AdjoinRoot.of _ (algebraMap M.O M.K a))) ∧
    algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _) ∧ ∀ c ∈ M.artin_galois_iff_of_mvpoly_poly_lem_72,
      (Algebra.adjoin M'.O ((fun f => i (AdjoinRoot.of _ f)) '' c.1), i (AdjoinRoot.of _ c.2)) ∈ M'.artin_galois_iff_of_mvpoly_poly_lem_72

def IsIrredIffPred : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) (h : M.O[X]), h.Monic → Irreducible (h.map (residue M.O)) →
  ∃ (K' : Type) (_ : Field K') (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* K'), ∀ W W' : ValuationSubring K',
    (∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) → (∀ f, i (AdjoinRoot.of _ f) ∈ W' ↔ f ∈ Γ.V) → W = W'

def IsSchemesCurvesEqPred28 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M), IsFunctionField M.PolynomialRingsStruct14 Γ.L

def IsDerivSumExistsPred4 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) (z : Γ.V), ∀ c ∈ M.artin_galois_iff_of_mvpoly_poly_lem_72, (c.1 : Set M.K) ⊆ Γ.V → z.1 = c.2 →
  ∃ δ : Derivation M.F M.K M.K, δ z.1 = 1 ∧ (∀ f, D M.F M.K f = δ f • D M.F M.K z.1) ∧
    (∀ P : ValuationSubring M.K, Over M.F P → (c.1 : Set M.K) ⊆ P → ∀ f ∈ P, δ f ∈ P) ∧ D M.PolynomialRingsStruct14 Γ.L (Γ.ρ z) ≠ 0 ∧
      ∀ f : Γ.V, ∃ f' : Γ.V, f'.1 = δ f.1 ∧ D M.PolynomialRingsStruct14 Γ.L (Γ.ρ f) = Γ.ρ f' • D M.PolynomialRingsStruct14 Γ.L (Γ.ρ z)

def IsSchemesCurvesMemPred12 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) (s z : Γ.V),
  s.1 • D M.F M.K z.1 ∈ core_arithmetic_eq_lem_2900 M.F M.K → Γ.ρ s • D M.PolynomialRingsStruct14 Γ.L (Γ.ρ z) ∈ core_arithmetic_eq_lem_2900 M.PolynomialRingsStruct14 Γ.L

def IsSchemesCurvesLePred42 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) g g', IsFinrankEventuallyPred M.F M.K g → IsFinrankEventuallyPred M.PolynomialRingsStruct14 Γ.L g' → g ≤ g'

def WittSubspacePointsNs4 : Prop := ∀ (M : ArtinGaloisNs80) (Γ : CoreArithmeticNs1128 M) g, IsFinrankEventuallyPred M.F M.K g → IsFinrankEventuallyPred M.PolynomialRingsStruct14 Γ.L g ∧
  ∃ φ : Γ.V, Transcendental M.PolynomialRingsStruct14 (Γ.ρ φ) ∧ finrank M.PolynomialRingsStruct14⟮Γ.ρ φ⟯ Γ.L = finrank M.F⟮φ.1⟯ M.K

def PrimeSpectrumFinPlaceValStruct : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (a : F),
    a ∈ (l.valuation F).valuationSubring ↔ NumberField.FinitePlace.mk l a ≤ 1

def IsPrimeExistsPred196 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (w : NumberField.FinitePlace F)
  (O : ValuationSubring F) (𝒜 : Set (Subalgebra O K × K)) (g : ℕ), (∀ a, a ∈ O ↔ w a ≤ 1) →
    (IsDiscreteValuationRing O ∧ Finite (ResidueField O)) ∧ (IsAbsExistsPred288 𝒜 → IsFinrankEventuallyPred F K g → IsFinrankSurjAbsIffPred K g w.1)

def ArtinGaloisRedNs : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (w : NumberField.FinitePlace F) (O : ValuationSubring F) (g : ℕ), (∀ a, a ∈ O ↔ w a ≤ 1) → IsFinrankEventuallyPred F K g →
  IsFinrankSurjAbsIffPred K g w.1 → ∃ φ : K, Transcendental F φ ∧ ∀ ψ ∈ ({φ, φ⁻¹} : Set K), Algebra.Smooth O (convex_measure_eq_lem_122 O ψ) ∧
    Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)

end Arithmetic2.SmoothCurve
