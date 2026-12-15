module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurves662

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry NumberField Module MvPolynomial SchemesCurvesNs610

def SchemesCurvesStruct38 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k],
    ∃ θ : 𝓞 k, θ ≠ 0 ∧ IntermediateField.adjoin ℚ {(θ : k)} = ⊤

def SchemesCurvesStruct232 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    IntermediateField.adjoin ℚ (Set.range (V.schemesCurvesDef_318 θ)) = ⊤

def SchemesCurvesStruct244 : Prop :=
  ∀ (k : Type) [Field k] (V : SchemesCurvesNs610 k), Module.rank V.K Ω[V.K⁄k] = V.dim

def SchemesCurvesStruct86 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → Nonempty (Basis (Fin n) K (Derivation ℚ K K))

def InjStruct16 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → ∀ deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K),
    ∃ E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K, IsSchemesCurvesPropPred74 deriv_sum_eq_of_coeff_lem E ∧ Function.Injective E

def SchemesCurvesStruct164 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → ∀ j : Fin (2 * V.M + 1 + 1),
    ((Algebra.adjoin ℚ (Set.range fun i => V.schemesCurvesDef_318 θ i / V.schemesCurvesDef_318 θ j) : Subalgebra ℚ V.K) :
        Set V.K) =
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩)

def IdealPrimeStruct46 : Prop :=
  ∀ (k : Type) [Field k] (V : SchemesCurvesNs610 k) (b : Fin (V.M + 1))
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b))),
    ∃ x ∈ (V.artin_galois_eq_lem_7100 b).1, ∀ y : V.K,
      (∃ s : Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b), s ∉ q.asIdeal ∧
        (s : V.K) * y ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) ↔
      PolynomialRingsNs314 x y

def IdealPrimeStruct60 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
    (D : V.X.IdealSheafData) (d : V.CoreArithmeticNs244 D) (j : Fin (2 * V.M + 1 + 1))
    (q : PrimeSpectrum (d.idealDef_2.artin_galois_eq_lem_7100 j)),
    ∃ x ∈ (V.artin_galois_eq_lem_7100 ⟨j / 2, by have := j.isLt; omega⟩).1, ∀ y : V.K,
      d.idealDef_2.ArtinGaloisRegularNs j q y ↔ PolynomialRingsNs314 x y

def IsSchemesCurvesEqPred168 : Prop := SchemesCurvesStruct164 → IdealPrimeStruct46 → IdealPrimeStruct60

def ClosedStruct2 : Prop :=
  ∀ (k : Type) [Field k] (V : SchemesCurvesNs610 k) (x : V.X) (U : V.X.Opens), x ∈ U →
    ∃ x' ∈ U, x ⤳ x' ∧ IsClosed ({x'} : Set V.X)

def LinIndepSumStruct4 : Prop :=
  ∀ (k : Type) [Field k] (V : SchemesCurvesNs610 k) (x : V.X),
    ∃ b : Fin V.dim → V.X.presheaf.stalk x,
      (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
          ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))) ∧
      LinearIndependent V.K fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))

def ClosedSumStruct : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    IsSchemesCurvesPropPred (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ a : V.X.presheaf.stalk x, ∃ e : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (e i) •
          KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i)))

def IsSumExistsPred68 : Prop :=
  ∀ (k K O : Type) [Field k] [Field K] [Algebra k K] [CommRing O] [Algebra O K] (n : ℕ)
    (y : Fin n → O), (∀ a : O, ∃ c : Fin n → O,
      KaehlerDifferential.D k K (algebraMap O K a) =
        ∑ i, algebraMap O K (c i) • KaehlerDifferential.D k K (algebraMap O K (y i))) →
    ∀ (T : ℕ) (c : Fin T → O) (a : Fin T → Fin n → O), ∃ s : O,
      ∑ τ, algebraMap O K (c τ) • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (a τ i))) =
        algebraMap O K s • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (y i)))

def ClosedStruct : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    IsSchemesCurvesPropPred (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ ω, V.IsIdealSumExistsPred x ω → ∃ s : V.X.presheaf.stalk x,
      ω = algebraMap _ V.K s • exteriorPower.ιMulti V.K V.dim
        (fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i))))

def IsSchemesCurvesEqPred126 : Prop :=
  LinIndepSumStruct4 → ClosedSumStruct → IsSumExistsPred68 → ClosedStruct

def IdealClosedSumStruct : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
    (D : V.X.IdealSheafData), SchemesCurvesNs636 D → ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]),
    V.IsMvpolyPolyIdealExistsPred140 D a ω → ∀ (x : V.X) (b : Fin (V.M + 1)),
    IsClosed ({x} : Set V.X) → x ∈ (V.artin_galois_eq_lem_7100 b).1 →
    ∃ (T : ℕ) (c : Fin T → V.K) (u : Fin T → Fin V.dim → V.K),
      (∀ τ, PolynomialRingsNs314 x (c τ)) ∧ (∀ τ i, V.IsIdealSuppIdealExistsPred D x (u τ i)) ∧
      (V.coord 0 / V.coord b) ^ a • ω = ∑ τ, c τ • exteriorPower.ιMulti V.K V.dim
        (fun i => (u τ i)⁻¹ • KaehlerDifferential.D k V.K (u τ i))

def IsSchemesCurvesEqPred218 : Prop := ClosedStruct → IdealClosedSumStruct

def IdealStruct12 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
    (D : V.X.IdealSheafData), SchemesCurvesNs636 D → ∀ (d : V.CoreArithmeticNs244 D)
    (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), IsSchemesCurvesPropPred74 d.deriv_sum_eq_of_coeff_lem E →
    ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]), V.IsMvpolyPolyIdealExistsPred140 D a ω →
    d.idealDef_2.IsSumProdExistsPred2 1 a (E ω)

def IsSchemesCurvesEqPred68 : Prop :=
  IdealPrimeStruct60 → ClosedStruct2 → IdealClosedSumStruct → IdealStruct12

def MvpolyPolyIdealStruct54 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
    (D : V.X.IdealSheafData) (x : V.X), x ∉ D.support →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.IsWittMvpolyPropPred12 D G ∧
      ∀ b, x ∈ (V.artin_galois_eq_lem_7100 b).1 → ∃ c : V.X.presheaf.stalk x, IsUnit c ∧
        algebraMap _ V.K c = aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k))

def MvpolyPolyIdealStruct102 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k), θ ≠ 0 → IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    ∃ (N L : ℕ), 0 < N ∧ ∀ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ),
      G.IsHomogeneous e → V.IsWittMvpolyPropPred12 D G → ∀ b : Fin (V.M + 1),
      ∃ g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, g.IsHomogeneous (e + L) ∧
        V.IsMvpolyPolyPropPred192 θ D g ∧ ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (V.M + 1) → F),
          aeval (schemesCurvesDef_662 V.M θ y) g = N * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k))

def MvpolyPolyIdealStruct90 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k),
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) (deg : Fin r → ℕ),
      (∀ j, (g j).IsHomogeneous (deg j)) ∧ (∀ j, V.IsMvpolyPolyPropPred192 θ D (g j)) ∧
      ∀ G e, G.IsHomogeneous e → V.IsMvpolyPolyPropPred192 θ D G → G ∈ Ideal.span (Set.range g)

def IdealStruct32 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
    (D : V.X.IdealSheafData), SchemesCurvesNs636 D → Nonempty (V.CoreArithmeticNs244 D)

def IsSchemesCurvesEqPred390 : Prop :=
  SchemesCurvesStruct38 → SchemesCurvesStruct232 → SchemesCurvesStruct244 → SchemesCurvesStruct86 →
    MvpolyPolyIdealStruct54 → MvpolyPolyIdealStruct102 → MvpolyPolyIdealStruct90 → IdealStruct32

def MvpolyPolyIdealStruct160 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
    (D : V.X.IdealSheafData) (d : V.CoreArithmeticNs244 D), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧
        V.IsWittMvpolyPropPred12 D G ∧ aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) →
      (finrank ℚ k : ℝ) * d.idealDef_2.IsPrimeSpectrumIdealNormIdealLtPred4 (schemesCurvesDef_662 V.M d.θ y) ≤
        V.idealDef_112 D y + C

def IsSchemesCurvesEqPred86 : Prop := MvpolyPolyIdealStruct102 → MvpolyPolyIdealStruct160

def MvpolyPolyIdealStruct194 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
    (D : V.X.IdealSheafData) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F)
    (y : Fin (V.M + 1) → F), P.pt ∉ D.support → IsSchemesCurvesPropPred26 P V.coord y →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.IsWittMvpolyPropPred12 D G ∧
      aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0

def IsSchemesCurvesEqPred308 : Prop := MvpolyPolyIdealStruct54 → MvpolyPolyIdealStruct194

def IsSchemesCurvesExistsPred34 : Prop :=
  ∃ V : SchemesCurvesNs610 ℚ, V.dim = 1 ∧ Nonempty (V.CoreArithmeticNs62 ℚ) ∧
    ∃ ω, ω ≠ 0 ∧ V.IsMvpolyPolyIdealExistsPred140 ⊤ 2 ω

def LogHeightFinrankStruct20 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (M : ℕ) (y : Fin (M + 1) → F), y ≠ 0 →
      Height.logHeight (schemesCurvesDef_662 M θ y) ≤ Height.logHeight y + C * finrank k F

def SchemesCurvesStruct142 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k) (A : Subalgebra ℚ V.K),
    A.FG → ∃ Z : TopologicalSpace.Closeds V.X, Z ≠ ⊤ ∧ ∀ x : V.X, x ∉ Z → ∀ a ∈ A, PolynomialRingsNs314 x a

def SchemesCurvesStruct66 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k) (A : Subalgebra ℚ V.K)
    (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F),
    (∀ a ∈ A, PolynomialRingsNs314 P.pt a) → ∃ φ : A →ₐ[ℚ] F, ∀ (a : A) (c : V.X.presheaf.stalk P.pt),
      algebraMap _ V.K c = (a : V.K) → φ a = P.iso ((V.X.residue P.pt).hom c)

def IdealFinrankStruct : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
    (D : V.X.IdealSheafData), SchemesCurvesNs636 D → ∀ (d : V.CoreArithmeticNs244 D) (a N : ℕ)
    (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]), (∀ i, V.IsMvpolyPolyIdealExistsPred140 D a (ω i)) →
    ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
    ∀ P : V.CoreArithmeticNs62 F, P.pt ∉ Z →
    ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), IsSchemesCurvesPropPred26 P V.coord y → IsSchemesCurvesPropPred26 P ω z →
      Height.logHeight z / finrank k F ≤
        (finrank ℚ k : ℝ) * d.idealDef_2.IsPrimeSpectrumIdealNormIdealLtPred4 (schemesCurvesDef_662 V.M d.θ y) +
        Real.log |(discr F : ℝ)| / finrank k F +
        (a + ε) * (Height.logHeight (schemesCurvesDef_662 V.M d.θ y) / finrank k F) + C

def IsSchemesCurvesEqPred334 : Prop :=
  SchemesCurvesStruct244 → InjStruct16 → IdealStruct12 → SchemesCurvesStruct142 →
    SchemesCurvesStruct66 → AbcStatement.IsAbelianHeightsExistsPred258 → IdealFinrankStruct

end Arithmetic2.V.SchemeSetting
