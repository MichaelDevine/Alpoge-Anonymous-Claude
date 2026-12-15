import Proofs.SchemesCurves.AbelianSettingAlgebraic2Part2
import Proofs.AbelianHeights.LogCotangentHomogeneous2

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module IsDedekindDomain Corollaries.LogCotangent

structure SchemesCurvesNs232 (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  comm : IsCommMonObj X
  base : AbelianVariety K
  proj : toGrp ⟶ base.toGrp
  t : ℕ
  convexMeasureDef_208 : ∀ {R : Type} [CommRing R] (i : K →+* R), (Fin t → Rˣ) →* (Over.mk (specMap i) ⟶ X)
  prop_fld_1644 : ∀ {R S : Type} [CommRing R] [CommRing S] (i : K →+* R) (f : R →+* S) (u : Fin t → Rˣ),
    (convexMeasureDef_208 (f.comp i) fun j => Units.map (f : R →* S) (u j)).left = specMap f ≫ (convexMeasureDef_208 i u).left
  inj_eq_fld : ∀ {R : Type} [CommRing R] (i : K →+* R), Function.Injective (convexMeasureDef_208 i)
  exact : ∀ {R : Type} [CommRing R] (i : K →+* R) (P : Over.mk (specMap i) ⟶ X),
    P ≫ proj.hom.hom = 1 ↔ ∃ u, convexMeasureDef_208 i u = P
  schemes_curves_prop_of_ideal_lem_288 : ∀ x : base.X.left, ∃ (U : base.X.left.Opens) (s : (U : Scheme) ⟶ X.left),
    x ∈ U ∧ s ≫ proj.hom.hom.left = U.ι

namespace SchemesCurvesNs232

variable {K : Ground} (G : SchemesCurvesNs232 K) {m : ℕ}

abbrev CoreArithmeticNs62 : Type := Over.mk (specMap (algebraMap K Algebraic2)) ⟶ G.X

structure WittSubspaceNs1084 (m : ℕ) where
  IsChart : Fin m → Prop
  domain : {j // IsChart j} → G.X.left.Opens
  ratio : ∀ j, Fin m → Γ(G.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = G.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ G.X.left) i j l, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → value_2 P _ (ratio j l) = value_2 P _ (ratio j i) * value_2 P _ (ratio i l)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K, ∀ (R : Type) [CommRing R] (e : K →+* R)
    (P : Over.mk (specMap e) ⟶ G.X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      value_2 P.left (domain j) s = p.eval₂ e fun i => value_2 P.left _ (ratio j i)

def WittSubspaceNs1084.SchemesCurvesNs798 {G : SchemesCurvesNs232 K} (c : G.WittSubspaceNs1084 m) (P : G.CoreArithmeticNs62) (y : Fin m → Algebraic2) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ y j ≠ 0 ∧ ∀ i, y i = y j * value_2 P.left _ (c.ratio j i)

noncomputable def WittSubspaceNs1084.IsMvpolyPolyFinPlaceExistsPred2 {G : SchemesCurvesNs232 K} (c : G.WittSubspaceNs1084 m) {F : Type} [Field F] [NumberField F]
    (z : Fin m → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, c.IsChart o → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def IsMvpolyPolyClosedIffPred : Prop :=
  ∀ (K : Ground) [NumberField K] (G : SchemesCurvesNs232 K), ∃ (r n : ℕ) (c : G.WittSubspaceNs1084 (r + 1))
    (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (ω : PolynomialRingsNs1216 ρ) (H : ω.PolynomialRingsNs1508)
    (e : Additive G.CoreArithmeticNs62 ≃+ H.CoreArithmeticNs62 Algebraic2), Homogeneous2 ρ ∧ ω.IsMvpolyPolySumExistsPred ∧ ω.Closed2 ∧
      (∀ o, ω.Λ o = ∅ ↔ c.IsChart o) ∧ (∀ P y, (e (.ofMul P)).ConvexMeasureNs74 y ↔ c.SchemesCurvesNs798 P y) ∧
      ∀ X : Set G.X.left, IsClosed X → ∃ (n' : ℕ) (σ : Fin n' → MvPolynomial (Fin (r + 1)) K), Homogeneous2 σ ∧
        ∀ P : G.CoreArithmeticNs62, Set.range P.left ⊆ X ↔ (e (.ofMul P)).ArtinGaloisNs2186 σ

def IsClosedExistsPred : Prop :=
  ∀ (K : Ground) [NumberField K] (G : SchemesCurvesNs232 K), ∃ (m : ℕ) (c : G.WittSubspaceNs1084 m),
    ∀ X : Set G.X.left, IsClosed X → ∃ (A : ℝ) (B : ℕ → ℝ), ∀ (F : Ground) [NumberField F], K ≤ F →
      ∀ (P : G.CoreArithmeticNs62) (z : Fin m → F), c.SchemesCurvesNs798 P (fun l => z l) → Set.range P.left ⊆ X →
        (∃ H : Subgroup G.CoreArithmeticNs62, Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ A * c.IsMvpolyPolyFinPlaceExistsPred2 z + B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsClosedIffPred : Prop :=
  ∀ (K : Ground) [NumberField K] (G : SchemesCurvesNs232 K) (X : Set G.X.left), IsClosed X →
    ∀ Γ : Subgroup G.CoreArithmeticNs62, Γ.FG → ∃ s : Finset (G.CoreArithmeticNs62 × Subgroup G.CoreArithmeticNs62),
      ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def SchemesCurvesProductNs : Prop :=
  ∀ (K : Ground) (A : AbelianVariety K) (t : ℕ), ∃ G : SchemesCurvesNs232 K, G.base = A ∧ G.t = t

end SchemesCurvesNs232
end AbelianSetting
