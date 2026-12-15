import Proofs.ArtinGalois.WittSubspaceNs940MvpolyPoly380

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs940
open MvPolynomial IntermediateField
structure ArtinGaloisNs2150 (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : artinGaloisDef_1112 s
  hΘ : PolynomialRingsNs56 X b Θ ∧ (minpoly (mvpolyPolyDef_380 s) Θ).natDegree ≤ b
  χ : artinGaloisDef_1112 s →+* ℂ
  hχ : ∀ i, χ (artinGaloisDef_46 (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → artinGaloisDef_1112 s
  hy : ∀ i, (y i : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ ∧ PolynomialRingsNs56 X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : artinGaloisDef_1112 s
  hζ : (ζ : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ ∧ ζ ^ d.factorial = 1 ∧
    IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : artinGaloisDef_666 s) / g₀) P = ((artinGaloisDef_46 (MvPolynomial.X j) : artinGaloisDef_1112 s) : artinGaloisDef_666 s)

def IsFinrankLePred54 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : MatrixLinearStateNs X b s r (coeffDef_90 d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (ArtinGaloisNs2150 X (G b) s d S.combinatorics_graph_eq_of_finrank_lem fun i => σ i x₀)

structure PolyStruct (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : artinGaloisDef_1112 s)
    (f : Φ → (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) where
  dl : mvpolyPolyDef_380 s
  δ : mvpolyPolyDef_380 s
  el : Φ → Polynomial (mvpolyPolyDef_380 s)
  small : ConvexMeasurePermNs X b dl ∧ ConvexMeasurePermNs X b δ ∧ MatrixLinearNs2674 X b (minpoly (mvpolyPolyDef_380 s) Θ) ∧
    ∀ φ, MatrixLinearNs2674 X b (el φ) ∧ MatrixLinearNs2674 X b (minpoly (mvpolyPolyDef_380 s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((artinGaloisDef_46 dl : artinGaloisDef_1112 s) : artinGaloisDef_666 s) * (f φ : artinGaloisDef_666 s) =
    (Polynomial.aeval Θ (el φ) : artinGaloisDef_1112 s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = mvpolyPolyDef_882 _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (witt_fld : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (mvpolyPolyDef_380 s) Θ).eval₂ (aeval T').toRingHom witt_fld = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom witt_fld) →
    IsUnit ((minpoly (mvpolyPolyDef_380 s) Θ).derivative.eval₂ (aeval T').toRingHom witt_fld) ∧
    (∀ φ, (minpoly (mvpolyPolyDef_380 s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom witt_fld) = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : artinGaloisDef_1112 s →+* ℂ, χ (artinGaloisDef_46 δ) ≠ 0 → ∀ φ,
    ((minpoly (mvpolyPolyDef_380 s) (Polynomial.aeval Θ (el φ))).map (χ.comp artinGaloisDef_46)).Separable ∧
    ∀ c, ((minpoly (mvpolyPolyDef_380 s) (Polynomial.aeval Θ (el φ))).map (χ.comp artinGaloisDef_46)).IsRoot c →
      ∃ ϑ, ((minpoly (mvpolyPolyDef_380 s) Θ).map (χ.comp artinGaloisDef_46)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp artinGaloisDef_46) ϑ

def artinGaloisDef_262 {s : ℕ} {K : artinGaloisDef_462 s} {MatrixLinearNs1282 : Type} (v : MatrixLinearNs1282 → K) (β : Fin s → Option MatrixLinearNs1282)
    (i : Fin s) : K :=
  (β i).elim (mvpolyPolyDef_882 K i) v

def PolyFinrankProdStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ))
      (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C
    (σ i x))

def IsArtinGaloisEqPred662 : Prop := PolyFinrankProdStruct2 → WittSubspaceNs1156 IsLogHeightFinrankLogLePred2

def IsArtinGaloisEqPred1332 : Prop :=
  MvpolyPolyDerivStruct30 → IsMvpolyPolyLePred26 → CombinatoricsGraphNs1104 → IsPolyCoeffLePred → IsPolyProdExistsPred2 → WittSubspaceNs704 → IsCoeffTotDegLePred →
      IsFinrankNatDegExistsPred6 →
    WittSubspaceNs1156 ArtinGaloisConstantsNs2

end ExplicitBounds.WittSubspaceNs940
