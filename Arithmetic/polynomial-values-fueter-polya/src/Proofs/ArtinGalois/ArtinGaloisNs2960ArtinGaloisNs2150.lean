module
public import Proofs.ArtinGalois.ArtinGaloisNs2960MvpolyPoly380

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core MvPolynomial IntermediateField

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
  hζ : (ζ : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯ ∧ ζ ^ d.factorial = 1 ∧ IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : artinGaloisDef_666 s) / g₀) P = ((artinGaloisDef_46 (MvPolynomial.X j) : artinGaloisDef_1112 s) : artinGaloisDef_666 s)

def IsFinrankNatDegExistsPred (G : ℕ → ℕ) : Prop :=
  ∀ (X b s n : ℕ) (g : Fin n → artinGaloisDef_1112 s), 2 ≤ X → n ≤ b → (∀ k, PolynomialRingsNs56 X b (g k)) →
    Module.finrank (artinGaloisDef_1536 s) (adjoin (artinGaloisDef_1536 s) (Set.range fun k => (g k : artinGaloisDef_666 s))) ≤ b →
    ∃ Θ : artinGaloisDef_1112 s, PolynomialRingsNs56 X (G b) Θ ∧ (minpoly (mvpolyPolyDef_380 s) Θ).natDegree ≤ b ∧
      ∀ k, (g k : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯

def IsFinrankLePred54 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : MatrixLinearStateNs X b s r (coeffDef_90 d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (ArtinGaloisNs2150 X (G b) s d S.combinatorics_graph_eq_of_finrank_lem fun i => σ i x₀)

structure PolyStruct (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : artinGaloisDef_1112 s) (f : Φ → (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯) where
  dl : mvpolyPolyDef_380 s
  δ : mvpolyPolyDef_380 s
  el : Φ → Polynomial (mvpolyPolyDef_380 s)
  small : ConvexMeasurePermNs X b dl ∧ ConvexMeasurePermNs X b δ ∧ MatrixLinearNs2674 X b (minpoly (mvpolyPolyDef_380 s) Θ) ∧
    ∀ φ, MatrixLinearNs2674 X b (el φ) ∧ MatrixLinearNs2674 X b (minpoly (mvpolyPolyDef_380 s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((artinGaloisDef_46 dl : artinGaloisDef_1112 s) : artinGaloisDef_666 s) * (f φ : artinGaloisDef_666 s) = (Polynomial.aeval Θ (el φ) : artinGaloisDef_1112 s)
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

def IsCardNatDegLePred2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Φ : Type) [Fintype Φ] (Θ : artinGaloisDef_1112 s) (f : Φ → (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯), 2 ≤ X → s ≤ b →
    Fintype.card Φ ≤ b → PolynomialRingsNs56 X b Θ → (minpoly (mvpolyPolyDef_380 s) Θ).natDegree ≤ b → (∀ φ, ArtinGaloisClosureNs X b (f φ)) →
    Nonempty (PolyStruct X (G b) Θ f)

def artinGaloisDef_262 {s : ℕ} {K : artinGaloisDef_462 s} {MatrixLinearNs1282 : Type} (v : MatrixLinearNs1282 → K) (β : Fin s → Option MatrixLinearNs1282) (i : Fin s) : K :=
  (β i).elim (mvpolyPolyDef_882 K i) v

def WittSubspaceNs724 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (MatrixLinearNs1282 : Type) [Fintype MatrixLinearNs1282] [DecidableEq MatrixLinearNs1282] (Θ : artinGaloisDef_1112 s) (𝒟 : ArtinGaloisNs1078 (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯)
    (v : MatrixLinearNs1282 → (artinGaloisDef_1536 s)⟮(Θ : artinGaloisDef_666 s)⟯), 2 ≤ X → 0 < s → s ≤ b → PolynomialRingsNs56 X b Θ →
    (minpoly (mvpolyPolyDef_380 s) Θ).natDegree ≤ b → (∀ a, ArtinGaloisClosureNs X b (v a)) →
    ∃ (S : Finset (Fin s → Option MatrixLinearNs1282)) (root : S) (par : S → S) (pos : S → Fin s)
      (P : S → MvPolynomial (Option (Fin s)) ℤ),
      root.1 = (fun _ => none) ∧ (∀ β : S, 𝒟.det (artinGaloisDef_262 v β) ≠ 0 ∧ ConvexMeasurePermNs X (G b) (P β)) ∧
      (∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧
        aeval (fun o => o.elim (mvpolyPolyDef_882 _ (pos β)) (artinGaloisDef_262 v β)) (P β) = 0 ∧
        aeval (fun o => o.elim (mvpolyPolyDef_882 _ (pos β)) (artinGaloisDef_262 v β)) (pderiv none (P β)) ≠ 0 ∧
        aeval (fun o => o.elim (mvpolyPolyDef_882 _ (pos β)) (artinGaloisDef_262 v β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
        𝒟.det (artinGaloisDef_262 v (par β)) * aeval (fun o => o.elim (mvpolyPolyDef_882 _ (pos β)) (artinGaloisDef_262 v β)) (pderiv none (P β)) =
          -(aeval (fun o => o.elim (mvpolyPolyDef_882 _ (pos β)) (artinGaloisDef_262 v β)) (pderiv (some (pos β)) (P β)) *
            𝒟.det (artinGaloisDef_262 v β))) ∧
      ∀ H : Fin s → MatrixLinearNs1282, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S

def ArtinGaloisStruct344 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] (Γ : Subring (K × L)) {d s : ℕ} (ζ : K) (ζ' : L) (x : Fin d → K) (x' : Fin d → L)
    (g : Fin d → Fin s → K) (g' : Fin d → Fin s → L), (ζ, ζ') ∈ Γ →
    (∀ i, (x i, x' i) ∈ Γ ∧ ((x i)⁻¹, (x' i)⁻¹) ∈ Γ ∧ ∀ j, (g i j, g' i j) ∈ Γ) →
    (∀ b : LinearRecurrenceSymbolsNs d, (b.ArtinGaloisStruct12 ζ x, b.ArtinGaloisStruct12 ζ' x') ∈ Γ ∧ (b.val ζ x, b.val ζ' x') ∈ Γ ∧
      ∀ j, (b.deriv_sum_eq_lem_42 ζ x g j, b.deriv_sum_eq_lem_42 ζ' x' g' j) ∈ Γ) ∧
    ∀ H : Fin s → LinearRecurrenceSymbolsNs d, (∀ a, (((H a).ArtinGaloisStruct12 ζ x)⁻¹, ((H a).ArtinGaloisStruct12 ζ' x')⁻¹) ∈ Γ) →
      (matrixDetDerivDef ζ x g H, matrixDetDerivDef ζ' x' g' H) ∈ Γ

def MatrixDetProdStruct : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] {d s : ℕ} (D : Fin s → Derivation ℤ K K) (ζ : K) (x : Fin d → K),
    ζ ^ d.factorial = 1 →
    (∀ (b : LinearRecurrenceSymbolsNs d) j, D j (b.ArtinGaloisStruct12 ζ x) = b.deriv_sum_eq_lem_42 ζ x (fun i j => D j (x i)) j) ∧
    ∀ H : Fin s → LinearRecurrenceSymbolsNs d, (∀ a, (H a).ArtinGaloisStruct12 ζ x ≠ 0) →
      (Matrix.of fun a j => D j ((H a).val ζ x)).det = (∏ a, (H a).val ζ x) * matrixDetDerivDef ζ x (fun i j => D j (x i)) H

def IsMvpolyPolyExistsPred12 (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (b : LinearRecurrenceSymbolsNs d), ∃ P P' : MvPolynomial (Option (Fin d × Bool)) ℤ, ConvexMeasurePermNs 2 (G d) P ∧ ConvexMeasurePermNs 2 (G d) P' ∧
    ∀ (K : Type) [Field K] (ζ : K) (x : Fin d → K),
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P = b.ArtinGaloisStruct12 ζ x ∧
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P' = b.val ζ x

def PolyGaloisFinrankStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Polynomial ℚ), q ≠ 0 → ∃ L : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nat.card (L ≃ₐ[ℚ] L) ≤ (q.natDegree + Module.finrank ℚ F).factorial ∧
    (∀ z : ℂ, Polynomial.aeval z q = 0 → z ∈ L) ∧ ∀ (σ : F →ₐ[ℚ] ℂ) y, σ y ∈ L

def MatrixDetSumStruct8 : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (g : Fin d → Fin s → L), (∀ j, ∃ c : Fin d → L, ∑ i, c i • g i = Pi.single j 1) →
    ∃ A : Fin s → Fin d, (Matrix.of fun a => g (A a)).det ≠ 0

def PolyFinrankProdStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C (σ i x))

def IsArtinGaloisEqPred662 : Prop := PolyFinrankProdStruct2 → WittSubspaceNs1156 IsLogHeightFinrankLogLePred2

def IsArtinGaloisEqPred508 : Prop :=
  PolyFinrankProdStruct2 → CombinatoricsGraphNs1104 → IsMvpolyPolyLePred26 → IsPolyCoeffLePred → IsPolyProdExistsPred2 → WittSubspaceNs1156 IsFinrankNatDegExistsPred →
    WittSubspaceNs1156 IsFinrankLePred54

def IsArtinGaloisEqPred1178 : Prop :=
  IsMvpolyPolyLePred26 → CombinatoricsGraphNs1104 → IsCoeffTotDegLePred → IsFinrankNatDegExistsPred6 → WittSubspaceNs1156 IsPolyDerivNatDegExistsPred

def IsArtinGaloisEqPred1784 : Prop :=
  MvpolyPolyDerivStruct30 → IsMvpolyPolyLePred26 → IsFinrankNatDegExistsPred6 → CoreArithmeticRingNs → WittSubspaceNs1156 ArtinGaloisHouseNs

def IsArtinGaloisEqPred1466 : Prop :=
  IsMvpolyPolyLePred26 → CombinatoricsGraphNs1104 → IsCoeffTotDegLePred → IsFinrankNatDegExistsPred6 → CoreArithmeticRingNs → WittSubspaceNs1156 IsDetDerivNatDegExistsPred

def IsArtinGaloisEqPred68 : Prop := CoreArithmeticRingNs → WittSubspaceNs1156 IsDetDerivNatDegExistsPred → WittSubspaceNs1156 WittSubspaceNs724

def IsArtinGaloisEqPred1198 : Prop :=
  MvpolyPolyDerivStruct30 → IsMvpolyPolyLePred26 → CombinatoricsGraphNs1104 → IsPolyCoeffLePred → IsPolyProdExistsPred2 → WittSubspaceNs704 → IsCoeffTotDegLePred → IsFinrankNatDegExistsPred6 →
    WittSubspaceNs1156 IsPolyDerivNatDegExistsPred → WittSubspaceNs1156 IsCardNatDegLePred2

def IsArtinGaloisEqPred1332 : Prop :=
  MvpolyPolyDerivStruct30 → IsMvpolyPolyLePred26 → CombinatoricsGraphNs1104 → IsPolyCoeffLePred → IsPolyProdExistsPred2 → WittSubspaceNs704 → IsCoeffTotDegLePred → IsFinrankNatDegExistsPred6 →
    WittSubspaceNs1156 ArtinGaloisConstantsNs2

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
