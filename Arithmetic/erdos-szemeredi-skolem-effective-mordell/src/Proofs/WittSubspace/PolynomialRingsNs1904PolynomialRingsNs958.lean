module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinear1596
public import Proofs.PolynomialRings.AbelianHeightsSumMemMvpoly
public import Proofs.WittSubspace.AbelianHeightsWittSubspace198
public import Proofs.WittSubspace.AbelianHeightsAbelianHeightsNs38

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Fintype
open scoped Nat

variable {g M : ℕ}

def PolynomialRingsNs958 (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ Bounded2 s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def PolynomialRingsNs1654 (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  PolynomialRingsNs958 s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | Siegel d.2} fun (o : Option (Option (matrixDef_580 g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * matrixDef_668 M d.2 (f i)

def IsIdealMatrixNormExistsPred (g M s : ℕ) : Prop := (∀ a : CoreArithmeticNs3768 g M, PolynomialRingsNs1654 s M 1 fun τ => matrixDef_668 M τ a) ∧
  (∀ f : Frame g M, PolynomialRingsNs1654 s M (abelianHeightsDef_282 g) fun τ => matrixDetMatrixDef_8 M τ f) ∧
  (∀ E : Fin g → CoreArithmeticNs3768 g M, PolynomialRingsNs1654 s M (g + 2) fun τ => matrixDetMatrixDef_14 M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → CoreArithmeticNs3768 g M),
    PolynomialRingsNs958 s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | Siegel d.2.1}
      (Sum.elim (fun i d => d.1.1 * matrixDef_668 M d.2.1 (f i)) fun j d => d.1.2 * matrixDef_362 M d.2.1 d.2.2 (c j))

def IsPolynomialRingsLtPred86 (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → IsIdealMatrixNormExistsPred g M (G (g + M))

def IsWittSubspacePropPred28 (P : PolynomialRingsNs1208 g M) (σ₀ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M)
    (n₂ : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ) : Prop :=
  IsCombinatoricsGraphEqPred32 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) ∧ (IsProdIffPred4 M σ₀).1 ≠ 0 ∧
    sumDef_478 M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ₀).1 →
      (x₂ : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def IsWittSubspaceExistsPred62 (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ IsSubmoduleExistsPred54 g M ∧ IsCardLePred74 g M ∧
  IsSumExistsPred138 g M ∧ LinIndepStruct8 g M ∧ IsIdealMatrixExistsPred g M ∧
    ∀ P : PolynomialRingsNs1208 g M, ∃ σ₀ n₂, IsWittSubspacePropPred28 P σ₀ n₂

def IsWittSubspaceLePred212 (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → IsWittSubspaceExistsPred62 g M

def WittSubspaceStruct272 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (s : ℕ) (w : ι → K) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (y : τ → K) (h : AlgebraicIndependent ℚ y), (ArtinGaloisNs758.mk K τ y h).ConvexMeasureNs1988 s w

def IsCardAbsSumLePred2 (T : PolynomialRingsNs1592 g M) : (T.cone.θ ⊕ T.cone.η) ⊕ CoreArithmeticNs3768 g M → CoreArithmeticStruct348 g :=
  Sum.elim (fun l => coreArithmeticDef_1292 g (T.ρ (X l))) (coreArithmeticDef_2682 M)

def wittSubspaceDef_970 (g M : ℕ) :
    Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M)) ⊕ CoreArithmeticNs3768 g M → CoreArithmeticStruct348 g :=
  Sum.elim (fun o => injDef_124 g (o.elim (algebraMap ℂ _ (matrixLinearDef_1310 M))
    (Sum.elim (matrixSumMatrixDef_10 M) (Sum.elim (combinatoricsGraphDef_520 M) (matrixDetDef_70 M))))) (coreArithmeticDef_2682 M)

structure PolynomialRingsNs894 (P : PolynomialRingsNs1208 g M) (s : ℕ) : Prop where
  level : g + M ≤ s
  sized : WittSubspaceStruct272 s (Sum.elim (fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)) (wittSubspaceDef_970 g M))
  weight : ∀ y, P.wt y ≤ s
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℤ), q.Monic ∧ PolynomialRingsNs1488 s q ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.WittSubspaceNs16 ℤ) ∈ P.mvpolyPolyIdealDef_2
  forms : ∃ n : ℕ, 0 < n ∧ n ≤ s ∧
    (∀ f, ∃ y, P.gen y = n * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M f)) ∧
    ∀ E, ∃ y, P.gen y = n * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (matrixDetDef_70 M E)

structure PolynomialRingsBoundsNs2 (T : PolynomialRingsNs1592 g M) (s : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ s
  sized : WittSubspaceStruct272 s (IsCardAbsSumLePred2 T)
  weight : ∀ y, T.cone.wt y ≤ s
  matrix_linear_le_lem_2140 : T.c ≤ s ∧ T.r ≤ s ∧ T.Φ.natDegree ≤ s ∧ card T.cone.A ≤ s ∧ T.N₀ ∣ s.factorial
  forms : (∀ f, Bounded2 s (T.cone.W f)) ∧ (∀ E, Bounded2 s (T.D E)) ∧ (∀ k, Bounded2 s (T.ch k)) ∧ Bounded2 s T.root
  artin_galois_iff_of_mvpoly_poly_lem_72 : ∃ f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
    (∀ j, f j ∈ T.cone.I ∧ Bounded2 s (f j) ∧ ∃ d, (f j).IsWeightedHomogeneous T.cone.mvpolyPolyIdealDef d) ∧
    (∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ PolynomialRingsNs1488 s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, T.cone.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ),
      (∃ a, n ∣ s.factorial ^ a) ∧ T.cone.Δ α = n • Δ ∧ Bounded2 s Δ ∧
      (Matrix.of fun i j : T.cone.bound α => pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (T.cone.eqn α))

variable (G : ℕ → ℕ)

def IsWittSubspaceEqPred448 : Prop := ConvexMeasureNs2232 G ∧ PolynomialRingsNs100 G ∧ SchemesCurvesNs112 G

def IsCoeffNeZeroPred : Prop := ∀ g M s, IsWittSubspaceExistsPred62 g M → g + M ≤ s → IsIdealMatrixNormExistsPred g M s → WittSubspaceStruct272 (G s) (wittSubspaceDef_970 g M)

def IsWittSubspaceMemPred6 : Prop := ∀ g M, IsWittSubspaceExistsPred62 g M → ∀ x ∈ matrixLinearDef_302 g M,
  coreArithmeticDef_1292 g x ∈ Subfield.closure (Set.range fun o => wittSubspaceDef_970 g M (.inl o))

def WittSubspaceNs72 : Prop := ∀ g M s, IsWittSubspaceExistsPred62 g M → g + M ≤ s → WittSubspaceStruct272 s (wittSubspaceDef_970 g M) →
  ∃ P : PolynomialRingsNs1208 g M, PolynomialRingsNs894 P (G s)

def Pair : Prop := ∀ g M s (P : PolynomialRingsNs1208 g M), IsWittSubspaceExistsPred62 g M → PolynomialRingsNs894 P s →
  ∃ σ₀ n₂, IsWittSubspacePropPred28 P σ₀ n₂ ∧ ∀ σ, (n₂ σ).natAbs ≤ G s

def ArtinGaloisNs716 : Prop := ∀ g M s (P : PolynomialRingsNs1208 g M), IsWittSubspaceExistsPred62 g M → PolynomialRingsNs894 P s →
  ∃ T : PolynomialRingsNs1592 g M, PolynomialRingsBoundsNs2 T (G s)

def IsWittSubspaceNeZeroPred8 : Prop := ∀ (E : ArtinGaloisNs758) (s : ℕ) (ι c : Type) [Fintype ι] [Fintype c] [LinearOrder c] (w : ι → E.K)
  (y : c → E.K) (N : ℕ), E.ConvexMeasureNs1988 s w → E.ConvexMeasureNs1988 s y → N ≠ 0 → (G s)! ∣ N →
  let 𝔞 := RingHom.ker (aeval (R := mvpolyPolyIdealDef_44 N w) y)
  (∀ F ∈ 𝔞, ∀ m, homogeneousComponent m F ∈ 𝔞) →
  (∀ a, Module.Flat (mvpolyPolyIdealDef_44 N w) (Localization.Away (Ideal.Quotient.mk 𝔞 (X a)))) →
  ∀ (B' ν : Type) [CommRing B'] [Algebra (mvpolyPolyIdealDef_44 N w) B'] (q m : ℕ), G s ≤ m →
    MatrixLinearNs8.WittSubspaceVanishingNs2 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 𝔞 (ν →₀ B')) (MatrixLinearNs8.mvpolyPolySubmoduleDef_4 𝔞 (ν →₀ B')) q m

def AbelianHeightsStateNs : Prop := ∀ g M s (T : PolynomialRingsNs1592 g M), IsWittSubspaceExistsPred62 g M → PolynomialRingsBoundsNs2 T s →
  ∃ (N : ℕ) (F : MatrixLinearNs1642 T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) g), T.N₀ ∣ N ∧ N ∣ (G s)! ∧ F.schemes_curves_prop_lem_1272 ∣ (G s)! ∧
    F.rank ≤ G s ∧ F.coreArithmeticDef_1082 ≤ G s ∧ card F.val_fld_466 ≤ s ∧ (∀ a, ∃ c, F.coord a = coreArithmeticDef_2682 M c) ∧
    Nonempty (T.ComplexAnalyticStruct8 N F)

def IsWeightedHomogPrimeTotDegExistsPred : Prop := ∀ g M s (T : PolynomialRingsNs1592 g M), IsWittSubspaceExistsPred62 g M → PolynomialRingsBoundsNs2 T s →
  ∃ b ≤ G s, T.cone.IsWeightedHomogPrimeTotDegExistsPred2 g (g * abelianHeightsDef_282 g - 2) b fun _ => G s

def IsWittSubspaceExistsPred2 : Prop := ∀ g M s (T : PolynomialRingsNs1592 g M) (e b p₀ : ℕ), PolynomialRingsBoundsNs2 T s → s ≤ p₀ →
  T.cone.IsWeightedHomogPrimeTotDegExistsPred2 g e b (fun _ => p₀) →
    ∃ 𝒞 : Cone, 𝒞.CoreArithmeticNs218 g M ∧ 𝒞.AbelianHeightsNs38 (2 ^ (s + abelianHeightsDef_282 g)) ∧ 𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g e b fun _ => p₀

def IsWittSubspaceExistsPred312 (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M →
  ∃ 𝒞 : Cone, 𝒞.CoreArithmeticNs218 g M ∧ 𝒞.AbelianHeightsNs38 (G (g + M)) ∧
    𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g (g * abelianHeightsDef_282 g - 2) (G (g + M)) fun _ => 2 * G (g + M)

def IsWittSubspaceEqPred522 : Prop := ∀ G G', Lift G G' → IsCoeffNeZeroPred G'
def PolynomialRingsNs738 : Prop := IsWittSubspaceMemPred6 → ∀ G G', Lift G G' → IsWittSubspaceEqPred448 G → WittSubspaceNs72 G'
def IsWittSubspaceEqPred390 : Prop := ∀ G G', Lift G G' → IsWittSubspaceEqPred448 G → Pair G'
def IsWittSubspaceEqPred1446 : Prop := ∀ G G', Lift G G' → IsWittSubspaceEqPred448 G → Pair G → ArtinGaloisNs716 G'
def IsWittSubspaceEqPred524 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → IsWittSubspaceEqPred448 G → IsWittSubspaceNeZeroPred8 G'
def IsWittSubspaceEqPred462 : Prop := ∀ G G', Lift G G' → IsWittSubspaceEqPred448 G → IsWittSubspaceNeZeroPred8 G → AbelianHeightsStateNs G'
def IsWittSubspaceEqPred344 : Prop := ∀ G G', Lift G G' → IsWittSubspaceEqPred448 G → AbelianHeightsStateNs G → IsWeightedHomogPrimeTotDegExistsPred G'
def IsWittSubspaceEqPred570 : Prop := IsWittSubspaceExistsPred2 → ∀ M₁ M₂ G G', Lift G G' → IsWittSubspaceLePred212 M₁ → IsPolynomialRingsLtPred86 M₂ G → IsCoeffNeZeroPred G →
  WittSubspaceNs72 G → ArtinGaloisNs716 G → IsWeightedHomogPrimeTotDegExistsPred G → IsWittSubspaceExistsPred312 G' fun g => M₁ g * M₂ g

def sumDef_410 (R : ℕ → ℕ) : ℕ → ℕ := jump^[3] fun b => matrixLinearDef_1368 b + ∑ j ∈ Finset.range (b + 1), R j

def IsComputableEqPred44 : Prop := ∀ M₁ M₂ R, IsWittSubspaceLePred212 M₁ → IsPolynomialRingsLtPred86 M₂ R →
  IsWittSubspaceExistsPred166 (fun g => M₁ g * M₂ g) (fun g M => sumDef_410 R (g + M)) (fun g M => sumDef_410 R (g + M))
    (fun g M _ => 2 * sumDef_410 R (g + M)) ∧ (Computable R → Computable (sumDef_410 R))

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
