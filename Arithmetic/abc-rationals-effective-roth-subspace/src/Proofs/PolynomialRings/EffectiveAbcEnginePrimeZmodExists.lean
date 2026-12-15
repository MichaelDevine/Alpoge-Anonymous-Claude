import Proofs.ConvexMeasure.EffectiveAbcEngineBlocksMeasurableExpAbsPart2

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718 ConvexMeasureSitesNs convexMeasureDef_662 MatrixLinearNs1280 CoreArithmeticNs106 CoreArithmeticNs1034 ConvexMeasureNs1122 ArtinGaloisNs2300 ConvexMeasureModNs2 artinGaloisDef_1574 InjSurjStruct absDef_456)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (CombinatoricsGraphNs4 ConvexMeasureNs106 CoreArithmeticNs16 submoduleDef_258 wittDef_82 matrixLinearDef_1512 ConvexMeasureConeNs4 IsSubmoduleAbsLePred IsSubmoduleAbsLtPred2 submoduleDef_36 wittSubspaceDef_564 ev)

def IsPrimeZmodExistsPred4 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ)
  (ζ : Heights.SchemesCurvesNs758 W n) (κ : ℝ) (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (E : B × Bool → MatrixLinearNs370.towerBound → ZMod (p ^ n)) (d : ArtinGaloisNs2300 ζ κ j E), ∃ X : MeasurableExpAbsStruct p W.M j κ, X.toCoreArithmeticNs1034 = d.polynomial_rings_eq_lem_2166
def IsPrimeExistsPred240 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ) (c : ℕ)
  (η : ℝ), 0 < η → ∃ s : ℕ, ∀ (M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)) (w : CoreArithmeticNs106 M j c), Nonempty (ConvexMeasureModuleNs w s η)
def IsPrimeAbsExistsPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)) (κ : ℝ) (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) (D : ℕ) (G : MatrixLinearNs1280 (X.CoreArithmeticNs1920 P) (B → ℕ)),
  (∀ H : Set (B → ℕ), G.core_arithmetic_prop_lem_12 H = X.mvpoly_poly_eq_lem_4 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, CoreArithmeticNs1034.matrix_linear_eq_of_finrank_lem (p := p) P D ω β = h β})) →
  ∀ S, X.C.ConvexMeasureShiftNs2 S → G.MatrixLinearNs130 (X.mvpoly_poly_eq_lem_4 P S)
def IsPrimeEventuallyPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)) (κ : ℝ) (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) (c : ℕ) (η : ℝ), 0 < η →
  ∀ᶠ D in atTop, ConvexMeasureModNs2 X D c → Nonempty (PrimeSumStruct X P D η)
def IsPrimeCardExistsPred10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, ConvexMeasureConeNs4 p dep (CoreArithmeticNs2718 p) π e ∧ ∀ (Ω : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)) (κ : ℝ) (X : CoreArithmeticNs1034 p Ω (artinGaloisDef_1574 dep) κ) (P : ConvexMeasureNs1122) (D : ℕ) (η : ℝ),
    0 ≤ P.R + P.Δ → Fintype.card (ConvexMeasureNs106 dep) * (P.R + P.Δ + 2) < p → PrimeSumStruct X P D η → Nonempty (ConvexMeasureBlocksNs X P η e)
def IsDerivEqZeroPred6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : ConvexMeasureBlocksNs2 p dep), (∀ (a : CombinatoricsGraphNs4 dep) t u, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 →
    ∀ ω : ι → ℝ, primeSumDef_6 p ω u = primeSumDef_6 p ω t + matrixLinearDef_1512 p ω a) ∧
  ∀ φ, MvPolynomial.constantCoeff φ = 1 → IsUnit (Z.ϱ φ)
def IsPrimeEqPred28 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : ConvexMeasureBlocksNs2 p dep) (h : ℕ), Nonempty (Z.CoreArithmeticNs2216 h)
def IsPrimeAbsLePred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω N : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)) (κ η r : ℝ) (X : CoreArithmeticNs1034 p Ω j κ) (P : ConvexMeasureNs1122) (G : MatrixLinearNs1280 N (B → ℕ)) (τ : (B → ℕ) → B → ℝ)
  (L : PolynomialRingsNs26 X P η G τ r) (S S' : Ω.Sub Unit), S ≤ X.M P →
  (X.CoreArithmeticNs98 P ≤ S → X.CoreArithmeticNs98 P ≤ S' → S' ≤ X.M P → |ConvexMeasureNs2062.rel S S' - ConvexMeasureNs2062.rel (L.lift S) (L.lift S')| ≤ η ∧
    ConvexMeasureNs2062.rel (L.lift (S ⊔ S')) (L.lift S ⊔ L.lift S') ≤ 2 * η) ∧
  (S' ≤ S → matrixLinearDef_900 (L.lift S) - matrixLinearDef_900 (L.lift S') ≤ matrixLinearDef_900 S - matrixLinearDef_900 S' + η)
def IsPolynomialRingsLePred68 : Prop := ∀ (b n : ℕ) (a e σ : ℝ) (P : ConvexMeasureNs1122), ConvexMeasureNs2232 b n a e σ → P = IsMatrixCoeffMatrixEqZeroPred b n a e σ →
  80 * b ≤ P.Δ ∧ 8 * P.Δ ≤ P.N ∧ 2 * b * P.Δ = e * P.N ∧ 24 * P.N ≤ σ ∧ 3 * σ ≤ P.A ∧ 8 * b * (P.A * P.N) ≤ σ ^ 2 ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3
def AbsSumStruct8 : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (σ c w : ℝ) (T : Finset B), 0 < σ → 0 ≤ w → T.Nonempty →
  (convexMeasureDef_662 j (σ ^ 2)).real {ω | c ≤ ∑ β ∈ T, (ω β).1 ∧ ∑ β ∈ T, (ω β).1 ≤ c + w} ≤ 2 / 5 * w / σ
def CardAbsStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ) (P : ConvexMeasureNs1122),
  (∀ l, dep l ≤ n) → ConvexMeasureNs2232 (Fintype.card (ConvexMeasureNs106 dep)) n a e σ → P = IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ →
  ∃ v : ℝ, 2 * expCardProdDef dep n a e ≤ v ∧
    v ≤ (convexMeasureDef_662 (artinGaloisDef_1574 dep) (σ ^ 2)).real (P.PolynomialRingsNs1660 ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}) ∧
    (∀ I : Finset (ConvexMeasureNs106 dep), (convexMeasureDef_662 (artinGaloisDef_1574 dep) (σ ^ 2)).real (P.PolynomialRingsNs1660 ∩ {ω | ∀ β,
      P.y ω β - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) ≤ 3 * v) ∧
    (convexMeasureDef_662 (artinGaloisDef_1574 dep) (σ ^ 2)).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ 1 / σ
def IsAbsLePred48 : Prop := IsPrimePropPred22 fun p _ ι _ _ _ _ _ e _ S _ P => S.X.CoreArithmeticNs98 P ≤ S.X.CoreArithmeticNs16 P ∧ S.X.CoreArithmeticNs16 P ≤ S.X.M P ∧
  S.Z.G.core_arithmetic_prop_lem_12 {t | (1 + e) * P.N ≤ primeSumDef_6 p 1 t} ≤ S.Z.L.lift (S.X.CoreArithmeticNs16 P) ∧
  S.Z.L.lift (S.X.CoreArithmeticNs16 P) ≤ S.Z.G.core_arithmetic_prop_lem_12 {t | (1 - e) * P.N ≤ primeSumDef_6 p 1 t} ∧
  ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → S.Z.L.lift (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P (.c ω γ)) ≤
    S.Z.G.core_arithmetic_prop_lem_12 {t | (γ - e) * P.N ≤ primeSumDef_6 p (fun l => ω l) t ∨ (1 - e) * P.N ≤ primeSumDef_6 p 1 t}
def IsPolynomialRingsLePred132 : Prop := IsPrimePropPred22 fun _ _ _ _ _ _ _ _ _ σ S b P => ∀ z T (θ : ℝ), T.Nonempty →
  S.Z.convexMeasureDef_26 (.t z T θ) ≤ S.Z.L.lift (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P (.t z T θ)) ∧
    ConvexMeasureNs2062.rel (S.Z.L.lift (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P (.t z T θ))) (S.Z.convexMeasureDef_26 (.t z T θ)) ≤ (18 / 5 * b + 3 / 4) / σ
def IsPolynomialRingsLePred204 : Prop := IsPrimePropPred22 fun _ _ ι _ _ _ _ _ _ σ S b P => ∀ K : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι (ι → ℤ)), K.CoreArithmeticNs186 MatrixLinearNs106 →
  (S.X.CoreArithmeticNs16 P ≤ K.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P) ∧ K.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P) ≤ S.X.M P) ∧
  K.eval S.Z.convexMeasureDef_26 ≤ S.Z.L.lift (K.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P)) ∧
    ConvexMeasureNs2062.rel (S.Z.L.lift (K.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P))) (K.eval S.Z.convexMeasureDef_26) ≤ absDef_456 K * (5 * b / σ)
def IsExpAbsExistsPred12 : Prop := IsPrimePropPred22 fun p _ _ _ _ dep _ a _ σ S _ P => ∀ (I : Finset (ConvexMeasureNs106 dep)), ∀ β ∉ I,
  matrixLinearDef_900 (S.Z.G.core_arithmetic_prop_lem_12 {t | ∀ β', convexMeasureDef_572 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)} ⊓
           Sub.IsMatrixLinearIffPred130 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    Real.exp (-(a - 1) ^ 2 / 4) * (convexMeasureDef_662 (artinGaloisDef_1574 dep) (σ ^ 2)).real (P.PolynomialRingsNs1660 ∩ {ω | ∀ β',
      P.y ω β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) +
    (convexMeasureDef_662 (artinGaloisDef_1574 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
def ZetaLSeriesNs38 : Prop := IsPrimePropPred22 fun _ _ _ _ _ dep n a e σ S b P => expCardProdDef dep n a e - 3 / 2 * b / σ ≤
  matrixLinearDef_900 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) - matrixLinearDef_900 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊)
def IsAbsLePred156 : Prop := IsPrimePropPred22 fun p _ ι _ _ dep _ _ e _ S _ P => ∀ (ρ : S.Z.CoreArithmeticNs2216 ⌈P.N⌉₊) z
  (K : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι (ι → ℤ))) (U : S.Z.N.Sub Unit), K.CoreArithmeticNs186 MatrixLinearNs106 → IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) 1 ((1 - e) * P.N) ≤
    submoduleAbsPrimeDef p dep P.N ((1 - e) * P.N) (K.map (convex_measure_le_lem_586 e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  U ≤ S.Z.G.core_arithmetic_prop_lem_12 {t | primeSumDef_6 p 1 t ≤ 2 * e * P.N} → U.matrixLinearDef_58 (S.Z.ϱ (S.E z)) ≤ K.eval S.Z.convexMeasureDef_26 →
  ∀ a : CombinatoricsGraphNs4 dep, matrixLinearDef_1512 p 1 a < (1 - e) * P.N → U.matrixLinearDef_58 (ρ.π a) = ⊥
def IsPrimeEqZeroPred16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) π E,
  ConvexMeasureConeNs4 p dep (CoreArithmeticNs2718 p) π E → ∀ (N x : ℝ) (z : ι → ℤ) (ws : List (ι → ℤ)) (T : Finset ι), 0 < N → N ≤ p →
  (∀ F ∈ IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) 1 N, (∀ w ∈ ws, F ∈ submoduleDef_36 dep (CoreArithmeticNs2718 p) (wittDef_82 p (CoreArithmeticNs2718 p) w) (wittSubspaceDef_564 T) x) →
    ev (CoreArithmeticNs2718 p) dep (wittDef_82 p (CoreArithmeticNs2718 p) z) F = 0) →
  E z ∈ (⨆ w ∈ ws, (MatrixLinearNs1650.WittSubspaceNs1048.IsSubmoduleAbsLePred6 p dep (CoreArithmeticNs2718 p) (wittSubspaceDef_564 T) x).map (LinearMap.mulLeft (CoreArithmeticNs2718 p) (E w))) ⊔
    MatrixLinearNs1650.WittSubspaceNs1048.IsSubmodulePrimeAbsLePred p dep (CoreArithmeticNs2718 p) 1 N
def IsLogPrimeEqZeroPred : Prop := IsPrimePropPred22 fun p _ _ _ _ dep _ _ e σ S b P => ∀ z w ws T T' (x x' : ℝ), T.Nonempty → T ⊆ T' →
  (∀ F ∈ IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) 1 ((1 + e) * P.N), (∀ v ∈ w :: ws, F ∈ submoduleDef_36 dep (CoreArithmeticNs2718 p) (wittDef_82 p (CoreArithmeticNs2718 p) v) (wittSubspaceDef_564 T) (x * P.N)) →
    ev (CoreArithmeticNs2718 p) dep (wittDef_82 p (CoreArithmeticNs2718 p) z) F = 0) →
  ConvexMeasureNs2062.rel (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P (.t z T' x')) ((convexMeasureDef_214 w ws T (x + x' + e)).eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P)) ≤ 5 * b / σ
def CoreArithmeticNs166 : Prop := IsPrimePropPred22 fun p _ ι _ _ dep n a e σ S b P => ∀ z T (x : ℝ) (K : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι (ι → ℤ))),
  T.Nonempty → e ≤ x → K.CoreArithmeticNs186 MatrixLinearNs106 → IsSubmoduleAbsLtPred2 p dep (CoreArithmeticNs2718 p) 1 ((1 - e) * P.N) ≤
    submoduleAbsPrimeDef p dep P.N ((1 - e) * P.N) (K.map (convex_measure_le_lem_586 e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  expCardProdDef dep n a e - (absDef_456 K + 1) * (5 * b / σ) ≤
    ConvexMeasureNs2062.rel (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P (.t z T x)) (K.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P))
def IsPrimeExistsPred222 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z : ι → ℤ)
  (F G : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep) (x : ℝ), ev (CoreArithmeticNs2718 p) dep (wittDef_82 p (CoreArithmeticNs2718 p) z) F ≠ 0 →
  ∃ H ∈ IsSubmoduleAbsLePred p dep (CoreArithmeticNs2718 p) 1 x, G - F * H ∈ submoduleDef_36 dep (CoreArithmeticNs2718 p) (wittDef_82 p (CoreArithmeticNs2718 p) z) (wittSubspaceDef_564 Finset.univ) x
def IsPrimeMemPred14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι V : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (N e : ℝ)
  (y y' : V → ι → ℤ) (K : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)), (∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ dep l]) →
  ∀ F ∈ ConstantTuple.submoduleAbsDef_12 p dep ((1 - e) * N) y K,
    F.1 ∈ submoduleAbsPrimeDef p dep N ((1 - e) * N) (((K.map (absDef_202 e)).map (G.absDef_576 y')).map (convex_measure_le_lem_586 e))
def ExpCardStruct : Prop := ∀ (ι : Type) [Fintype ι] (dep : ι → ℕ) (n c E : ℕ) (a b F : ℝ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → Fintype.card ι ≤ c → 4 ≤ E → a = coreArithmeticDef_2584 (c * n) → b = Fintype.card (ConvexMeasureNs106 dep) →
  F = coreArithmeticDef_2604 c n E → 3 ≤ a ∧ 6 * b ≤ Real.exp ((a - 1) ^ 2 / 4) ∧ 2 ≤ F * expCardProdDef dep n a (1 / E) ∧
    320 * b ^ 3 * n * a * E ^ 2 ≤ F

def IsPolynomialRingsEqPred766 : Prop := IsPrimeExistsPred240 → IsPrimeAbsExistsPred → IsPrimeEventuallyPred
def IsPolynomialRingsEqPred1184 : Prop := IsPolynomialRingsLePred68 → CardAbsStruct
def IsPolynomialRingsEqPred1168 : Prop := IsPolynomialRingsLePred68 → IsAbsLePred48
def IsPolynomialRingsEqPred1670 : Prop := IsPolynomialRingsLePred68 → IsDerivEqZeroPred6 → IsPrimeAbsLePred2 → AbsSumStruct8 → IsAbsLePred48 → IsPolynomialRingsLePred132
def IsPolynomialRingsEqPred1372 : Prop := IsPolynomialRingsLePred68 → IsPrimeAbsLePred2 → IsAbsLePred48 → IsPolynomialRingsLePred132 → IsPolynomialRingsLePred204
def IsPolynomialRingsEqPred40 : Prop := IsPolynomialRingsLePred68 → IsPrimeAbsLePred2 → IsExpAbsExistsPred12
def PolynomialRingsNs2204 : Prop := IsPolynomialRingsLePred68 → CardAbsStruct → IsExpAbsExistsPred12 → ZetaLSeriesNs38
def IsPolynomialRingsEqPred620 : Prop := IsPolynomialRingsLePred68 → IsAbsLePred48 → IsAbsLePred156
def IsCoreArithmeticEqPred1882 : Prop :=
  IsPolynomialRingsLePred68 → IsDerivEqZeroPred6 → IsPrimeAbsLePred2 → IsAbsLePred48 → IsPolynomialRingsLePred132 → IsPolynomialRingsLePred204 → IsPrimeEqZeroPred16 → IsLogPrimeEqZeroPred
def WittSubspaceValuesNs4 : Prop := IsPolynomialRingsLePred68 → IsDerivEqZeroPred6 → IsPrimeAbsLePred2 → IsAbsLePred48 → IsPrimeEqPred28 → IsPolynomialRingsLePred132 → IsPolynomialRingsLePred204 →
  ZetaLSeriesNs38 → IsAbsLePred156 → CoreArithmeticNs166
def IsPolynomialRingsEqPred548 : Prop := IsPolynomialRingsLePred68 → IsPrimeZmodExistsPred4 → IsPrimeEventuallyPred → IsPrimeCardExistsPred10 → IsLogPrimeEqZeroPred →
  CoreArithmeticNs166 → IsPrimeExistsPred222 → IsPrimeMemPred14 → ExpCardStruct → ConvexMeasureNs1770 coreArithmeticDef_2604

theorem polynomial_rings_prop_lem_1648 (polynomial_rings_eq_lem_2166 : IsPrimeZmodExistsPred4) (coreArithmeticDef_804 : IsPrimeExistsPred240) (trace : IsPrimeAbsExistsPred) (IsMatrixLinearIffPred80 : IsPolynomialRingsEqPred766)
    (cells : IsPrimeCardExistsPred10) (shift : IsDerivEqZeroPred6) (res : IsPrimeEqPred28) (len : IsPrimeAbsLePred2) (scale : IsPolynomialRingsLePred68)
    (card_le_lem_910 : AbsSumStruct8) (box : IsPolynomialRingsEqPred1184) (log_eventually_lem_8 : IsPolynomialRingsEqPred1168) (sum_ne_zero_of_abs_lem : IsPolynomialRingsEqPred1670) (word : IsPolynomialRingsEqPred1372)
    (block : IsPolynomialRingsEqPred40) (kernel : PolynomialRingsNs2204) (val_fld_412 : IsPolynomialRingsEqPred620) (point : IsPrimeEqZeroPred16)
    (upper : IsCoreArithmeticEqPred1882) (lower : WittSubspaceValuesNs4) (unit : IsPrimeExistsPred222) (absDef_202 : IsPrimeMemPred14) (bound : ExpCardStruct)
    (glue : IsPolynomialRingsEqPred548) : ConvexMeasureNs1770 coreArithmeticDef_2604 :=
  have hf := log_eventually_lem_8 scale
  have hn := sum_ne_zero_of_abs_lem scale shift len card_le_lem_910 hf
  have hw := word scale len hf hn
  glue scale polynomial_rings_eq_lem_2166 (IsMatrixLinearIffPred80 coreArithmeticDef_804 trace) cells (upper scale shift len hf hn hw point)
    (lower scale shift len hf res hn hw (kernel scale (box scale) (block scale len)) (val_fld_412 scale hf)) unit absDef_202 bound

end Arithmetic2.EffectiveAbcEngine
