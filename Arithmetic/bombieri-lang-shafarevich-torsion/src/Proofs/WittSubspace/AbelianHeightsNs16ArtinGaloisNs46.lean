import Proofs.WittSubspace.AbelianHeightsNs16PolynomialRingsNs244

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
open Polynomial NumberField Height Module Finset
open Polynomial.Bivariate (swap)
open scoped Classical

def ArtinGaloisNs46 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ConvexMeasureNs30 K L),
  ∃ τ A, S.IsCardLePred12 τ A

def CoreArithmeticNs2740 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ConvexMeasureNs30 K L) (τ : WittSubspaceSetupNs K L)
  (A : Finset K), S.IsCardLePred12 τ A → ∃ CoreArithmeticNs1748, S.IsMvpolyPolyNeZeroPred8 CoreArithmeticNs1748

def MatrixLinearNs2454 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ConvexMeasureNs30 K L) (τ : WittSubspaceSetupNs K L)
  (A : Finset K), S.IsCardLePred12 τ A → S.IsFinPlaceCardLePred τ

def PolynomialRingsNs136 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ConvexMeasureNs30 K L) (τ : WittSubspaceSetupNs K L)
  (towerBound : L[X][X]), MatrixLinearNs232 S.P.m towerBound → 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 < (S.on towerBound).card →
  ∃ WittSubspaceNs304 : Finset (L × L), WittSubspaceNs304.card ≤ 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 ∧ ∀ z, ev towerBound z = 0 → z ∉ WittSubspaceNs304 →
    S.P.s₁ * S.A.hh z.1 ≤ S.U → S.P.s₁ * S.A'.hh z.2 ≤ S.U → S.P.T * S.artinGaloisDef_44 τ z ≤ S.Λ.wt

def IsCardNormExistsPred4 : Prop := ∀ (r : ℕ) (T : Finset ℂ), 2 ≤ r → 65 * r ≤ T.card → ∃ a ∈ T, ∃ a' ∈ T, a ≠ a' ∧
  r ≤ (T.filter fun x => ‖x - a‖ ≤ ‖a' - a‖).card ∧ r ≤ (T.filter fun x => 2 * ‖a' - a‖ ≤ ‖x - a‖).card

def MatrixLinearNs1934 : Prop := ∀ (K : Type) [Field K] [NumberField K] (U : ℝ) (n : ℕ) (T : Finset K), (finrank ℚ K : ℝ) ≤ U →
  120 * U ≤ n → ConvexMeasureNs1754 U n (T : Set K) → T.card < 65 * n ^ 2

def CoreArithmeticNs3744 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ConvexMeasureNs30 K L)
  (CoreArithmeticNs1748 towerBound : L[X][X]), S.IsMvpolyPolyNeZeroPred8 CoreArithmeticNs1748 → S.IsCardLtPred4 CoreArithmeticNs1748 towerBound → ∃ ρ, S.IsIdealExistsPred32 towerBound ρ

def EuclideanPlaneR2 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ConvexMeasureNs30 K L)
  (CoreArithmeticNs1748 O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : WittSubspaceSetupNs K L), S.ConvexMeasureFlatNs CoreArithmeticNs1748 O₁ O₂ ρ₁ ρ₂ →
  ∃ ArtinGaloisNs2700 : Finset L, ArtinGaloisNs2700.card ≤ 3 * S.P.m * S.P.coreArithmeticDef_1150 ∧ ∀ x, x ∉ ArtinGaloisNs2700 → ∀ n, IsMatrixLinearPropPred40 CoreArithmeticNs1748 (n + 2) x →
    Full O₁ O₂ x ∧ (∃ x', CoreArithmeticNs24 O₁ O₂ x x' ∧ x' ≠ x) ∧ ∀ y ∈ matrix_linear_nonempty_lem_12 O₁ x, S.IsWittSubspaceLePred130 τ₁ τ₂ ρ₁ (x, y) ∧
      ∀ x' ∈ matrix_linear_nonempty_lem_12 (swap O₂) y, S.IsWittSubspaceLePred130 τ₁ τ₂ ρ₂ (x', y) ∧ IsMatrixLinearPropPred40 CoreArithmeticNs1748 n x'

def PolynomialRingsNs606 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ConvexMeasureNs30 K L)
  (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : WittSubspaceSetupNs K L) (x y x' : L) (i : ℕ), 1 ≤ S.P.m * ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ ≤ S.P.m → i ≤ S.P.m →
  S.IsWittSubspaceLePred130 τ₁ τ₂ ρ₁ (x, y) → S.IsWittSubspaceLePred130 τ₁ τ₂ ρ₂ (x', y) →
  S.P.E * S.A.hh x ≤ (i + 1) * (12 * S.P.m * S.P.PolynomialRingsNs2238) * S.U →
    S.P.E * S.A.hh x' ≤ (i + 2) * (12 * S.P.m * S.P.PolynomialRingsNs2238) * S.U ∧ S.P.s₀ * S.A.hh x' ≤ S.U ∧
      S.P.T * S.wittSubspaceDef_366 τ₁ x x' ≤ 2 * S.Λ.wt ∧ S.P.T * S.wittSubspaceDef_366 τ₂ x x' ≤ 2 * S.Λ.wt

def CoreArithmeticNs2568 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ConvexMeasureNs30 K L)
  (CoreArithmeticNs1748 O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : WittSubspaceSetupNs K L), S.ConvexMeasureFlatNs CoreArithmeticNs1748 O₁ O₂ ρ₁ ρ₂ → S.IsFinPlaceCardLePred τ₁ →
  ∃ F : Finset K, F.card ≤ S.P.fail ∧ ∀ x ∈ S.X, x ∉ F → ∃ ConvexMeasureGenNs, S.absDef_4 O₁ O₂ τ₂ (S.s x) ConvexMeasureGenNs

def ArtinGaloisNs896 : Prop := ∀ (L : Type) [Field L] (m : ℕ) (O₁ O₂ : L[X][X]) (ConvexMeasureGenNs : Finset L), MatrixLinearNs232 m O₁ → MatrixLinearNs232 m O₂ →
  polyNatDegDef O₁ * natDegDef_22 O₂ ≤ natDegDef_22 O₁ * polyNatDegDef O₂ → (∀ v ∈ ConvexMeasureGenNs, Full O₁ O₂ v ∧ ∀ v', CoreArithmeticNs24 O₁ O₂ v v' → v' ∈ ConvexMeasureGenNs) →
    ∑ v ∈ ConvexMeasureGenNs, absDef_232 O₁ O₂ v = 0

def PolynomialRingsNs78 : Prop := ∀ (L : Type) [Field L] [NumberField L] (O₁ O₂ : L[X][X]) (ConvexMeasureGenNs : Finset L), ConvexMeasureGenNs.Nonempty →
  (∀ v ∈ ConvexMeasureGenNs, Full O₁ O₂ v ∧ (∃ v', CoreArithmeticNs24 O₁ O₂ v v' ∧ v' ≠ v) ∧ ∀ v', CoreArithmeticNs24 O₁ O₂ v v' → v' ∈ ConvexMeasureGenNs) →
    ∃ v ∈ ConvexMeasureGenNs, absDef_232 O₁ O₂ v ≠ 0

def FinPlaceCardNatDegStruct : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (G : L[X]) (T : Finset L) (f : L → L),
  G.natDegree < T.card → (∀ x ∈ T, G.eval x ≠ 0) → (∀ x ∈ T, ∀ a ∈ T, x ≠ a → w (f x - x) < w (x - a)) →
    ∃ x ∈ T, w (G.eval (f x) - G.eval x) < w (G.eval x)

def CardStruct124 : Prop := ∀ (α : Type) (Y : Finset α) (rel : α → α → Prop) (n c : ℕ), 1 ≤ c → 8 * c ≤ n → n ≤ 2 * Y.card →
  (∀ T ⊆ Y, T.card = c + 1 → ∃ x ∈ T, ∃ a ∈ T, x ≠ a ∧ rel x a) →
    n ^ 2 ≤ 64 * c * ((Y ×ˢ Y).filter fun z => z.1 ≠ z.2 ∧ rel z.1 z.2).card

def FinPlaceLogPrimeStruct : Prop := ∀ (L ι : Type) [Field L] [NumberField L] (w : FinitePlace L) (p D M ν : ℕ) (I : Finset ι) (t : ι → L),
  p.Prime → w (p : L) < 1 → 1 ≤ M → (∀ i ∈ I, t i ≠ 0) → (∀ i ∈ I, ∀ j ∈ I, (minpoly ℚ (t i / t j)).natDegree ≤ D) →
  (∀ i ∈ I, (I.filter fun j => w (t j) = w (t i)).card ≤ ν) →
    I.card * -Real.log (w (p : L)) ≤ (2 * M + 1) * ν * -Real.log (w (p : L)) + D / M * ∑ i ∈ I, |Real.log (w (t i))|

def FinPlaceLogHeightLogStruct : Prop := ∀ (L : Type) [Field L] [NumberField L] (S : Finset (FinitePlace L)) (t : L),
  ∑ w ∈ S, |Real.log (w t)| ≤ 2 * logHeight₁ t

def FinPlaceFinrankLogStruct2 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (w : FinitePlace L)
  (p D M c : ℕ) (Y : Finset K) (P Q : L[X]) (f : K → L), p.Prime → w (p : L) < 1 → 1 ≤ M → finrank ℚ K ≤ D → 1 ≤ c →
  8 * c ≤ Y.card → P.natDegree ≤ c → Q.natDegree ≤ c →
  (∀ x ∈ Y, P.eval (s x) ≠ 0 ∧ Q.eval (s x) ≠ 0 ∧
    w (P.eval (s x) / Q.eval (s x)) ≤ w (P.eval (f x) / Q.eval (f x) - P.eval (s x) / Q.eval (s x))) →
  ∃ a e : K, e ≠ 0 ∧ (Y.card : ℝ) ^ 2 * -Real.log (w (p : L)) ≤ 64 * c * (Y.card * (2 * M + 1) *
    (Y.filter fun x => ¬ complex_analytic_eq_lem_4 w ![(s x - s a) / s e, 1] ![(f x - s a) / s e, 1] < 1).card * -Real.log (w (p : L)) +
      D / M * ∑ x ∈ Y, ∑ x' ∈ Y, |Real.log (w (s x - s x'))|)

def CoreArithmeticNs2 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ConvexMeasureNs30 K L)
  (CoreArithmeticNs1748 O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ), ¬ S.ConvexMeasureFlatNs CoreArithmeticNs1748 O₁ O₂ ρ₁ ρ₂

def TensorLiouvilleNs4 {K L : Type} [Field K] [Field L] (s s' : K →+* L) (X : Finset K) (B : ℕ) : Prop :=
  ∃ a b c e : L, ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) ∧ ∃ X' ⊆ X, X.card ≤ X'.card + B ∧
    ∀ x ∈ X', a * s x * s' x + b * s x + c * s' x + e = 0

def WittSubspaceStruct238 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ConvexMeasureNs30 K L) (CoreArithmeticNs1748 : L[X][X]),
  S.CombinatoricsGraphNs34 CoreArithmeticNs1748 → TensorLiouvilleNs4 S.s S.s' S.X (2 * S.P.m * S.P.N)

def IsWittSubspaceExistsPred224 : Prop := ∀ (G : AlgebraicNumbers[X][X]) (V : Finset AlgebraicNumbers) (n : ℕ), ∃ Y : Finset AlgebraicNumbers,
  ∀ (L : Type) [Field L] (j : L →+* AlgebraicNumbers), (∀ y ∈ Y, y ∈ j.range) →
    ∃ H : L[X][X], H.map (mapRingHom j) = G ∧ ∀ v, j v ∈ V → IsMatrixLinearPropPred40 H n v

def SchemesCurvesNs38 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ σ' : K →+* AlgebraicNumbers) (P : ConvexMeasureNs1122) (U : ℝ) (X : Finset K) (t : K → K),
  finrank ℚ K ^ 2 ≤ P.D → 1 ≤ U → MatrixLinearReductionNs σ σ' P.p₀ (U / P.Q) →
  (∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : SchemesCurvesNs40 L P (U * finrank ℚ L), A.MatrixLinearNs364 s X t) →
    TensorLiouvilleNs4 σ σ' X (2 * P.m * P.N)

structure WittSubspaceNs1158 : Prop where
  p1 : PolynomialRingsNs244
  p2 : PolynomialRingsNs244 → BinaryPolynomial
  core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854
  val_fld_3634 : MatrixLinearNs1854 → FinPlaceSumStruct4
  val_fld_2868 : WittSubspaceStruct134
  val_fld_4720 : PolynomialRingsNs244 → MatrixLinearNs1854 → WittSubspaceStruct214
  core_arithmetic_iff_lem_736 : PolynomialRingsNs612
  val_fld_5902 : PolynomialRingsNs244 → AbelianHeightsNs278
  core_arithmetic_le_lem_5828 : PolynomialRingsNs612 → AbelianHeightsNs278 → DiscrFinrankLogStruct46
  x1 : PolynomialRingsNs1846
  core_arithmetic_le_lem_5742 : PolynomialRingsNs1846 → PolynomialRingsNs1210
  core_arithmetic_le_lem_5916 : PolynomialRingsNs1130
  core_arithmetic_le_lem_306 : PolynomialRingsNs1210 → PolynomialRingsNs1896
  core_arithmetic_le_lem_2382 : BinaryPolynomial → MatrixLinearNs1854 → PolynomialRingsNs1130 → PolynomialRingsNs1896 → CoeffNatDegStruct → SubmoduleDegStruct → SchemesCurvesNs568
  val_fld_4142 : CoeffNatDegStruct
  val_fld_3802 : CoeffNatDegStruct → CardStruct110
  val_fld_2832 : CoeffNatDegStruct → CardStruct48
  val_fld_3046 : CoeffNatDegStruct → SubmoduleDegStruct
  c1 : CoeffNatDegStruct → SchemesCurvesNs34
  c2 : CoeffNatDegStruct → CardStruct110 → SchemesCurvesNs34 → ArtinGaloisNs674
  matrix_linear_eq_lem_12938 : CoeffNatDegStruct → ArtinGaloisNs674 → MatrixLinearNs1582
  combinatoricsGraphDef_634 : PolynomialRingsNs1868
  combinatoricsGraphDef_290 : CoeffNatDegStruct → SchemesCurvesNs34 → ArtinGaloisNs674 → PolynomialRingsNs1868 → PolynomialRingsNs2338
  polynomial_rings_prop_lem_1164 : CoeffNatDegStruct → PolynomialRingsNs2174
  matrix_linear_prop_lem_1382 : CoeffNatDegStruct → ArtinGaloisNs1898
  matrix_linear_prop_lem_1058 : CoeffNatDegStruct → CardStruct110 → ArtinGaloisNs674 → ArtinGaloisNs714
  matrix_linear_le_lem_1420 : CoeffNatDegStruct → CardStruct110 → IsMvpolyPolyPrimeLePred54
  s1 : MatrixLinearNs1854 → ArtinGaloisNs46
  s2 : MatrixLinearNs1854 → FinPlaceSumStruct4 → WittSubspaceStruct214 → SchemesCurvesNs568 → CoeffNatDegStruct → CardStruct48 → CoreArithmeticNs2740
  witt_subspace_eq_lem_2272 : MatrixLinearNs1854 → FinPlaceSumStruct4 → SchemesCurvesNs568 → CoeffNatDegStruct → CardStruct48 → MatrixLinearNs2454
  witt_subspace_eq_lem_3180 : FinPlaceSumStruct4 → WittSubspaceStruct214 → SchemesCurvesNs568 → CoeffNatDegStruct → ArtinGaloisNs674 → MatrixLinearNs1582 → PolynomialRingsNs136
  witt_subspace_eq_lem_1370 : IsCardNormExistsPred4
  witt_subspace_le_lem_560 : PolynomialRingsNs1130 → PolynomialRingsNs1896 → IsCardNormExistsPred4 → MatrixLinearNs1934
  e1 : CoeffNatDegStruct → CardStruct110 → ArtinGaloisNs674 → PolynomialRingsNs2338 → PolynomialRingsNs2174 → ArtinGaloisNs1898 → CoreArithmeticNs3744
  e2 : CoeffNatDegStruct → CardStruct110 → ArtinGaloisNs674 → ArtinGaloisNs1898 → ArtinGaloisNs714 → PolynomialRingsNs136 → EuclideanPlaneR2
  matrix_linear_eq_lem_9940 : FinPlaceSumStruct4 → PolynomialRingsNs606
  matrix_linear_eq_lem_662 : FinPlaceSumStruct4 → EuclideanPlaneR2 → PolynomialRingsNs606 → CoreArithmeticNs2568
  matrix_linear_eq_lem_8308 : CoeffNatDegStruct → CardStruct110 → ArtinGaloisNs896
  core_arithmetic_eq_lem_18972 : PolynomialRingsNs78
  witt_subspace_eq_lem_1998 : FinPlaceCardNatDegStruct
  witt_subspace_eq_lem_1976 : CardStruct124
  witt_subspace_lt_lem_104 : PolynomialRingsNs244 → FinPlaceLogPrimeStruct
  log_height_sum_ne_zero_lem : FinPlaceLogHeightLogStruct
  witt_subspace_lt_lem_120 : MatrixLinearNs1854 → FinPlaceCardNatDegStruct → CardStruct124 → FinPlaceLogPrimeStruct → FinPlaceFinrankLogStruct2
  witt_subspace_eq_lem_2668 : PolynomialRingsNs244 → FinPlaceSumStruct4 → IsMvpolyPolyPrimeLePred54 → ArtinGaloisNs46 → MatrixLinearNs2454 → CoreArithmeticNs2568 → ArtinGaloisNs896 → PolynomialRingsNs78 → FinPlaceLogHeightLogStruct → FinPlaceFinrankLogStruct2 → CoreArithmeticNs2
  core_arithmetic_eq_lem_2660 : WittSubspaceStruct134 → CoeffNatDegStruct → ArtinGaloisNs1898 → CoreArithmeticNs3744 → CoreArithmeticNs2 → WittSubspaceStruct238
  combinatorics_graph_exists_lem_508 : IsWittSubspaceExistsPred224
  key : CoeffNatDegStruct → ArtinGaloisNs46 → CoreArithmeticNs2740 → WittSubspaceStruct238 → IsWittSubspaceExistsPred224 → SchemesCurvesNs38

theorem WittSubspaceNs1158.witt_subspace_eq_lem_1532 (h : WittSubspaceNs1158) : DiscrFinrankLogStruct46 ∧ MatrixLinearNs1934 ∧ SchemesCurvesNs38 := by
  have p2 := h.p2 h.p1
  have val_fld_3634 := h.val_fld_3634 h.core_arithmetic_ne_zero_lem_70
  have val_fld_4720 := h.val_fld_4720 h.p1 h.core_arithmetic_ne_zero_lem_70
  have core_arithmetic_le_lem_306 := h.core_arithmetic_le_lem_306 (h.core_arithmetic_le_lem_5742 h.x1)
  have b := h.val_fld_3802 h.val_fld_4142
  have c := h.val_fld_2832 h.val_fld_4142
  have core_arithmetic_le_lem_2382 := h.core_arithmetic_le_lem_2382 p2 h.core_arithmetic_ne_zero_lem_70 h.core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 h.val_fld_4142 (h.val_fld_3046 h.val_fld_4142)
  have c1 := h.c1 h.val_fld_4142
  have c2 := h.c2 h.val_fld_4142 b c1
  have matrix_linear_prop_lem_1382 := h.matrix_linear_prop_lem_1382 h.val_fld_4142
  have s1 := h.s1 h.core_arithmetic_ne_zero_lem_70
  have witt_subspace_eq_lem_3180 := h.witt_subspace_eq_lem_3180 val_fld_3634 val_fld_4720 core_arithmetic_le_lem_2382 h.val_fld_4142 c2 (h.matrix_linear_eq_lem_12938 h.val_fld_4142 c2)
  have matrix_linear_eq_lem_662 := h.matrix_linear_eq_lem_662 val_fld_3634 (h.e2 h.val_fld_4142 b c2 matrix_linear_prop_lem_1382 (h.matrix_linear_prop_lem_1058 h.val_fld_4142 b c2) witt_subspace_eq_lem_3180) (h.matrix_linear_eq_lem_9940 val_fld_3634)
  have witt_subspace_eq_lem_2668 := h.witt_subspace_eq_lem_2668 h.p1 val_fld_3634 (h.matrix_linear_le_lem_1420 h.val_fld_4142 b) s1 (h.witt_subspace_eq_lem_2272 h.core_arithmetic_ne_zero_lem_70 val_fld_3634 core_arithmetic_le_lem_2382 h.val_fld_4142 c) matrix_linear_eq_lem_662 (h.matrix_linear_eq_lem_8308 h.val_fld_4142 b) h.core_arithmetic_eq_lem_18972 h.log_height_sum_ne_zero_lem
    (h.witt_subspace_lt_lem_120 h.core_arithmetic_ne_zero_lem_70 h.witt_subspace_eq_lem_1998 h.witt_subspace_eq_lem_1976 (h.witt_subspace_lt_lem_104 h.p1))
  have e1 := h.e1 h.val_fld_4142 b c2 (h.combinatoricsGraphDef_290 h.val_fld_4142 c1 c2 h.combinatoricsGraphDef_634) (h.polynomial_rings_prop_lem_1164 h.val_fld_4142) matrix_linear_prop_lem_1382
  exact ⟨h.core_arithmetic_le_lem_5828 h.core_arithmetic_iff_lem_736 (h.val_fld_5902 h.p1), h.witt_subspace_le_lem_560 h.core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 h.witt_subspace_eq_lem_1370,
    h.key h.val_fld_4142 s1 (h.s2 h.core_arithmetic_ne_zero_lem_70 val_fld_3634 val_fld_4720 core_arithmetic_le_lem_2382 h.val_fld_4142 c) (h.core_arithmetic_eq_lem_2660 h.val_fld_2868 h.val_fld_4142 matrix_linear_prop_lem_1382 e1 witt_subspace_eq_lem_2668) h.combinatorics_graph_exists_lem_508⟩

end MatrixLinearNs184.AbelianHeightsNs16
