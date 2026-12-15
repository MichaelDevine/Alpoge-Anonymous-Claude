import Proofs.AbelianHeights.CoreArithmeticNs2522BoundsLogHeightFinrank
import Proofs.AbelianHeights.AbelianSettingWittSubspaceNs60
import Proofs.CoreArithmetic.Closed2CoreArithmeticNs3170

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module CategoryTheory AlgebraicGeometry PolynomialRingsNs1366 IsDedekindDomain

abbrev IsAbelianHeightsEqPred1064 (p : ∀ {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}, PolynomialRingsNs1366 g k Γ → Prop) : Prop :=
  ∀ g k Γ (X : PolynomialRingsNs1366 g k Γ), p X

def MatrixLinearNs1206 : Prop := IsAbelianHeightsEqPred1064 fun {g _ _} X => ∃ (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ) (f : _ → Fin m → ℂ) (Λ : _),
  Submodule.span ℂ (Set.range ψ) = submoduleMatrixDef_4 X.Ω X.lattice (16 ^ 2) ∧ ComplexAnalyticNs28 f Λ ∧
    (∀ a, convex_measure_exists_lem_240 X.Ω a ∈ Λ ↔ a ∈ X.matrixMatrixDef_12) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (convex_measure_exists_lem_240 X.Ω a)

def PolynomialRingsNs180 : Prop := IsAbelianHeightsEqPred1064 fun X => ∀ σ a, ∃ a', X.IsArtinGaloisExistsPred326 σ a a'

def MatrixLinearNs1326 : Prop := IsAbelianHeightsEqPred1064 fun {g _ _} X => ∀ σ,
  (∀ a a' b b', X.IsArtinGaloisExistsPred326 σ a a' → b - a ∈ X.matrixMatrixDef_12 → (X.IsArtinGaloisExistsPred326 σ b b' ↔ b' - a' ∈ X.matrixMatrixDef_12)) ∧
    (∀ a a' : PolynomialRingsStruct384 (Fin g), X.action σ a = a' → X.IsArtinGaloisExistsPred326 σ (linear_recurrence_eq_of_computable_lem a) (linear_recurrence_eq_of_computable_lem a')) ∧ ∀ a a', X.IsArtinGaloisExistsPred326 σ a a' → X.IsArtinGaloisExistsPred326 σ⁻¹ a' a

def CoreArithmeticNs3486 : Prop := IsAbelianHeightsEqPred1064 fun X => ∀ σ a a' b b', X.IsArtinGaloisExistsPred326 σ a a' → X.IsArtinGaloisExistsPred326 σ b b' → X.IsArtinGaloisExistsPred326 σ (a - b) (a' - b')

def CoreArithmeticNs3852 : Prop := IsAbelianHeightsEqPred1064 fun {g k Γ} X => ∀ N ≠ 0, Even N → X.MatrixLinearNs2140 N (matrixDef_834 N X.Ω) ∧
  (∀ a, ∃ b, matrixDef_834 N X.Ω b a ≠ 0) ∧ ∀ d, Γ.index ≠ 0 → Γ.index ≤ d →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ), finrank ℚ L ≤ (d * coreArithmeticDef_2762 g k N).factorial ∧
      ∀ a, X.ConvexMeasureFixedNs a → ∃ y, PolynomialRingsRepresentsNs i y (matrixDef_834 N X.Ω · a)

def ArtinGaloisNs808 : Prop := ∀ (ι L L' : Type) [Fintype ι] [Field L] [NumberField L] [Field L'] [NumberField L']
  (i : L →+* ℂ) (i' : L' →+* ℂ) (v : ι → ℂ) y y', PolynomialRingsRepresentsNs i y v → PolynomialRingsRepresentsNs i' y' v →
    logHeight y / finrank ℚ L = logHeight y' / finrank ℚ L'

def CoreArithmeticNs152 : Prop := IsAbelianHeightsEqPred1064 fun {g _ Γ} X => ∀ (r s : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ]
  (F : ι → V (Fin g) → ℂ) (G : κ → V (Fin g) → ℂ), Γ.index ≠ 0 → X.MatrixLinearNs2140 r F → X.MatrixLinearNs2140 s G →
    (∀ a, ∃ l, F l a ≠ 0) → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (c : ℝ), ∀ a, X.ConvexMeasureFixedNs a →
      ∃ x y, PolynomialRingsRepresentsNs i x (F · a) ∧ PolynomialRingsRepresentsNs i y (G · a) ∧ r ^ 2 * logHeight y ≤ s ^ 2 * logHeight x + c

def AbelianHeightsNs248 : Prop := IsAbelianHeightsEqPred1064 fun {g _ Γ} X => ∀ a (η : ℝ), X.ConvexMeasureFixedNs a →
  (∀ (r : ℕ) (ι : Type) [Fintype ι] (F : ι → V (Fin g) → ℂ), Γ.index ≠ 0 → X.MatrixLinearNs2140 r F → (∀ x, ∃ l, F l x ≠ 0) →
    IsLogHeightFinrankMatrixEventuallyPred F a (r ^ 2 * η) → X.AbelianHeightsNs536 a η) ∧ ∀ (ν : ℕ) a', ν ≠ 0 → ν • a - a' ∈ X.matrixMatrixDef_12 →
      X.ConvexMeasureFixedNs a' ∧ (X.AbelianHeightsNs536 a η → X.AbelianHeightsNs536 a' (ν ^ 2 * η))

def ConvexMeasureNs1498 : Prop := IsAbelianHeightsEqPred1064 fun {_ _ Γ} X => ∀ g' k' (Y : PolynomialRingsNs1366 g' k' Γ) (φ : Hom Y X) b, φ.CoreArithmeticNs222 →
  (X.ConvexMeasureFixedNs (φ.real b) ↔ Y.ConvexMeasureFixedNs b) ∧ (Γ.index ≠ 0 → Y.ConvexMeasureFixedNs b → ∀ η, X.AbelianHeightsNs536 (φ.real b) η ↔ Y.AbelianHeightsNs536 b η)

def CoreArithmeticNs2288 : Prop := IsAbelianHeightsEqPred1064 fun {g _ Γ} X => ∃ (W : PolynomialRingsNs1366 (8 * g) 1 Γ) (ψ : Hom X W) (χ : Hom W X),
  ψ.CoreArithmeticNs222 ∧ ∀ a, χ.real (ψ.real a) = a

def CoreArithmeticNs2474 : Prop := IsAbelianHeightsEqPred1064 fun {g k _} X => ∀ r t a, g + k + r ≤ t → r ≠ 0 → Even r → X.ConvexMeasureFixedNs a →
  ¬ X.IsAbelianHeightsEqZeroPred4 r a → ∃ (p : _) (q : V (Fin g) →ₗ[ℝ] V (Fin g)), X.MatrixStruct114 p (coreArithmeticDef_1506 t).factorial ∧
    (∀ x, linear_recurrence_eq_of_computable_lem (p x) = q (linear_recurrence_eq_of_computable_lem x)) ∧ ∃ x, (coreArithmeticDef_1506 t).factorial • a - q x ∈ X.matrixMatrixDef_12

def CoreArithmeticNs3444 : Prop := IsAbelianHeightsEqPred1064 fun {g k Γ} X => ∀ c p (q : V (Fin g) →ₗ[ℝ] V (Fin g)), c ≠ 0 →
  X.MatrixStruct114 p c → (∀ x, linear_recurrence_eq_of_computable_lem (p x) = q (linear_recurrence_eq_of_computable_lem x)) →
    ∃ g' < g, ∃ (Y : PolynomialRingsNs1366 g' (k * k * c) Γ) (φ : Hom Y X), φ.CoreArithmeticNs222 ∧ ∀ x, ∃ b, φ.real b = q x

abbrev MatrixLinearNs1664 (e C : ℕ → ℕ → ℕ) : Prop := ∀ t, WittSubspaceNs424.IsMvpolyPolyFinrankNeZeroPred6 t (e t) (C t)

def AbelianHeightsNs54 : Prop := ∀ e C (g N d : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (L : Type) [Field L]
  [NumberField L] (i : L →+* ℂ) (y : ℕ → MatrixLinearNs1568 (Fin g) N → L) (η : ℝ), MatrixLinearNs1664 e C → g ≠ 0 → 2 * coreArithmeticDef_1530 g ≤ N →
  4 ∣ N → MatrixLinearNs1282 Ω → finrank ℚ L ≤ d → (∀ j, PolynomialRingsRepresentsNs i (y j) (core_arithmetic_nonempty_lem N Ω (j • a))) → IsLogHeightEventuallyPred y η →
  WittSubspaceNs412 N (abelianHeightsDef_560 e C g N d) Ω (fun j : ℕ => j • a) → 1 + logHeight (y 0) ≤ coreArithmeticDef_522 e C g N d * η ∧
    ∀ j : ℕ, logHeight (y j) ≤ η * j ^ 2 + logHeight (y 0) + 4 ^ g * d

def PolynomialRingsNs516 : Prop := IsAbelianHeightsEqPred1064 fun {g k _} X => ∀ r N n a, N ≠ 0 → Even N → r ≠ 0 →
  ((n + 2) * N ^ 2).factorial ∣ r → X.IsAbelianHeightsEqZeroPred4 r a → WittSubspaceNs412 N n X.Ω (fun j : ℕ => j • (N : ℝ) • a) ∧ ∀ σ, X.ConvexMeasureFixedNs a →
    (∀ j < (16 * (N * k) ^ 2) ^ g, ∃ κ : ℂ, σ.1 ∘ (matrixDef_834 N X.Ω · (j • a)) = κ • (matrixDef_834 N X.Ω · (j • a))) →
      X.WittSubspacePointsNs4 σ (matrixDef_834 N X.Ω)

def IsNormPrimeNeZeroPred {L ι : Type} [Field L] {p : ℕ} [Fact p.Prime] (f : L →+* PadicAlgCl p) (y : ι → L) : Prop :=
  ∀ b b', y b ≠ 0 → y b' ≠ 0 → ‖f (y b)‖ = ‖f (y b')‖

def ArtinGaloisReductionNs : Prop := ∀ (g p : ℕ) [Fact p.Prime] (Ω : Matrix (Fin g) (Fin g) ℂ) (e : AlgebraicNumbers →+* ℂ)
  (ι : AlgebraicNumbers →+* PadicAlgCl p) (y : MatrixLinearNs1568 (Fin g) 8 → AlgebraicNumbers) (σ : RingAut ℂ) (γ : RingAut AlgebraicNumbers) (a a' : PolynomialRingsStruct384 (Fin g)) (n : ℕ) (κ : ℂ),
  MatrixLinearNs1282 Ω → p ≠ 2 → PolynomialRingsRepresentsNs e y (matrixMatrixDef_44 8 Ω) → IsNormPrimeNeZeroPred ι y → (∀ z, σ (e z) = e (γ z)) → IsNormAbsPrimeLePred ι 1 γ → ¬ p ∣ n →
  n • (a - a') ∈ MatrixLinearNs2444 _ → σ ∘ (matrixDef_834 4 Ω · (linear_recurrence_eq_of_computable_lem a)) = κ • (matrixDef_834 4 Ω · (linear_recurrence_eq_of_computable_lem a')) → a - a' ∈ MatrixLinearNs2444 _

def AbelianHeightsNs556 : Prop := ∀ (L : Type) [Field L] [NumberField L],
  (∀ (ι : Type) [Fintype ι] (y : ι → L), ∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ 2 * Fintype.card ι * logHeight y ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : L →+* PadicAlgCl p), p ∉ S → IsNormPrimeNeZeroPred f y) ∧
  (∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ Real.log |(discr L : ℝ)| ∧ ∀ (p : ℕ) [Fact p.Prime] (f : L →+* AlgebraicNumbers)
    (ι : AlgebraicNumbers →+* PadicAlgCl p) (γ : RingAut AlgebraicNumbers), p ∉ S → IsNormAbsPrimeLePred ι 1 γ → ∀ z, γ (f z) = f z) ∧
  ∀ S : Finset ℕ, ∃ T : Finset (HeightOneSpectrum (𝓞 L)), ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤
    finrank ℚ L * ∑ p ∈ S, Real.log p ∧ ∀ w ∉ T, ∀ p ∈ S, p.Prime → (p : 𝓞 L) ∉ w.asIdeal

def CoreArithmeticNs500 : Prop := ∀ e C, MatrixLinearNs1664 e C → IsAbelianHeightsEqPred1064 fun {g k Γ} X => ∀ d t a (η : ℝ), g ≠ 0 → g + k ≤ t →
  Γ.index ≠ 0 → Γ.index ≤ d → X.ConvexMeasureFixedNs a → X.AbelianHeightsNs536 a η → X.IsAbelianHeightsEqZeroPred4 (sumDef_592 e C d t) a →
    X.ArtinGaloisNs2078 (sumDef_154 e C d t) (sumDef_154 e C d t * η)

def IsSubmoduleMatrixNeZeroPred : Prop := ∀ e C, MatrixLinearNs1664 e C → ∀ G Γ (X : PolynomialRingsNs1366 G 1 Γ) d a (η : ℝ), Γ.index ≠ 0 → Γ.index ≤ d →
  X.ConvexMeasureFixedNs a → X.AbelianHeightsNs536 a η → X.PolynomialRingsNs84 a (abelianHeightsDef_484 e C G d) η

def IsSubmoduleSubmoduleMatrixMemPred {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Submodule ℚ (PolynomialRingsStruct384 (Fin g))) : Prop :=
  ∀ v ∈ Submodule.span ℝ (linear_recurrence_eq_of_computable_lem '' U), ∀ w, convex_measure_exists_lem_240 Ω w = Complex.I • convex_measure_exists_lem_240 Ω v → w ∈ Submodule.span ℝ (linear_recurrence_eq_of_computable_lem '' U)

def MatrixLinearNs2020 : Prop := IsAbelianHeightsEqPred1064 fun {g _ _} X => ∀ (U : Submodule ℚ (PolynomialRingsStruct384 (Fin g))) (ν : ℕ), U ≠ ⊤ → ν ≠ 0 →
  IsSubmoduleSubmoduleMatrixMemPred X.Ω U → ∃ r ≠ 0, Even r ∧ ∃ F ≠ 0, MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F ∧
    ∀ x, ∀ v ∈ Submodule.span ℝ (linear_recurrence_eq_of_computable_lem '' U), ν • x - v ∈ X.matrixMatrixDef_12 → F x = 0

def SchemesCurvesNs322 {g k Γ} (X : PolynomialRingsNs1366 g k Γ) (S : Set (V (Fin g))) : Prop :=
  ∀ r ≠ 0, Even r → ∀ F, MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F → (∀ x ∈ S, F x = 0) → F = 0

def CoreArithmeticNs48 : Prop := IsAbelianHeightsEqPred1064 fun {g _ Γ} X => ∀ a (ν : ℕ), g ≠ 0 → ν ≠ 0 →
  SchemesCurvesNs322 X (.range fun ρ : Hom X X => ρ.real a) → ν • a ∉ X.matrixMatrixDef_12 ∧ ∀ g' k' (Y : PolynomialRingsNs1366 g' k' Γ)
    (φ : Hom Y X) b, ν • a - φ.real b ∈ X.matrixMatrixDef_12 → ∀ S, Y.IsPrimeEqPred98 S → X.IsPrimeEqPred98 S

def MatrixLinearNs1024 : Prop := IsAbelianHeightsEqPred1064 fun {g _ Γ} X => ∀ G (W : PolynomialRingsNs1366 G 1 Γ) (ψ : Hom X W) (χ : Hom W X) g' k'
  (Y : PolynomialRingsNs1366 g' k' Γ) (φ : Hom Y W) a b (ν : ℕ), ψ.CoreArithmeticNs222 → (∀ x, χ.real (ψ.real x) = x) → φ.CoreArithmeticNs222 →
  ν ≠ 0 → SchemesCurvesNs322 X (.range fun j : ℤ => j • a) → ν • ψ.real a - φ.real b ∈ W.matrixMatrixDef_12 →
    ∃ (N : Matrix (Fin g') (Fin g) ℂ) (Q : Matrix (Fin g) (Fin g') ℂ), Q * N = k' • 1 ∧
      (∀ x ∈ X.matrixMatrixDef_12, ∃ l, N *ᵥ convex_measure_exists_lem_240 X.Ω x = convex_measure_exists_lem_240 Y.Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l)) ∧
        ∀ l, ∃ x ∈ X.matrixMatrixDef_12, Q *ᵥ convex_measure_exists_lem_240 Y.Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l) = convex_measure_exists_lem_240 X.Ω x

abbrev IsAbelianHeightsPropPred14 (p : ∀ {K : AlgClosureLoc10} [NumberField K] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {m : ℕ}, WittSubspaceNs1084 A.X (Fin m) →
    ((Fin (dim A) → ℂ) →+ ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))) → Prop) : Prop :=
  ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (e : AlgebraicNumbers →+* ℂ) m (c : WittSubspaceNs1084 A.X (Fin m)) U (t : Fin (dim A) → _) u,
    SchemesCurvesStruct78 (U := U) t u → p (e := e) c u

def SchemesCurvesNs854 : Prop := IsAbelianHeightsPropPred14 fun c u => ∃ k, Nonempty (AbelianHeightsBoundsNs2 c u k)

def CoreArithmeticNs3638 : Prop := IsAbelianHeightsPropPred14 fun c u => ∀ k (Z : AbelianHeightsBoundsNs2 c u k), ∃ X, Z.MatrixLinearNs1238 X

def SchemesCurvesNs230 : Prop := IsAbelianHeightsPropPred14 fun c u => ∀ k (Z : AbelianHeightsBoundsNs2 c u k) X, Z.MatrixLinearNs1238 X →
  X.MatrixLinearNs2140 2 Z.artin_galois_prop_lem_18 ∧ (∀ a, ∃ i, Z.artin_galois_prop_lem_18 i a ≠ 0) ∧ ∀ σ a a', X.IsArtinGaloisExistsPred326 σ a a' ↔ Z.ConvexMeasureNs1152 σ.1 a a'

def SchemesCurvesNs98 : Prop := IsAbelianHeightsPropPred14 fun {K _ A e m} c u => ∀ k (Z : AbelianHeightsBoundsNs2 c u k) X (P : ArtinGaloisNs1088 A (RingHom.id K)),
  Z.MatrixLinearNs1238 X → ∃ a, X.ConvexMeasureFixedNs a ∧ ∀ j : ℤ, Z.IsAbelianHeightsEqPred1194 (j • P) (j • a) ∧ (j • a ∈ X.matrixMatrixDef_12 ↔ j • P = 0) ∧
    ∀ y y' : Fin m → K, c.SchemesCurvesNs414 (j • P).artinGaloisDef_16 y → c.SchemesCurvesNs414 (-(j • P)).artinGaloisDef_16 y' → ∃ w,
      PolynomialRingsRepresentsNs (e.comp (algebraMap K AlgebraicNumbers)) w (Z.artin_galois_prop_lem_18 · (j • a)) ∧ logHeight w = 2 * (logHeight y + logHeight y')

def ComplexAnalyticNs206 : Prop := IsAbelianHeightsPropPred14 fun {K _ A _ _} c u => ∀ k (Z : AbelianHeightsBoundsNs2 c u k) X (α : Type)
  (P : α → ArtinGaloisNs1088 A (RingHom.id K)) (a : α → _), Z.MatrixLinearNs1238 X → (∀ j, Z.IsAbelianHeightsEqPred1194 (P j) (a j)) →
    (∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).artinGaloisDef_16 ⁻¹ᵁ O) → SchemesCurvesNs322 X (.range a)

def SchemesCurvesNs154 : Prop := IsAbelianHeightsPropPred14 fun {_ _ A _ _} c u => ∀ k (Z : AbelianHeightsBoundsNs2 c u k) X
  (f : Grp.mk A.X ⟶ Grp.mk A.X), Z.MatrixLinearNs1238 X →
    ∃ ρ : Hom X X, ∀ a, (Z.cover (ρ.real a)).hom = (Z.cover a).hom ≫ f.hom.hom

def SchemesCurvesNs850 : Prop := IsAbelianHeightsPropPred14 fun {K _ A _ _} c u => ∀ k (Z : AbelianHeightsBoundsNs2 c u k) X S (w : ArtinGaloisNs2550 K), Z.MatrixLinearNs1238 X →
  X.IsPrimeEqPred98 S → (∀ p ∈ S, p.Prime → (p : 𝓞 K) ∉ w.asIdeal) → ArtinGaloisNs3078 A w

def ArtinGaloisNs3184 : Prop := ∀ g (Ω : AbelianSetting.Siegel g) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) y,
  PolynomialRingsRepresentsNs i y (matrixMatrixDef_44 8 Ω.1) → AbelianSetting.IsLogHeightFinrankExistsPred6 Ω (128 * finrank ℚ L) (128 * logHeight y)

def CoreArithmeticNs298 : Prop := ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : ℕ → MatrixLinearNs1568 (Fin g) N → L), MatrixLinearNs1282 Ω → N ≠ 0 → 4 ∣ N → (∀ j, PolynomialRingsRepresentsNs i (y j) (core_arithmetic_nonempty_lem N Ω (j • a))) →
    ∃ η : ℝ, Filter.Tendsto (fun j : ℕ => logHeight (y j) / j ^ 2) Filter.atTop (nhds η)

open AbelianSetting in
def ExplicitInequalities : Prop := ∀ e C, MatrixLinearNs1664 e C → IsAbelianHeightsExistsPred112 (abelianHeightsDef_26 e C) ∧ IsIdealNormIdealLogExistsPred (abelianHeightsDef_26 e C) ∧
  IsAbelianHeightsExistsPred168 (abelianHeightsDef_26 e C) ∧
    ∀ c, AbelianSetting.PolynomialRingsNs100 c → IsAbelianHeightsNeZeroPred60 fun g d => abelianHeightsDef_26 e C g d * (c (g, d, 1) + 1)

def ConvexMeasureNs2232 : Prop := ∀ e C : ℕ → ℕ → ℕ, (Computable₂ e → Computable₂ C → Computable₂ (abelianHeightsDef_26 e C)) ∧
  ∀ G, Closed2.CoreArithmeticNs3170 G → (∀ t n, e t n ≤ G (t + n)) → (∀ t n, C t n ≤ G (t + n)) →
    ∀ g d, abelianHeightsDef_26 e C g d ≤ Closed2.jump^[3] G (g + d)

open AbelianSetting in
def IsAbelianHeightsLePred2 : Prop := ∀ c c' : ℕ → ℕ → ℕ, (∀ g d, c g d ≤ c' g d) → (IsAbelianHeightsExistsPred112 c → IsAbelianHeightsExistsPred112 c') ∧
  (IsIdealNormIdealLogExistsPred c → IsIdealNormIdealLogExistsPred c') ∧ (IsAbelianHeightsExistsPred168 c → IsAbelianHeightsExistsPred168 c') ∧
    (IsAbelianHeightsNeZeroPred60 c → IsAbelianHeightsNeZeroPred60 c')

def IsComputableEqPred : Prop := AbelianSetting.AbelianHeightsNs140 ∧ ExplicitInequalities ∧ ConvexMeasureNs2232 ∧ IsAbelianHeightsLePred2

end CoreArithmeticNs2522.AbelianHeightsNs4
