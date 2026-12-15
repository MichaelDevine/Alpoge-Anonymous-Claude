import Proofs.CoreArithmetic.PolynomialRingsNs34MatrixLinearNs1182

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.PolynomialRingsNs34
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)

def SchemesCurvesNs34 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (E : WittSubspaceNs624 A k), E.MatrixLinearNs2764 (0, 1) → ∀ s : Finset Nat.Primes,
  ∑ ℓ ∈ s, WittSubspaceNs806.IsPrimeSumPrimeLePred E ℓ * Real.log ℓ ≤ WittSubspaceNs134 d E

def ArtinGaloisNs674 : Prop := ∀ (A : MatrixLinearNs110) (k : ℕ) (E : WittSubspaceNs624 A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.MatrixLinearNs2764 ((s : ℚ), 1) →
  E.polynomialRingsDef_1168 (j + 1) ≤ IsAbsExistsPred156 (ConvexMeasureNs2026.matrixDef_736 !![1, -s; 0, 1] (j + 1))
    (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun i : Fin (j + 1) => (E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - (i : ℕ) * k))

def MatrixLinearNs1582 : Prop := ∀ (A : MatrixLinearNs110) (k : ℕ) (E : WittSubspaceNs624 A k) (ℓ : Nat.Primes) (s : ℤ) (j : ℕ), 2 ≤ k → s ≠ 0 → E.MatrixLinearNs2764 ((s : ℚ), 1) →
  (A.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (j + 1))).map (WittSubspaceNs806.ev 0 (j + 1)) ≤
    (A.pl ℓ).T.tensorPower (((E.PolynomialRingsNs1248 : ℝ) - j) / k * padicValInt ℓ s)
      ((A.pl ℓ).val_fld_6074 ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.convex_measure_eq_lem_120 ((s : ℚ), 1))).pt.1

def WeightedHomogProdStruct : Prop := ∀ (A : MatrixLinearNs110) (ℓ : Nat.Primes) (y : A.M.F) (R : ℕ) (ξ : ℝ≥0), ConvexMeasureNs2026.ConvexMeasureNs836 y R →
  (A.pl ℓ).T.Bounded2 ((A.pl ℓ).val_fld_6074 (ξ • y)).pt.1 (ξ * R) ∧
  (∀ a : ℤ, (A.pl ℓ).T.tensorPower (-((ξ : ℝ) * a)) (A.IsPolynomialRingsExistsPred102 ℓ (y.step a)) ≤ ((A.pl ℓ).val_fld_6074 (ξ • y)).pt.1) ∧
  ∀ G : (A.pl ℓ).T.Sub Unit, (A.pl ℓ).T.tensorPower (ξ * R) (A.pl ℓ).T.o ≤ G →
    (A.pl ℓ).T.rel ((A.pl ℓ).val_fld_6074 (ξ • y)).pt.1 G ≤
      ∑ a ∈ Finset.Ioc (-(R : ℤ)) R, (A.pl ℓ).T.rel ((A.pl ℓ).T.tensorPower (-((ξ : ℝ) * a)) (A.IsPolynomialRingsExistsPred102 ℓ (y.step a))) G

def PolynomialRingsNs1868 : Prop := ∀ (A : MatrixLinearNs110) (_ : ConvexMeasureNs62 A) (k : ℕ) (E : WittSubspaceNs624 A k) (ℓ : Nat.Primes) (s : ℤ), 2 ≤ k → s ≠ 0 →
  E.MatrixLinearNs2764 (0, 1) → E.MatrixLinearNs2764 ((s : ℚ), 1) →
  dist ((A.pl ℓ).nu_2 ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.convex_measure_eq_lem_120 (0, 1)))
    ((A.pl ℓ).nu_2 ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.convex_measure_eq_lem_120 ((s : ℚ), 1))) ^ 2 ≤
    8 * ((padicValInt ℓ s : ℝ) * E.PolynomialRingsNs1248 / k) * WittSubspaceNs806.IsPrimeSumPrimeLePred E ℓ

def PolynomialRingsNs2338 : Prop := ∀ (A : MatrixLinearNs110) (k : ℕ) (E : WittSubspaceNs624 A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
  E.MatrixLinearNs2764 (0, 1) → E.MatrixLinearNs2764 ((s : ℚ), 1) →
  (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j)))
    ((A.pl ℓ).T.coreArithmeticDef_804 ((G : ℝ) * padicValInt ℓ u) (A.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - G * k)))) ≤
    A.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1))

def PolynomialRingsNs2174 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (E : WittSubspaceNs624 A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.MatrixLinearNs2764 (0, 1) → E.MatrixLinearNs2764 ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * CoreArithmeticNs908.logSumDef_22 A u G ((E.convex_measure_eq_lem_120 (0, 1)).step a) ((E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ WittSubspaceNs134 d E

def PolynomialRingsNs120 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (q : Nat.Primes) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (n : A.X q),
  (∀ T, A.primePrimeDef_26 q (convexMeasureDef_344 A g T) (g • n) = A.primePrimeDef_26 q T n) ∧ (∀ T, A.ConvexMeasureNs104 T → MatrixLinearNs1182 d q (g • n) (convexMeasureDef_344 A g T) = MatrixLinearNs1182 d q n T) ∧
  (∀ y, A.ConvexMeasureReductionNs2 y → logPrimeDef_12 d q (g • n) (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = logPrimeDef_12 d q n y) ∧
  ∀ y z, A.suppSumDef q (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g z) = A.suppSumDef q y z

def MatrixLinearNs352 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).convex_measure_eq_lem_7024 n = 0 → (A.pl q).convex_measure_eq_lem_7024 n' = 0 →
  (∀ T, |MatrixLinearNs1182 d q n T - MatrixLinearNs1182 d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |logPrimeDef_12 d q n y - logPrimeDef_12 d q n' y| ≤ Real.log q * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.primePrimeDef_26 q S n - A.primePrimeDef_26 q T n| ≤ √(ConvexMeasureNs2062.convexMeasureDef_34 S T) * dist n Chain2.o) ∧
  (∀ y, A.ConvexMeasureReductionNs2 y → -logPrimeDef_12 d q n y ≤ Real.log q * dist n Chain2.o * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) ∧
  ∀ y w : A.M.F, logPrimeDef_12 d q ((A.pl q).nu_2 w) y ≤ d.D y - Real.log q * tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 w.matrix_linear_eq_lem_3254

def PolynomialRingsNs1402 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (q : Nat.Primes) (n : A.X q), (A.pl q).convex_measure_eq_lem_7024 n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), logPrimeDef_12 d q n (c • FilteredRingGrading.propIndicator T) = -(c * MatrixLinearNs1182 d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.IsLogLePred24 C → 1 ≤ R → A.ConvexMeasureReductionNs2 y → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 y R → ConvexMeasureNs2026.ConvexMeasureNs836 z R →
    logPrimeDef_12 d q n (y ⊞₂ z) ≤ logPrimeDef_12 d q n y + logPrimeDef_12 d q n z + C * R * Real.log (2 * R)

def PolynomialRingsNs736 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 T →
  0 ≤ logPrimeDef_2 A q S T ∧ MatrixLinearNs1182 d q n S + MatrixLinearNs1182 d q n T + logPrimeDef_2 A q S T ≤ MatrixLinearNs1182 d q n (S ⊔ T) + MatrixLinearNs1182 d q n (S ⊓ T) + 4

def PolynomialRingsNs16 : Prop := ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
  (A.pl q).convex_measure_eq_lem_7024 n = 0 → A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R → 0 < L →
  A.ConvexMeasureReductionNs2 (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧ norm_integral_eq_of_measurable_lem (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ∧
  (∀ P, A.primeDef_126 P (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) = Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) (A.primeDef_126 P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
    logPrimeDef_12 d q n (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) - logPrimeDef_12 d q n y ≤ L * MatrixLinearNs1182 d q n (y.step c)

def MatrixLinearNs2380 : Prop := ∀ (A : MatrixLinearNs110) (_ : ConvexMeasureNs62 A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → CoreArithmeticNs908.logSumDef_22 A m φ U U' ≤ CoreArithmeticNs908.logSumDef_22 A m φ' U U') ∧
  (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    CoreArithmeticNs908.logSumDef_22 A m φ (U ⊔ U') V ≤ CoreArithmeticNs908.logSumDef_22 A m φ U V + CoreArithmeticNs908.logSumDef_22 A m φ U' V + logPrimeDef_2 A q U U' ∧
    CoreArithmeticNs908.logSumDef_22 A m φ V (U ⊓ U') ≤ CoreArithmeticNs908.logSumDef_22 A m φ V U + CoreArithmeticNs908.logSumDef_22 A m φ V U' + logPrimeDef_2 A q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
    Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * ConvexMeasureNs2062.rel U U' - CoreArithmeticNs908.logSumDef_22 A (m f) (φ f) U U') ≤ logPrimeDef_2 A q U U'

def MatrixLinearNs1292 : Prop := ∀ (L : Type) [Lattice L] (α : Type) (v : α → L) (ok : α → Prop) (f : L → ℝ) (j : L → L → ℝ) (e : ℝ) (N : ℕ),
  0 ≤ e → (∀ a, ok a → -e ≤ f (v a)) → (∀ x : ArtinGaloisJoinNs α, x.CoreArithmeticNs186 ok → CoreArithmeticNs908.absPrimeAbsDef x ≤ N → f (x.eval v) ≤ e) →
  (∀ x x' : ArtinGaloisJoinNs α, x.CoreArithmeticNs186 ok → x'.CoreArithmeticNs186 ok → 0 ≤ j (x.eval v) (x'.eval v) ∧
    f (x.eval v) + f (x'.eval v) + j (x.eval v) (x'.eval v) ≤ f (x.eval v ⊔ x'.eval v) + f (x.eval v ⊓ x'.eval v) + e) →
  (∀ x : ArtinGaloisJoinNs α, x.CoreArithmeticNs186 ok → CoreArithmeticNs908.absPrimeAbsDef x ≤ N → -f (x.eval v) ≤ (3 * CoreArithmeticNs908.absPrimeAbsDef x - 2) * e) ∧
  ∀ x x' : ArtinGaloisJoinNs α, x.CoreArithmeticNs186 ok → x'.CoreArithmeticNs186 ok → CoreArithmeticNs908.absPrimeAbsDef x + CoreArithmeticNs908.absPrimeAbsDef x' ≤ N →
    j (x.eval v) (x'.eval v) ≤ 3 * (CoreArithmeticNs908.absPrimeAbsDef x + CoreArithmeticNs908.absPrimeAbsDef x') * e

end Arithmetic2.E.PolynomialRingsNs34
