import Proofs.WittSubspace.ParshinWittSubspaceExists
import Proofs.AbelianHeights.ParshinPolynomialRingsFinrank
import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

set_option linter.unusedVariables false

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s : ℕ} (b : Fin s → k)

def ArtinGaloisNs1088 (N w : ℕ) (φ : K) : Prop := ∀ Q, IsWittSubspaceExistsPred130 X b N Q → v (Q.val φ) * (⨅ l, v (Q.val X.x - b l)) ^ w ≤ 1

def MatrixLinearNs44 (p : k[X]) (m : ℕ) (a A : ℝ) : Prop := ∀ i j, j ≠ i → a * matrix_linear_dvd_of_ideal_prime_lem v p (b i) (v (b i - b j)) ≤
  A * (∏ l ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l))) ^ m

def CoreArithmeticNs1634 (r R : ℝ) : Prop := 0 < r ∧ ∀ i j, j ≠ i → r ≤ v (b i - b j) ∧ v (b i - b j) ≤ R

end

section

variable {E K : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] (A : Set K)
  (X : Frame ArtinGaloisStruct462 K) (m : ℕ)

structure InfPlaceFinPlaceStruct2 {N : ℕ} (f : Fin N → K) (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E)
    (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E) : Prop where
  mem : ∀ j, f j ∈ A
  basis : LinearIndependent ArtinGaloisStruct462 f ∧ Submodule.span ArtinGaloisStruct462 (.range f) = X.R m 0
  inf : ∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : ArtinGaloisStruct462 →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) →
    IsNormSumIntegralEqPred σ m (∑ j, up (γ v i j) • f j) X.x ≤ 1
  fin : ∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue ArtinGaloisStruct462 ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
    IsArtinGaloisPropPred20 V v' → ∃ c ∈ V, ∃ u ∈ A, ∑ j, up (γ' v i j) • f j = c * (X.D u / u) ^ m
  unit : {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite

variable (E) in
def IsInfPlaceMatrixLePred (h : ℝ) : Prop := ∀ (N : ℕ) (f : Fin N → K) (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) γ',
  InfPlaceFinPlaceStruct2 A X m f γ γ' → convex_measure_eq_lem_7024 γ γ' ≤ h

def CoreArithmeticNs2200 (C : SmoothCurve E) (j : C.field →+* K) : Prop :=
  (∀ a : E, j (algebraMap E _ a) = algebraMap ArtinGaloisStruct462 K (up a)) ∧ adjoin ArtinGaloisStruct462 (Set.range j) = ⊤

end

def IsWittSubspacePropPred44 (N₀ N w : ℕ) (p : ∀ (K : Type) [Field K] [Algebra ArtinGaloisStruct462 K] (_ : Frame ArtinGaloisStruct462 K) (s : ℕ),
    (Fin s → ArtinGaloisStruct462) → Prop) : Prop :=
  MatrixLinearStruct136 fun K _ _ X s b => deg_ne_lem X + s ≤ N₀ → w * N₀ ^ 2 + N₀ ≤ N → 0 < w → p K X s b

def IsWittSubspacePropPred34 (p : ∀ (E K : Type) [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K]
    (C : SmoothCurve E), (C.field →+* K) → Prop) : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462]
  [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] (C : SmoothCurve E) (j : C.field →+* K), CoreArithmeticNs2200 C j → p E K C j

def CoreArithmeticNs2422 : Prop := ∀ N₀ N w, IsWittSubspacePropPred44 N₀ N w fun K _ _ X _ b => {Q | IsWittSubspaceExistsPred130 X b N Q}.Finite ∧
  ∀ (r : ℕ) (f : Fin r → K), LinearIndependent ArtinGaloisStruct462 f → (∀ j, f j ∈ X.R w 0) → ∃ Q : Fin r → Place ArtinGaloisStruct462 K,
    (∀ j, IsWittSubspaceExistsPred130 X b N (Q j) ∧ (Q j).val X.x ∉ Set.range b) ∧ (Matrix.of fun i j => (Q j).val (f i)).det ≠ 0

def MatrixDetSumStruct : Prop := ∀ (E P : Type) [Field E] [Finite P] (v : AbsoluteValue E ℝ) (r : ℕ) (a : Fin r → P → E),
  (∃ Q : Fin r → P, (Matrix.of fun i j => a i (Q j)).det ≠ 0) → ∃ γ : Matrix (Fin r) (Fin r) E,
    v γ.det * ⨆ Q : Fin r → P, v (Matrix.of fun i j => a i (Q j)).det = 1 ∧ ∀ i y, v (∑ j, γ i j * a j y) ≤ 1

def IsCardNatDegNeZeroPred : Prop := ∀ (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (p : ArtinGaloisStruct462[X]) (c e : ArtinGaloisStruct462) (N : ℕ) (Λ : Finset ℕ) (t : ℝ), e ≠ 0 →
  (∀ l ∈ Λ, l ≤ N ∧ v (p.eval (c + l * e)) ≤ t) → p.natDegree < Λ.card →
    (IsNonarchimedean v → v N.factorial ^ N * matrix_linear_dvd_of_ideal_prime_lem v p c (v e) ≤ t) ∧
      ((∀ j : ℕ, v j = j) → matrix_linear_dvd_of_ideal_prime_lem v p c (v e) ≤ (N + 1) ^ (N + 1) * t)

def IsWittSubspaceExistsPred210 : Prop := ∀ N₀ N w, ∃ A : ℝ, IsWittSubspacePropPred44 N₀ N w fun _ _ _ X _ b => ∀ (v : AbsoluteValue ArtinGaloisStruct462 ℝ), ∀ φ ∈ X.R w 0,
  ArtinGaloisNs1088 v X b N w φ → ∀ i, 0 < i → i ≤ N₀ →
    (IsNonarchimedean v → MatrixLinearNs44 v b (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ i)) (w * i) (v N.factorial ^ N) 1) ∧
      ((∀ j : ℕ, v j = j) → MatrixLinearNs44 v b (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ i)) (w * i) 1 A)

def IsWittSubspaceExistsPred304 : Prop := ∀ N₀ N w, IsWittSubspacePropPred44 N₀ N w fun K _ _ X _ b => ∀ (v : AbsoluteValue ArtinGaloisStruct462 ℝ), IsNonarchimedean v →
  ∀ φ ∈ X.R w 0, ArtinGaloisNs1088 v X b N w φ → ∀ V, IsArtinGaloisPropPred20 V v →
    ∃ i, (N.factorial : K) ^ (N + 1) * φ * (X.x - algebraMap ArtinGaloisStruct462 K (b i)) ^ w ∈ V

def WittSubspaceVanishingNs2 : Prop := MatrixLinearStruct136 fun _ _ _ X _ b => ∀ w i : ℕ, 0 < w → 0 < i → ∀ φ ∈ X.R w 0, ∀ l,
  (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ i)).eval (b l) = 0

def ArtinGaloisNs76 : Prop := ∀ (s m : ℕ) (b : Fin s → ℂ) (p : ℂ[X]) (A r R : ℝ) (T : ℂ) (i : Fin s), 2 ≤ s → 0 < m →
  CoreArithmeticNs1634 (fun z : ℂ => ‖z‖) b r R → p.natDegree ≤ (s - 2) * m → p.eval (b i) = 0 → MatrixLinearNs44 (fun z : ℂ => ‖z‖) b p m 1 A →
  (∀ l, ‖T - b i‖ ≤ ‖T - b l‖) → ‖p.eval T‖ ≤ (s * m + 1) * 2 ^ (s * m) * A *
    (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m * min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))

def IsNormExistsPred46 : Prop := ∀ N₀ N w, ∃ A : ℝ, IsWittSubspacePropPred44 N₀ N w fun K _ _ X _ b => ∀ (χ : K →+* ℂ) (r R : ℝ), ∀ φ ∈ X.R w 0,
  ArtinGaloisNs1088 (fun a => ‖χ (algebraMap ArtinGaloisStruct462 K a)‖) X b N w φ → CoreArithmeticNs1634 (fun a => ‖χ (algebraMap ArtinGaloisStruct462 K a)‖) b r R →
    ∃ i, ∀ ρ, ρ = ‖χ (X.x - algebraMap ArtinGaloisStruct462 K (b i))‖ →
      0 < ρ ∧ ‖χ φ‖ * ρ ^ w ≤ A * min 1 (min (ρ / r) (R / ρ)) ^ (1 / N₀ : ℝ)

def IsNormIntegralExistsPred : Prop := ∀ δ > (0 : ℝ), ∃ A : ℝ, ∀ (c : ℂ) (r R : ℝ), 0 < r → r ≤ R →
  ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2) ≤ ENNReal.ofReal (A * (R / r) ^ δ)

def IsNormAbsExistsPred4 : Prop := ∀ N₀ N w, ∀ δ > (0 : ℝ), ∃ A : ℝ, IsWittSubspacePropPred44 N₀ N w fun K _ _ X _ b => ∀ (σ : ArtinGaloisStruct462 →+* ℂ) (r R : ℝ),
  ∀ φ ∈ X.R w 0, ArtinGaloisNs1088 (fun a => ‖σ a‖) X b N w φ → CoreArithmeticNs1634 (fun a => ‖σ a‖) b r R → ∀ q : ℚ,
    |(q : ℝ)| * (A * (R / r) ^ δ) ≤ 1 → IsNormSumIntegralEqPred σ w ((q : ArtinGaloisStruct462) • φ) X.x ≤ 1

def IsTendstoExistsPred6 : Prop := IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => ∀ S : Finset K, ∃ Z : Finset ArtinGaloisStruct462,
  FinPlaceStruct2 fun E _ _ _ => (∀ a ∈ Z, ArtinGaloisNs846 E a) → ∀ φ ∈ S, C.WittSubspaceNs42 E φ

def IsInfPlaceFinrankLogExistsPred4 : Prop := ∀ N₀ : ℕ, ∃ A : ℝ, FinPlaceStruct2 fun E _ _ _ => ∀ s ≤ N₀, ∀ b : Fin s → E, Function.Injective b →
  ∃ r R : InfinitePlace E → ℝ, (∀ v, r v ≤ R v ∧ CoreArithmeticNs1634 v b (r v) (R v)) ∧
    ∑ v, v.mult * Real.log (R v / r v) ≤ finrank ℚ E * (A * (ht (fun i => up (b i)) + 1))

def IsLinIndepMatrixDetExistsPred : Prop := ∀ N₀ N w, IsWittSubspacePropPred44 N₀ N w fun K _ _ X _ b => ∀ (r : ℕ) (f : Fin r → K),
  LinearIndependent ArtinGaloisStruct462 f → (∀ j, f j ∈ X.R w 0) → ∃ Z : Finset ArtinGaloisStruct462, FinPlaceStruct2 fun E _ _ _ => (∀ a ∈ Z, ArtinGaloisNs846 E a) →
    (∀ T : Ext E, {v | IsWittSubspaceEqPred1374 (T.fin v) X b N w f ≠ 1}.Finite) ∧
    ∀ v : AbsoluteValue E ℝ, ∃ γ : Matrix (Fin r) (Fin r) E, ∀ v' : AbsoluteValue ArtinGaloisStruct462 ℝ, (∀ a, v' (up a) = v a) →
      v γ.det * IsWittSubspaceEqPred1374 v' X b N w f = 1 ∧ ∀ i, ArtinGaloisNs1088 v' X b N w (∑ j, up (γ i j) • f j)

def IsMvpolyPolyFinrankExistsPred102 : Prop := ∀ N₀ N w r : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → ∃ A : ℝ,
  IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C => ∀ (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (f : Fin r → K),
  MatrixLinearStruct222 C X b N₀ → LinearIndependent ArtinGaloisStruct462 f → Submodule.span ArtinGaloisStruct462 (.range f) = X.R w 0 → ∃ Z : Finset ArtinGaloisStruct462,
    FinPlaceStruct2 fun E _ _ _ => ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E → (∀ a ∈ Z, ArtinGaloisNs846 E a) → ∀ T : Ext E,
      ∃ (γ : InfinitePlace E → Matrix (Fin r) (Fin r) E) (γ' : _), InfPlaceFinPlaceStruct2 {y | C.WittSubspaceNs42 E y} X w f γ γ' ∧
        T.matrix_linear_eq_lem_60 (fun v => -Real.log (IsWittSubspaceEqPred1374 v X b N w f)) ≤ convex_measure_eq_lem_7024 γ γ' + finrank ℚ E * (ε * ht b + A)

def IsWittSubspaceExistsPred96 : Prop := IsMatrixLinearPropPred22 fun _ K _ _ _ _ _ _ C =>
  ∃ (X : Frame ArtinGaloisStruct462 K) (s N₀ : ℕ) (b : Fin s → ArtinGaloisStruct462), MatrixLinearStruct222 C X b N₀

def IsWittSubspaceEqPred1348 : Prop := IsWittSubspacePropPred34 fun E _ _ _ _ _ _ C j => ∀ (σ : ArtinGaloisStruct462 →+* ℂ) (m : ℕ) (φ t : C.field),
  IsNormSumIntegralEqPred σ m (j φ) (j t) = IsNormSumIntegralEqPred (σ.comp (algebraMap E ArtinGaloisStruct462)) m φ t

def IsWittSubspaceLePred186 : Prop := IsWittSubspacePropPred34 fun E K _ _ _ _ _ C j => ∀ (F : Type) [Field F] [Algebra F ArtinGaloisStruct462] (n : ℕ)
  (P : Plane F K n) (X : Frame ArtinGaloisStruct462 K) (σ : ArtinGaloisStruct462 →+* ℂ) (m : ℕ), (∀ y, P.WittSubspaceNs42 F y → y ∈ Set.range j) → P.WittSubspaceNs42 F X.x →
  ∀ φ ∈ Set.range j, IsNormSumIntegralEqPred σ m φ X.x ≤ 1 → (2 ≤ m → IsPolyNormIntegralLePred P X σ m φ) ∧ (0 < m → IsPolyNormIntegralLePred P X σ (m * 2) (φ ^ 2))

def IsLogHeightDiscrFinrankExistsPred14 : Prop := IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ P => ∀ (X : Frame ArtinGaloisStruct462 K) (s N₀ m : ℕ) (b : Fin s → ArtinGaloisStruct462),
  MatrixLinearStruct222 P X b N₀ → 0 < m → ∃ B : ℝ, FinPlaceStruct2 fun E _ _ _ => ∀ (C : SmoothCurve E) (j : C.field →+* K), CoreArithmeticNs2200 C j →
    (∀ y, P.WittSubspaceNs42 F y → y ∈ Set.range j) → IsInfPlaceMatrixLePred E (Set.range j) X m (finrank ℚ E * B)

def IsArtinGaloisExistsPred8 : Prop := IsWittSubspacePropPred34 fun E K _ _ _ _ _ C j => ∀ (X : Frame ArtinGaloisStruct462 K) (m : ℕ) (h : ℝ), X.x ∈ Set.range j →
  0 < m → (IsPrimeLePred60 C m h ↔ IsInfPlaceMatrixLePred E (Set.range j) X m h)

def MvpolyPolyStruct390 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F),
  ∃ (n : ℕ) (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F), MatrixLinearNs1476 n z G

def Base : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (n : ℕ) (z : Fin 2 → C.field)
  (G : MvPolynomial (Fin 2) F), MatrixLinearNs1476 n z G → ∃ (K : Type) (_ : Field K) (_ : Algebra F ArtinGaloisStruct462) (_ : Algebra ArtinGaloisStruct462 K)
    (_ : MatrixLinearNs232 ArtinGaloisStruct462 K) (j : C.field →+* K) (P : Plane F K n), CoreArithmeticNs2200 C j ∧ genus ArtinGaloisStruct462 K = C.genus ∧
      finrank ℚ F * P.H ≤ logHeightSuppCoeffDef G ∧ 0 ≤ P.H ∧ ∀ y, P.WittSubspaceNs42 F y ↔ y ∈ Set.range j

def IsFinPlaceIdealValIffPred : Prop := IsWittSubspacePropPred34 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : Plane F K n) (X : Frame ArtinGaloisStruct462 K)
  (l : FinitePlace F) (ν : ℕ), 2 ≤ genus ArtinGaloisStruct462 K → (∀ y, P.WittSubspaceNs42 F y ↔ y ∈ Set.range j) → P.WittSubspaceNs42 F X.x →
    IsSchemeExistsPred8 C (l.maximalIdeal.valuation F).valuationSubring ν → IsSubmoduleSumFinPlaceIffPred P X (genus ArtinGaloisStruct462 K) l ν

def ArtinGaloisDefsNs : Prop := IsWittSubspacePropPred34 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : Plane F K n),
  (∀ y, P.WittSubspaceNs42 F y ↔ y ∈ Set.range j) → FinPlaceStruct2 fun E _ _ _ => ∀ [Algebra F E] (C' : SmoothCurve E) (p : C'.X ⟶ C.X),
    (∀ a : F, up (algebraMap F E a) = up a) → IsSchemesCurvesEqPred p →
      ∃ j' : C'.field →+* K, CoreArithmeticNs2200 C' j' ∧ ∀ y, P.WittSubspaceNs42 E y ↔ y ∈ Set.range j'

def CoreArithmeticNs152 : Prop := ∀ N₀ g : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, IsWittSubspacePropPred34 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : Plane F K n)
  (X : Frame ArtinGaloisStruct462 K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462) (V : ℝ), (∀ y, P.WittSubspaceNs42 F y ↔ y ∈ Set.range j) → MatrixLinearStruct222 P X b N₀ →
    Parshin.WittSubspaceLawsNs2 X b g ((N₀ + 1) ^ 2) V → ∀ h ∈ polynomial_rings_prop_of_finrank_lem C 1, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

def IsWittSubspaceEqPred526 : Prop := LinearRecurrenceNs64 → Val.CoreArithmeticNs134 → CoreArithmeticNs2422
def IsWittSubspaceEqPred94 : Prop := MatrixDetSumStruct
def IsWittSubspaceEqPred788 : Prop := IsCardNatDegNeZeroPred
def IsWittSubspaceEqPred1464 : Prop := LinearRecurrenceNs64 → Val.CoreArithmeticNs134 → IsSumProdExistsPred10 → IsCardNatDegNeZeroPred → IsWittSubspaceExistsPred210
def IsWittSubspaceEqPred488 : Prop := Val.CoreArithmeticNs134 → Val.InjNatDegValStruct → IsWittSubspaceExistsPred210 → IsWittSubspaceExistsPred304
def IsWittSubspaceEqPred110 : Prop := LinearRecurrenceNs64 → Val.CoreArithmeticNs134 → WittSubspaceVanishingNs2
def IsCoreArithmeticEqPred2890 : Prop := ArtinGaloisNs76
def IsWittSubspaceEqPred398 : Prop := Val.CoreArithmeticNs134 → IsWittSubspaceExistsPred210 → WittSubspaceVanishingNs2 → ArtinGaloisNs76 → IsNormExistsPred46
def IsWittSubspaceEqPred340 : Prop := IsNormIntegralExistsPred
def IsWittSubspaceEqPred1034 : Prop := Val.CoreArithmeticNs134 → IsNormExistsPred46 → IsNormIntegralExistsPred → IsNormAbsExistsPred4
def IsWittSubspaceEqPred40 : Prop := IsTendstoExistsPred6
def IsWittSubspaceEqPred452 : Prop := WittSubspaceNs188 → IsInfPlaceFinrankLogExistsPred4
def IsWittSubspaceEqPred358 : Prop := LinearRecurrenceNs64 → IsSumProdExistsPred10 → CoreArithmeticNs2422 → MatrixDetSumStruct → IsLinIndepMatrixDetExistsPred
def IsWittSubspaceEqPred1154 : Prop := WittSubspaceNs188 → IsWittSubspaceExistsPred304 → IsNormAbsExistsPred4 → IsTendstoExistsPred6 → IsInfPlaceFinrankLogExistsPred4 → IsLinIndepMatrixDetExistsPred → IsMvpolyPolyFinrankExistsPred102
def IsWittSubspaceEqPred852 : Prop := LinearRecurrenceNs64 → IsLinIndepSumEqZeroPred → IsWittSubspaceExistsPred96
def IsSchemeEqPred6 : Prop := Scheme.SchemesCurvesStruct36 → IsWittSubspaceEqPred1348
def IsSchemeEqPred14 : Prop := LinearRecurrenceNs64 → Scheme.SchemesCurvesStruct36 → Scheme.SchemesCurvesStruct162 → Scheme.IsSchemesCurvesLePred4 → IsWittSubspaceEqPred1348 → IsWittSubspaceLePred186
def IsWittSubspaceEqPred1214 : Prop := LinearRecurrenceNs64 → WittSubspaceNs188 → MatrixLinearStruct278 → IsMatrixDetSumLePred → CoreArithmeticNs2422 → IsWittSubspaceLePred186 → IsLogHeightDiscrFinrankExistsPred14
def IsCoreArithmeticEqPred2614 : Prop := LinearRecurrenceNs64 → WittSubspaceNs188 → Scheme.SchemesCurvesStruct36 → Scheme.SchemesCurvesStruct162 → Scheme.PolynomialRingsNs24 → Scheme.IsSchemesCurvesIffPred38 →
  Scheme.IsFinrankLinIndepSubmoduleIffPred → Scheme.SchemesCurvesStruct98 → Scheme.SchemesCurvesStruct124 → IsWittSubspaceEqPred1348 → IsArtinGaloisExistsPred8
def IsSchemeEqPred16 : Prop := Scheme.SchemesCurvesStruct36 → MvpolyPolyStruct390
def CoreArithmeticNs2410 : Prop := Scheme.SchemesCurvesStruct36 → Scheme.SchemesCurvesStruct162 → Scheme.PolynomialRingsNs24 → Scheme.IsFinrankLinIndepSubmoduleIffPred → Scheme.IsMvpolyPolyFinrankIffPred →
  Scheme.TowerConstants → Base
def IsSchemeEqPred12 : Prop := LinearRecurrenceNs64 → Scheme.SchemesCurvesStruct36 → Scheme.SchemesCurvesStruct162 → Scheme.WittSubspaceNs1084 → Scheme.IsFinPlaceIffPred2 → IsFinPlaceIdealValIffPred
def IsSchemeEqPred8 : Prop := Scheme.SchemesCurvesStruct36 → WittSubspaceNs188 → ArtinGaloisDefsNs
def IsCoreArithmeticEqPred2288 : Prop := SmoothCurve.SchemesCurvesStruct40 → WittSubspaceNs188 → IsMvpolyPolyFinrankExistsPred102 → IsArtinGaloisExistsPred8 → ArtinGaloisDefsNs → CoreArithmeticNs152
def IsWittSubspaceEqPred824 : Prop := LinearRecurrenceNs64 → SmoothCurve.SchemesCurvesStruct40 → WittSubspaceNs188 → IsMvpolyPolyFinrankExistsPred102 → IsWittSubspaceExistsPred96 → IsLogHeightDiscrFinrankExistsPred14 → IsArtinGaloisExistsPred8 →
  MvpolyPolyStruct390 → Base → ArtinGaloisDefsNs → AbelianHeightsStruct180
def IsSchemeLePred2 : Prop := WittSubspaceNs188 → Scheme.SchemesCurvesStruct48 → IsWittSubspaceLePred186 → IsArtinGaloisExistsPred8 → Base → IsFinPlaceIdealValIffPred → ArtinGaloisDefsNs →
  CoreArithmeticNs152 → AbelianHeightsStruct180 → (∀ g, 2 ≤ g → SmoothCurve.IsMvpolyPolyFinrankExistsPred72 g) → IsFinPlaceFinrankExistsPred16 → IsPrimeSpectrumIdealNormIdealExistsPred4

end Arithmetic2.Parshin.WittSubspaceLawsNs2
