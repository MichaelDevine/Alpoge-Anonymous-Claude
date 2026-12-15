import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20
import Proofs.CoreArithmetic.ArtinGaloisNs490WittSubspaceNs1000

noncomputable section
open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
namespace Arithmetic2.MilnorWood.ArtinGaloisNs490
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

section
variable {k K K' κ L M : Type} [Field k] [Field K] [Field K'] [Field κ] [Field L] [Algebra k K] [Algebra K K']
  [Algebra κ L] [AddCommGroup M] [Module K M]

def IsFinrankEqPred (n : ℕ) (f : K) (w : K') : Prop := w ^ n = algebraMap K K' f ∧ K⟮w⟯ = ⊤ ∧ finrank K K' = n

def ArtinGaloisNs2296 (n : ℕ) (f : K) : Prop := ∀ (d : ℕ) (h : K), 0 < d → d < n → h ^ (2 * n) ≠ f ^ (2 * d)

variable (κ) in
def AbelianHeightsReductionNs4 (w : AbsoluteValue k ℝ) {V : ValuationSubring K} (ρ : V →+* L) (φ : V) : Prop :=
  (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ ρ φ ∉ (algebraMap κ L).range ∧
      finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

def IsWittSubspaceExistsPred176 (i j : K →ₐ[k] k⸨X⸩) (h : K) : Prop := ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
  (∃ y ∈ P, (i y).order < 0) → (∃ y ∈ P, (j y).order < 0) → h ∈ P

def IsWittSubspaceExistsPred84 (i j : K →ₐ[k] k⸨X⸩) (e : ℕ) (f : K) : Prop := (∃ t, (i t).order = 1) ∧ (∃ t, (j t).order = 1) ∧
  0 < e ∧ (i f).order = e ∧ (j f).order = -e ∧ IsWittSubspaceExistsPred176 i j f ∧ IsWittSubspaceExistsPred176 i j f⁻¹

def CoreArithmeticNs2844 (O : ValuationSubring K) (D : K → M) (s : Set K) (η : M) : Prop :=
  η ∈ AddSubgroup.closure {m | ∃ a ∈ O, ∃ u ∈ O, u ∈ Subfield.closure s ∧ m = a • D u}

def SchemesCurvesNs32 (t x y : K) : K := ((5 * t ^ 2 - 6 * t + 5) * x ^ 4 - (18 * t ^ 2 - 12 * t + 2) * x ^ 3 +
  (27 * t ^ 2 - 18 * t + 3) * x ^ 2 - (20 * t ^ 2 - 12 * t) * x + 6 * t ^ 2 - ((2 * t - 2) * x - 2 * t) * y) /
    ((t - 3) ^ 2 * x ^ 4)

def artin_galois_eq_lem_34 (n : ℕ) : ℤ[X] := (X - 3) ^ n + 1
end

def IsWittSubspacePropPred6 (P : ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K'], Prop) :
    Prop := ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'], P k K K'

def ArtinGaloisNs840 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K)
  (j : K →ₐ[k] k⸨X⸩), FiniteDimensional k⟮φ⟯ K → (∃ t, (j t).order = 1) → ∃ g, IsFinrankEventuallyPred k K g

def WittSubspaceStruct160 : Prop := ∀ (K : Type) [Field K] (n : ℕ) (f : K), 0 < n → ArtinGaloisNs2296 n f →
  ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (w : K'), IsFinrankEqPred n f w

def IsCoeffExistsPred24 : Prop := IsWittSubspacePropPred6 fun k K K' _ _ _ _ _ _ => ∀ (n : ℕ) (f : K) (w : K') (j : K →ₐ[k] k⸨X⸩) (c : k),
  (n : k) ≠ 0 → IsFinrankEqPred n f w → c ≠ 0 → (j f).order = 0 → (j f).coeff 0 = c ^ n → ∃ j' : K' →ₐ[k] k⸨X⸩,
    (∀ y, j' (algebraMap K K' y) = j y) ∧ (j' w).order = 0 ∧ (j' w).coeff 0 = c

def CoreArithmeticNs2976 : Prop := IsWittSubspacePropPred6 fun k K K' _ _ _ _ _ _ => ∀ (n : ℕ) (f φ : K) (w : K') (a : Fin n → K), (n : k) ≠ 0 →
  IsFinrankEqPred n f w → (IsIntegral (Algebra.adjoin k {algebraMap K K' φ}) (∑ i, a i • w ^ i.1) ↔
    ∀ i, IsIntegral (Algebra.adjoin k {φ}) (a i ^ n * f ^ i.1))

def IsFinrankSubmoduleIffPred : Prop := ArtinGaloisStruct466 fun {k K} _ _ _ g j => ∀ i e f, IsWittSubspaceExistsPred84 i j e f → ∀ α : ℤ, ∀ᶠ β : ℤ in atTop,
  ∀ W : Submodule k K, (∀ h, h ∈ W ↔ h = 0 ∨ IsWittSubspaceExistsPred176 i j h ∧ -α ≤ (i h).order ∧ -β ≤ (j h).order) →
    FiniteDimensional k W ∧ (finrank k W : ℤ) + g = α + β + 1

def MatrixLinearNs2858 : Prop := IsWittSubspacePropPred6 fun k K K' _ _ _ _ _ _ => ∀ (g g' n e : ℕ) (f : K) (w : K') (i j : K →ₐ[k] k⸨X⸩),
  PerfectField k → (n : k) ≠ 0 → IsFinrankEventuallyPred k K g → IsWittSubspaceExistsPred84 i j e f → IsFinrankEqPred n f w → IsFinrankEventuallyPred k K' g' →
    g' + n.gcd e = n * g + 1

def FinPlaceSeparableNatDegStruct : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (G : ℤ[X]) (N : ℤ)
  (x y : K) (w : FinitePlace F), (∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (2 : κ) ≠ 0 ∧
    (G.map (Int.castRingHom κ)).Separable ∧ 0 < (G.map (Int.castRingHom κ)).natDegree) → w N = 1 →
  WittSubspaceNs232 (G.map (Int.castRingHom F)) x y → ∃ (V : ValuationSubring K) (κ L : Type) (_ : Field κ) (_ : Field L)
    (_ : Algebra κ L) (ρ : V →+* L) (hx : x ∈ V) (hy : y ∈ V), Finite κ ∧ (N : κ) ≠ 0 ∧ AbelianHeightsReductionNs4 κ w.1 ρ ⟨x, hx⟩ ∧
      WittSubspaceNs232 (G.map (Int.castRingHom κ)) (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩)

def IsWittSubspaceLtPred58 : Prop := IsWittSubspacePropPred6 fun k K K' _ _ _ _ _ _ => IsWittSubspacePropPred6 fun κ L L' _ _ _ _ _ _ =>
  ∀ (v : AbsoluteValue k ℝ) (V : ValuationSubring K) (ρ : V →+* L) (φ f : V) (g n : ℕ) (w : K') (w' : L'), 0 < n →
    AbelianHeightsReductionNs4 κ v ρ φ → IsFinrankEqPred n f.1 w → IsFinrankEqPred n (ρ f) w' → IsFinrankEventuallyPred κ L' g → IsFinrankSurjAbsIffPred K' g v

def IsWittCardExistsPred : Prop := ArtinGaloisStruct466 fun {k K} _ _ _ _ j => ∀ η : k⸨X⸩, (∀ O : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ O) → η ∈ AddSubgroup.closure {m | ∃ a ∈ O, ∃ u ∈ O,
    m = j a * LaurentSeries.derivative k (j u)}) → IsPluriform 1 (regularOff j) η

def ValStruct18 : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (s : Set L) (η : L),
  CoreArithmeticNs2844 O D s η → ∃ u ∈ Subfield.closure s, O.valuation η ≤ O.valuation (D u / u)

def IsMeasurableDerivCoeffNeZeroPred : Prop := ∀ (Φ Ψ : ℂ[X][X]) (h : ℂ → ℝ≥0∞), (∀ i, Ψ.coeff i = derivative (Φ.coeff i)) → Measurable h →
  ∫⁻ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧ Ψ.evalEval z T ≠ 0},
    h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤ Φ.natDegree * ∫⁻ z, h z

def FinrankStruct22 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (G p : k[X]) (x y : K) (a b : k)
  (j : K →ₐ[k] k⸨X⸩) (σ : k →+* ℂ), IsFinrankEventuallyPred k K g → IsCoeffNeZeroPred4 j x y a b → y ^ 2 = aeval x G →
    finrank k⟮x⟯ K ^ 2 * mass_2 (p.map σ) (G.map σ) ≤ 1 → HasUnitMass 1 (regularOff j) (j (aeval x p / y)) σ

def ConvexMeasureNs414 : Prop := (∀ (c : ℂ) (p G : ℂ[X]), c ≠ 0 → mass_2 (C c * p) G = ‖c‖ₑ ^ 2 * mass_2 p G) ∧
  ∀ G : ℂ[X], G.Separable → 3 ≤ G.natDegree → mass_2 1 G < ⊤

def ArtinGaloisNs960 : Prop := ∀ (F : Type) [Field F] [NumberField F] (A : Subalgebra F F⸨X⸩) (η : InfinitePlace F → F⸨X⸩)
  (θ θ' : F⸨X⸩) (b c : F) (R : ℕ) (h : ℝ), b ≠ 0 → R ≠ 0 →
  (∀ v, IsPluriform 1 A (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → HasUnitMass 1 A (η v) σ) →
  IsPluriform 1 A θ → IsPluriform 1 A θ' → θ.coeff 0 = R / b → θ'.coeff 0 = R * c / b →
  (∀ v : FinitePlace F, (v c < 1 → IsIntegralForm 1 A θ v.1) ∧ IsIntegralForm 1 A θ' v.1) → FormsLe 1 (extend_2 A F) h →
    logHeight₁ c - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v ((η v).coeff 0 * b)) - log⁺ (v c)) ≤ h

def ValStruct30 : Prop := IsSchemePropPred24 fun {k K} _ _ _ _ x y => ∀ j a b, IsCoeffNeZeroPred4 j x y a b → ∀ P : ValuationSubring K,
  (∀ c, algebraMap k K c ∈ P) → P.valuation (x - algebraMap k K a) < 1 → P.valuation (y - algebraMap k K b) < 1 →
    ∀ z ∈ P, 0 ≤ (j z).order

def ArtinGaloisNs3162 : Prop := ∀ (κ K : Type) [Field κ] [Field K] [Algebra κ K] (t : κ) (x y : K),
  6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 → WittSubspaceNs232 (mvpolyPolyAbsDef t) x y →
    (∃ i j : K →ₐ[κ] κ⸨X⸩, IsWittSubspaceExistsPred84 i j 4 (SchemesCurvesNs32 (algebraMap κ K t) x y) ∧
      ∀ h, IsArtinGaloisExistsPred56 j h → (j h).order ≠ -1 ∧ (j h).order ≠ -2) ∧ ∃ q : K →ₐ[κ] κ⸨X⸩, (∃ s, (q s).order = 1) ∧
        (q (SchemesCurvesNs32 (algebraMap κ K t) x y)).order = 0 ∧ (q (SchemesCurvesNs32 (algebraMap κ K t) x y)).coeff 0 = 1

def IsWittSubspaceNeZeroPred12 : Prop := IsWittSubspacePropPred6 fun κ K K' _ _ _ _ _ _ => ∀ (n : ℕ) (t : κ) (x y : K), PerfectField κ →
  (n : κ) ≠ 0 → 6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 → WittSubspaceNs232 (mvpolyPolyAbsDef t) x y →
    ArtinGaloisNs2296 n (SchemesCurvesNs32 (algebraMap κ K t) x y) ∧
      ∀ w : K', IsFinrankEqPred n (SchemesCurvesNs32 (algebraMap κ K t) x y) w → IsFinrankEventuallyPred κ K' (2 * n + 1 - n.gcd 4)

def ArtinGaloisNs2650 : Prop := ∀ (n t : ℕ) (a : ℚ), 0 < n → 13 ≤ t → a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1)) →
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (x y : K) (j : K →ₐ[ℚ] ℚ⸨X⸩) (b : ℚ), y ^ 2 = aeval x (mvpolyPolyAbsDef (t : ℤ)) ∧
    IsCoeffNeZeroPred4 j x y a b ∧ finrank ℚ⟮x⟯ K = 2 * n ∧ IsFinrankEventuallyPred ℚ K (2 * n + 1 - n.gcd 4) ∧ ∀ w : FinitePlace ℚ,
      w (6 * n * (t * (t + 1) * (3 * t - 1) * (t - 3))) = 1 → IsFinrankSurjAbsIffPred K (2 * n + 1 - n.gcd 4) w.1

def ArtinGaloisNs3192 : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℤ, N ≠ 0 ∧ ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 →
  (10 : κ) ≠ 0 ∧ (((X ^ 3 - 2) * artin_galois_eq_lem_34 n).map (Int.castRingHom κ)).Separable

def ArtinGaloisNs1106 : Prop := IsWittSubspacePropPred6 fun κ K K' _ _ _ _ _ _ => ∀ (G H : κ[X]) (x y : K), PerfectField κ → (2 : κ) ≠ 0 →
  (G * H).Separable → G.natDegree = 3 → 0 < H.natDegree → WittSubspaceNs232 G x y → ArtinGaloisNs2296 2 (aeval x H) ∧
    ∀ (w : K') g, IsFinrankEqPred 2 (aeval x H) w → IsFinrankEventuallyPred κ K' g → g = H.natDegree + 1

def IsWittSubspaceExistsPred186 : Prop := ∀ n : ℕ, 0 < n → ∃ R : ℕ, R ≠ 0 ∧ ∀ (L M : Type) [Field L] [AddCommGroup M] [Module L M]
  (D : Derivation ℤ L M) (O : ValuationSubring L) (x y w : L), y * w ≠ 0 → y ^ 2 = x ^ 3 - 2 →
    w ^ 2 = aeval x (artin_galois_eq_lem_34 n) → CoreArithmeticNs2844 O D {x, y, w} ((R / y) • D x) ∧ CoreArithmeticNs2844 O D {x, y, w} ((R / (y * w)) • D x)

def IsFinPlaceFinrankExistsPred : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℤ, N ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (a b c : F), b ≠ 0 →
  c ≠ 0 → b ^ 2 = a ^ 3 - 2 → c ^ 2 = aeval a (artin_galois_eq_lem_34 n) → ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x y w : K)
    (j : K →ₐ[F] F⸨X⸩), y ^ 2 = x ^ 3 - 2 ∧ w ^ 2 = aeval x (artin_galois_eq_lem_34 n) ∧ IsCoeffNeZeroPred4 j x y a b ∧ IsCoeffNeZeroPred4 j x w a c ∧
      finrank F⟮x⟯ K = 4 ∧ IsFinrankEventuallyPred F K (n + 1) ∧ ∀ v : FinitePlace F, v N = 1 → IsFinrankSurjAbsIffPred K (n + 1) v.1

def WittSubspaceNs448 : Prop := ∀ (n r : ℕ) (α β B : ℝ), 0 < n → FinPlaceDiscrFinrankStruct (n + 1) r α β B → ∃ s : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (a b c : F), finrank ℚ F ≤ r → b ≠ 0 → c ≠ 0 → b ^ 2 = a ^ 3 - 2 →
    c ^ 2 = aeval a (artin_galois_eq_lem_34 n) → logHeight₁ c ≤ β * Real.log |(NumberField.discr F : ℝ)| + s

structure CoreArithmeticStruct334 : Prop extends IsMvpolyPolyDegLtPred4 where
  slope : ArtinGaloisNs386.WittSubspaceWeightsNs
  val_fld_2660 : ArtinGaloisNs386.IdealFinrankSubmoduleStruct
  val_fld_3602 : WittSubspaceStruct154
  normal : PolynomialRingsNs74
  val_fld_1300 : IsWittSubspaceExistsPred152
  reverse : SeparableNatDegStruct
  val_fld_3154 : ArtinGaloisNs1110
  leibniz : MatrixLinearRingNs
  radical : PolynomialRingsDerivativeNs
  val_fld_4248 : NatDegStruct22
  measurable_det_deriv_subset_lem : ConvexMeasureNs706
  val_fld_1462 : WittSubspaceNs826
  IsPrimeSpectrumAbsExistsPred : FinPlaceFinrankLogStruct10
  val_fld_2098 : DerivStruct8
  val_fld_212 : IsValExistsPred108
  val_fld_1572 : IsWittSubspaceExistsPred252
  val_fld_6594 : IsLogHeightLogAbsExistsPred
  val_fld_2918 : IsLogHeightExistsPred4
  IsArtinGaloisLtPred100 : WittSubspaceNs508
  polyIrredDef : LogHeightDiscrFinrankStruct16

def IsWittSubspaceEqPred954 : Prop := CoreArithmeticStruct334 → ArtinGaloisNs840
def IsWittSubspaceEqPred1104 : Prop := CoreArithmeticStruct334 → IsFinrankSubmoduleIffPred
def IsWittSubspaceEqPred248 : Prop := CoreArithmeticStruct334 → CoreArithmeticNs2976 → IsFinrankSubmoduleIffPred → MatrixLinearNs2858
def IsWittSubspaceEqPred252 : Prop := CoreArithmeticStruct334 → FinPlaceSeparableNatDegStruct
def IsWittSubspaceEqPred320 : Prop := CoreArithmeticStruct334 → IsWittCardExistsPred
def IsWittSubspaceEqPred536 : Prop := CoreArithmeticStruct334 → IsMeasurableDerivCoeffNeZeroPred
def IsWittSubspaceEqPred1018 : Prop := CoreArithmeticStruct334 → IsMeasurableDerivCoeffNeZeroPred → FinrankStruct22
def IsWittSubspaceEqPred886 : Prop := CoreArithmeticStruct334 → ArtinGaloisNs960
def IsWittSubspaceEqPred544 : Prop := CoreArithmeticStruct334 → ValStruct30 → ArtinGaloisNs3162
def IsWittSubspaceEqPred1400 : Prop := CoreArithmeticStruct334 → ValStruct30
def IsWittSubspaceEqPred722 : Prop := CoreArithmeticStruct334 → ArtinGaloisNs840 → IsCoeffExistsPred24 → MatrixLinearNs2858 → ArtinGaloisNs3162 → IsWittSubspaceNeZeroPred12
def IsWittSubspaceEqPred304 : Prop :=
  CoreArithmeticStruct334 → WittSubspaceStruct160 → IsCoeffExistsPred24 → FinPlaceSeparableNatDegStruct → IsWittSubspaceLtPred58 → IsWittSubspaceNeZeroPred12 → ArtinGaloisNs2650
def IsWittSubspaceEqPred1092 : Prop := CoreArithmeticStruct334 → IsWittCardExistsPred → FinrankStruct22 → ConvexMeasureNs414 → ArtinGaloisNs960 → ArtinGaloisNs2650 → WittSubspaceNs1000
def IsWittSubspaceEqPred416 : Prop := CoreArithmeticStruct334 → CoreArithmeticNs2976 → ArtinGaloisNs1106
def IsWittSubspaceEqPred14 : Prop := CoreArithmeticStruct334 → ArtinGaloisNs3192 → IsWittSubspaceExistsPred186
def IsWittSubspaceEqPred508 : Prop :=
  CoreArithmeticStruct334 → ArtinGaloisNs840 → WittSubspaceStruct160 → IsCoeffExistsPred24 → FinPlaceSeparableNatDegStruct → IsWittSubspaceLtPred58 → ArtinGaloisNs3192 → ArtinGaloisNs1106 → IsFinPlaceFinrankExistsPred
def IsWittSubspaceEqPred1128 : Prop :=
  CoreArithmeticStruct334 → IsWittCardExistsPred → ValStruct18 → FinrankStruct22 → ConvexMeasureNs414 → ArtinGaloisNs960 → ArtinGaloisNs3192 → IsWittSubspaceExistsPred186 → IsFinPlaceFinrankExistsPred → WittSubspaceNs448
def IsWittSubspaceEqPred620 : Prop := CoreArithmeticStruct334 → WittSubspaceNs448 → ArtinGaloisNs3210

theorem witt_subspace_prop_lem_698 (b : CoreArithmeticStruct334) (gen : IsWittSubspaceEqPred954) (h_step_hyp_2038 : WittSubspaceStruct160) (sumDef_340 : IsCoeffExistsPred24) (par : CoreArithmeticNs2976)
    (two : IsWittSubspaceEqPred1104) (core_arithmetic_exists_lem_1364 : IsWittSubspaceEqPred248) (hyp : IsWittSubspaceEqPred252) (red : IsWittSubspaceLtPred58) (loc : IsWittSubspaceEqPred320)
    (log : ValStruct18) (h_step_hyp_18198 : IsWittSubspaceEqPred536) (witt_subspace_le_lem_1198 : IsWittSubspaceEqPred1018) (law : ConvexMeasureNs414) (matrixLinearDef_1116 : IsWittSubspaceEqPred886) (div : IsWittSubspaceEqPred544)
    (h_step_hyp_13430 : IsWittSubspaceEqPred722) (cof : IsWittSubspaceEqPred304) (one : IsWittSubspaceEqPred1092) (artin_galois_mem_lem_392 : ArtinGaloisNs3192) (h_step_hyp_7522 : IsWittSubspaceEqPred416)
    (h_step_hyp_36012 : IsWittSubspaceEqPred14) (h_step_hyp_44030 : IsWittSubspaceEqPred508) (h_step_hyp_60720 : IsWittSubspaceEqPred1128) (fin : IsWittSubspaceEqPred620)
    (core_arithmetic_prop_lem_2490 : IsWittSubspaceEqPred1400) : WittSubspaceNs1000 ∧ ArtinGaloisNs3210 :=
  ⟨one b (loc b) (witt_subspace_le_lem_1198 b (h_step_hyp_18198 b)) law (matrixLinearDef_1116 b)
      (cof b h_step_hyp_2038 sumDef_340 (hyp b) red (h_step_hyp_13430 b (gen b) sumDef_340 (core_arithmetic_exists_lem_1364 b par (two b)) (div b (core_arithmetic_prop_lem_2490 b)))),
    fin b (h_step_hyp_60720 b (loc b) log (witt_subspace_le_lem_1198 b (h_step_hyp_18198 b)) law (matrixLinearDef_1116 b) artin_galois_mem_lem_392 (h_step_hyp_36012 b artin_galois_mem_lem_392)
      (h_step_hyp_44030 b (gen b) h_step_hyp_2038 sumDef_340 (hyp b) red artin_galois_mem_lem_392 (h_step_hyp_7522 b par)))⟩

end Arithmetic2.MilnorWood.ArtinGaloisNs490
