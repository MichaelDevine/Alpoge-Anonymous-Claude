import Proofs.ArtinGalois.ArtinGaloisNs386ArtinGaloisNs2500
import Proofs.WittSubspace.ArtinGaloisNs490FinPlaceDiscr

noncomputable section
open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
namespace Arithmetic2.MilnorWood.ArtinGaloisNs490
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

section
variable {k K Λ : Type} [Field k] [Field K] [Algebra k K] [CommRing Λ]

def ArtinGaloisNs20 (g : ℕ) (G : k[X]) : Prop := (2 : k) ≠ 0 ∧ G.Separable ∧ G.natDegree = 2 * g + 2 ∧ IsSquare G.leadingCoeff

def AbsStruct18 (g : ℕ) (G : ℤ[X]) (N : ℤ) : Prop :=
  ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → ArtinGaloisNs20 g (G.map (Int.castRingHom κ))

def WittSubspaceNs232 (G : k[X]) (x y : K) : Prop := Transcendental k x ∧ y ^ 2 = aeval x G ∧ adjoin k {x, y} = ⊤

def IsCoeffNeZeroPred4 (j : K →ₐ[k] k⸨X⸩) (x y : K) (a b : k) : Prop :=
  j x = algebraMap k _ a + HahnSeries.single 1 1 ∧ (j y).order = 0 ∧ (j y).coeff 0 = b ∧ b ≠ 0

def WittSubspaceNs516 (R : Λ) (G : Λ[X]) : Prop := C R ∈ Ideal.span {G, derivative G}

def CoreArithmeticNs2582 (O : ValuationSubring K) (D : Derivation ℤ K K) (x y η : K) : Prop :=
  ∃ u ∈ Subfield.closure {x, y}, O.valuation η ≤ O.valuation (D u / u)

def mass_2 (p G : ℂ[X]) : ℝ≥0∞ := ∫⁻ z : ℂ, ‖p.eval z‖ₑ ^ 2 / ‖G.eval z‖ₑ

def mvpolyPolyAbsDef (t : Λ) : Λ[X] :=
  (4 * X ^ 2 - 4 * X + 3) * (C t * (X - 1) ^ 2 + X * (X + 2)) * (C t * ((X - 1) * (X - 3)) + X ^ 2)

def sum_eq_lem_856 : ℤ[X] := 25 * X ^ 4 + 127 * X ^ 3 + 240 * X ^ 2 + 200 * X + 62
end

def IsSchemePropPred24 (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], k[X] → K → K → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : k[X]) (x y : K), (2 : k) ≠ 0 → G.Separable →
    0 < G.natDegree → WittSubspaceNs232 G x y → P G x y

def IsWittSubspacePropPred46 (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], (K →ₐ[k] k⸨X⸩) → k[X] → k[X] → k⸨X⸩ → k → Prop) :
    Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (g : ℕ) (G p : k[X]) (x y : K) (a b : k)
  (j : K →ₐ[k] k⸨X⸩), ArtinGaloisNs20 g G → WittSubspaceNs232 G x y → IsFinrankEventuallyPred k K g → IsCoeffNeZeroPred4 j x y a b → p.natDegree + 1 ≤ g →
    P j G p (j (aeval x p / y)) (p.eval a / b)

def WittSubspaceStruct154 : Prop := ∀ (k : Type) [Field k] (G : k[X]),
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (x y : K), WittSubspaceNs232 G x y

def PolynomialRingsNs74 : Prop := IsSchemePropPred24 fun {k K} _ _ _ _ x y => finrank k⟮x⟯ K = 2 ∧
  (∀ p q : k[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0) ∧ ∀ f : K,
    (∃ p q s : k[X], s ≠ 0 ∧ f * aeval x s = aeval x p + aeval x q * y) ∧
    (IsIntegral (Algebra.adjoin k {x}) f ↔ ∃ p q : k[X], f = aeval x p + aeval x q * y)

def IsWittSubspaceExistsPred152 : Prop := IsSchemePropPred24 fun G x y => ∀ a b, b ≠ 0 → b ^ 2 = G.eval a → ∃ j, IsCoeffNeZeroPred4 j x y a b

def SeparableNatDegStruct : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (G : k[X]), ArtinGaloisNs20 g G →
  (reflect (2 * g + 2) G).Separable ∧ 0 < (reflect (2 * g + 2) G).natDegree ∧
    ∀ x y : K, WittSubspaceNs232 G x y → WittSubspaceNs232 (reflect (2 * g + 2) G) x⁻¹ (y / x ^ (g + 1))

def ArtinGaloisNs1110 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (G : k[X])
  (x y : K), ArtinGaloisNs20 g G → WittSubspaceNs232 G x y → IsFinrankEventuallyPred k K g

def IsPrimeExistsPred196 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (G : ℤ[X]) (N : ℤ)
  (x y : K) (w : FinitePlace F), AbsStruct18 g G N → w N = 1 → WittSubspaceNs232 (G.map (Int.castRingHom F)) x y → IsFinrankSurjAbsIffPred K g w.1

def MatrixLinearRingNs : Prop := ∀ (k : Type) [Field k], ∃ D : Derivation k k⸨X⸩ k⸨X⸩, ∀ f, D f = LaurentSeries.derivative k f

def PolynomialRingsDerivativeNs : Prop := ∀ (Λ : Type) [CommRing Λ] (G : Λ[X]) (N : Λ),
  (∀ (κ : Type) [Field κ] (ρ : Λ →+* κ), ρ N ≠ 0 → (G.map ρ).Separable) → ∃ e : ℕ, WittSubspaceNs516 (N ^ e) G

def NatDegStruct22 : Prop := ∀ (Λ L M : Type) [CommRing Λ] [Field L] [Algebra Λ L] [AddCommGroup M] [Module L M]
  [Module Λ M] [IsScalarTower Λ L M] (D : Derivation Λ L M) (O : ValuationSubring L) (g : ℕ) (G p : Λ[X]) (R : Λ)
  (x y : L), (∀ c, algebraMap Λ L c ∈ O) → G.natDegree ≤ 2 * g + 2 → p.natDegree + 1 ≤ g → WittSubspaceNs516 R G →
  WittSubspaceNs516 R (reflect (2 * g + 2) G) → y ≠ 0 → y ^ 2 = aeval x G → ∃ a ∈ O, ∃ b ∈ O, ∃ u ∈ O, ∃ v ∈ O,
    u ∈ Subfield.closure {x, y} ∧ v ∈ Subfield.closure {x, y} ∧
      (algebraMap Λ L R * aeval x p / y) • D x = a • D u + b • D v

def IsCoeffEqPred2 : Prop := IsWittSubspacePropPred46 fun j _ _ η c => IsPluriform 1 (regularOff j) η ∧ η.coeff 0 = c

def ConvexMeasureNs706 : Prop := ∀ (U : Set ℂ) (Φ : ℂ → ℂ) (h : ℂ → ℝ≥0∞), IsOpen U → DifferentiableOn ℂ Φ U → Measurable h →
  ∫⁻ T, ∑' z : {z ∈ U | Φ z = T ∧ deriv Φ z ≠ 0}, h z ≤ ∫⁻ z in U, h z * ‖deriv Φ z‖ₑ ^ 2

def ConvexMeasureNs760 : Prop := IsWittSubspacePropPred46 fun j G p η _ => ∀ σ, 4 * mass_2 (p.map σ) (G.map σ) ≤ 1 → HasUnitMass 1 (regularOff j) η σ

def CombinatoricsGraphNs1060 : Prop := ∀ (g : ℕ) (G p : ℂ[X]), ArtinGaloisNs20 g G → p.natDegree + 1 ≤ g →
  ∀ᶠ c : ℕ in Filter.atTop, 4 * mass_2 (C (c : ℂ)⁻¹ * p) G ≤ 1

def WittSubspaceNs826 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : F) (e R : ℕ) (c : FinitePlace F → F), b ≠ 0 →
  R ≠ 0 → (∀ v, c v = R * (if v a < 1 then 1 else a ^ e) / b) → {v : FinitePlace F | v (c v) ≠ 1}.Finite ∧
    ∑ᶠ v : FinitePlace F, Real.log (v (c v)) = e * logHeight₁ a - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v b) - e * log⁺ (v a))

def FinPlaceFinrankLogStruct10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℤ), n ≠ 0 → ∃ S : Finset (FinitePlace F),
  (∀ w ∉ S, w n = 1) ∧ 0 ≤ primeSum (S : Set (FinitePlace F)) ∧
    primeSum (S : Set (FinitePlace F)) ≤ finrank ℚ F * Real.log |(n : ℝ)|

def WittSubspaceNs884 : Prop := ∀ (F : Type) [Field F] [NumberField F] (e R : ℕ) (G : ℤ[X]) (N : ℤ) (a b : F)
  (p : InfinitePlace F → F[X]), N ≠ 0 → R ≠ 0 → AbsStruct18 (e + 1) G N → b ≠ 0 → b ^ 2 = aeval a G →
  (∀ v, (p v).natDegree ≤ e ∧ (p v).eval a ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v →
    4 * mass_2 ((p v).map σ) (G.map (Int.castRingHom ℂ)) ≤ 1) →
  (∀ (L : Type) [Field L] [Algebra F L] (D : Derivation ℤ L L) (O : ValuationSubring L) (x y : L), y ≠ 0 →
    y ^ 2 = aeval x G → CoreArithmeticNs2582 O D x y (R * x ^ e / y * D x) ∧
      (O.valuation (algebraMap F L a) < 1 → CoreArithmeticNs2582 O D x y (R / y * D x))) →
  ∃ A : Subalgebra F F⸨X⸩, IsPointedCurve (e + 1) A ∧
    (∀ w : FinitePlace F, w N = 1 → w (small (e + 1)) = 1 → GoodReduction (e + 1) A w.1) ∧
    ∀ h, FormsLe 1 (extend_2 A F) h → e * logHeight₁ a - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v ((p v).eval a)) - e * log⁺ (v a)) ≤ h

def Node2 : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (G : ℤ[X]) (x y : L),
  x ∈ O → y ≠ 0 → y ^ 2 = aeval x G → O.valuation 2 = 1 → (∃ i ≤ 2, O.valuation (aeval x (derivative^[i] G)) = 1) →
    CoreArithmeticNs2582 O D x y (1 / y * D x)

def DerivStruct8 : Prop := ∀ (κ : Type) [Field κ] (t : κ), (6 : κ) ≠ 0 →
  (t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 → ArtinGaloisNs20 2 (mvpolyPolyAbsDef t)) ∧
  (∀ x, (∀ i ≤ 2, (derivative^[i] (mvpolyPolyAbsDef t)).eval x = 0) → t = 0 ∧ x = 0) ∧
    ∃ i ≤ 2, (derivative^[i] (reflect 6 (mvpolyPolyAbsDef t))).eval 0 ≠ 0

def MatrixLinearNs1498 : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (t : ℤ) (x y : L), y ≠ 0 →
  y ^ 2 = aeval x (mvpolyPolyAbsDef t) → O.valuation 6 = 1 → O.valuation t < 1 → O.valuation x < 1 → CoreArithmeticNs2582 O D x y (x / y * D x)

def IsValExistsPred108 : Prop := ∃ R : ℕ, R ≠ 0 ∧ ∀ (t : ℤ) (L : Type) [Field L] (D : Derivation ℤ L L)
  (O : ValuationSubring L) (x y : L), t % 12 = 1 → y ≠ 0 → y ^ 2 = aeval x (mvpolyPolyAbsDef t) →
    CoreArithmeticNs2582 O D x y (R * x / y * D x) ∧ (O.valuation t = 1 → CoreArithmeticNs2582 O D x y (R / y * D x))

def IsWittSubspaceExistsPred252 : Prop := ∃ c t₀ : ℕ, c ≠ 0 ∧ ∀ t : ℕ, t₀ ≤ t → 4 * mass_2 (C (t / c : ℂ) * (X - 1)) (mvpolyPolyAbsDef (t : ℂ)) ≤ 1

def IsLogHeightLogAbsExistsPred : Prop := ∀ (t : ℕ) (a : ℚ), 13 ≤ t → a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1)) →
  (∃ b : ℚ, b ≠ 0 ∧ b ^ 2 = aeval a (mvpolyPolyAbsDef (t : ℤ))) ∧ |a| ≤ 1 ∧ 1 / 8 ≤ |a - 1| ∧ 2 * Real.log t - 5 ≤ logHeight₁ a

def IsLogHeightDiscrFinrankExistsPred22 : Prop := ∀ (e r : ℕ) (G : ℤ[X]) (N : ℤ) (α β B : ℝ), N ≠ 0 → AbsStruct18 (e + 1) G N →
  FinPlaceDiscrFinrankStruct (e + 1) r α β B → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b : F), finrank ℚ F ≤ r →
    b ≠ 0 → b ^ 2 = aeval a G → e * logHeight₁ a ≤ β * Real.log |(NumberField.discr F : ℝ)| + c

def CoreArithmeticNs150 : Prop := AbsStruct18 2 (X ^ 6 - 2) 6 ∧ ∀ r : ℕ, 0 < r → AbsStruct18 (2 * r - 1) (sum_eq_lem_856.comp (X ^ r)) (930 * r)

def IsLogHeightExistsPred4 : Prop := ∀ M : ℝ, (∃ u v : ℚ, v ≠ 0 ∧ v ^ 2 = u ^ 3 - 2 ∧ IsSquare u.den ∧ M ≤ logHeight₁ u) ∧
  ∃ z v : ℚ, v ≠ 0 ∧ v ^ 2 = aeval z sum_eq_lem_856 ∧ M ≤ logHeight₁ z

def WittSubspaceNs508 : Prop := ∀ (z : ℚ) (r : ℕ), 0 < r → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (θ : F),
  θ ^ r = z ∧ ℚ⟮θ⟯ = ⊤ ∧ finrank ℚ F ≤ r ∧ r * logHeight₁ θ = finrank ℚ F * logHeight₁ z

def MatrixLinearNs1456 : Prop := ∀ (F : Type) [Field F] [NumberField F] (θ : F), ℚ⟮θ⟯ = ⊤ →
  Real.log |(NumberField.discr F : ℝ)| ≤ (2 * finrank ℚ F - 2) * logHeight₁ θ + finrank ℚ F ^ 2

def LogHeightDiscrFinrankStruct16 : Prop := ∀ (F : Type) [Field F] [NumberField F] (θ : F) (u : ℚ), ℚ⟮θ⟯ = ⊤ → θ ^ 2 = u →
  IsSquare u.den → finrank ℚ F = 2 → Real.log |(NumberField.discr F : ℝ)| ≤ logHeight₁ u + 2

structure IsMvpolyPolyDegLtPred4 : Prop where
  closure : ArtinGaloisNs8
  prime_abs_eq_lem : WittSubspaceNs188
  val_fld_2594 : IsArtinGaloisExistsPred142
  card_le_of_prime_lem_16 : IsArtinGaloisExistsPred10
  core_arithmetic_le_lem_5394 : SchemeSetting
  schemes_curves_prop_lem_330 : ArtinGaloisNs386.IsMatrixMatrixEqPred

def IsWittSubspaceEqPred1544 : Prop := PolynomialRingsNs74 → IsWittSubspaceExistsPred152
def IsWittSubspaceEqPred922 : Prop := IsMvpolyPolyDegLtPred4 → PolynomialRingsNs74 → IsWittSubspaceExistsPred152 → SeparableNatDegStruct → ArtinGaloisNs1110
def IsCoreArithmeticEqPred882 : Prop := WittSubspaceStruct154 → PolynomialRingsNs74 → ArtinGaloisNs1110 → IsPrimeExistsPred196
def IsWittSubspaceEqPred538 : Prop := IsMvpolyPolyDegLtPred4 → MatrixLinearRingNs → SeparableNatDegStruct → NatDegStruct22 → IsCoeffEqPred2
def IsCoreArithmeticEqPred1552 : Prop := IsMvpolyPolyDegLtPred4 → MatrixLinearRingNs → PolynomialRingsNs74 → ConvexMeasureNs706 → ConvexMeasureNs760
def IsWittSubspaceEqPred1470 : Prop :=
  IsMvpolyPolyDegLtPred4 → WittSubspaceStruct154 → IsWittSubspaceExistsPred152 → ArtinGaloisNs1110 → IsPrimeExistsPred196 → MatrixLinearRingNs → IsCoeffEqPred2 → ConvexMeasureNs760 → WittSubspaceNs826 → WittSubspaceNs884
def IsWittSubspaceEqPred1028 : Prop := SeparableNatDegStruct → PolynomialRingsDerivativeNs → NatDegStruct22 → Node2 → DerivStruct8 → MatrixLinearNs1498 → IsValExistsPred108
def IsWittSubspaceEqPred1204 : Prop := FinPlaceFinrankLogStruct10 → WittSubspaceNs884 → DerivStruct8 → IsValExistsPred108 → IsWittSubspaceExistsPred252 → IsLogHeightLogAbsExistsPred → CoreArithmeticNs2570
def IsWittSubspaceEqPred1014 : Prop := SeparableNatDegStruct → PolynomialRingsDerivativeNs → NatDegStruct22 → CombinatoricsGraphNs1060 → FinPlaceFinrankLogStruct10 → WittSubspaceNs884 → IsLogHeightDiscrFinrankExistsPred22
def IsWittSubspaceEqPred98 : Prop :=
  IsLogHeightDiscrFinrankExistsPred22 → CoreArithmeticNs150 → IsLogHeightExistsPred4 → WittSubspaceNs508 → MatrixLinearNs1456 → LogHeightDiscrFinrankStruct16 → IsWittSubspaceLePred72

theorem core_arithmetic_prop_lem_1570 (e : IsMvpolyPolyDegLtPred4) (polynomialRingsDef_528 : WittSubspaceStruct154) (matrix_linear_prop_lem_2132 : PolynomialRingsNs74) (exp : IsWittSubspaceEqPred1544) (rev : SeparableNatDegStruct)
    (gen : IsWittSubspaceEqPred922) (red : IsCoreArithmeticEqPred882) (abs_eq_zero_lem_442 : MatrixLinearRingNs) (sum_mem_of_ideal_lem_10 : PolynomialRingsDerivativeNs) (res : NatDegStruct22) (idealMatrixDetDef : IsWittSubspaceEqPred538)
    (h_step_hyp_18198 : ConvexMeasureNs706) (witt_subspace_le_lem_1198 : IsCoreArithmeticEqPred1552) (fin : CombinatoricsGraphNs1060) (sum : WittSubspaceNs826) (matrix_linear_eq_lem_3946 : FinPlaceFinrankLogStruct10) (low : IsWittSubspaceEqPred1470)
    (matrix_linear_eq_lem_7754 : Node2) (h_step_hyp_2038 : DerivStruct8) (core_arithmetic_eq_zero_lem_48 : MatrixLinearNs1498) (log : IsWittSubspaceEqPred1028) (lin_indep_exists_lem : IsWittSubspaceExistsPred252) (contDetSumDef : IsLogHeightLogAbsExistsPred)
    (one : IsWittSubspaceEqPred1204) (fix : IsWittSubspaceEqPred1014) (polynomial_rings_iff_lem_290 : CoreArithmeticNs150) (h_step_hyp_24484 : IsLogHeightExistsPred4) (IsAbsExistsPred256 : WittSubspaceNs508)
    (norm_exists_of_closed_lem : MatrixLinearNs1456) (mvpoly_poly_sum_eq_lem_64 : LogHeightDiscrFinrankStruct16) (two : IsWittSubspaceEqPred98) : CoreArithmeticNs2570 ∧ IsWittSubspaceLePred72 :=
  have g := gen e matrix_linear_prop_lem_2132 (exp matrix_linear_prop_lem_2132) rev
  have h := low e polynomialRingsDef_528 (exp matrix_linear_prop_lem_2132) g (red polynomialRingsDef_528 matrix_linear_prop_lem_2132 g) abs_eq_zero_lem_442 (idealMatrixDetDef e abs_eq_zero_lem_442 rev res) (witt_subspace_le_lem_1198 e abs_eq_zero_lem_442 matrix_linear_prop_lem_2132 h_step_hyp_18198) sum
  ⟨one matrix_linear_eq_lem_3946 h h_step_hyp_2038 (log rev sum_mem_of_ideal_lem_10 res matrix_linear_eq_lem_7754 h_step_hyp_2038 core_arithmetic_eq_zero_lem_48) lin_indep_exists_lem contDetSumDef, two (fix rev sum_mem_of_ideal_lem_10 res fin matrix_linear_eq_lem_3946 h) polynomial_rings_iff_lem_290 h_step_hyp_24484 IsAbsExistsPred256 norm_exists_of_closed_lem mvpoly_poly_sum_eq_lem_64⟩

end Arithmetic2.MilnorWood.ArtinGaloisNs490
