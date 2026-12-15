import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CorePrimeSpectrumPrime
import Proofs.WittSubspace.GMvpolyPolySupp
import Proofs.ArtinGalois.MRingMatrix336
import Proofs.PolynomialRings.EPolynomialRingsLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X

open MvPolynomial NumberField IsDedekindDomain AbelianHeightsNs446.G AbelianHeightsNs446.E

noncomputable section

abbrev MvpolyPolyStruct20 : Type := MvPolynomial (Fin 10) ℤ

def ev {F : Type*} [CommRing F] (x : Fin 10 → F) : MvpolyPolyStruct20 →+* F := (aeval x).toRingHom

def abelianHeightsDef_110 : MvpolyPolyStruct20 := mvpolyPolyDef_1216 0 - mvpolyPolyDef_290 0

def abelianHeightsDef_386 (b : Y) : MvpolyPolyStruct20 := bind₁ mvpolyPolyDef_290 b

def polySumDef_12 (μ c : ℕ) : MvpolyPolyStruct20 :=
  C (μ.factorial : ℤ) * abelianHeightsDef_110 ^ (μ + 1) +
    ∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * mvpolyPolySumDef_6 μ (AbelianHeightsNs446.M.matrixDef_650 i)

def polySumDef_6 (μ T c : ℕ) : Polynomial MvpolyPolyStruct20 :=
  Polynomial.C (C ((μ.factorial * T.factorial : ℕ) : ℤ)) +
    ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T,
      Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        abelianHeightsDef_386 ((D ℤ)^[j] (X (AbelianHeightsNs446.M.matrixDef_650 i)))) * Polynomial.X ^ (j - μ - 1)

def coeffNatDegSumDef_20 {F : Type*} [CommRing F] (MatrixLinearNs2128 : Polynomial MvpolyPolyStruct20) (x : Fin 10 → F) (u v : F) : F :=
  ∑ n ∈ Finset.range (MatrixLinearNs2128.natDegree + 1), ev x (MatrixLinearNs2128.coeff n) * u ^ n * v ^ (MatrixLinearNs2128.natDegree - n)

def IsPolyExistsPred32 (z : ℕ) (f g : MvpolyPolyStruct20) : Prop :=
  ∃ A B : MvpolyPolyStruct20, A.vars ⊆ IsPolynomialRingsLtPred94 z ∧ B.vars ⊆ IsPolynomialRingsLtPred94 z ∧ A * f + B * g ≠ 0 ∧
    (A * f + B * g).vars ⊆ IsPolynomialRingsLtPred94 (z - 1)

def polyPolyDef_4 (lam : Fin 10 → MvpolyPolyStruct20) (μ T' c : ℕ) (N MatrixLinearNs2128 : Polynomial MvpolyPolyStruct20) (α β' : MvpolyPolyStruct20) :
    Polynomial MvpolyPolyStruct20 :=
  Polynomial.C (C (((T' + μ).factorial ^ MatrixLinearNs2128.natDegree : ℕ) : ℤ) * α) * N +
    Polynomial.C β' * ∑ i ∈ Finset.range (MatrixLinearNs2128.natDegree + 1),
      Polynomial.C (MatrixLinearNs2128.coeff (MatrixLinearNs2128.natDegree - i) *
          C (((T' + μ).factorial ^ (MatrixLinearNs2128.natDegree - i) : ℕ) : ℤ)) *
        (Polynomial.X * (polySumDef_6 μ (T' + μ) c).map (bind₁ lam)) ^ i

def abelianHeightsDef_824 {F : Type*} [CommRing F] (j : Fin 10) (c : Fin 10 → ℕ) (ξ : Fin 10 → F) : Fin 10 → F :=
  fun i => aeval ξ (IsMvpolyPolyLtPred6 j c i)

def abelianHeightsDef_584 (j : Fin 10) (c : Fin 10 → ℕ) (P : Fin 10 → MvpolyPolyStruct20) : Fin 10 → MvpolyPolyStruct20 :=
  fun i => bind₁ (wittSubspaceDef_454 j c) (P i)

def abelianHeightsDef_480 (j : Fin 10) (c : Fin 10 → ℕ) (mu : Fin 10 → MvpolyPolyStruct20) : Fin 10 → MvpolyPolyStruct20 :=
  fun i => bind₁ mu (IsMvpolyPolyLtPred6 j c i)

def PureShimura : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvpolyPolyStruct20), 1024 ≤ δ → IsMvpolyPolyPropPred234 x z δ ξ lam mu m →
    (∀ i, mvpolyPolySuppDef_6 (lam i) ≤ 2 ^ δ ∧ mvpolyPolySuppDef_6 (mu i) ≤ 2 ^ δ) →
    (∀ j : Fin 10, z ≤ j.val → mvpolyPolySuppDef_6 (m j) ≤ 2 ^ δ) →
    ∀ (mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 : Fin 10) (c1 c2 : Fin 10 → ℕ), mvpolyPolyDef_950.val < z → core_arithmetic_eq_lem_9840.val < z →
      (∀ i, c1 i ≤ δ ^ 14 + 1) → (∀ i, c2 i ≤ δ ^ 62 + 1) →
      IsMvpolyPolyPropPred234 x z δ (abelianHeightsDef_824 mvpolyPolyDef_950 c1 ξ) (abelianHeightsDef_584 mvpolyPolyDef_950 c1 lam) (abelianHeightsDef_480 mvpolyPolyDef_950 c1 mu) (abelianHeightsDef_584 mvpolyPolyDef_950 c1 m) ∧
      IsMvpolyPolyPropPred234 x z δ (abelianHeightsDef_824 core_arithmetic_eq_lem_9840 c2 (abelianHeightsDef_824 mvpolyPolyDef_950 c1 ξ)) (abelianHeightsDef_584 core_arithmetic_eq_lem_9840 c2 (abelianHeightsDef_584 mvpolyPolyDef_950 c1 lam))
        (abelianHeightsDef_480 core_arithmetic_eq_lem_9840 c2 (abelianHeightsDef_480 mvpolyPolyDef_950 c1 mu)) (abelianHeightsDef_584 core_arithmetic_eq_lem_9840 c2 (abelianHeightsDef_584 mvpolyPolyDef_950 c1 m))

def PolyCoeffNatDegStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvpolyPolyStruct20),
    1024 ≤ δ → IsMvpolyPolyPropPred234 (mvpolyPolyDef_302 y q) z δ ξ lam mu m →
    ∀ (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (η : Fin 10 → MvpolyPolyStruct378), IsMvpolyPolyPropPred194 z δ ξ m η →
      ∃ N : Polynomial MvpolyPolyStruct20, N.coeff 0 ≠ 0 ∧ N.natDegree ≤ mvpolyPolyDef_1386 δ ∧
        (∀ i, (N.coeff i).vars ⊆ IsPolynomialRingsLtPred94 z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
          mvpolyPolySuppDef_6 (N.coeff i) ≤ 2 ^ (δ ^ 312)) ∧
        (N.map (ev η)).eval (mvpolyPolyMvpolyDef_136 lam η) = 0

def PolyPrimeSpectrumFinrankStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ξ : Fin 10 → F) (t : F) (N : Polynomial MvpolyPolyStruct20) (n0 : ℤ), n0 ≠ 0 → N.coeff 0 = C n0 →
    (∀ w ∈ S, (∀ i, w.valuation F (ξ i) ≤ 1) ∧ Core.primeSpectrumPrimeSpectrumDef_4 w t < 1 ∧
      Core.primeSpectrumPrimeSpectrumDef_4 w ((N.map (ev ξ)).eval t) ≤ Core.primeSpectrumPrimeSpectrumDef_4 w t) →
    ∑ w ∈ S, Real.log (Core.primeSpectrumPrimeSpectrumDef_4 w t)⁻¹ / (Module.finrank ℚ F : ℝ) ≤ Real.log |(n0 : ℝ)|

def AbelianHeightsStruct152 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (m : Fin 10 → MvpolyPolyStruct20)
    (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (η : Fin 10 → MvpolyPolyStruct378), IsMvpolyPolyPropPred194 z δ ξ m η →
    ∀ (w : Fin 10), w.val + 1 = z → ∀ (l : MvpolyPolyStruct378) (d : Fin 10 → Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378),
    (∀ i : Fin 10, i.val < z → TorusFourierNs6 z η (d i) i) → (∃ i : Fin 10, i.val < z ∧ d i l ≠ 0) →
    ∀ MatrixLinearNs996 : MvpolyPolyStruct20, MatrixLinearNs996.vars ⊆ IsPolynomialRingsLtPred94 z → 0 < MatrixLinearNs996.totalDegree →
      ∃ c : Fin 10 → ℕ, (∀ i, c i ≤ MatrixLinearNs996.totalDegree + 1) ∧ (∀ i, w ≤ i → c i = 0) ∧
        CombinatoricsGraphNs888 w (bind₁ (wittSubspaceDef_454 w c) MatrixLinearNs996) ∧
        ∀ d' : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378, TorusFourierNs6 z (fun i => aeval η (IsMvpolyPolyLtPred6 w c i)) d' w → d' l ≠ 0

def IsPolyFinrankNatDegNeZeroPred : Prop :=
  ∀ (ackermannBound K : Type) [Field ackermannBound] [CharZero ackermannBound] [Field K] [Algebra ackermannBound K] (σ : K),
    Transcendental ackermannBound σ → FiniteDimensional (IntermediateField.adjoin ackermannBound {σ}) K →
    ∀ (N : Polynomial ackermannBound) (ρ cont_eq_lem_108 : ℕ), N ≠ 0 → N.natDegree ≤ cont_eq_lem_108 →
      Module.finrank (IntermediateField.adjoin ackermannBound {σ}) K ≤ ρ →
      ∀ (ι : Type) [Fintype ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K),
        Function.Injective nu → (∀ j, IsWittSubspacePropPred56 (κ := ackermannBound) σ (nu j) (pi j)) →
        (∀ j, 0 < nu j (Polynomial.aeval σ N)) → Fintype.card ι ≤ cont_eq_lem_108 * ρ

def CardStruct50 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι]
    (nu : ι → AddValuation K (WithTop ℤ)), (∀ j (r : ℕ), r ≠ 0 → nu j (r : K) = 0) →
    ∀ (x : Fin 10 → K) (μ : ℕ), aeval x abelianHeightsDef_110 ≠ 0 →
      (∀ j, 0 < nu j (aeval x abelianHeightsDef_110) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu j (aeval x (mvpolyPolySumDef_6 μ i)) ≤ ((μ : ℤ) : WithTop ℤ)) →
      ∃ c : ℕ, c ≤ 3 * Fintype.card ι ∧ aeval x (polySumDef_12 μ c) ≠ 0 ∧ ∀ j,
        nu j (aeval x (polySumDef_12 μ c)) = min (nu j (aeval x abelianHeightsDef_110 ^ (μ + 1)))
            (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu j (aeval x (mvpolyPolySumDef_6 μ i))) ∧
          nu j (aeval x (polySumDef_12 μ c)) ≤ nu j (aeval x abelianHeightsDef_110 ^ μ)

def PolynomialRingsNs1846 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (lam m : Fin 10 → MvpolyPolyStruct20),
    1024 ≤ δ → ∀ (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (η : Fin 10 → MvpolyPolyStruct378), IsMvpolyPolyPropPred194 z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ MatrixLinearNs996 : MvpolyPolyStruct20, CombinatoricsGraphNs888 w MatrixLinearNs996 → MatrixLinearNs996.totalDegree ≤ δ ^ 14 →
    mvpolyPolyMvpolyDef_136 lam η ≠ 0 →
    (∀ (nu : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (π : MvpolyPolyStruct378), IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) nu π →
      0 < nu (mvpolyPolyMvpolyDef_136 lam η) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (mvpolyPolySumDef_6 (polynomialRingsDef_702 δ) i)) / ((polynomialRingsDef_702 δ).factorial : MvpolyPolyStruct378)) ≤
          (((polynomialRingsDef_702 δ : ℕ) : ℤ) : WithTop ℤ)) →
    ∃ c : ℕ, c ≤ 3 * δ ^ 24 ∧ aeval η (bind₁ lam (polySumDef_12 (polynomialRingsDef_702 δ) c)) ≠ 0 ∧
      ∀ (nu : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (π : MvpolyPolyStruct378), IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) nu π →
        0 < nu (aeval η MatrixLinearNs996) →
          nu (aeval η (bind₁ lam (polySumDef_12 (polynomialRingsDef_702 δ) c))) = min (nu (mvpolyPolyMvpolyDef_136 lam η ^ (polynomialRingsDef_702 δ + 1)))
              (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu (aeval η (bind₁ lam (mvpolyPolySumDef_6 (polynomialRingsDef_702 δ) i)))) ∧
            nu (aeval η (bind₁ lam (polySumDef_12 (polynomialRingsDef_702 δ) c))) ≤ nu (mvpolyPolyMvpolyDef_136 lam η ^ polynomialRingsDef_702 δ)

def PolynomialRingsNs1210 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvpolyPolyStruct20), 1024 ≤ δ → IsMvpolyPolyPropPred234 (mvpolyPolyDef_302 y q) z δ ξ lam mu m →
    ∀ (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (η : Fin 10 → MvpolyPolyStruct378), IsMvpolyPolyPropPred194 z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ MatrixLinearNs996 : MvpolyPolyStruct20, CombinatoricsGraphNs888 w MatrixLinearNs996 → MatrixLinearNs996.totalDegree ≤ δ ^ 14 →
    ∀ c : ℕ, c ≤ 3 * δ ^ 24 → mvpolyPolyMvpolyDef_136 lam η ≠ 0 → aeval η (bind₁ lam (polySumDef_12 (polynomialRingsDef_702 δ) c)) ≠ 0 →
    (∀ (nu : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (π : MvpolyPolyStruct378), IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) nu π →
      0 < nu (aeval η MatrixLinearNs996) →
        nu (aeval η (bind₁ lam (polySumDef_12 (polynomialRingsDef_702 δ) c))) ≤ nu (mvpolyPolyMvpolyDef_136 lam η ^ polynomialRingsDef_702 δ)) →
    ∃ MatrixLinearNs2128 : Polynomial MvpolyPolyStruct20,
      (∀ n, (MatrixLinearNs2128.coeff n).vars ⊆ IsPolynomialRingsLtPred94 z) ∧ (∀ n ≤ MatrixLinearNs2128.natDegree, (MatrixLinearNs2128.coeff n).totalDegree + n ≤ δ ^ 43) ∧
      ∑ n ∈ Finset.range (MatrixLinearNs2128.natDegree + 1), mvpolyPolySuppDef_6 (MatrixLinearNs2128.coeff n) ≤ 2 ^ (δ ^ 892) ∧
      coeffNatDegSumDef_20 MatrixLinearNs2128 η (mvpolyPolyMvpolyDef_136 lam η ^ polynomialRingsDef_702 δ) (aeval η (bind₁ lam (polySumDef_12 (polynomialRingsDef_702 δ) c))) = 0 ∧
      IsPolyExistsPred32 z MatrixLinearNs996 MatrixLinearNs2128.leadingCoeff

def PolynomialRingsNs1130 : Prop :=
  ∀ (z δ : ℕ) (w : Fin 10), w.val + 1 = z → 1024 ≤ δ →
    ∀ MatrixLinearNs996 matrix_linear_eq_lem_4104 : MvpolyPolyStruct20, CombinatoricsGraphNs888 w MatrixLinearNs996 → MatrixLinearNs996.totalDegree ≤ δ ^ 14 →
    mvpolyPolySuppDef_6 MatrixLinearNs996 ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) →
    matrix_linear_eq_lem_4104.vars ⊆ IsPolynomialRingsLtPred94 z → matrix_linear_eq_lem_4104.totalDegree ≤ δ ^ 43 → mvpolyPolySuppDef_6 matrix_linear_eq_lem_4104 ≤ 2 ^ (δ ^ 892) → IsPolyExistsPred32 z MatrixLinearNs996 matrix_linear_eq_lem_4104 →
      ∃ α β' : MvpolyPolyStruct20, α.vars ⊆ IsPolynomialRingsLtPred94 z ∧ β'.vars ⊆ IsPolynomialRingsLtPred94 z ∧ α * MatrixLinearNs996 + β' * matrix_linear_eq_lem_4104 ≠ 0 ∧
        (α * MatrixLinearNs996 + β' * matrix_linear_eq_lem_4104).vars ⊆ IsPolynomialRingsLtPred94 (z - 1) ∧
        α.totalDegree ≤ δ ^ 62 ∧ β'.totalDegree ≤ δ ^ 62 ∧
        (α * MatrixLinearNs996 + β' * matrix_linear_eq_lem_4104).totalDegree ≤ δ ^ 62 ∧
        mvpolyPolySuppDef_6 α ≤ 2 ^ (δ ^ 1530) ∧ mvpolyPolySuppDef_6 β' ≤ 2 ^ (δ ^ 1530) ∧
        mvpolyPolySuppDef_6 (α * MatrixLinearNs996 + β' * matrix_linear_eq_lem_4104) ≤ 2 ^ (δ ^ 1530)

def PrimeSpectrumStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (μ T' c : ℕ), 1 ≤ T' → q 0 - y 0 ≠ 0 → Core.WittSubspaceNs48 w y q (T' + μ) →
      Core.primeSpectrumPrimeSpectrumDef_4 w (((T' + μ).factorial : F) * aeval (mvpolyPolyDef_302 y q) (polySumDef_12 μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (polySumDef_6 μ (T' + μ) c).eval₂ (ev (mvpolyPolyDef_302 y q)) (q 0 - y 0)) ≤
        Core.primeSpectrumPrimeSpectrumDef_4 w (q 0 - y 0) ^ T'

def PolyPrimeSpectrumValStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (ξ : Fin 10 → F) (lam : Fin 10 → MvpolyPolyStruct20), (∀ i, aeval ξ (lam i) = mvpolyPolyDef_302 y q i) →
    (∀ i, w.valuation F (ξ i) ≤ 1) →
    ∀ (μ T' c : ℕ) (N MatrixLinearNs2128 : Polynomial MvpolyPolyStruct20) (α β' : MvpolyPolyStruct20), q 0 - y 0 ≠ 0 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      coeffNatDegSumDef_20 MatrixLinearNs2128 ξ ((q 0 - y 0) ^ μ) (aeval (mvpolyPolyDef_302 y q) (polySumDef_12 μ c)) = 0 →
      Core.primeSpectrumPrimeSpectrumDef_4 w (((T' + μ).factorial : F) * aeval (mvpolyPolyDef_302 y q) (polySumDef_12 μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (polySumDef_6 μ (T' + μ) c).eval₂ (ev (mvpolyPolyDef_302 y q)) (q 0 - y 0)) ≤
        Core.primeSpectrumPrimeSpectrumDef_4 w (q 0 - y 0) ^ T' →
      Core.primeSpectrumPrimeSpectrumDef_4 w (((polyPolyDef_4 lam μ T' c N MatrixLinearNs2128 α β').map (ev ξ)).eval (q 0 - y 0)) ≤
        Core.primeSpectrumPrimeSpectrumDef_4 w (q 0 - y 0) ^ T'

def PolyCoeffNatDegStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ K : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvpolyPolyStruct20), 1024 ≤ K → K ≤ δ → IsMvpolyPolyPropPred234 (mvpolyPolyDef_302 y q) z δ ξ lam mu m →
    ∀ w : Fin 10, w.val + 1 = z → ∀ c1 : Fin 10 → ℕ, (∀ i, c1 i ≤ δ ^ 14 + 1) →
    ∀ (c : ℕ) (N MatrixLinearNs2128 : Polynomial MvpolyPolyStruct20) (α β' : MvpolyPolyStruct20), c ≤ 3 * δ ^ 24 →
      CombinatoricsGraphNs888 w (N.coeff 0) → N.natDegree ≤ mvpolyPolyDef_1386 δ →
      (∀ i, (N.coeff i).vars ⊆ IsPolynomialRingsLtPred94 z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
        mvpolyPolySuppDef_6 (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) →
      (∀ n, (MatrixLinearNs2128.coeff n).vars ⊆ IsPolynomialRingsLtPred94 z) → (∀ n ≤ MatrixLinearNs2128.natDegree, (MatrixLinearNs2128.coeff n).totalDegree + n ≤ δ ^ 43) →
      ∑ n ∈ Finset.range (MatrixLinearNs2128.natDegree + 1), mvpolyPolySuppDef_6 (MatrixLinearNs2128.coeff n) ≤ 2 ^ (δ ^ 892) →
      α.vars ⊆ IsPolynomialRingsLtPred94 z → β'.vars ⊆ IsPolynomialRingsLtPred94 z → α.totalDegree ≤ δ ^ 62 → β'.totalDegree ≤ δ ^ 62 →
      mvpolyPolySuppDef_6 α ≤ 2 ^ (δ ^ 1530) → mvpolyPolySuppDef_6 β' ≤ 2 ^ (δ ^ 1530) →
      (α * N.coeff 0 + β' * MatrixLinearNs2128.leadingCoeff).vars ⊆ IsPolynomialRingsLtPred94 (z - 1) →
      0 < (α * N.coeff 0 + β' * MatrixLinearNs2128.leadingCoeff).totalDegree →
      (α * N.coeff 0 + β' * MatrixLinearNs2128.leadingCoeff).totalDegree ≤ δ ^ 62 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      ∃ T' CoreArithmeticNs646 : ℕ, 1 ≤ CoreArithmeticNs646 ∧ T' = K * CoreArithmeticNs646 ∧ T' ≤ δ ^ 673 ∧
        ∃ SchemesCurvesNs450 : MvpolyPolyStruct20, SchemesCurvesNs450 ≠ 0 ∧ SchemesCurvesNs450.vars ⊆ IsPolynomialRingsLtPred94 z ∧ SchemesCurvesNs450.totalDegree ≤ CoreArithmeticNs646 ∧
          CoreArithmeticNs2664 (bind₁ (IsMvpolyPolyLtPred6 w c1) SchemesCurvesNs450) (ConvexMeasureNs86 δ) ∧
          ∀ p : HeightOneSpectrum (𝓞 F), (∀ i, p.valuation F (ξ i) ≤ 1) →
            Core.primeSpectrumPrimeSpectrumDef_4 p (((polyPolyDef_4 lam (polynomialRingsDef_702 δ) T' c N MatrixLinearNs2128 α β').map (ev ξ)).eval (q 0 - y 0)) ≤
              Core.primeSpectrumPrimeSpectrumDef_4 p (q 0 - y 0) ^ T' →
            Core.primeSpectrumPrimeSpectrumDef_4 p (aeval ξ SchemesCurvesNs450) ≤ Core.primeSpectrumPrimeSpectrumDef_4 p (q 0 - y 0) ^ T'

def PrimeSpectrumTotDegStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (ξ : Fin 10 → F) (δ : ℕ)
    (lam mu : Fin 10 → MvpolyPolyStruct20), IsMvpolyPolyMvpolyLePred δ lam mu → (∀ i, aeval ξ (lam i) = mvpolyPolyDef_302 y q i) →
    ∀ (K CoreArithmeticNs646 T' : ℕ) (SchemesCurvesNs450 : MvpolyPolyStruct20) (S : Finset (HeightOneSpectrum (𝓞 F))),
      1 ≤ K → K ≤ δ → 1 ≤ CoreArithmeticNs646 → T' = K * CoreArithmeticNs646 → SchemesCurvesNs450.totalDegree ≤ CoreArithmeticNs646 → CoreArithmeticNs2664 SchemesCurvesNs450 (ConvexMeasureNs86 δ) →
      aeval ξ SchemesCurvesNs450 ≠ 0 → (∀ w ∈ S, Core.primeSpectrumPrimeSpectrumDef_4 w (aeval ξ SchemesCurvesNs450) ≤ Core.primeSpectrumPrimeSpectrumDef_4 w (q 0 - y 0) ^ T') →
      ∑ w ∈ S, Real.log (Core.primeSpectrumPrimeSpectrumDef_4 w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
        Height.logHeight (Core.primeSpectrumDef_30 y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
          2 * (ConvexMeasureNs86 δ : ℝ)

def SchemesCurvesNs568 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), CoreArithmeticNs3170 y → CoreArithmeticNs3170 q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K → ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvpolyPolyStruct20),
      K ≤ δ → δ ≤ K ^ (50000 ^ 10) → IsMvpolyPolyPropPred234 (mvpolyPolyDef_302 y q) z δ ξ lam mu m → ArtinGaloisNs1996 z δ ξ →
      (∀ i, mvpolyPolySuppDef_6 (lam i) ≤ 2 ^ δ ∧ mvpolyPolySuppDef_6 (mu i) ≤ 2 ^ δ) →
      (∀ j : Fin 10, z ≤ j.val → mvpolyPolySuppDef_6 (m j) ≤ 2 ^ δ) →
        affineHeight (y 0) ≤ (Core.abelianHeightsDef_240 K : ℝ) ∨ Core.MatrixLinearNs1300 y (Core.abelianHeightsDef_240 K) ∨
          ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ Core.abelianHeightsDef_240 K, Core.WittSubspaceNs48 w y q T) →
            ∑ w ∈ S, Real.log (Core.primeSpectrumPrimeSpectrumDef_4 w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
              Height.logHeight (Core.primeSpectrumDef_30 y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
                (Core.abelianHeightsDef_240 K : ℝ)

theorem abelian_heights_eq_lem_3160 (h2 : EuclideanPlaneR2) (h5 : SchemesCurvesNs568) : Core.Core := by
  intro F _ _ y q hy hq ht K hK
  obtain ⟨z, δ, h_le_hyp_11792, h_log_abs_hyp_18, ξ, lam, mu, m, hS, hG, hm, hlm⟩ := h2 F (mvpolyPolyDef_302 y q) K hK
  exact h5 F y q hy hq ht K hK z δ ξ lam mu m h_le_hyp_11792 h_log_abs_hyp_18 hS hG hlm hm

end

end AbelianHeightsNs446.X
