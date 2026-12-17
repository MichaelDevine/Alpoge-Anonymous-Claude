import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.NumberField.NumberFieldMvpolyFinrank32
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly52
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation8

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X

open MvPolynomial NumberField IsDedekindDomain aux_sym_8266.G aux_sym_8266.E

noncomputable section

abbrev aux_sym_703 : Type := MvPolynomial (Fin 10) ℤ

def ev {F : Type*} [CommRing F] (x : Fin 10 → F) : aux_sym_703 →+* F := (aeval x).toRingHom

def auxDef_1531 : aux_sym_703 := mvpolyDef_290 0 - auxDef_2734 0

def auxDef_5848 (b : Y) : aux_sym_703 := bind₁ auxDef_2734 b

def sumDef_144 (μ c : ℕ) : aux_sym_703 :=
  C (μ.factorial : ℤ) * auxDef_1531 ^ (μ + 1) +
    ∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * mvpolySumDef_5 μ (aux_sym_8266.M.auxDef_9338 i)

def polyFinsetSumDef_3 (μ T c : ℕ) : Polynomial aux_sym_703 :=
  Polynomial.C (C ((μ.factorial * T.factorial : ℕ) : ℤ)) +
    ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T,
      Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        auxDef_5848 ((D ℤ)^[j] (X (aux_sym_8266.M.auxDef_9338 i)))) * Polynomial.X ^ (j - μ - 1)

def aux_decl_932 {F : Type*} [CommRing F] (aux_sym_8204 : Polynomial aux_sym_703) (x : Fin 10 → F) (u v : F) : F :=
  ∑ n ∈ Finset.range (aux_sym_8204.natDegree + 1), ev x (aux_sym_8204.coeff n) * u ^ n * v ^ (aux_sym_8204.natDegree - n)

def auxDef_12868 (z : ℕ) (f g : aux_sym_703) : Prop :=
  ∃ A B : aux_sym_703, A.vars ⊆ aux_sym_5967 z ∧ B.vars ⊆ aux_sym_5967 z ∧ A * f + B * g ≠ 0 ∧
    (A * f + B * g).vars ⊆ aux_sym_5967 (z - 1)

def polyFinsetCoeffDef_11 (lam : Fin 10 → aux_sym_703) (μ T' c : ℕ) (N aux_sym_8204 : Polynomial aux_sym_703) (α β' : aux_sym_703) :
    Polynomial aux_sym_703 :=
  Polynomial.C (C (((T' + μ).factorial ^ aux_sym_8204.natDegree : ℕ) : ℤ) * α) * N +
    Polynomial.C β' * ∑ i ∈ Finset.range (aux_sym_8204.natDegree + 1),
      Polynomial.C (aux_sym_8204.coeff (aux_sym_8204.natDegree - i) *
          C (((T' + μ).factorial ^ (aux_sym_8204.natDegree - i) : ℕ) : ℤ)) *
        (Polynomial.X * (polyFinsetSumDef_3 μ (T' + μ) c).map (bind₁ lam)) ^ i

def aevalDef_35 {F : Type*} [CommRing F] (j : Fin 10) (c : Fin 10 → ℕ) (ξ : Fin 10 → F) : Fin 10 → F :=
  fun i => aeval ξ (auxDef_696 j c i)

def auxDef_9619 (j : Fin 10) (c : Fin 10 → ℕ) (P : Fin 10 → aux_sym_703) : Fin 10 → aux_sym_703 :=
  fun i => bind₁ (aux_sym_4519 j c) (P i)

def auxDef_7708 (j : Fin 10) (c : Fin 10 → ℕ) (mu : Fin 10 → aux_sym_703) : Fin 10 → aux_sym_703 :=
  fun i => bind₁ mu (auxDef_696 j c i)

def aux_sym_6671 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → aux_sym_703), 1024 ≤ δ → auxDef_13735 x z δ ξ lam mu m →
    (∀ i, aux_sym_1060 (lam i) ≤ 2 ^ δ ∧ aux_sym_1060 (mu i) ≤ 2 ^ δ) →
    (∀ j : Fin 10, z ≤ j.val → aux_sym_1060 (m j) ≤ 2 ^ δ) →
    ∀ (aux_sym_7167 aux_sym_4350 : Fin 10) (c1 c2 : Fin 10 → ℕ), aux_sym_7167.val < z → aux_sym_4350.val < z →
      (∀ i, c1 i ≤ δ ^ 14 + 1) → (∀ i, c2 i ≤ δ ^ 62 + 1) →
      auxDef_13735 x z δ (aevalDef_35 aux_sym_7167 c1 ξ) (auxDef_9619 aux_sym_7167 c1 lam) (auxDef_7708 aux_sym_7167 c1 mu) (auxDef_9619 aux_sym_7167 c1 m) ∧
      auxDef_13735 x z δ (aevalDef_35 aux_sym_4350 c2 (aevalDef_35 aux_sym_7167 c1 ξ)) (auxDef_9619 aux_sym_4350 c2 (auxDef_9619 aux_sym_7167 c1 lam))
        (auxDef_7708 aux_sym_4350 c2 (auxDef_7708 aux_sym_7167 c1 mu)) (auxDef_9619 aux_sym_4350 c2 (auxDef_9619 aux_sym_7167 c1 m))

def numberFieldMvpolyPolyDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → aux_sym_703),
    1024 ≤ δ → auxDef_13735 (auxDef_2825 y q) z δ ξ lam mu m →
    ∀ (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (η : Fin 10 → aux_sym_9700), mvpolyAevalDef_89 z δ ξ m η →
      ∃ N : Polynomial aux_sym_703, N.coeff 0 ≠ 0 ∧ N.natDegree ≤ auxDef_13698 δ ∧
        (∀ i, (N.coeff i).vars ⊆ aux_sym_5967 z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
          aux_sym_1060 (N.coeff i) ≤ 2 ^ (δ ^ 312)) ∧
        (N.map (ev η)).eval (mvpolyDef_114 lam η) = 0

def numberFieldPolyFinrankDef_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ξ : Fin 10 → F) (t : F) (N : Polynomial aux_sym_703) (n0 : ℤ), n0 ≠ 0 → N.coeff 0 = C n0 →
    (∀ w ∈ S, (∀ i, w.valuation F (ξ i) ≤ 1) ∧ Core.numberFieldDef_19 w t < 1 ∧
      Core.numberFieldDef_19 w ((N.map (ev ξ)).eval t) ≤ Core.numberFieldDef_19 w t) →
    ∑ w ∈ S, Real.log (Core.numberFieldDef_19 w t)⁻¹ / (Module.finrank ℚ F : ℝ) ≤ Real.log |(n0 : ℝ)|

def derivationMvpolyAevalDef_5 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (m : Fin 10 → aux_sym_703)
    (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (η : Fin 10 → aux_sym_9700), mvpolyAevalDef_89 z δ ξ m η →
    ∀ (w : Fin 10), w.val + 1 = z → ∀ (l : aux_sym_9700) (d : Fin 10 → Derivation ℚ aux_sym_9700 aux_sym_9700),
    (∀ i : Fin 10, i.val < z → AuxNs1177 z η (d i) i) → (∃ i : Fin 10, i.val < z ∧ d i l ≠ 0) →
    ∀ aux_sym_3759 : aux_sym_703, aux_sym_3759.vars ⊆ aux_sym_5967 z → 0 < aux_sym_3759.totalDegree →
      ∃ c : Fin 10 → ℕ, (∀ i, c i ≤ aux_sym_3759.totalDegree + 1) ∧ (∀ i, w ≤ i → c i = 0) ∧
        AuxNs5705 w (bind₁ (aux_sym_4519 w c) aux_sym_3759) ∧
        ∀ d' : Derivation ℚ aux_sym_9700 aux_sym_9700, AuxNs1177 z (fun i => aeval η (auxDef_696 w c i)) d' w → d' l ≠ 0

def intermediateFieldPolyFinrankDef_3 : Prop :=
  ∀ (aux_sym_10288 K : Type) [Field aux_sym_10288] [CharZero aux_sym_10288] [Field K] [Algebra aux_sym_10288 K] (σ : K),
    Transcendental aux_sym_10288 σ → FiniteDimensional (IntermediateField.adjoin aux_sym_10288 {σ}) K →
    ∀ (N : Polynomial aux_sym_10288) (ρ aux_sym_2809 : ℕ), N ≠ 0 → N.natDegree ≤ aux_sym_2809 →
      Module.finrank (IntermediateField.adjoin aux_sym_10288 {σ}) K ≤ ρ →
      ∀ (ι : Type) [Fintype ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K),
        Function.Injective nu → (∀ j, algHomDef_258 (κ := aux_sym_10288) σ (nu j) (pi j)) →
        (∀ j, 0 < nu j (Polynomial.aeval σ N)) → Fintype.card ι ≤ aux_sym_2809 * ρ

def finsetCardAevalDef : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι]
    (nu : ι → AddValuation K (WithTop ℤ)), (∀ j (r : ℕ), r ≠ 0 → nu j (r : K) = 0) →
    ∀ (x : Fin 10 → K) (μ : ℕ), aeval x auxDef_1531 ≠ 0 →
      (∀ j, 0 < nu j (aeval x auxDef_1531) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu j (aeval x (mvpolySumDef_5 μ i)) ≤ ((μ : ℤ) : WithTop ℤ)) →
      ∃ c : ℕ, c ≤ 3 * Fintype.card ι ∧ aeval x (sumDef_144 μ c) ≠ 0 ∧ ∀ j,
        nu j (aeval x (sumDef_144 μ c)) = min (nu j (aeval x auxDef_1531 ^ (μ + 1)))
            (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu j (aeval x (mvpolySumDef_5 μ i))) ∧
          nu j (aeval x (sumDef_144 μ c)) ≤ nu j (aeval x auxDef_1531 ^ μ)

def aux_sym_8729 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (lam m : Fin 10 → aux_sym_703),
    1024 ≤ δ → ∀ (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (η : Fin 10 → aux_sym_9700), mvpolyAevalDef_89 z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ aux_sym_3759 : aux_sym_703, AuxNs5705 w aux_sym_3759 → aux_sym_3759.totalDegree ≤ δ ^ 14 →
    mvpolyDef_114 lam η ≠ 0 →
    (∀ (nu : AddValuation aux_sym_9700 (WithTop ℤ)) (π : aux_sym_9700), algHomDef_258 (κ := intermediateFieldDef_78 z η) (η w) nu π →
      0 < nu (mvpolyDef_114 lam η) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (mvpolySumDef_5 (auxDef_7947 δ) i)) / ((auxDef_7947 δ).factorial : aux_sym_9700)) ≤
          (((auxDef_7947 δ : ℕ) : ℤ) : WithTop ℤ)) →
    ∃ c : ℕ, c ≤ 3 * δ ^ 24 ∧ aeval η (bind₁ lam (sumDef_144 (auxDef_7947 δ) c)) ≠ 0 ∧
      ∀ (nu : AddValuation aux_sym_9700 (WithTop ℤ)) (π : aux_sym_9700), algHomDef_258 (κ := intermediateFieldDef_78 z η) (η w) nu π →
        0 < nu (aeval η aux_sym_3759) →
          nu (aeval η (bind₁ lam (sumDef_144 (auxDef_7947 δ) c))) = min (nu (mvpolyDef_114 lam η ^ (auxDef_7947 δ + 1)))
              (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu (aeval η (bind₁ lam (mvpolySumDef_5 (auxDef_7947 δ) i)))) ∧
            nu (aeval η (bind₁ lam (sumDef_144 (auxDef_7947 δ) c))) ≤ nu (mvpolyDef_114 lam η ^ auxDef_7947 δ)

def aux_sym_5471 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → aux_sym_703), 1024 ≤ δ → auxDef_13735 (auxDef_2825 y q) z δ ξ lam mu m →
    ∀ (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (η : Fin 10 → aux_sym_9700), mvpolyAevalDef_89 z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ aux_sym_3759 : aux_sym_703, AuxNs5705 w aux_sym_3759 → aux_sym_3759.totalDegree ≤ δ ^ 14 →
    ∀ c : ℕ, c ≤ 3 * δ ^ 24 → mvpolyDef_114 lam η ≠ 0 → aeval η (bind₁ lam (sumDef_144 (auxDef_7947 δ) c)) ≠ 0 →
    (∀ (nu : AddValuation aux_sym_9700 (WithTop ℤ)) (π : aux_sym_9700), algHomDef_258 (κ := intermediateFieldDef_78 z η) (η w) nu π →
      0 < nu (aeval η aux_sym_3759) →
        nu (aeval η (bind₁ lam (sumDef_144 (auxDef_7947 δ) c))) ≤ nu (mvpolyDef_114 lam η ^ auxDef_7947 δ)) →
    ∃ aux_sym_8204 : Polynomial aux_sym_703,
      (∀ n, (aux_sym_8204.coeff n).vars ⊆ aux_sym_5967 z) ∧ (∀ n ≤ aux_sym_8204.natDegree, (aux_sym_8204.coeff n).totalDegree + n ≤ δ ^ 43) ∧
      ∑ n ∈ Finset.range (aux_sym_8204.natDegree + 1), aux_sym_1060 (aux_sym_8204.coeff n) ≤ 2 ^ (δ ^ 892) ∧
      aux_decl_932 aux_sym_8204 η (mvpolyDef_114 lam η ^ auxDef_7947 δ) (aeval η (bind₁ lam (sumDef_144 (auxDef_7947 δ) c))) = 0 ∧
      auxDef_12868 z aux_sym_3759 aux_sym_8204.leadingCoeff

def aux_sym_5185 : Prop :=
  ∀ (z δ : ℕ) (w : Fin 10), w.val + 1 = z → 1024 ≤ δ →
    ∀ aux_sym_3759 aux_sym_3389 : aux_sym_703, AuxNs5705 w aux_sym_3759 → aux_sym_3759.totalDegree ≤ δ ^ 14 →
    aux_sym_1060 aux_sym_3759 ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) →
    aux_sym_3389.vars ⊆ aux_sym_5967 z → aux_sym_3389.totalDegree ≤ δ ^ 43 → aux_sym_1060 aux_sym_3389 ≤ 2 ^ (δ ^ 892) → auxDef_12868 z aux_sym_3759 aux_sym_3389 →
      ∃ α β' : aux_sym_703, α.vars ⊆ aux_sym_5967 z ∧ β'.vars ⊆ aux_sym_5967 z ∧ α * aux_sym_3759 + β' * aux_sym_3389 ≠ 0 ∧
        (α * aux_sym_3759 + β' * aux_sym_3389).vars ⊆ aux_sym_5967 (z - 1) ∧
        α.totalDegree ≤ δ ^ 62 ∧ β'.totalDegree ≤ δ ^ 62 ∧
        (α * aux_sym_3759 + β' * aux_sym_3389).totalDegree ≤ δ ^ 62 ∧
        aux_sym_1060 α ≤ 2 ^ (δ ^ 1530) ∧ aux_sym_1060 β' ≤ 2 ^ (δ ^ 1530) ∧
        aux_sym_1060 (α * aux_sym_3759 + β' * aux_sym_3389) ≤ 2 ^ (δ ^ 1530)

def numberFieldAevalEvalDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (μ T' c : ℕ), 1 ≤ T' → q 0 - y 0 ≠ 0 → Core.AuxNs272 w y q (T' + μ) →
      Core.numberFieldDef_19 w (((T' + μ).factorial : F) * aeval (auxDef_2825 y q) (sumDef_144 μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (polyFinsetSumDef_3 μ (T' + μ) c).eval₂ (ev (auxDef_2825 y q)) (q 0 - y 0)) ≤
        Core.numberFieldDef_19 w (q 0 - y 0) ^ T'

def numberFieldPolyAevalDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (ξ : Fin 10 → F) (lam : Fin 10 → aux_sym_703), (∀ i, aeval ξ (lam i) = auxDef_2825 y q i) →
    (∀ i, w.valuation F (ξ i) ≤ 1) →
    ∀ (μ T' c : ℕ) (N aux_sym_8204 : Polynomial aux_sym_703) (α β' : aux_sym_703), q 0 - y 0 ≠ 0 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      aux_decl_932 aux_sym_8204 ξ ((q 0 - y 0) ^ μ) (aeval (auxDef_2825 y q) (sumDef_144 μ c)) = 0 →
      Core.numberFieldDef_19 w (((T' + μ).factorial : F) * aeval (auxDef_2825 y q) (sumDef_144 μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (polyFinsetSumDef_3 μ (T' + μ) c).eval₂ (ev (auxDef_2825 y q)) (q 0 - y 0)) ≤
        Core.numberFieldDef_19 w (q 0 - y 0) ^ T' →
      Core.numberFieldDef_19 w (((polyFinsetCoeffDef_11 lam μ T' c N aux_sym_8204 α β').map (ev ξ)).eval (q 0 - y 0)) ≤
        Core.numberFieldDef_19 w (q 0 - y 0) ^ T'

def numberFieldMvpolyPolyDef_18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ K : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → aux_sym_703), 1024 ≤ K → K ≤ δ → auxDef_13735 (auxDef_2825 y q) z δ ξ lam mu m →
    ∀ w : Fin 10, w.val + 1 = z → ∀ c1 : Fin 10 → ℕ, (∀ i, c1 i ≤ δ ^ 14 + 1) →
    ∀ (c : ℕ) (N aux_sym_8204 : Polynomial aux_sym_703) (α β' : aux_sym_703), c ≤ 3 * δ ^ 24 →
      AuxNs5705 w (N.coeff 0) → N.natDegree ≤ auxDef_13698 δ →
      (∀ i, (N.coeff i).vars ⊆ aux_sym_5967 z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
        aux_sym_1060 (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) →
      (∀ n, (aux_sym_8204.coeff n).vars ⊆ aux_sym_5967 z) → (∀ n ≤ aux_sym_8204.natDegree, (aux_sym_8204.coeff n).totalDegree + n ≤ δ ^ 43) →
      ∑ n ∈ Finset.range (aux_sym_8204.natDegree + 1), aux_sym_1060 (aux_sym_8204.coeff n) ≤ 2 ^ (δ ^ 892) →
      α.vars ⊆ aux_sym_5967 z → β'.vars ⊆ aux_sym_5967 z → α.totalDegree ≤ δ ^ 62 → β'.totalDegree ≤ δ ^ 62 →
      aux_sym_1060 α ≤ 2 ^ (δ ^ 1530) → aux_sym_1060 β' ≤ 2 ^ (δ ^ 1530) →
      (α * N.coeff 0 + β' * aux_sym_8204.leadingCoeff).vars ⊆ aux_sym_5967 (z - 1) →
      0 < (α * N.coeff 0 + β' * aux_sym_8204.leadingCoeff).totalDegree →
      (α * N.coeff 0 + β' * aux_sym_8204.leadingCoeff).totalDegree ≤ δ ^ 62 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      ∃ T' aux_sym_1531 : ℕ, 1 ≤ aux_sym_1531 ∧ T' = K * aux_sym_1531 ∧ T' ≤ δ ^ 673 ∧
        ∃ aux_sym_4831 : aux_sym_703, aux_sym_4831 ≠ 0 ∧ aux_sym_4831.vars ⊆ aux_sym_5967 z ∧ aux_sym_4831.totalDegree ≤ aux_sym_1531 ∧
          AuxStruct232 (bind₁ (auxDef_696 w c1) aux_sym_4831) (aux_sym_318 δ) ∧
          ∀ p : HeightOneSpectrum (𝓞 F), (∀ i, p.valuation F (ξ i) ≤ 1) →
            Core.numberFieldDef_19 p (((polyFinsetCoeffDef_11 lam (auxDef_7947 δ) T' c N aux_sym_8204 α β').map (ev ξ)).eval (q 0 - y 0)) ≤
              Core.numberFieldDef_19 p (q 0 - y 0) ^ T' →
            Core.numberFieldDef_19 p (aeval ξ aux_sym_4831) ≤ Core.numberFieldDef_19 p (q 0 - y 0) ^ T'

def numberFieldMvpolyFinrankDef_69 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (ξ : Fin 10 → F) (δ : ℕ)
    (lam mu : Fin 10 → aux_sym_703), mvpolyDef_206 δ lam mu → (∀ i, aeval ξ (lam i) = auxDef_2825 y q i) →
    ∀ (K aux_sym_1531 T' : ℕ) (aux_sym_4831 : aux_sym_703) (S : Finset (HeightOneSpectrum (𝓞 F))),
      1 ≤ K → K ≤ δ → 1 ≤ aux_sym_1531 → T' = K * aux_sym_1531 → aux_sym_4831.totalDegree ≤ aux_sym_1531 → AuxStruct232 aux_sym_4831 (aux_sym_318 δ) →
      aeval ξ aux_sym_4831 ≠ 0 → (∀ w ∈ S, Core.numberFieldDef_19 w (aeval ξ aux_sym_4831) ≤ Core.numberFieldDef_19 w (q 0 - y 0) ^ T') →
      ∑ w ∈ S, Real.log (Core.numberFieldDef_19 w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
        Height.logHeight (Core.aux_sym_3542 y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
          2 * (aux_sym_318 δ : ℝ)

def aux_sym_6276 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), aux_sym_8606 y → aux_sym_8606 q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K → ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → aux_sym_703),
      K ≤ δ → δ ≤ K ^ (50000 ^ 10) → auxDef_13735 (auxDef_2825 y q) z δ ξ lam mu m → AuxNs4317 z δ ξ →
      (∀ i, aux_sym_1060 (lam i) ≤ 2 ^ δ ∧ aux_sym_1060 (mu i) ≤ 2 ^ δ) →
      (∀ j : Fin 10, z ≤ j.val → aux_sym_1060 (m j) ≤ 2 ^ δ) →
        aux_decl_372 (y 0) ≤ (Core.aux_sym_2850 K : ℝ) ∨ Core.AuxNs3273 y (Core.aux_sym_2850 K) ∨
          ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ Core.aux_sym_2850 K, Core.AuxNs272 w y q T) →
            ∑ w ∈ S, Real.log (Core.numberFieldDef_19 w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
              Height.logHeight (Core.aux_sym_3542 y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
                (Core.aux_sym_2850 K : ℝ)

theorem aux_lem_32530 (h2 : AuxNs119) (h5 : aux_sym_6276) : Core.Core := by
  intro F _ _ y q hy hq ht K hK
  obtain ⟨z, δ, h_step_42362, h_step_44582, ξ, lam, mu, m, hS, hG, hm, hlm⟩ := h2 F (auxDef_2825 y q) K hK
  exact h5 F y q hy hq ht K hK z δ ξ lam mu m h_step_42362 h_step_44582 hS hG hlm hm

end

end aux_sym_8266.X
