module
public import Proofs.WittSubspace.AbelianHeightsSystemWittSubspace858

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField Height Module SharpForm

section Data

variable {𝒞 : Cone} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L']

def Cone.wittPolyDef (𝒞 : Cone) (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') : 𝒞.θ ⊕ 𝒞.η → L' :=
  Sum.elim (fun a => algebraMap L L' (s * t a)) fun j => algebraMap L L' s ^ 𝒞.wt j * y j

def IsPolySumEqPred {K : Type} [Field K] {m : ℕ} (θ : K) (n : ℤ) (N : Fin m → ℤ) (α : K) : Prop :=
  α = ∑ k, ((N k : K) / n) * θ ^ (k : ℕ)

def polySumDef_2 (m : ℕ) (n : ℤ) (N : Fin m → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ m + ∑ k : Fin m, Polynomial.C ((N k : ℚ) / n) * Polynomial.X ^ (k : ℕ)

variable (𝒞 L L') in
structure CoreArithmeticNs3828 where
  val_fld_3814 : L'
  mvpolyPolyDef_720 : L
  s : L
  G : L'
  A : 𝒞.Φ → L'

namespace CoreArithmeticNs3828

variable (D : CoreArithmeticNs3828 𝒞 L L')

def core_arithmetic_nonempty_lem (t : 𝒞.θ → L) (y : 𝒞.η → L') : 𝒞.θ ⊕ 𝒞.η → L' := 𝒞.wittPolyDef D.s t y

def omega (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) : L' := aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f) / D.G

def IsSumNeZeroPred2 (g : ℕ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  IntermediateField.adjoin ℚ {D.val_fld_3814} = ⊤ ∧ IntermediateField.adjoin ℚ {D.mvpolyPolyDef_720} = ⊤ ∧ D.s ≠ 0 ∧
    D.G ≠ 0 ∧ ∑ f, D.A f * aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f) ^ g = D.G ^ g

def IsExpNormExistsPred14 (C : ℝ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∀ φ : L' →+* ℂ, ‖φ D.val_fld_3814‖ ≤ Real.exp C) ∧
  (∀ φ ψ : L' →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ D.val_fld_3814 - ψ D.val_fld_3814‖) ∧
  (∀ φ : L →+* ℂ, ‖φ D.mvpolyPolyDef_720‖ ≤ Real.exp C) ∧
  (∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ D.mvpolyPolyDef_720 - ψ D.mvpolyPolyDef_720‖) ∧
  (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-C) ≤ ‖φ (D.core_arithmetic_nonempty_lem t y (Sum.inl a))‖) ∧
    ∀ v, ‖φ (D.core_arithmetic_nonempty_lem t y v)‖ ≤ Real.exp C) ∧
  (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-C) ≤ ‖φ (D.omega t y f)‖) ∧
    ∀ f, ‖φ (D.omega t y f)‖ ≤ Real.exp C) ∧
  ∀ (φ : L' →+* ℂ) f, ‖φ (D.A f)‖ ≤ Real.exp C

def IsPrimeSpectrumIdealValLePred (q : ℕ) (α : L') : Prop :=
  ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → w.valuation L' α ≤ 1

def IsPrimeSpectrumIdealValExistsPred {ι : Type} (q : ℕ) (v : ι → L') : Prop :=
  ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
    (∀ i, w.valuation L' (v i) ≤ 1) ∧ ∃ i, w.valuation L' (v i) = 1

def IsPadicValSubmoduleExistsPred (S : Finset ℕ) (c₀ : ℕ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∃ θ : 𝓞 L, D.mvpolyPolyDef_720 = θ ∧ ∀ q ∈ S, padicValNat q
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) ∧
  (∃ θ : 𝓞 L', D.val_fld_3814 = θ ∧ ∀ q ∈ S, padicValNat q
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) ∧
  ∀ q ∈ S, IsPrimeSpectrumIdealValExistsPred q (fun a => D.core_arithmetic_nonempty_lem t y (Sum.inl a)) ∧
    (∀ j, IsPrimeSpectrumIdealValLePred q (D.core_arithmetic_nonempty_lem t y (Sum.inr j))) ∧ (∀ f, IsPrimeSpectrumIdealValLePred q (D.A f)) ∧
    IsPrimeSpectrumIdealValExistsPred q (D.omega t y)

def IsPolyPrimeSpectrumIdealMemPred (S : Finset ℕ) (n : ℤ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ∈ S) ∧
  ∀ q : ℕ, q.Prime → q ∉ S →
    (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' (algebraMap L L' (Polynomial.aeval D.mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ D.mvpolyPolyDef_720)))) = 1 ∧
      w.valuation L' D.G = 1) ∧
    IsPrimeSpectrumIdealValExistsPred q (fun a => D.core_arithmetic_nonempty_lem t y (Sum.inl a)) ∧
    (∀ j, IsPrimeSpectrumIdealValLePred q (D.core_arithmetic_nonempty_lem t y (Sum.inr j))) ∧
    IsPrimeSpectrumIdealValExistsPred q (fun f => aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f))

variable (d₀ d' : ℕ)

def ArtinGaloisNs138 (c : Bool) (t : 𝒞.θ → L) (y : 𝒞.η → L') (ζ : SharpForm 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ (den c) ∧
  minpoly ℚ D.val_fld_3814 = polySumDef_2 d' (ζ (den c)) (fun k => ζ (wittSubspaceDef_634 c k)) ∧
  minpoly ℚ D.mvpolyPolyDef_720 = polySumDef_2 d₀ (ζ (den c)) (fun k => ζ (coeffFinrankDef c k)) ∧
  IsPolySumEqPred D.val_fld_3814 (ζ (den c)) (fun k => ζ (wittSubspaceDef_216 c k)) (algebraMap L L' D.mvpolyPolyDef_720) ∧
  (∀ a, IsPolySumEqPred D.mvpolyPolyDef_720 (ζ (den c)) (fun k => ζ (wittSubspaceDef_644 c a k)) (D.s * t a)) ∧
  (∀ j, IsPolySumEqPred D.val_fld_3814 (ζ (den c)) (fun k => ζ (wittSubspaceDef_802 c j k)) (D.core_arithmetic_nonempty_lem t y (Sum.inr j))) ∧
  IsPolySumEqPred D.val_fld_3814 (ζ (den c)) (fun k => ζ (wittSubspaceDef_796 c k)) D.G ∧
  ∀ f, IsPolySumEqPred D.val_fld_3814 (ζ (den c)) (fun k => ζ (wittSubspaceDef_792 c f k)) (D.A f)

end CoreArithmeticNs3828

variable (d₀ d' : ℕ)

def IsAbelianHeightsLtPred6 (D IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L') (ζ : SharpForm 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ wittSubspaceDef_268 ∧ IsPolySumEqPred D.val_fld_3814 (ζ wittSubspaceDef_268) (fun k => ζ (wittSubspaceDef_54 k)) IsMvpolyPolyExistsPred176.val_fld_3814 ∧
    IsPolySumEqPred IsMvpolyPolyExistsPred176.val_fld_3814 (ζ wittSubspaceDef_268) (fun k => ζ (wittSubspaceDef_724 k)) D.val_fld_3814 ∧
    IsPolySumEqPred D.mvpolyPolyDef_720 (ζ wittSubspaceDef_268) (fun k => ζ (wittSubspaceDef_814 k)) (IsMvpolyPolyExistsPred176.s / D.s)

def CoreArithmeticNs3828.polyDerivDef (D : CoreArithmeticNs3828 𝒞 L L') (g a : ℕ) : ℚ :=
  Algebra.norm ℚ (algebraMap L L' (Polynomial.aeval D.mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ D.mvpolyPolyDef_720))) * D.G) ^
    (g * a)

def abelianHeightsDef_436 (D IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L') (n convexMeasureDef_254 : ℤ) (g e a a' : ℕ) : ℚ :=
  (n : ℚ) ^ a' * D.polyDerivDef g a *
      Algebra.norm ℚ (algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s)) ^ (-(mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)).toNat /
    ((convexMeasureDef_254 : ℚ) ^ a' * IsMvpolyPolyExistsPred176.polyDerivDef g a *
      Algebra.norm ℚ (algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s)) ^ (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat)

def padicValProdDef (S : Finset ℕ) (A : ℤ) : ℕ := ∏ q ∈ S, q ^ padicValInt q A

def IsCoprimeLePred2 (X : ℚ) (S : Finset ℕ) (ζ : SharpForm 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ (norm_iff_lem 1) ∧ IsCoprime (ζ (norm_iff_lem 0)) (ζ (norm_iff_lem 1)) ∧
    ((ζ (norm_iff_lem 0) : ℚ) / ζ (norm_iff_lem 1)) = X ∧ ζ (norm_iff_lem 2) = padicValProdDef S (ζ (norm_iff_lem 0)) ∧
    ζ (norm_iff_lem 0) = ζ (norm_iff_lem 2) * ζ (norm_iff_lem 3) ∧
    ζ (norm_iff_lem 4) * ζ (norm_iff_lem 1) + ζ (norm_iff_lem 5) * ζ (norm_iff_lem 2) = 1 ∧
    0 ≤ ζ (norm_iff_lem 4) ∧ ζ (norm_iff_lem 4) < ζ (norm_iff_lem 2)

end Data

open CoreArithmeticNs3828

def logHeightFinrankDef_4 {L ι : Type} [Field L] [NumberField L] [Finite ι] (t : ι → L) : ℝ :=
  logHeight t / finrank ℚ L

def Cone.IsAbelianHeightsPropPred26 (𝒞 : Cone) (d : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A) {L L' : Type} [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    Prop :=
  finrank ℚ L' ≤ d ∧ IntermediateField.adjoin L (Set.range y) = ⊤ ∧
    (∀ G ∈ 𝒞.I, aeval (𝒞.abelianHeightsDef_86 t y) G = 0) ∧ aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.Δ α) ≠ 0 ∧
    t a₀ ≠ 0 ∧ (∃ f, aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f) ≠ 0) ∧
    Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * (logHeightFinrankDef_4 t + 1)

def IsLogHeightFinrankExistsPred30 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L'), 𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y →
      ∃ D : CoreArithmeticNs3828 𝒞 L L', D.IsSumNeZeroPred2 g t y ∧ D.IsExpNormExistsPred14 C t y ∧
        logHeight ![(1 : L'), D.val_fld_3814] / finrank ℚ L' ≤ C * (logHeightFinrankDef_4 t + 1) ∧
        logHeight ![(1 : L), D.mvpolyPolyDef_720] / finrank ℚ L ≤ C * (logHeightFinrankDef_4 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), D.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤ C * (logHeightFinrankDef_4 t + 1)) ∧
        logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C * (logHeightFinrankDef_4 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C * (logHeightFinrankDef_4 t + 1)

def IsLogHeightFinrankExistsPred32 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : CoreArithmeticNs3828 𝒞 L L'), 𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y →
      D.IsSumNeZeroPred2 g t y → D.IsExpNormExistsPred14 C₀ t y →
      logHeight ![(1 : L'), D.val_fld_3814] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L), D.mvpolyPolyDef_720] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      (∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1)) →
      ∃ ζ : SharpForm 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, D.ArtinGaloisNs138 _ _ true t y ζ ∧
        Real.log (ζ (den true)) ≤ C * (logHeightFinrankDef_4 t + 1) ∧
        ∀ l, absDef_4 true l → |(ζ l : ℝ)| ≤ ζ (den true) * Real.exp C

def IsLogHeightFinrankExistsPred18 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : CoreArithmeticNs3828 𝒞 L L') (n : ℤ), 𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y →
      D.IsSumNeZeroPred2 g t y → D.IsExpNormExistsPred14 C₀ t y →
      logHeight ![(1 : L'), D.val_fld_3814] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L), D.mvpolyPolyDef_720] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      0 < n → Real.log n ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ D.IsPolyPrimeSpectrumIdealMemPred S n t y ∧
        ∑ q ∈ S, Real.log q ≤ C * (logHeightFinrankDef_4 t + 1)

def IsLogHeightFinrankExistsPred24 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ (c₀ : ℕ) (C : ℝ), 0 < c₀ ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : CoreArithmeticNs3828 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y → D.IsSumNeZeroPred2 g t y → D.IsExpNormExistsPred14 C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.IsPolyPrimeSpectrumIdealMemPred S n t y → ∑ q ∈ S, Real.log q ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      ∃ IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L', IsMvpolyPolyExistsPred176.IsSumNeZeroPred2 g t y ∧ IsMvpolyPolyExistsPred176.IsPadicValSubmoduleExistsPred S c₀ t y ∧
        logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.val_fld_3814] / finrank ℚ L' ≤ C * (logHeightFinrankDef_4 t + 1) ∧
        logHeight ![(1 : L), IsMvpolyPolyExistsPred176.mvpolyPolyDef_720] / finrank ℚ L ≤ C * (logHeightFinrankDef_4 t + 1) ∧
        logHeight ![(1 : L), IsMvpolyPolyExistsPred176.s / D.s] / finrank ℚ L ≤ C * (logHeightFinrankDef_4 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤ C * (logHeightFinrankDef_4 t + 1)) ∧
        logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.G] / finrank ℚ L' ≤ C * (logHeightFinrankDef_4 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.A f] / finrank ℚ L' ≤ C * (logHeightFinrankDef_4 t + 1)

def IsLogHeightFinrankPrimeExistsPred : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L') (S : Finset ℕ),
      (∀ q ∈ S, q.Prime) →
      𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y → IsMvpolyPolyExistsPred176.IsSumNeZeroPred2 g t y → IsMvpolyPolyExistsPred176.IsPadicValSubmoduleExistsPred S c₀ t y →
      logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.val_fld_3814] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L), IsMvpolyPolyExistsPred176.mvpolyPolyDef_720] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      (∀ v, logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.core_arithmetic_nonempty_lem t y v] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1)) →
      logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      (∀ f, logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.A f] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1)) →
      ∃ ζ : SharpForm 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, IsMvpolyPolyExistsPred176.ArtinGaloisNs138 _ _ false t y ζ ∧
        (∀ q ∈ S, padicValInt q (ζ (den false)) ≤ padicValNat q c₀) ∧
        Real.log (ζ (den false)) ≤ C * (logHeightFinrankDef_4 t + 1) ∧
        ∀ l, absDef_4 false l → Arithmetic2.artinGaloisDef (ζ l) ≤ C * (logHeightFinrankDef_4 t + 1)

def IsLogHeightFinrankExistsPred20 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L'), 𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y →
      D.IsSumNeZeroPred2 g t y → IsMvpolyPolyExistsPred176.IsSumNeZeroPred2 g t y →
      logHeight ![(1 : L'), D.val_fld_3814] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.val_fld_3814] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L), D.mvpolyPolyDef_720] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L), IsMvpolyPolyExistsPred176.s / D.s] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      ∃ ζ : SharpForm 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, IsAbelianHeightsLtPred6 _ _ D IsMvpolyPolyExistsPred176 ζ ∧
        ∀ l : wittSubspaceDef_770 (finrank ℚ L) (finrank ℚ L'), Arithmetic2.artinGaloisDef (ζ (Sum.inr (Sum.inl l))) ≤
          C * (logHeightFinrankDef_4 t + 1)

def IsLogHeightPrimeExistsPred : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' : ℕ) (X : ℚ) (S : Finset ℕ), X ≠ 0 → (∀ q ∈ S, q.Prime) →
    ∃ ζ : Fin 6 → ℤ, ∀ ζ' : SharpForm 𝒞 d₀ d' → ℤ, (∀ i, ζ' (norm_iff_lem i) = ζ i) →
      IsCoprimeLePred2 _ _ X S ζ' ∧ ∀ i, Arithmetic2.artinGaloisDef (ζ i) ≤ 2 * logHeight₁ X + 1

def IsPrimeExistsPred110 : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ, ∀ a a' : ℕ,
    0 < a →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L') (n convexMeasureDef_254 : ℤ) (S : Finset ℕ),
      𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y → D.IsSumNeZeroPred2 g t y → D.IsExpNormExistsPred14 C₀ t y →
      (∀ q ∈ S, q.Prime) → D.IsPolyPrimeSpectrumIdealMemPred S n t y → 0 < n →
      IsMvpolyPolyExistsPred176.IsSumNeZeroPred2 g t y → IsMvpolyPolyExistsPred176.IsPadicValSubmoduleExistsPred S c₀ t y → 0 < convexMeasureDef_254 →
      (∀ q ∈ S, padicValInt q convexMeasureDef_254 ≤ padicValNat q c₀) →
      (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
          (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / finrank ℚ L') - e * logHeightFinrankDef_4 t -
          g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * logHeightFinrankDef_4 t -
          C * (a + a' + 1) ≤
        Real.log (padicValProdDef S (abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 g e a a').num)

def IsFinrankEqPred2 : Prop :=
  ∀ (𝒞 : Cone) (g e d a a' : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A) (L L' : Type) [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (D IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L') (S : Finset ℕ) (ζ : SharpForm 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ),
    𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y → D.IsSumNeZeroPred2 g t y → IsMvpolyPolyExistsPred176.IsSumNeZeroPred2 g t y →
    D.ArtinGaloisNs138 _ _ true t y ζ → IsMvpolyPolyExistsPred176.ArtinGaloisNs138 _ _ false t y ζ → IsAbelianHeightsLtPred6 _ _ D IsMvpolyPolyExistsPred176 ζ →
    IsCoprimeLePred2 _ _ (abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 (ζ (den true)) (ζ (den false)) g e a a') S ζ →
    (∀ i, eval ζ (absDef_142 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') g e a a' i) = 0) ∧
      eval ζ (polyDerivProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) ≠ 0

def IsLogHeightFinrankExistsPred8 : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ, ∀ a a' : ℕ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L') (n convexMeasureDef_254 : ℤ),
      𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y → D.IsSumNeZeroPred2 g t y → IsMvpolyPolyExistsPred176.IsSumNeZeroPred2 g t y →
      logHeight ![(1 : L), D.mvpolyPolyDef_720] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L), IsMvpolyPolyExistsPred176.mvpolyPolyDef_720] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      logHeight ![(1 : L), IsMvpolyPolyExistsPred176.s / D.s] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      0 < n → 0 < convexMeasureDef_254 → Real.log n ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      Real.log convexMeasureDef_254 ≤ C₀ * (logHeightFinrankDef_4 t + 1) →
      abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 g e a a' ≠ 0 ∧
        logHeight₁ (abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 g e a a') ≤ C * (a + a' + 1) * (logHeightFinrankDef_4 t + 1)

def IsAbelianHeightsEqPred458 : Prop :=
  IsLogHeightFinrankExistsPred12 → IsLogHeightFinrankExistsPred30 → IsLogHeightFinrankExistsPred32 → IsLogHeightFinrankExistsPred18 →
    IsLogHeightFinrankExistsPred24 → IsLogHeightFinrankPrimeExistsPred → IsLogHeightFinrankExistsPred20 → IsLogHeightPrimeExistsPred → IsLogHeightFinrankExistsPred8 → IsPrimeExistsPred110 →
    IsFinrankEqPred2 → IsFinrankExistsPred50

def IsAbelianHeightsEqPred144 : Prop :=
  IsLogHeightDiscrFinrankExistsPred4 → IsLogHeightDiscrFinrankExistsPred2 → IsLogHeightFinrankExpExistsPred → IsExpNormExistsPred →
    IsLogHeightDiscrFinrankExistsPred24 → IsLogHeightFinrankExistsPred30

def IsAbelianHeightsEqPred942 : Prop := IsFinrankExpNormExistsPred → WittSubspaceNs512 → IsLogHeightFinrankExistsPred32

def IsAbelianHeightsEqPred972 : Prop :=
  IsLogHeightPadicValFinrankExistsPred2 → IsPrimeSpectrumLogHeightIdealExistsPred2 → IsPrimeSpectrumIdealFinrankExistsPred → IsExpNormExistsPred →
    IsLogHeightDiscrFinrankExistsPred24 → IsLogHeightFinrankExistsPred24

def IsAbelianHeightsEqPred496 : Prop := IsFinrankExpNormExistsPred → WittSubspaceNs512 → IsLogHeightFinrankPrimeExistsPred

def IsAbelianHeightsEqPred734 : Prop := WittSubspaceNs512 → IsLogHeightFinrankExistsPred20


def IsAbelianHeightsEqPred378 : Prop := WittSubspaceNs512 → IsLogHeightFinrankExistsPred18

def IsAbelianHeightsEqPred1138 : Prop := WittSubspaceNs512 → IsLogHeightFinrankExistsPred8

end Arithmetic2.AbelianHeights
