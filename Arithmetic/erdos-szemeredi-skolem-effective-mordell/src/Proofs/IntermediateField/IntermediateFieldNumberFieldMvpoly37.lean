module
public import Proofs.WittVector.WittIntermediateFieldNumberField5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField Height Module AuxNs1303

section Data

variable {𝒞 : Cone} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L']

def Cone.aux_sym_4097 (𝒞 : Cone) (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') : 𝒞.θ ⊕ 𝒞.η → L' :=
  Sum.elim (fun a => algebraMap L L' (s * t a)) fun j => algebraMap L L' s ^ 𝒞.wt j * y j

def sumDef_120 {K : Type} [Field K] {m : ℕ} (θ : K) (n : ℤ) (N : Fin m → ℤ) (α : K) : Prop :=
  α = ∑ k, ((N k : K) / n) * θ ^ (k : ℕ)

def polySumDef_6 (m : ℕ) (n : ℤ) (N : Fin m → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ m + ∑ k : Fin m, Polynomial.C ((N k : ℚ) / n) * Polynomial.X ^ (k : ℕ)

variable (𝒞 L L') in
structure aux_sym_10522 where
  aux_sym_6362 : L'
  aux_sym_5344 : L
  s : L
  G : L'
  A : 𝒞.Φ → L'

namespace aux_sym_10522

variable (D : aux_sym_10522 𝒞 L L')

def aux_sym_296 (t : 𝒞.θ → L) (y : 𝒞.η → L') : 𝒞.θ ⊕ 𝒞.η → L' := 𝒞.aux_sym_4097 D.s t y

def omega (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) : L' := aeval (D.aux_sym_296 t y) (𝒞.W f) / D.G

def intermediateFieldAevalSumDef (g : ℕ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  IntermediateField.adjoin ℚ {D.aux_sym_6362} = ⊤ ∧ IntermediateField.adjoin ℚ {D.aux_sym_5344} = ⊤ ∧ D.s ≠ 0 ∧
    D.G ≠ 0 ∧ ∑ f, D.A f * aeval (D.aux_sym_296 t y) (𝒞.W f) ^ g = D.G ^ g

def ringHomComplexNormDef_10 (C : ℝ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∀ φ : L' →+* ℂ, ‖φ D.aux_sym_6362‖ ≤ Real.exp C) ∧
  (∀ φ ψ : L' →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ D.aux_sym_6362 - ψ D.aux_sym_6362‖) ∧
  (∀ φ : L →+* ℂ, ‖φ D.aux_sym_5344‖ ≤ Real.exp C) ∧
  (∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ D.aux_sym_5344 - ψ D.aux_sym_5344‖) ∧
  (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-C) ≤ ‖φ (D.aux_sym_296 t y (Sum.inl a))‖) ∧
    ∀ v, ‖φ (D.aux_sym_296 t y v)‖ ≤ Real.exp C) ∧
  (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-C) ≤ ‖φ (D.omega t y f)‖) ∧
    ∀ f, ‖φ (D.omega t y f)‖ ≤ Real.exp C) ∧
  ∀ (φ : L' →+* ℂ) f, ‖φ (D.A f)‖ ≤ Real.exp C

def auxDef_5568 (q : ℕ) (α : L') : Prop :=
  ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → w.valuation L' α ≤ 1

def auxDef_5842 {ι : Type} (q : ℕ) (v : ι → L') : Prop :=
  ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
    (∀ i, w.valuation L' (v i) ≤ 1) ∧ ∃ i, w.valuation L' (v i) = 1

def finsetDef_449 (S : Finset ℕ) (c₀ : ℕ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∃ θ : 𝓞 L, D.aux_sym_5344 = θ ∧ ∀ q ∈ S, padicValNat q
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) ∧
  (∃ θ : 𝓞 L', D.aux_sym_6362 = θ ∧ ∀ q ∈ S, padicValNat q
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) ∧
  ∀ q ∈ S, auxDef_5842 q (fun a => D.aux_sym_296 t y (Sum.inl a)) ∧
    (∀ j, auxDef_5568 q (D.aux_sym_296 t y (Sum.inr j))) ∧ (∀ f, auxDef_5568 q (D.A f)) ∧
    auxDef_5842 q (D.omega t y)

def finsetDef_191 (S : Finset ℕ) (n : ℤ) (t : 𝒞.θ → L) (y : 𝒞.η → L') : Prop :=
  (∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ∈ S) ∧
  ∀ q : ℕ, q.Prime → q ∉ S →
    (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' (algebraMap L L' (Polynomial.aeval D.aux_sym_5344 (Polynomial.derivative (minpoly ℚ D.aux_sym_5344)))) = 1 ∧
      w.valuation L' D.G = 1) ∧
    auxDef_5842 q (fun a => D.aux_sym_296 t y (Sum.inl a)) ∧
    (∀ j, auxDef_5568 q (D.aux_sym_296 t y (Sum.inr j))) ∧
    auxDef_5842 q (fun f => aeval (D.aux_sym_296 t y) (𝒞.W f))

variable (d₀ d' : ℕ)

def AuxNs566 (c : Bool) (t : 𝒞.θ → L) (y : 𝒞.η → L') (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ (den c) ∧
  minpoly ℚ D.aux_sym_6362 = polySumDef_6 d' (ζ (den c)) (fun k => ζ (auxDef_8348 c k)) ∧
  minpoly ℚ D.aux_sym_5344 = polySumDef_6 d₀ (ζ (den c)) (fun k => ζ (auxDef_10853 c k)) ∧
  sumDef_120 D.aux_sym_6362 (ζ (den c)) (fun k => ζ (auxDef_2507 c k)) (algebraMap L L' D.aux_sym_5344) ∧
  (∀ a, sumDef_120 D.aux_sym_5344 (ζ (den c)) (fun k => ζ (auxDef_8474 c a k)) (D.s * t a)) ∧
  (∀ j, sumDef_120 D.aux_sym_6362 (ζ (den c)) (fun k => ζ (auxDef_10725 c j k)) (D.aux_sym_296 t y (Sum.inr j))) ∧
  sumDef_120 D.aux_sym_6362 (ζ (den c)) (fun k => ζ (auxDef_10509 c k)) D.G ∧
  ∀ f, sumDef_120 D.aux_sym_6362 (ζ (den c)) (fun k => ζ (auxDef_10446 c f k)) (D.A f)

end aux_sym_10522

variable (d₀ d' : ℕ)

def auxDef_1908 (D aux_sym_6401 : aux_sym_10522 𝒞 L L') (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ auxDef_3142 ∧ sumDef_120 D.aux_sym_6362 (ζ auxDef_3142) (fun k => ζ (auxDef_627 k)) aux_sym_6401.aux_sym_6362 ∧
    sumDef_120 aux_sym_6401.aux_sym_6362 (ζ auxDef_3142) (fun k => ζ (auxDef_9399 k)) D.aux_sym_6362 ∧
    sumDef_120 D.aux_sym_5344 (ζ auxDef_3142) (fun k => ζ (auxDef_10837 k)) (aux_sym_6401.s / D.s)

def aux_sym_10522.polyAlgHomNormDef_2 (D : aux_sym_10522 𝒞 L L') (g a : ℕ) : ℚ :=
  Algebra.norm ℚ (algebraMap L L' (Polynomial.aeval D.aux_sym_5344 (Polynomial.derivative (minpoly ℚ D.aux_sym_5344))) * D.G) ^
    (g * a)

def algHomNormDef (D aux_sym_6401 : aux_sym_10522 𝒞 L L') (n aux_sym_3125 : ℤ) (g e a a' : ℕ) : ℚ :=
  (n : ℚ) ^ a' * D.polyAlgHomNormDef_2 g a *
      Algebra.norm ℚ (algebraMap L L' (aux_sym_6401.s / D.s)) ^ (-(auxDef_7992 (𝒞 := 𝒞) g e a)).toNat /
    ((aux_sym_3125 : ℚ) ^ a' * aux_sym_6401.polyAlgHomNormDef_2 g a *
      Algebra.norm ℚ (algebraMap L L' (aux_sym_6401.s / D.s)) ^ (auxDef_7992 (𝒞 := 𝒞) g e a).toNat)

def finsetProdDef_21 (S : Finset ℕ) (A : ℤ) : ℕ := ∏ q ∈ S, q ^ padicValInt q A

def finsetDef_112 (X : ℚ) (S : Finset ℕ) (ζ : AuxNs1303 𝒞 d₀ d' → ℤ) : Prop :=
  0 < ζ (aux_sym_195 1) ∧ IsCoprime (ζ (aux_sym_195 0)) (ζ (aux_sym_195 1)) ∧
    ((ζ (aux_sym_195 0) : ℚ) / ζ (aux_sym_195 1)) = X ∧ ζ (aux_sym_195 2) = finsetProdDef_21 S (ζ (aux_sym_195 0)) ∧
    ζ (aux_sym_195 0) = ζ (aux_sym_195 2) * ζ (aux_sym_195 3) ∧
    ζ (aux_sym_195 4) * ζ (aux_sym_195 1) + ζ (aux_sym_195 5) * ζ (aux_sym_195 2) = 1 ∧
    0 ≤ ζ (aux_sym_195 4) ∧ ζ (aux_sym_195 4) < ζ (aux_sym_195 2)

end Data

open aux_sym_10522

def numberFieldFinrankDef_40 {L ι : Type} [Field L] [NumberField L] [Finite ι] (t : ι → L) : ℝ :=
  logHeight t / finrank ℚ L

def Cone.intermediateFieldNumberFieldFinrankDef_53 (𝒞 : Cone) (d : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A) {L L' : Type} [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    Prop :=
  finrank ℚ L' ≤ d ∧ IntermediateField.adjoin L (Set.range y) = ⊤ ∧
    (∀ G ∈ 𝒞.I, aeval (𝒞.aux_sym_1161 t y) G = 0) ∧ aeval (𝒞.aux_sym_1161 t y) (𝒞.Δ α) ≠ 0 ∧
    t a₀ ≠ 0 ∧ (∃ f, aeval (𝒞.aux_sym_1161 t y) (𝒞.W f) ≠ 0) ∧
    Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * (numberFieldFinrankDef_40 t + 1)

def numberFieldFinrankDef_108 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L'), 𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y →
      ∃ D : aux_sym_10522 𝒞 L L', D.intermediateFieldAevalSumDef g t y ∧ D.ringHomComplexNormDef_10 C t y ∧
        logHeight ![(1 : L'), D.aux_sym_6362] / finrank ℚ L' ≤ C * (numberFieldFinrankDef_40 t + 1) ∧
        logHeight ![(1 : L), D.aux_sym_5344] / finrank ℚ L ≤ C * (numberFieldFinrankDef_40 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), D.aux_sym_296 t y v] / finrank ℚ L' ≤ C * (numberFieldFinrankDef_40 t + 1)) ∧
        logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C * (numberFieldFinrankDef_40 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C * (numberFieldFinrankDef_40 t + 1)

def numberFieldFinrankExpDef_9 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : aux_sym_10522 𝒞 L L'), 𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y →
      D.intermediateFieldAevalSumDef g t y → D.ringHomComplexNormDef_10 C₀ t y →
      logHeight ![(1 : L'), D.aux_sym_6362] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L), D.aux_sym_5344] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.aux_sym_296 t y v] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      (∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1)) →
      ∃ ζ : AuxNs1303 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, D.AuxNs566 _ _ true t y ζ ∧
        Real.log (ζ (den true)) ≤ C * (numberFieldFinrankDef_40 t + 1) ∧
        ∀ l, aux_sym_107 true l → |(ζ l : ℝ)| ≤ ζ (den true) * Real.exp C

def numberFieldFinrankPrimeDef_9 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : aux_sym_10522 𝒞 L L') (n : ℤ), 𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y →
      D.intermediateFieldAevalSumDef g t y → D.ringHomComplexNormDef_10 C₀ t y →
      logHeight ![(1 : L'), D.aux_sym_6362] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L), D.aux_sym_5344] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.aux_sym_296 t y v] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      0 < n → Real.log n ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ D.finsetDef_191 S n t y ∧
        ∑ q ∈ S, Real.log q ≤ C * (numberFieldFinrankDef_40 t + 1)

def numberFieldFinrankPrimeDef_10 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ (c₀ : ℕ) (C : ℝ), 0 < c₀ ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : aux_sym_10522 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y → D.intermediateFieldAevalSumDef g t y → D.ringHomComplexNormDef_10 C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.aux_sym_296 t y v] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.finsetDef_191 S n t y → ∑ q ∈ S, Real.log q ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      ∃ aux_sym_6401 : aux_sym_10522 𝒞 L L', aux_sym_6401.intermediateFieldAevalSumDef g t y ∧ aux_sym_6401.finsetDef_449 S c₀ t y ∧
        logHeight ![(1 : L'), aux_sym_6401.aux_sym_6362] / finrank ℚ L' ≤ C * (numberFieldFinrankDef_40 t + 1) ∧
        logHeight ![(1 : L), aux_sym_6401.aux_sym_5344] / finrank ℚ L ≤ C * (numberFieldFinrankDef_40 t + 1) ∧
        logHeight ![(1 : L), aux_sym_6401.s / D.s] / finrank ℚ L ≤ C * (numberFieldFinrankDef_40 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), aux_sym_6401.aux_sym_296 t y v] / finrank ℚ L' ≤ C * (numberFieldFinrankDef_40 t + 1)) ∧
        logHeight ![(1 : L'), aux_sym_6401.G] / finrank ℚ L' ≤ C * (numberFieldFinrankDef_40 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), aux_sym_6401.A f] / finrank ℚ L' ≤ C * (numberFieldFinrankDef_40 t + 1)

def numberFieldFinrankPrimeDef_3 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (aux_sym_6401 : aux_sym_10522 𝒞 L L') (S : Finset ℕ),
      (∀ q ∈ S, q.Prime) →
      𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y → aux_sym_6401.intermediateFieldAevalSumDef g t y → aux_sym_6401.finsetDef_449 S c₀ t y →
      logHeight ![(1 : L'), aux_sym_6401.aux_sym_6362] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L), aux_sym_6401.aux_sym_5344] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      (∀ v, logHeight ![(1 : L'), aux_sym_6401.aux_sym_296 t y v] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1)) →
      logHeight ![(1 : L'), aux_sym_6401.G] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      (∀ f, logHeight ![(1 : L'), aux_sym_6401.A f] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1)) →
      ∃ ζ : AuxNs1303 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, aux_sym_6401.AuxNs566 _ _ false t y ζ ∧
        (∀ q ∈ S, padicValInt q (ζ (den false)) ≤ padicValNat q c₀) ∧
        Real.log (ζ (den false)) ≤ C * (numberFieldFinrankDef_40 t + 1) ∧
        ∀ l, aux_sym_107 false l → aux_sym_5167.aux_sym_17 (ζ l) ≤ C * (numberFieldFinrankDef_40 t + 1)

def numberFieldFinrankDef_72 : Prop :=
  ∀ (𝒞 : Cone) (g d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D aux_sym_6401 : aux_sym_10522 𝒞 L L'), 𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y →
      D.intermediateFieldAevalSumDef g t y → aux_sym_6401.intermediateFieldAevalSumDef g t y →
      logHeight ![(1 : L'), D.aux_sym_6362] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L'), aux_sym_6401.aux_sym_6362] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L), D.aux_sym_5344] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L), aux_sym_6401.s / D.s] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      ∃ ζ : AuxNs1303 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, auxDef_1908 _ _ D aux_sym_6401 ζ ∧
        ∀ l : auxDef_10097 (finrank ℚ L) (finrank ℚ L'), aux_sym_5167.aux_sym_17 (ζ (Sum.inr (Sum.inl l))) ≤
          C * (numberFieldFinrankDef_40 t + 1)

def primeFinsetDef_2 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' : ℕ) (X : ℚ) (S : Finset ℕ), X ≠ 0 → (∀ q ∈ S, q.Prime) →
    ∃ ζ : Fin 6 → ℤ, ∀ ζ' : AuxNs1303 𝒞 d₀ d' → ℤ, (∀ i, ζ' (aux_sym_195 i) = ζ i) →
      finsetDef_112 _ _ X S ζ' ∧ ∀ i, aux_sym_5167.aux_sym_17 (ζ i) ≤ 2 * logHeight₁ X + 1

def numberFieldFinrankPrimeDef_7 : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ, ∀ a a' : ℕ,
    0 < a →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D aux_sym_6401 : aux_sym_10522 𝒞 L L') (n aux_sym_3125 : ℤ) (S : Finset ℕ),
      𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y → D.intermediateFieldAevalSumDef g t y → D.ringHomComplexNormDef_10 C₀ t y →
      (∀ q ∈ S, q.Prime) → D.finsetDef_191 S n t y → 0 < n →
      aux_sym_6401.intermediateFieldAevalSumDef g t y → aux_sym_6401.finsetDef_449 S c₀ t y → 0 < aux_sym_3125 →
      (∀ q ∈ S, padicValInt q aux_sym_3125 ≤ padicValNat q c₀) →
      (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
          (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / finrank ℚ L') - e * numberFieldFinrankDef_40 t -
          g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * numberFieldFinrankDef_40 t -
          C * (a + a' + 1) ≤
        Real.log (finsetProdDef_21 S (algHomNormDef D aux_sym_6401 n aux_sym_3125 g e a a').num)

def numberFieldFinrankFinsetDef_4 : Prop :=
  ∀ (𝒞 : Cone) (g e d a a' : ℕ) (K : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A) (L L' : Type) [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (D aux_sym_6401 : aux_sym_10522 𝒞 L L') (S : Finset ℕ) (ζ : AuxNs1303 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ),
    𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y → D.intermediateFieldAevalSumDef g t y → aux_sym_6401.intermediateFieldAevalSumDef g t y →
    D.AuxNs566 _ _ true t y ζ → aux_sym_6401.AuxNs566 _ _ false t y ζ → auxDef_1908 _ _ D aux_sym_6401 ζ →
    finsetDef_112 _ _ (algHomNormDef D aux_sym_6401 (ζ (den true)) (ζ (den false)) g e a a') S ζ →
    (∀ i, eval ζ (auxDef_3151 (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') g e a a' i) = 0) ∧
      eval ζ (polyAevalProdDef (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) ≠ 0

def numberFieldFinrankLogDef_35 : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ, ∀ a a' : ℕ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D aux_sym_6401 : aux_sym_10522 𝒞 L L') (n aux_sym_3125 : ℤ),
      𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y → D.intermediateFieldAevalSumDef g t y → aux_sym_6401.intermediateFieldAevalSumDef g t y →
      logHeight ![(1 : L), D.aux_sym_5344] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L), aux_sym_6401.aux_sym_5344] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L'), aux_sym_6401.G] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L), aux_sym_6401.s / D.s] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      0 < n → 0 < aux_sym_3125 → Real.log n ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      Real.log aux_sym_3125 ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      algHomNormDef D aux_sym_6401 n aux_sym_3125 g e a a' ≠ 0 ∧
        logHeight₁ (algHomNormDef D aux_sym_6401 n aux_sym_3125 g e a a') ≤ C * (a + a' + 1) * (numberFieldFinrankDef_40 t + 1)

def auxDef_5381 : Prop :=
  numberFieldFinrankAevalDef_2 → numberFieldFinrankDef_108 → numberFieldFinrankExpDef_9 → numberFieldFinrankPrimeDef_9 →
    numberFieldFinrankPrimeDef_10 → numberFieldFinrankPrimeDef_3 → numberFieldFinrankDef_72 → primeFinsetDef_2 → numberFieldFinrankLogDef_35 → numberFieldFinrankPrimeDef_7 →
    numberFieldFinrankFinsetDef_4 → intermediateFieldNumberFieldFinrankDef_13

def auxDef_1740 : Prop :=
  intermediateFieldNumberFieldFinrankDef_4 → numberFieldFinrankRingHomDef_2 → numberFieldFinrankRingHomDef_31 → numberFieldRingHomAlgHomDef_5 →
    intermediateFieldNumberFieldFinrankDef_37 → numberFieldFinrankDef_108

def auxDef_11490 : Prop := intermediateFieldNumberFieldFinrankDef_26 → AuxNs3106 → numberFieldFinrankExpDef_9

def auxDef_11802 : Prop :=
  intermediateFieldNumberFieldFinrankDef_43 → numberFieldFinrankLogDef_90 → numberFieldFinrankLogDef_98 → numberFieldRingHomAlgHomDef_5 →
    intermediateFieldNumberFieldFinrankDef_37 → numberFieldFinrankPrimeDef_10

def auxDef_5701 : Prop := intermediateFieldNumberFieldFinrankDef_26 → AuxNs3106 → numberFieldFinrankPrimeDef_3

def auxDef_8767 : Prop := AuxNs3106 → numberFieldFinrankDef_72


def auxDef_4655 : Prop := AuxNs3106 → numberFieldFinrankPrimeDef_9

def auxDef_13593 : Prop := AuxNs3106 → numberFieldFinrankLogDef_35

end aux_sym_5167.aux_sym_6953
