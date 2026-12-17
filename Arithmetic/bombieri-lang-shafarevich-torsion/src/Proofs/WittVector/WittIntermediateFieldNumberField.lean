module
public import Proofs.MvPolynomial.MvpolyIdealPrime
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly45
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly37

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Height Module AuxNs1303

section h_step_27400

variable {𝒞 : Cone} {d₀ d' : ℕ}

variable (𝒞 d') in
abbrev mvpolyFinsetDef_3 (aux_sym_1281 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) :=
  Fin d' ⊕ ({G // G ∈ aux_sym_1281} × Fin d') ⊕ Fin d'

variable (𝒞 d') in
abbrev mvpolyFinsetDef_22 (aux_sym_1281 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) :=
  (Bool × mvpolyFinsetDef_3 𝒞 d' aux_sym_1281) ⊕ auxDef_2512 𝒞 d' ⊕ Fin 3

def mvpolyFinsetAevalDef_4 (aux_sym_1281 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (g : ℕ) (c : Bool) :
    mvpolyFinsetDef_3 𝒞 d' aux_sym_1281 → mvpolyDef_152 𝒞 d₀ d'
  | Sum.inl k => polyDef_49 c ((polySumDef_16 c).comp (polyDef_29 c)) k
  | Sum.inr (Sum.inl (G, k)) => polyDef_49 c (aeval (auxDef_9411 c) G.1) k
  | Sum.inr (Sum.inr k) => polyDef_49 c
      (∑ f, polyDef_56 c f * aeval (auxDef_9411 c) (𝒞.W f) ^ g - polyDef_33 c ^ g) k

def mvpolyFinsetDef_6 (aux_sym_1281 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) (g e a a' : ℕ) :
    mvpolyFinsetDef_22 𝒞 d' aux_sym_1281 → mvpolyDef_152 𝒞 d₀ d'
  | Sum.inl (c, i) => auxDef_2382 (mvpolyFinsetAevalDef_4 aux_sym_1281 g c i)
  | Sum.inr (Sum.inl i) => auxDef_2382 (polyDef_206 i)
  | Sum.inr (Sum.inr i) => auxDef_5003 g e a a' i

end h_step_27400

def mvpolyIdealPrimeDef_13 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (aux_sym_1281 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)),
    Ideal.span (aux_sym_1281 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I →
    (∀ ζ : AuxNs1303 𝒞 d₀ d' → ℤ, ζ (den true) ≠ 0 → ζ (den false) ≠ 0 → ζ auxDef_3142 ≠ 0 →
      ((∀ i, eval ζ (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
        ∀ i, eval ζ (mvpolyFinsetDef_6 (d₀ := d₀) (d' := d') aux_sym_1281 g e a a' i) = 0)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S]
      (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S),
      IsUnit ((aeval x (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      ((∀ i, aeval x (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
        ∀ i, aeval x (mvpolyFinsetDef_6 (d₀ := d₀) (d' := d') aux_sym_1281 g e a a' i) = 0)

def mvpolyFinsetCardDef_2 (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d₀ d' g e a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (aux_sym_1281 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)),
    aux_sym_1281.card ≤ N → (∀ G ∈ aux_sym_1281, G.totalDegree ≤ N ∧ ∀ m, |G.coeff m| ≤ N) →
    Fintype.card 𝒞.θ ≤ N → Fintype.card 𝒞.η ≤ N → Fintype.card 𝒞.Φ ≤ N → 𝒞.k₁ ≤ N →
    (∀ y, 𝒞.wt y ≤ N) → (∀ f, (𝒞.W f).totalDegree ≤ N ∧ ∀ m, |(𝒞.W f).coeff m| ≤ N) →
    (𝒞.Δ α).totalDegree ≤ N → (∀ m, |(𝒞.Δ α).coeff m| ≤ N) →
    d₀ ≤ N → d' ≤ N → g ≤ N → e ≤ N →
    mvpolyCardCoeffDef_2 (mvpolyFinsetDef_6 (d₀ := d₀) (d' := d') aux_sym_1281 g e a a') (F N a a') ∧
      (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α).totalDegree ≤ F N a a' ∧
      ∀ m, |(polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α).coeff m| ≤ F N a a'

def computableDef_6 : Prop :=
  ∃ F : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => F x.1 x.2.1 x.2.2) ∧
    mvpolyFinsetCardDef_2 F

def primeDef_136 (a' p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ), d₀ ≤ N → d' ≤ N → g ≤ N → e ≤ N → b ≤ N →
    ∀ (p : ℕ) [Fact p.Prime], p₀ N a < p → a * b ≤ p →
    ∀ P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth, 𝒞.wittMvpolyPrimeDef_6 p g e b P →
      ∀ c : Bool, ∃ R, wittPolyPrimeDef_19 (d₀ := d₀) (d' := d') p g a b (a' N a) a₀ c P R

def computableDef_134 : Prop :=
  ∃ a' p₀ : ℕ → ℕ → ℕ, Computable₂ a' ∧ Computable₂ p₀ ∧ primeDef_136 a' p₀

def primeCoeffAevalDef_2 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime], a * b ≤ p →
    ∀ (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth), 𝒞.wittMvpolyPrimeDef_6 p g e b P →
    ∀ R R' : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d'),
      wittPolyPrimeDef_19 p g a b a' a₀ true P R → wittPolyPrimeDef_19 p g a b a' a₀ false P R' →
      ∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S),
        (∀ i, aeval x (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_2528 p _ _ (X (aux_sym_195 1)) * R) =
          ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_2528 p _ _ (X (aux_sym_195 0)) * R')

def wittPolyPrimeDef_2 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime], a * b ≤ p →
    ∀ (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth), 𝒞.wittMvpolyPrimeDef_6 p g e b P →
    ∀ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d'), wittPolyPrimeDef_19 p g a b a' a₀ true P R →
    ∀ (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') (aux_sym_1256.aux_sym_7932 p)) (ρ : Fin d' → WittVector p (aux_sym_1256.aux_sym_7932 p)),
      (∀ i, aeval x (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
      IsUnit ((aeval x (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      (polySumDef_4 true).map (wittRingHomEvalDef x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
      (∀ σ, ∃ f, ev (aux_sym_1256.aux_sym_7932 p) _ (wittEvalDef true x (ρ σ)) (P f) ≠ 0) →
      ev (aux_sym_1256.aux_sym_7932 p) _ x R ≠ 0

def intermediateFieldNumberFieldFinrankDef_57 (a₁ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d n : ℕ), 𝒞.AuxNs597 N → 0 < g → g ≤ N → e ≤ N → d ≤ N →
    ∀ a : ℕ, a₁ n ≤ a → ∀ (d₀ d' a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A),
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
      finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.aux_sym_1161 t y) G = 0) → aeval (𝒞.aux_sym_1161 t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      (e + 1 / (n + 1 : ℝ)) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) +
          C N n a a' < g * (logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / d') →
      ∃ ζ : AuxNs1303 𝒞 d₀ d' → ℤ,
        (∀ i, eval ζ (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ∧
        eval ζ (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) ≠ 0 ∧ 0 < ζ (aux_sym_195 2) ∧
        (∀ l, aux_sym_5167.aux_sym_17 (ζ l) ≤ C N n a a' * (logHeight t / d₀ + 1)) ∧
        (∀ l, aux_sym_107 true l → aux_sym_5167.aux_sym_17 (ζ l) ≤ aux_sym_5167.aux_sym_17 (ζ (den true)) + C N n a a') ∧
        a' * aux_sym_5167.aux_sym_17 (ζ (den true)) + a * (logHeight t / d₀) / (2 * (n + 1)) ≤
          Real.log ((ζ (aux_sym_195 2) : ℤ) : ℝ)

def computableDef_65 : Prop :=
  ∃ (a₁ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable a₁ ∧
    Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ intermediateFieldNumberFieldFinrankDef_57 a₁ C

section auxDef_3511

open aux_sym_10522

def numberFieldFinrankDef_64 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AuxNs597 N → g ≤ N → d ≤ N → K ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L'), 𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y →
      ∃ D : aux_sym_10522 𝒞 L L', D.intermediateFieldAevalSumDef g t y ∧ D.ringHomComplexNormDef_10 (F N) t y ∧
        logHeight ![(1 : L'), D.aux_sym_6362] / finrank ℚ L' ≤ F N * (numberFieldFinrankDef_40 t + 1) ∧
        logHeight ![(1 : L), D.aux_sym_5344] / finrank ℚ L ≤ F N * (numberFieldFinrankDef_40 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), D.aux_sym_296 t y v] / finrank ℚ L' ≤ F N * (numberFieldFinrankDef_40 t + 1)) ∧
        logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ F N * (numberFieldFinrankDef_40 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ F N * (numberFieldFinrankDef_40 t + 1)

def numberFieldFinrankExpDef (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AuxNs597 N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : aux_sym_10522 𝒞 L L'), 𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y →
      D.intermediateFieldAevalSumDef g t y → D.ringHomComplexNormDef_10 C₀ t y →
      logHeight ![(1 : L'), D.aux_sym_6362] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L), D.aux_sym_5344] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.aux_sym_296 t y v] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      (∀ f, logHeight ![(1 : L'), D.A f] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1)) →
      ∃ ζ : AuxNs1303 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, D.AuxNs566 _ _ true t y ζ ∧
        Real.log (ζ (den true)) ≤ F N * (numberFieldFinrankDef_40 t + 1) ∧
        ∀ l, aux_sym_107 true l → |(ζ l : ℝ)| ≤ ζ (den true) * Real.exp (F N)

def numberFieldFinrankPrimeDef_12 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AuxNs597 N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : aux_sym_10522 𝒞 L L') (n : ℤ), 𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y →
      D.intermediateFieldAevalSumDef g t y → D.ringHomComplexNormDef_10 C₀ t y →
      logHeight ![(1 : L'), D.aux_sym_6362] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L), D.aux_sym_5344] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      (∀ v, logHeight ![(1 : L'), D.aux_sym_296 t y v] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1)) →
      logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      0 < n → Real.log n ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧ D.finsetDef_191 S n t y ∧
        ∑ q ∈ S, Real.log q ≤ F N * (numberFieldFinrankDef_40 t + 1)

def numberFieldFinrankPrimeDef (c₀ F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AuxNs597 N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N → 0 < c₀ N ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : aux_sym_10522 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y → D.intermediateFieldAevalSumDef g t y → D.ringHomComplexNormDef_10 C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.aux_sym_296 t y v] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.finsetDef_191 S n t y → ∑ q ∈ S, Real.log q ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      ∃ aux_sym_6401 : aux_sym_10522 𝒞 L L', aux_sym_6401.intermediateFieldAevalSumDef g t y ∧ aux_sym_6401.finsetDef_449 S (c₀ N) t y ∧
        logHeight ![(1 : L'), aux_sym_6401.aux_sym_6362] / finrank ℚ L' ≤ F N * (numberFieldFinrankDef_40 t + 1) ∧
        logHeight ![(1 : L), aux_sym_6401.aux_sym_5344] / finrank ℚ L ≤ F N * (numberFieldFinrankDef_40 t + 1) ∧
        logHeight ![(1 : L), aux_sym_6401.s / D.s] / finrank ℚ L ≤ F N * (numberFieldFinrankDef_40 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), aux_sym_6401.aux_sym_296 t y v] / finrank ℚ L' ≤ F N * (numberFieldFinrankDef_40 t + 1)) ∧
        logHeight ![(1 : L'), aux_sym_6401.G] / finrank ℚ L' ≤ F N * (numberFieldFinrankDef_40 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), aux_sym_6401.A f] / finrank ℚ L' ≤ F N * (numberFieldFinrankDef_40 t + 1)

def numberFieldFinrankPrimeDef_6 (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AuxNs597 N → g ≤ N → d ≤ N →
    K ≤ N → C₀ ≤ N →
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
        Real.log (ζ (den false)) ≤ F N c₀ * (numberFieldFinrankDef_40 t + 1) ∧
        ∀ l, aux_sym_107 false l → aux_sym_5167.aux_sym_17 (ζ l) ≤ F N c₀ * (numberFieldFinrankDef_40 t + 1)

def numberFieldFinrankDef_65 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AuxNs597 N → g ≤ N → d ≤ N → K ≤ N →
    C₀ ≤ N →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D aux_sym_6401 : aux_sym_10522 𝒞 L L'), 𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y →
      D.intermediateFieldAevalSumDef g t y → aux_sym_6401.intermediateFieldAevalSumDef g t y →
      logHeight ![(1 : L'), D.aux_sym_6362] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L'), aux_sym_6401.aux_sym_6362] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L), D.aux_sym_5344] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      logHeight ![(1 : L), aux_sym_6401.s / D.s] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      ∃ ζ : AuxNs1303 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ, auxDef_1908 _ _ D aux_sym_6401 ζ ∧
        ∀ l : auxDef_10097 (finrank ℚ L) (finrank ℚ L'), aux_sym_5167.aux_sym_17 (ζ (Sum.inr (Sum.inl l))) ≤
          F N * (numberFieldFinrankDef_40 t + 1)

def numberFieldFinrankLogDef_14 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d K C₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AuxNs597 N → g ≤ N → e ≤ N →
    d ≤ N → K ≤ N → C₀ ≤ N → ∀ a a' : ℕ,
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
        logHeight₁ (algHomNormDef D aux_sym_6401 n aux_sym_3125 g e a a') ≤ F N * (a + a' + 1) * (numberFieldFinrankDef_40 t + 1)

def numberFieldFinrankPrimeDef_4 (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N g e d K C₀ c₀ : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), 𝒞.AuxNs597 N → g ≤ N → e ≤ N →
    d ≤ N → K ≤ N → C₀ ≤ N → ∀ a a' : ℕ, 0 < a →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D aux_sym_6401 : aux_sym_10522 𝒞 L L') (n aux_sym_3125 : ℤ) (S : Finset ℕ),
      𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y → D.intermediateFieldAevalSumDef g t y → D.ringHomComplexNormDef_10 C₀ t y →
      (∀ q ∈ S, q.Prime) → D.finsetDef_191 S n t y → 0 < n →
      aux_sym_6401.intermediateFieldAevalSumDef g t y → aux_sym_6401.finsetDef_449 S c₀ t y → 0 < aux_sym_3125 →
      (∀ q ∈ S, padicValInt q aux_sym_3125 ≤ padicValNat q c₀) →
      (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
          (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / finrank ℚ L') - e * numberFieldFinrankDef_40 t -
          g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * numberFieldFinrankDef_40 t -
          F N c₀ * (a + a' + 1) ≤
        Real.log (finsetProdDef_21 S (algHomNormDef D aux_sym_6401 n aux_sym_3125 g e a a').num)

def computableDef_170 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ numberFieldFinrankDef_64 F

def computableDef_50 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ numberFieldFinrankExpDef F

def computableDef_58 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ numberFieldFinrankPrimeDef_12 F

def computableDef_156 : Prop :=
  ∃ c₀ F : ℕ → ℕ, Computable c₀ ∧ Computable F ∧ numberFieldFinrankPrimeDef c₀ F

def computableDef_164 : Prop := ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧ numberFieldFinrankPrimeDef_6 F

def computableDef_185 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ numberFieldFinrankDef_65 F

def computableDef_101 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ numberFieldFinrankLogDef_14 F

def computableDef_108 : Prop := ∃ F : ℕ → ℕ → ℕ, Computable₂ F ∧ numberFieldFinrankPrimeDef_4 F

def auxDef_2521 : Prop :=
  computableDef_42 → computableDef_161 → computableDef_51 → computableDef_95 →
    computableDef_23 → computableDef_170

def auxDef_1769 : Prop :=
  computableDef_116 → computableDef_168 → computableDef_50

def auxDef_651 : Prop := computableDef_168 → computableDef_58

def auxDef_10278 : Prop :=
  computableDef_47 → computableDef_53 → computableDef_49 → computableDef_95 →
    computableDef_23 → computableDef_156

def auxDef_13473 : Prop := computableDef_116 → computableDef_168 → computableDef_164

def auxDef_1044 : Prop := computableDef_168 → computableDef_185

def auxDef_9376 : Prop := computableDef_168 → computableDef_101

def auxDef_6231 : Prop :=
  computableDef_35 → computableDef_170 → computableDef_50 → computableDef_58 →
    computableDef_156 → computableDef_164 → computableDef_185 → primeFinsetDef_2 → computableDef_101 →
    computableDef_108 → numberFieldFinrankFinsetDef_4 → computableDef_65

end auxDef_3511

def auxDef_5574 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g e b N : ℕ) (p₀ : ℕ → ℕ), 𝒞.AuxNs597 N → 0 < g → g ≤ N → e ≤ N → b ≤ N →
    𝒞.wittMvpolyPrimeDef_17 g e b p₀ → ∀ d n : ℕ, p₀ d ≤ N →
      𝒞.AuxNs5247 g e d (1 / (n + 1 : ℝ)) fun D _ => g * D + C N d n

def computableDef_68 : Prop :=
  ∃ C : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2) ∧
    auxDef_5574 C

def auxDef_6533 : Prop :=
  computableDef_81 → mvpolyIdealPrimeDef_13 → computableDef_6 →
    wittPolyPrimeDef → computableDef_134 → primeCoeffAevalDef_2 → wittPolyPrimeDef_2 →
    wittPrimeCoeffDef_24 → computableDef_65 → auxDef_1255 → computableDef_35 →
    computableDef_68

def computableDef_88 : Prop :=
  computableDef_105 → computableDef_68 → computableDef_121 → numberFieldRingHomAlgHomDef_7 →
    ∃ (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable M₀ ∧
      Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ auxDef_11753 M₀ C

end aux_sym_5167.aux_sym_6953
