module
public import Proofs.Measure.MeasurableMeasureIntegral17
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly7
public import Proofs.NumberField.NumberFieldMvpolyMatrix11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Module MvPolynomial MeasureTheory

variable {g M : ℕ}

def ringHomAlgHomDef_17 {L E E' : Type} [Field L] [Field E] [Field E'] [Algebra L E']
    (φ : E →+* E') (Γ : E' ≃+* E') : Prop :=
  (∀ x, Γ (φ x) = φ x) ∧ ∀ a : L, Γ (algebraMap L E' a) ∈ Set.range (algebraMap L E')

def mvpolyMatrixRingHomDef_14 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) : Prop :=
  AuxNs1421 τ ∧ (∀ c, ‖ε c‖ = 1) ∧ RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε ∧
    (∀ P ∈ RingHom.ker ρ, aeval (fun c => auxDef_13540 hM ρ c) P = 0) ∧
    mvpolyMatrixRingHomDef_11 ρ s τ σ ε ∧ measureMvpolyMatrixDef_2 hM ρ s τ σ ε

def ringHomAlgHomDef_57 : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field E]
    [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositumInternal (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ γ : L ≃ₐ[K] L, ∃ Γ : E' ≃+* E', (∀ x, Γ (φ x) = φ x) ∧
      ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)

def galoisRingHomAlgHomDef : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositumInternal (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ e : E', (∀ Γ : E' ≃+* E', ringHomAlgHomDef_17 (L := L) φ Γ → Γ e = e) →
      e ∈ Set.range φ

def galoisRingHomAlgHomDef_2 : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositumInternal (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ e : E', e ≠ 0 →
      (∀ Γ : E' ≃+* E', ringHomAlgHomDef_17 (L := L) φ Γ → ∃ c : L,
        Γ e = algebraMap L E' c * e) →
      ∃ l : L, l ≠ 0 ∧ algebraMap L E' l * e ∈ Set.range φ

def auxDef_11801 : Prop :=
  ringHomAlgHomDef_57 → galoisRingHomAlgHomDef → galoisRingHomAlgHomDef_2

def ringHomAlgHomComplexDef_13 : Prop :=
  ∀ (g : ℕ) (L E' : Type) [Field L] [Field E'] [Algebra L E'] (γ : L ≃+* L) (Γ : E' ≃+* E'),
    (∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) →
    ∀ m : AuxNs1953 L E' g, ∃ n : AuxNs1953 L E' g,
      (∀ j, (n.coord j : E') = Γ (m.coord j)) ∧ (n.coeff : E') = Γ m.coeff ∧
      ∀ s : L →+* ℂ, n.integralRingHomAlgHomDef s = m.integralRingHomAlgHomDef (s.comp (γ : L →+* L))

def auxDef_4652 : Prop :=
  ∀ (g : ℕ) (L E : Type) [Field L] [CharZero L] [Field E] [Algebra L E] (m m' : AuxNs1953 L E g),
    m.aux_sym_198 ≠ 0 ∧ ∃ e : E, e ≠ 0 ∧ m.aux_sym_198 = e • m'.aux_sym_198

def ringHomAlgHomCoeffDef : Prop :=
  ∀ (g : ℕ) (L E' : Type) [Field L] [Field E'] [Algebra L E'] (γ : L ≃+* L) (Γ : E' ≃+* E'),
    (∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) →
    ∀ (m m' n n' : AuxNs1953 L E' g) (e : E'),
      (∀ j, (n.coord j : E') = Γ (m.coord j)) → (n.coeff : E') = Γ m.coeff →
      (∀ j, (n'.coord j : E') = Γ (m'.coord j)) → (n'.coeff : E') = Γ m'.coeff →
      m.aux_sym_198 = e • m'.aux_sym_198 → n.aux_sym_198 = Γ e • n'.aux_sym_198

def algHomDef_193 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : AuxNs1953 L K g) (c : L)
    (hc : c ≠ 0), (m.smul c hc).aux_sym_198 = algebraMap L K c • m.aux_sym_198

def ringHomAlgHomDef_5 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field E]
    [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositumInternal (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    Nonempty (AuxNs1953 L E' g) → Nonempty (AuxNs1953 K E g)

def galoisNumberFieldRingHomDef : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositumInternal (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ m m' : AuxNs1953 L E' g, m.AuxNs315 → m'.AuxNs315 →
      ∃ a : L, a ≠ 0 ∧ m.aux_sym_198 = algebraMap L E' a • m'.aux_sym_198) →
    (∀ (m m' : AuxNs1953 L E' g) (a : L), a ≠ 0 → m.aux_sym_198 = algebraMap L E' a • m'.aux_sym_198 →
      m'.AuxNs315 → m.AuxNs315) →
    (∃ m₁ : AuxNs1953 L E' g, m₁.AuxNs315) → Nonempty (AuxNs1953 K E g) →
    ∃ m : AuxNs1953 K E g, m.AuxNs315 ∧ ∃ m' : AuxNs1953 L E' g, m'.AuxNs315 ∧
      (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.integralRingHomAlgHomDef s = m.integralRingHomAlgHomDef (s.comp (algebraMap K L))

def auxDef_11140 : Prop :=
  numberFieldRingHomAlgHomDef → galoisRingHomAlgHomDef_2 → ringHomAlgHomComplexDef_13 → auxDef_4652 → ringHomAlgHomCoeffDef →
    galoisNumberFieldRingHomDef

def numberFieldFinrankRingHomDef_14 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositumInternal (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : AuxNs1953 K E g) (m' : AuxNs1953 L E' g), m.AuxNs315 → m'.AuxNs315 →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      (∀ s : L →+* ℂ, m'.integralRingHomAlgHomDef s = m.integralRingHomAlgHomDef (s.comp (algebraMap K L))) →
      m'.ringHomComplexLogDef = ((finrank K L : ℝ) : EReal) * m.ringHomComplexLogDef

def auxDef_1673 : Prop :=
  numberFieldPlaceRingHomDef_4 → numberFieldPlaceFinrankDef_7 → numberFieldFinrankRingHomDef_6 →
    numberFieldFinrankRingHomDef_14

def measureMvpolyMatrixDef_4 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g),
    mvpolyMatrixRingHomDef_14 hM ρ s τ σ ε → mvpolyAlgHomDef_13 hM m →
    ∃ (U : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ volume (matrixComplexDef_210 τ M \ U) = 0 ∧ DifferentiableOn ℂ X U ∧
      DifferentiableOn ℂ H U ∧
      (∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = mvpolyMatrixDetDef_8 hM m s τ σ ε u) ∧
      (∀ z : Fin g → ℂ,
        ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 ≤
          ∑' u : {u // u ∈ U ∩ matrixComplexDef_210 τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2) ∧
      ∀ᵐ z : Fin g → ℂ,
        ∑' u : {u // u ∈ U ∩ matrixComplexDef_210 τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 ≤
          ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

def auxDef_12349 : Prop :=
  matrixComplexDef_137 → matrixComplexDef_124 → measureMvpolyMatrixDef_4

def measureMvpolyMatrixDef : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (c : ℂ),
    mvpolyMatrixRingHomDef_14 hM ρ s τ σ ε → ρ (X (aux_sym_5276 hM)) ≠ 0 →
    (∀ᵐ z, mvpolyMatrixDetDef_8 hM m s τ σ ε z = c) →
    m.integralRingHomAlgHomDef s = (‖c‖₊ : ENNReal) ^ 2 * volume (matrixComplexDef_210 τ M)

def auxDef_5950 : Prop :=
  measurableMeasureMatrixDef_2 → measurableIntegralMatrixDef → measureMvpolyMatrixDef_4 → mvpolyAlgHomCoeffDef_5 →
    ringHomComplexCoeffDef_3 → measureMvpolyMatrixDef

def mvpolyMatrixRingHomDef_24 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
    AuxNs1421 τ → mvpolyMatrixRingHomDef_8 L i τ M F ρ →
    ∀ P ∈ RingHom.ker ρ, aeval (fun c => auxDef_13540 hM ρ c) P = 0

def auxDef_11737 : Prop :=
  matrixRingHomComplexDef_11 → matrixRingHomComplexDef_4 → mvpolyMatrixRingHomDef_24

def numberFieldMvpolyMatrixDef_5 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ s : L →+* ℂ,
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
            (ε : aux_sym_10374 g M → ℂ), mvpolyMatrixRingHomDef_14 hM ρ s τ' σ ε

def numberFieldMvpolyMatrixDef_20 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ (m m' : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (a : L),
          a ≠ 0 → m.aux_sym_198 = algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a • m'.aux_sym_198 → m'.AuxNs315 →
          m.AuxNs315

def auxDef_503 : Prop :=
  numberFieldMvpolyMatrixDef_5 → numberFieldMvpolyMatrixDef_59 → mvpolyMatrixRingHomDef_29 → numberFieldMvpolyMatrixDef_33 →
    matrixRingHomComplexDef_4 → measureMvpolyMatrixDef → numberFieldMvpolyMatrixDef_20

def numberFieldMvpolyMatrixDef_40 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m m' : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g,
          m'.AuxNs315 → m.auxDef_5676 m' → ∀ s : L →+* ℂ, m.integralRingHomAlgHomDef s = m'.integralRingHomAlgHomDef s

def auxDef_10258 : Prop :=
  numberFieldMvpolyMatrixDef_5 → numberFieldMvpolyMatrixDef_59 → mvpolyMatrixRingHomDef_29 → numberFieldMvpolyMatrixDef_33 →
    matrixRingHomComplexDef_4 → measureMvpolyMatrixDef → numberFieldMvpolyMatrixDef_40

def numberFieldMvpolyMatrixDef_43 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m m' : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g,
          m.AuxNs315 → m'.AuxNs315 →
          ∃ a : L, a ≠ 0 ∧ m.aux_sym_198 = algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a • m'.aux_sym_198

def auxDef_4742 : Prop :=
  numberFieldMvpolyMatrixDef_38 → (∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    numberFieldMvpolyMatrixDef_42 g M hM) → auxDef_10957 → normDef_21 → matrixRingHomComplexDef_14 →
    numberFieldMvpolyMatrixDef_43

def numberFieldMvpolyMatrixDef_37 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m m' : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g,
          m.AuxNs315 → m'.AuxNs315 → m.ringHomComplexLogDef = m'.ringHomComplexLogDef

def auxDef_10197 : Prop :=
  numberFieldMvpolyMatrixDef_43 → numberFieldMvpolyMatrixDef_53 → numberFieldMvpolyMatrixDef_35 → numberFieldIdealLogDef_3 → numberFieldMvpolyMatrixDef_40 →
    algHomDef_193 → numberFieldDef_51 → ringHomComplexNormDef_13 → numberFieldMvpolyMatrixDef_37

def intermediateFieldNumberFieldFinsetDef_2 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K),
    A.matrixRingHomComplexDef_12 → ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (∀ w ∉ S, A.algHomDef_122 w) → ∃ m : AuxNs1953 K A.auxDef_212 A.dim, m.AuxNs315 ∧
      ∃ h : ℝ, m.ringHomComplexLogDef = (h : EReal)

def intermediateFieldNumberFieldFinsetDef : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K),
    A.matrixRingHomComplexDef_12 → ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (∀ w ∉ S, A.algHomDef_122 w) → ∀ m m' : AuxNs1953 K A.auxDef_212 A.dim,
      m.AuxNs315 → m'.AuxNs315 → m.ringHomComplexLogDef = m'.ringHomComplexLogDef

end aux_sym_5167.aux_sym_6953
