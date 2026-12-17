module
public import Proofs.NumberField.NumberFieldPlacePoly33

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def numberFieldFinrankDef_34 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ L : ℕ, 0 < L ∧
    L ≤ auxDef_661 (Module.finrank ℚ K) ∧ ∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1

def intermediateFieldNumberFieldFinrankDef_56 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrenceInternal k H a u →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (β γ : Fin k → K),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective β ∧ (∀ j, β j ≠ 0) ∧ IntermediateField.adjoin ℚ (Set.range β) = ⊤ ∧
      (∀ j, numberFieldDef_78 (β j) ≤ H) ∧ aux_sym_9179 β ≤ k * H ∧
      (∀ j, numberFieldDef_78 (γ j) ≤ auxDef_5308 k H) ∧ ∀ m, (u m : K) = ∑ j, γ j * β j ^ m

def numberFieldSumDef_19 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (k L hβ hγ : ℕ) (β γ : Fin k → K),
    Function.Injective β → (∀ j, β j ≠ 0) → 0 < L →
    (∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1) →
    (∀ j, numberFieldDef_78 (β j) ≤ hβ) → (∀ j, numberFieldDef_78 (γ j) ≤ hγ) → ∀ r : ℕ, r < L →
    ∃ (n : ℕ) (α e : Fin n → K), n ≤ k ∧ auxDef_11405 α ∧ (∀ s, e s ≠ 0) ∧
      (∀ s, numberFieldDef_78 (α s) ≤ L * hβ) ∧ (∀ s, numberFieldDef_78 (e s) ≤ k * (hγ + L * hβ + 1)) ∧
      ∀ m : ℕ, ∑ j, γ j * β j ^ (L * m + r) = ∑ s, e s * α s ^ m

def numberFieldSumDef_7 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K),
    aux_sym_9179 x ≤ ∑ j, numberFieldDef_78 (x j) ∧ aux_decl_372 x ≤ aux_sym_9179 x

def complexDef_586 : Prop :=
  ∀ (n : ℕ) (e z : Fin n → ℂ) (R : ℝ), 0 < R → (∀ m, (complexNormFinsetDef_7 e z R m).im = 0) →
    ∀ m₁, (complexNormFinsetDef_7 e z R m₁).re < 0 → ∀ M : ℕ, ∃ m, M ≤ m ∧ (complexNormFinsetDef_7 e z R m).re < 0

def auxDef_7253 : Prop := complexNormDef_2 → complexDef_586

def numberFieldFinrankRingHomDef_43 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (n h D : ℕ) (α e : Fin n → K),
    auxDef_11405 α → (∀ s, e s ≠ 0) → (∀ s, numberFieldDef_78 (α s) ≤ h) →
    (∀ s, numberFieldDef_78 (e s) ≤ h) → Real.log |(discr K : ℝ)| ≤ D →
    (∀ m, (complexSumDef_30 (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0) →
    ∀ R : ℝ, (∃ s, ‖σ (α s)‖ = R) → (∀ s, ‖σ (α s)‖ ≤ R) →
    ∀ m, finsetDef_235 A n (Module.finrank ℚ K) h D ≤ m →
      (complexNormFinsetDef_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 ∧
      ((0 < (complexSumDef_30 (fun s => σ (e s)) (fun s => σ (α s)) m).re ∧
          0 < (complexNormFinsetDef_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).re) ∨
        ((complexSumDef_30 (fun s => σ (e s)) (fun s => σ (α s)) m).re < 0 ∧
          (complexNormFinsetDef_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).re < 0))

def auxDef_12442 : Prop :=
  ∀ A : ℕ → ℕ → ℕ → ℕ → ℕ, numberFieldFinrankRingHomDef_36 → complexDef_621 → numberFieldFinrankRingHomDef_34 → numberFieldSumDef_7 →
    auxDef_4331 A → numberFieldFinrankRingHomDef_43 A

def numberFieldFinrankSubmoduleDef : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Fin n → K) (h : ℕ), (∀ j, μ j ≠ 0) →
    (∀ j, numberFieldDef_78 (μ j) ≤ h) →
    ∃ (r : ℕ) (b : Fin r → Fin n → ℤ),
      (∀ i j, |b i j| ≤ auxDef_11550 n (Module.finrank ℚ K) h) ∧
      (∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ b i j) ^ m = 1) ∧
      ∀ c : Fin n → ℤ, (∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ c j) ^ m = 1) →
        ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b)

def auxDef_7659 : Prop := numberFieldFinrankDef_32 → numberFieldPlaceFinrankDef_63 → numberFieldFinrankRingHomDef_34 → numberFieldFinrankSubmoduleDef

def numberFieldPolyMatrixDef_7 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (s m D₀ h : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ), (∀ i j, |e i j| ≤ D₀) → (∀ i, numberFieldDef_78 (c i) ≤ h) →
    ∃ A : Matrix (Fin s → Fin (2 * auxDef_7611 s D₀)) (Fin s → Fin (2 * auxDef_7611 s D₀)) (Polynomial K),
      (∀ a b, (A a b).natDegree ≤ auxDef_13713 s D₀) ∧
      (∀ a b l, numberFieldDef_78 ((A a b).coeff l) ≤ auxDef_1522 s m D₀ h) ∧
      ∀ (u : ℂ) (x : Fin s → ℂ), (∀ j, x j ≠ 0) →
        (∀ j, x j ^ (auxDef_7611 s D₀ : ℤ) - x j ^ (-(auxDef_7611 s D₀ : ℤ)) =
          -u * ∑ i, (e i j : ℂ) * σ (c i) * complexProdDef_11 x (e i)) →
        ∀ a, ∑ b, ((A a b).map σ).eval u * complexProdDef_11 x (auxDef_7119 (auxDef_7611 s D₀) b) =
          complexSumDef_74 (fun i => σ (c i)) e x * complexProdDef_11 x (auxDef_7119 (auxDef_7611 s D₀) a)

def polyMatrixComplexDef : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (Polynomial ℂ)) (y₀ : ℂ),
    (∀ ε : ℝ, 0 < ε → ∀ U : ℝ, ∃ u y : ℂ, U ≤ ‖u‖ ∧ ‖y - y₀‖ < ε ∧
      ((polyMatrixDetDef_5 A).map (Polynomial.evalRingHom y)).eval u = 0) →
    (polyMatrixDetDef_5 A).leadingCoeff.eval y₀ = 0

def numberFieldPolyMatrixDef_4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι] (T hA : ℕ)
    (A : Matrix ι ι (Polynomial K)), (∀ a b, (A a b).natDegree ≤ T) →
    (∀ a b l, numberFieldDef_78 ((A a b).coeff l) ≤ hA) →
    (∀ i l, numberFieldDef_78 (((polyMatrixDetDef_5 A).coeff i).coeff l) ≤ auxDef_6472 (Fintype.card ι) T hA) ∧
      ∀ i, ((polyMatrixDetDef_5 A).coeff i).natDegree ≤ Fintype.card ι

def numberFieldFinrankRingHomDef_17 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (s m D₀ h : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ), (∀ i j, |e i j| ≤ D₀) → (∀ i, numberFieldDef_78 (c i) ≤ h) →
    (∀ x, complexNormDef_5 x → (complexSumDef_74 (fun i => σ (c i)) e x).im = 0) →
    (∀ x, complexNormDef_5 x → 0 ≤ (complexSumDef_74 (fun i => σ (c i)) e x).re) ∨
      ∃ x, complexNormDef_5 x ∧ (complexSumDef_74 (fun i => σ (c i)) e x).re ≤
        -1 / (auxDef_1116 (Module.finrank ℚ K) s m D₀ h : ℝ)

def auxDef_2914 : Prop :=
  complexSumDef_72 → numberFieldPolyMatrixDef_7 → polyMatrixComplexDef → numberFieldPolyMatrixDef_4 → numberFieldPolyFinrankDef_42 →
    numberFieldFinrankRingHomDef_34 → numberFieldFinrankRingHomDef_17

def numberFieldFinrankRingHomDef_33 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (n h : ℕ) (α e : Fin n → K) (R : ℝ),
    (∀ s, α s ≠ 0) → (∀ s, numberFieldDef_78 (α s) ≤ h) → (∀ s, numberFieldDef_78 (e s) ≤ h) →
    (∀ m, (complexNormFinsetDef_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0) →
    (∃ m₁, (complexNormFinsetDef_7 (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) →
    ∀ N₀ : ℕ, ∃ m, N₀ ≤ m ∧ m < N₀ + auxDef_10772 n (Module.finrank ℚ K) h ∧
      (complexNormFinsetDef_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).re < 0

def auxDef_539 : Prop :=
  numberFieldFinrankDef_34 → numberFieldFinrankSubmoduleDef → submoduleComplexDef_24 → complexNormDef_4 → numberFieldFinrankRingHomDef_17 →
    numberFieldFinrankRingHomDef_34 → numberFieldFinrankRingHomDef_33

def computableDef_5 : Prop :=
  ∀ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (C : ℕ × ℕ → ℕ), Computable A → Computable C →
    Computable₂ (finsetDef_329 (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d))) ∧
      Computable₂ (finsetDef_59 (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d)))

end aux_sym_5167.AuxNs191.AuxNs380
