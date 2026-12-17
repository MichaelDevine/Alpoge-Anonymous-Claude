import Proofs.MvPolynomial.MvpolyComplexDerivNeZero

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

def aux_decl_119 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) (c : AuxStruct22 R) : AuxStruct22 P :=
  fun l => ∑ i, c i * MvPolynomial.eval y (σ i l)

structure Pair (N n : ℕ) extends Cone N n where
  R : ℕ
  P : ℕ
  s : ℕ
  e : ℕ
  k : ℕ
  field : Fin R → Fin N → MvPolynomial (Fin N) ℂ
  value : Fin R → Fin P → MvPolynomial (Fin N) ℂ
  euler : Fin P → MvPolynomial (Fin N) ℂ
  aux_sym_5934 : Fin s → MvPolynomial (Fin N) ℂ
  degrees : (∀ i l, (field i l).IsHomogeneous e) ∧ (∀ i a, (value i a).IsHomogeneous (e + k)) ∧
    ∀ a, (euler a).IsHomogeneous (k + 1)
  aux_sym_10934 : ∀ i l, ∃ A : Fin s → MvPolynomial (Fin N) ℂ, ∀ y ∈ toCone.aux_sym_8060,
    MvPolynomial.eval y (∑ j, field i j * MvPolynomial.pderiv j (aux_sym_5934 l)) = MvPolynomial.eval y (∑ l', A l' * aux_sym_5934 l')
  fibre : ∀ y ∈ toCone.aux_sym_8060, (∀ c, toCone.AuxNs410 y (aux_decl_119 field y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (value i a)).rank = n + 1 ∧
    (∀ c, aux_decl_119 value y c = 0 → aux_decl_119 field y c = 0) ∧
    (∃ c, aux_decl_119 field y c = y ∧ aux_decl_119 value y c = fun a => MvPolynomial.eval y (euler a)) ∧
    ((∀ V, toCone.AuxNs410 y V → ∃ c, aux_decl_119 field y c = V) ↔ ∃ l, MvPolynomial.eval y (aux_sym_5934 l) ≠ 0)

namespace Pair
variable (C : Pair N n)

def aux_decl_300 : Set (AuxStruct22 N) := {y ∈ C.aux_sym_8060 | ∃ l, MvPolynomial.eval y (C.aux_sym_5934 l) ≠ 0}

def aux_sym_77 (y : AuxStruct22 N) (c : Fin n → AuxStruct22 C.R) : Fin (n + 1) → AuxStruct22 C.P :=
  Fin.cons (fun a => MvPolynomial.eval y (C.euler a)) fun j => aux_decl_119 C.value y (c j)

def AuxNs146 (y : AuxStruct22 N) (c : Fin n → AuxStruct22 C.R) : Prop := y ∈ C.aux_sym_8060 ∧ LinearIndependent ℂ (C.aux_sym_77 y c)

def aux_sym_1459 (δ : ℝ) (φ : AuxStruct22 N → ℝ) (y : AuxStruct22 N) (c : Fin n → AuxStruct22 C.R) : ℝ :=
  (1 + δ) * Real.log (aux_decl_156 (C.aux_sym_77 y c)) - ((n + 1) * (C.k + 1) - δ) * Real.log (aux_sym_1914 y) + φ y

def AuxNs4021 (K : AuxStruct22 N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.aux_sym_8060 ∧
  (∀ y ∈ C.aux_sym_8060, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ a : ℂ, a ≠ 0 → K y = (‖a‖ ^ 2 : ℝ) • K (a • y)) ∧
  ∀ (X : ℂ → AuxStruct22 N) (c : ℂ → Fin n → AuxStruct22 C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.AuxNs146 (X t) (c t)) →
      aux_sym_3547 (fun t => Real.log (aux_decl_156 (C.aux_sym_77 (X t) (c t)))) z 1 = aux_sym_1413 (Matrix.of (K (X z))) (deriv X z)

def AuxNs2932 (X : ℂ → AuxStruct22 N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.aux_decl_300

def derivDef (x : AuxStruct22 N) (D : ℝ) : Prop := ∀ X, C.AuxNs2932 X → X 0 = x → aux_decl_566 x (deriv X 0) ≤ D

def AuxNs337 (δ : ℝ) (x : AuxStruct22 N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → AuxStruct22 N) (c : ℂ → Fin n → AuxStruct22 C.R),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ c (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs146 (X z) (c z)) →
    C.aux_sym_1459 δ 0 x (c 0) - A ≤ Real.circleAverage (fun z => C.aux_sym_1459 δ 0 (X z) (c z)) 0 1

def complexDistDef_11 (T : ℝ) (X : ℂ → AuxStruct22 N) (c : ℂ → Fin n → AuxStruct22 C.R) (L : ℂ → Fin (n + 1) → AuxStruct22 C.P) : Prop :=
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_sym_8060 ∧ ∀ a b, L z a ⬝ᵥ C.aux_sym_77 (X z) (c z) b = if a = b then 1 else 0) ∧
    integralComplexDerivDef_12 T X ∧ integralComplexDerivDef_12 T c ∧ integralComplexDerivDef_12 T L

def AuxNs3938 (x : AuxStruct22 N) (A : ℝ) : Prop := ∀ c : Fin n → AuxStruct22 C.R, aux_decl_156 (C.aux_sym_77 x c) ≤
  Real.exp A * aux_sym_1914 x ^ ((n + 1) * C.k) * aux_decl_156 (Fin.cons x fun j => aux_decl_119 C.field x (c j) : Fin (n + 1) → AuxStruct22 N)

end Pair

structure aux_sym_1527 (N n : ℕ) extends Pair N n where
  aux_sym_3533 : AuxStruct22 N → Fin N → Fin N → ℂ
  aux_sym_2840 : toPair.AuxNs4021 aux_sym_3533

namespace aux_sym_1527
variable (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ)

def aux_sym_198 (y V : AuxStruct22 N) : ℝ :=
  (1 + δ) * aux_sym_1413 (Matrix.of (C.aux_sym_3533 y)) V - ((n + 1) * (C.k + 1) - δ) * aux_decl_566 y V + aux_sym_3547 φ y V

def auxDef_2433 (y : AuxStruct22 N) : Prop := ∃ c, C.AuxNs146 y c ∧ ∑ j, C.aux_sym_198 δ φ y (aux_decl_119 C.field y (c j)) < n ∧
  Real.exp (-φ y) * aux_sym_1914 y ^ ((n + 1) * (C.k + 1)) < aux_decl_156 (C.aux_sym_77 y c)

def auxDef_8313 : Prop := auxDef_262 φ ∧ ∀ y ∈ C.aux_sym_8060, C.auxDef_2433 δ φ y

def auxDef_780 (y : AuxStruct22 N) : ℝ := sInf {a | ∃ ψ, C.auxDef_8313 δ ψ ∧ ψ y = a}

def integralComplexDerivDef_2 (X : ℂ → AuxStruct22 N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.aux_sym_198 δ φ (X z) (deriv X z)

def aux_sym_5421 (ε : ℝ) (X : ℂ → AuxStruct22 N) : ℝ := aux_decl_566 (X 0) (deriv X 0) - C.integralComplexDerivDef_2 δ φ X - ε * aux_sym_1195 X

def AuxNs331 (x : AuxStruct22 N) (X : ℂ → AuxStruct22 N) : Prop := C.toPair.AuxNs2932 X ∧ (∃ a : ℂ, X 0 = a • x) ∧
  IntegrableOn (fun z => aux_sym_1914 (deriv X z) / aux_sym_1914 (X z)) (ball 0 1)

def complexDef_7 (ε : ℝ) (x : AuxStruct22 N) (X : ℂ → AuxStruct22 N) : Prop :=
  C.AuxNs331 x X ∧ ∀ Y, C.AuxNs331 x Y → C.aux_sym_5421 δ φ ε Y ≤ C.aux_sym_5421 δ φ ε X

def mvpolyMatrixComplexDef_14 (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) : Prop := ∀ y ∈ C.aux_sym_8060, aux_sym_1914 y = 1 →
  (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j)).PosDef ∧ ∀ c, C.AuxNs146 y c →
    (∀ ξ : AuxStruct22 C.P, (ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.euler a)) = 0 → aux_sym_1914 (fun j => ξ ⬝ᵥ aux_decl_119 C.value y (c j)) =
      aux_sym_1413 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j))
        fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.value i a)) →
    ∑ j, C.aux_sym_198 δ φ y (aux_decl_119 C.field y (c j)) ≤ n ∧ Real.exp (-φ y) ≤ aux_decl_156 (C.aux_sym_77 y c)

end aux_sym_1527

def auxDef_3803 : Prop := ∀ (N n : ℕ) (C : Pair N n), ∀ y ∈ C.aux_sym_8060, (∃ c, C.AuxNs146 y c) ∧
  (∀ c, C.AuxNs146 y c → (∀ b, ∃ (a₀ : ℂ) (a : Fin n → ℂ), aux_decl_119 C.value y b = a₀ • C.aux_sym_77 y c 0 +
      ∑ j, a j • aux_decl_119 C.value y (c j) ∧ aux_decl_119 C.field y b = a₀ • y + ∑ j, a j • aux_decl_119 C.field y (c j)) ∧
    (y ∈ C.aux_decl_300 ↔ C.AuxNs564 y (Fin.cons y fun j => aux_decl_119 C.field y (c j)))) ∧
  (y ∈ C.aux_decl_300 → (∀ a : ℂ, a ≠ 0 → a • y ∈ C.aux_decl_300) ∧ ∃ A, ∀ᶠ x in 𝓝[C.aux_sym_8060] y, C.AuxNs3938 x A) ∧
  ∀ (χ : AuxStruct22 n → AuxStruct22 N) (t₀ : AuxStruct22 n), AnalyticAt ℂ χ t₀ → χ t₀ = y → y ∈ C.aux_decl_300 →
    (∀ᶠ t in 𝓝 t₀, C.AuxNs564 (χ t) (complexDerivDef_41 χ t)) → ∃ c : AuxStruct22 n → Fin n → AuxStruct22 C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.AuxNs146 (χ t) (c t) ∧ ∀ j, aux_decl_119 C.field (χ t) (c t j) = fderiv ℂ χ t (aux_decl_1015 j)

def AuxNs4333 : Prop := ∀ (N n : ℕ) (C : Pair N n), ∃ K, C.AuxNs4021 K

def aux_decl_748 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ), auxDef_262 φ →
  (∃ H : AuxStruct22 N → Fin N → Fin N → ℂ, ContinuousOn H C.aux_sym_8060 ∧ ∀ y ∈ C.aux_sym_8060, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.aux_sym_198 δ φ y V = aux_sym_1413 (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.aux_sym_8060, |φ y| ≤ b ∧ ∀ V, |C.aux_sym_198 δ φ y V| ≤ b * aux_decl_566 y V ∧ |aux_sym_3547 φ y V| ≤ b * aux_decl_566 y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.aux_sym_198 δ φ (c • y) (c • V + a • y) = C.aux_sym_198 δ φ y V) ∧
  (∀ (X : ℂ → AuxStruct22 N) (c : ℂ → Fin n → AuxStruct22 C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.AuxNs146 (X t) (c t)) → ContDiffAt ℝ 2 (fun t => C.aux_sym_1459 δ φ (X t) (c t)) z ∧
      aux_sym_3547 (fun t => C.aux_sym_1459 δ φ (X t) (c t)) z 1 = C.aux_sym_198 δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → AuxStruct22 N) (c : ℂ → Fin n → AuxStruct22 C.R), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ c (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs146 (X z) (c z)) → C.integralComplexDerivDef_2 δ φ X =
      Real.circleAverage (fun z => C.aux_sym_1459 δ φ (X z) (c z)) 0 1 - C.aux_sym_1459 δ φ (X 0) (c 0)

def integralComplexDerivDef : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ), auxDef_262 φ → ∃ b, ∀ x X,
  C.AuxNs331 x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.AuxNs331 x (fun z => X (r * z)) ∧
    aux_sym_1195 (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, aux_sym_1914 (deriv X z) / aux_sym_1914 (X z) ∧
    |C.integralComplexDerivDef_2 δ φ X - C.integralComplexDerivDef_2 δ φ fun z => X (r * z)| ≤ b * aux_sym_1195 X * (-Real.log r)

def complexDistDef_28 : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℂ → AuxStruct22 N), AuxNs627 X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_sym_8060) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ c L, C.complexDistDef_11 T (fun z => X (r * z)) c L

def auxDef_13867 : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℕ → ℂ → AuxStruct22 N) (Y : ℂ → AuxStruct22 N), (∀ i, C.AuxNs2932 (X i)) →
  TendstoLocallyUniformlyOn X Y atTop (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0) → Y 0 ∈ C.aux_decl_300 → C.AuxNs2932 Y

def auxDef_12613 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (x : AuxStruct22 N) (D : ℝ), auxDef_262 φ →
  x ∈ C.aux_decl_300 → C.toPair.derivDef x D → C.toPair.AuxNs337 δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.complexDef_7 δ φ ε x X ∧
    ε * (1 + aux_sym_1195 X) ≤ η ∧ C.integralComplexDerivDef_2 δ φ X ≤ D

def AuxNs315 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (x : AuxStruct22 N) (ε : ℝ) (X : ℂ → AuxStruct22 N),
  auxDef_262 φ → 0 < ε → C.complexDef_7 δ φ ε x X →
    ∃ Y, AuxNs627 Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.aux_sym_8060

def AuxNs2077 : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ T', ∀ X c L (η : ℂ → ℂ) B M B' M', C.complexDistDef_11 T X c L →
  AnalyticOnNhd ℂ η (closedBall 0 1) → C.auxDef_5547 T X B M → C.auxDef_5547 T (fun z => exp (η z) • X z) B' M' →
    ∃ L', C.complexDistDef_11 T' (fun z => exp (η z) • X z) c L'

def AuxNs5881 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ), C.auxDef_8313 δ φ →
  ∃ h, C.mvpolyMatrixComplexDef_14 δ φ h

def integralComplexDistDef_3 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ), C.auxDef_8313 δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X c L, C.complexDistDef_11 T X c L → (∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (X z) = 1) → ∃ b : ℂ → Fin n → AuxStruct22 C.R, integralComplexDerivDef_12 T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs146 (X z) (b z)) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.aux_sym_198 δ φ (X z) (aux_decl_119 C.field (X z) (b z j)) ≤ n ∧
      ∑ j, aux_decl_566 (X z) (aux_decl_119 C.field (X z) (b z j)) ≤ A ∧ Real.exp (-φ (X z)) ≤ aux_decl_156 (C.aux_sym_77 (X z) (b z))) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, aux_sym_3547 (fun t => aux_decl_566 (X t) (t • aux_decl_119 C.field (X t) (b t j))) z 1 ≤ A * (1 + aux_sym_1195 X)

def aux_decl_37 : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ E : AuxStruct22 N × AuxStruct22 C.R → AuxStruct22 N, ∀ y, ‖y‖ ≤ T →
  E (y, 0) = y ∧ (∀ c, fderiv ℂ E (y, 0) (0, c) = aux_decl_119 C.field y c) ∧ ∀ c ∈ closedBall (0 : AuxStruct22 C.R) ρ,
    AnalyticAt ℂ E (y, c) ∧ (y ∈ C.aux_sym_8060 → E (y, c) ∈ insert 0 C.aux_sym_8060) ∧ (y ∈ C.aux_decl_300 → E (y, c) ∈ insert 0 C.aux_decl_300)

def complexDistDef_7 : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X c L (b : ℂ → AuxStruct22 C.R),
  C.complexDistDef_11 T X c L → integralComplexDerivDef_12 T b → integralComplexDerivDef_12 T' (fun z => z • aux_decl_119 C.field (X z) (b z)) ∧
    ∃ Y, C.aux_decl_738 ρ T' X (fun z => z • aux_decl_119 C.field (X z) (b z)) Y ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_decl_300 → Y t z ∈ C.aux_decl_300

def eventuallyNhdsDef_4 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (ρ T : ℝ), auxDef_262 φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X c L V Y, C.complexDistDef_11 T X c L → integralComplexDerivDef_12 T V → C.aux_decl_738 ρ T X V Y →
    CircleIntegrable (fun t => C.integralComplexDerivDef_2 δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.integralComplexDerivDef_2 δ φ (Y t)) 0 s ≤
      C.integralComplexDerivDef_2 δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.aux_sym_198 δ φ (X z) (V z)) 0 1 + η)

def auxDef_1333 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ), 0 ≤ δ → C.auxDef_8313 δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X c L B M v, C.complexDistDef_11 T X c L → C.auxDef_5547 T X B M → C.AuxNs331 x X →
    C.AuxNs3938 x v → (∀ Y, C.AuxNs331 x Y → C.aux_sym_5421 δ φ ε Y ≤ C.aux_sym_5421 δ φ ε X + θ) →
      -C.integralComplexDerivDef_2 δ φ X - A * ε * (1 + aux_sym_1195 X) - η - v ≤ φ x

def auxDef_9870 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (x : AuxStruct22 N) (D v : ℝ), 0 ≤ δ →
  C.auxDef_8313 δ φ → x ∈ C.aux_decl_300 → C.toPair.derivDef x D → C.toPair.AuxNs337 δ x → C.AuxNs3938 x v → -D - v ≤ φ x

end aux_sym_5167.AuxNs5459.AuxNs376
