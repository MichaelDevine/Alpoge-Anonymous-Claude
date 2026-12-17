import Proofs.Measure.MeasureIntegrableIntegral18
import Proofs.Measure.MeasureMvpolyPoly4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459

def complexEventuallyNhdsDef_28 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ), 0 < n → (∃ c : ℝ, C.auxDef_8313 δ fun _ => c) ∧
  (∀ φ, C.auxDef_8313 δ φ → ∀ᶠ δ' in 𝓝 δ, C.auxDef_8313 δ' φ) ∧
  (∀ φ, auxDef_262 φ → ∀ y ∈ C.aux_sym_8060, (∀ c : ℂ, c ≠ 0 → C.auxDef_2433 δ φ y → C.auxDef_2433 δ φ (c • y)) ∧
    ∀ V, C.AuxNs410 y V → C.aux_sym_198 δ φ y V < 0 → C.auxDef_2433 δ φ y) ∧
  ∀ φ, auxDef_262 φ → ∀ S ⊆ C.aux_sym_8060, IsCompact S → (∀ y ∈ S, C.auxDef_2433 δ φ y) → ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.aux_sym_8060 →
    ∀ ψ, φ y - η ≤ ψ y → (∀ V, C.AuxNs410 y V → aux_sym_3547 ψ y V ≤ aux_sym_3547 φ y V + η * aux_decl_566 y V) → C.auxDef_2433 δ ψ y

def derivDef_8 : Prop := ∀ (N n : ℕ) (C : Cone N n) (f : AuxStruct22 N → ℝ), auxDef_262 f → ∀ η > 0,
  ∃ g : AuxStruct22 N → ℝ, auxDef_262 g ∧ (∀ y, y ≠ 0 → |g y| ≤ η ∧ ∀ V, |aux_sym_3547 g y V| ≤ η * aux_decl_566 y V) ∧
    ∀ y ∈ C.aux_sym_8060, f y + g y = 0 → ∃ V, C.AuxNs410 y V ∧ fderiv ℝ (f + g) y V ≠ 0

def auxDef_2125 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ ψ : AuxStruct22 N → ℝ) (η : ℝ), 0 < n → 0 < η →
  C.auxDef_8313 δ φ → auxDef_262 ψ → (∀ y ∈ C.aux_sym_8060, ψ y ≤ φ y + η → C.auxDef_2433 δ ψ y) →
    ∃ χ, C.auxDef_8313 δ χ ∧ ∀ y ∈ C.aux_sym_8060, χ y ≤ φ y ∧ χ y ≤ ψ y + η

def eventuallyNhdsDef_2 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (ψ : AuxStruct22 N → ℝ) (y : AuxStruct22 N), 0 < n →
  auxDef_262 ψ → C.auxDef_2433 δ ψ y → (∀ᶠ z in 𝓝[C.aux_sym_8060] y, ∀ η > 0, ∃ φ, C.auxDef_8313 δ φ ∧ φ z < ψ z + η) →
    ∃ φ, C.auxDef_8313 δ φ ∧ φ y < ψ y

def AuxNs289 : Prop := ∀ (N n : ℕ) (χ : AuxStruct22 n → AuxStruct22 N) (t₀ : AuxStruct22 n) (ψ : AuxStruct22 n → ℝ), AnalyticAt ℂ χ t₀ →
  LinearIndependent ℂ (complexDerivDef_41 χ t₀) → (∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ ψ t) →
    ∃ φ, auxDef_262 φ ∧ ∀ᶠ t in 𝓝 t₀, φ (χ t) = ψ t

def complexEventuallyNhdsDef_23 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (U : Set (AuxStruct22 n)) (χ : AuxStruct22 n → AuxStruct22 N)
  (g : AuxStruct22 n → ℂ) (w : AuxStruct22 n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U → AnalyticOnNhd ℂ g U →
  (∀ t ∈ U, C.AuxNs564 (χ t) (complexDerivDef_41 χ t) ∧ g t ≠ 0 ∧
    w t = aux_sym_1459 δ (C.auxDef_780 δ) (χ t) (complexDerivDef_41 χ t) - (1 + δ) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.auxDef_8313 δ φ → -D ≤ φ (χ s)) →
  AuxNs4801 U w ∧ ∀ t ∈ U, ∃ r > 0, ∃ c > 0, auxDef_2736 (ball t r) c w

def NoEntireCurve2 {N : ℕ} (S : Set (AuxStruct22 N)) : Prop := ∀ f : ℂ → AuxStruct22 N, Differentiable ℂ f → (∀ z, f z ∈ S) →
  ∀ z w i j, f z i * f w j = f z j * f w i

def complexDef_118 {N : ℕ} (S : Set (AuxStruct22 N)) : Prop :=
  0 ∉ S ∧ IsClosed (insert 0 S) ∧ ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S

def AuxNs3700 : Prop := ∀ (N : ℕ) (S : Set (AuxStruct22 N)), complexDef_118 S → NoEntireCurve2 S → ∃ D, ∀ X : ℂ → AuxStruct22 N,
  DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → aux_decl_566 (X 0) (deriv X 0) ≤ D

def AuxNs2259 : Prop := ∀ (N n M e : ℕ) (C : Cone N n) (S : Set (AuxStruct22 M)) (a : Fin M → MvPolynomial (Fin N) ℂ)
  (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ), complexDef_118 S → NoEntireCurve2 S → 0 < e →
  (∀ i, (b i).IsHomogeneous e) → (∀ y ∈ C.aux_sym_8060, (fun i => MvPolynomial.eval y (a i)) ∈ insert 0 S ∧
    ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.aux_sym_8060, MvPolynomial.eval y h ≠ 0 → ∃ D, ∀ᶠ x in 𝓝 y, C.derivDef x D

def aux_sym_71 {R : Type} [CommRing R] {k N : ℕ} (l : Fin N → (Fin k → Fin N) → R) (y : Fin N → R)
    (B : Fin k → Fin N → R) : R := ∑ i, ∑ α, l i α * (y i * aux_sym_14 B α)

structure AuxNs804 {M n : ℕ} (C : Cone (M + 1) n) (Z : aux_sym_280 n) where
  e : ℕ
  num : Fin (n + 1) → Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)
  coeff : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ
  num_zero : num 0 0 = Polynomial.C (Z.aux_sym_8326 ^ e)
  frame : ∀ p ∈ Z.aux_sym_8060, C.AuxNs564 (Z.aux_sym_177 (num 0) e p) fun a => Z.aux_sym_177 (num a) e p
  aux_sym_3864 : ∀ U t, Z.auxDef_2664 U t → ∀ ξ ∈ U,
    complexDerivDef_41 (fun ζ => Z.aux_sym_177 (num 0) e (ζ, t ζ)) ξ = fun a => Z.aux_sym_177 (num a) e (ξ, t ξ)
  compare : ∃ B : ℝ, ∀ p ∈ Z.aux_sym_8060,
    aux_sym_1914 (Z.aux_sym_177 (num 0) e p) * aux_decl_156 (fun a => Z.aux_sym_177 (num a) e p) ≤
      B * (‖aux_sym_71 coeff (Z.aux_sym_177 (num 0) e p) fun a => Z.aux_sym_177 (num a) e p‖ ^ 2 * (1 + aux_sym_1914 p.1)) ∧
    ‖aux_sym_71 coeff (Z.aux_sym_177 (num 0) e p) fun a => Z.aux_sym_177 (num a) e p‖ ^ 2 * (1 + aux_sym_1914 p.1) ≤
      B * (aux_sym_1914 (Z.aux_sym_177 (num 0) e p) * aux_decl_156 fun a => Z.aux_sym_177 (num a) e p)

def AuxNs804.aux_sym_296 {M n : ℕ} {C : Cone (M + 1) n} {Z : aux_sym_280 n} (u : AuxNs804 C Z) (p : AuxStruct22 n × ℂ) :
    AuxStruct22 (M + 1) := Z.aux_sym_177 (u.num 0) u.e p

def mvpolyComplexNormDef_8 : Prop := ∀ (M n e m j : ℕ) (C : Cone (M + 1) n) (Z : aux_sym_280 n) (u : AuxNs804 C Z)
  (A B : MvPolynomial (Fin (M + 1)) ℂ) (δ c : ℝ), A.IsHomogeneous e → B.IsHomogeneous e → 0 < m →
  (j : ℝ) ≤ (1 + δ) * m → (∀ y ∈ C.aux_sym_8060, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.aux_sym_8060, y = y 0 • u.aux_sym_296 p) →
  (∀ p ∈ Z.aux_sym_8060, ‖MvPolynomial.eval (u.aux_sym_296 p) A‖ ^ 2 * aux_sym_1914 (u.aux_sym_296 p) ^ ((n + 2) * m) ≤
    c * ‖MvPolynomial.eval (u.aux_sym_296 p) B‖ ^ 2 * (1 + aux_sym_1914 p.1) ^ j) →
  ∀ p ∈ Z.aux_sym_8060, MvPolynomial.eval (u.aux_sym_296 p) (A * B) ≠ 0 → C.AuxNs337 δ (u.aux_sym_296 p)

def mvpolyComplexEventuallyDef_11 : Prop := ∀ (M n : ℕ) (C : Cone (M + 1) n) (Z : aux_sym_280 n) (u : AuxNs804 C Z) (δ : ℝ),
  0 < n → 0 ≤ δ → (∀ p ∈ Z.aux_sym_8060, ∃ D, ∀ᶠ x in 𝓝 (u.aux_sym_296 p), C.derivDef x D) →
  (∀ δ' > δ, ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.aux_sym_8060, MvPolynomial.eval p.1 h ≠ 0 →
    C.AuxNs337 δ' (u.aux_sym_296 p)) →
  ∃ (w : AuxStruct22 n × ℂ → ℝ) (A : ℝ), Z.complexDistDef_25 w ∧
    ∀ p ∈ Z.aux_sym_8060, w p ≤ A + (1 + δ) * Real.log (1 + aux_sym_1914 p.1) - (n + 2 : ℕ) * Real.log (aux_sym_1914 (u.aux_sym_296 p))

end aux_sym_5167.AuxNs5459
