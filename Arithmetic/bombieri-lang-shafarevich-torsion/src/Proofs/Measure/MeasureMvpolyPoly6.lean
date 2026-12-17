import Proofs.Measure.MeasureIntegrableIntegral24

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376

def complexEventuallyNhdsDef_28 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ), 0 < n → (∃ c : ℝ, C.auxDef_8313 δ fun _ => c) ∧
  (∀ φ, C.auxDef_8313 δ φ → ∀ᶠ δ' in 𝓝 δ, C.auxDef_8313 δ' φ) ∧
  (∀ φ, auxDef_262 φ → ∀ y ∈ C.aux_sym_8060, (∀ c : ℂ, c ≠ 0 → C.auxDef_2433 δ φ y → C.auxDef_2433 δ φ (c • y)) ∧
    (y ∉ C.aux_decl_300 → C.auxDef_2433 δ φ y) ∧ ∀ V, C.AuxNs410 y V → C.aux_sym_198 δ φ y V < 0 → C.auxDef_2433 δ φ y) ∧
  ∀ φ, auxDef_262 φ → ∀ S ⊆ C.aux_sym_8060, IsCompact S → (∀ y ∈ S, C.auxDef_2433 δ φ y) → ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.aux_sym_8060 →
    ∀ ψ, φ y - η ≤ ψ y → (∀ V, C.AuxNs410 y V → aux_sym_3547 ψ y V ≤ aux_sym_3547 φ y V + η * aux_decl_566 y V) → C.auxDef_2433 δ ψ y

def auxDef_2125 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (φ ψ : AuxStruct22 N → ℝ) (η : ℝ), 0 < n → 0 < η →
  C.auxDef_8313 δ φ → auxDef_262 ψ → (∀ y ∈ C.aux_sym_8060, ψ y ≤ φ y + η → C.auxDef_2433 δ ψ y) →
    ∃ χ, C.auxDef_8313 δ χ ∧ ∀ y ∈ C.aux_sym_8060, χ y ≤ φ y ∧ χ y ≤ ψ y + η

def eventuallyNhdsDef_2 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (ψ : AuxStruct22 N → ℝ) (y : AuxStruct22 N), 0 < n →
  auxDef_262 ψ → C.auxDef_2433 δ ψ y → (∀ᶠ z in 𝓝[C.aux_sym_8060] y, ∀ η > 0, ∃ φ, C.auxDef_8313 δ φ ∧ φ z < ψ z + η) →
    ∃ φ, C.auxDef_8313 δ φ ∧ φ y < ψ y

def complexEventuallyNhdsDef_23 : Prop := ∀ (N n : ℕ) (C : aux_sym_1527 N n) (δ : ℝ) (U : Set (AuxStruct22 n)) (χ : AuxStruct22 n → AuxStruct22 N)
  (c : AuxStruct22 n → Fin n → AuxStruct22 C.R) (g : AuxStruct22 n → ℂ) (w : AuxStruct22 n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U →
  AnalyticOnNhd ℂ c U → AnalyticOnNhd ℂ g U → (∀ t ∈ U, C.AuxNs564 (χ t) (complexDerivDef_41 χ t) ∧ C.AuxNs146 (χ t) (c t) ∧
    (∀ j, aux_decl_119 C.field (χ t) (c t j) = fderiv ℂ χ t (aux_decl_1015 j)) ∧ g t ≠ 0 ∧
    w t = C.aux_sym_1459 δ (C.auxDef_780 δ) (χ t) (c t) - (1 + δ) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.auxDef_8313 δ φ → -D ≤ φ (χ s)) →
  AuxNs4801 U w ∧ ∀ t ∈ U, ∃ r > 0, ∃ c > 0, auxDef_2736 (ball t r) c w

def AuxNs2259 : Prop := ∀ (N n M e e' : ℕ) (C : Pair N n) (S Δ : Set (AuxStruct22 M)) (a₀ : Fin M → MvPolynomial (Fin N) ℂ)
  (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ), 0 ∉ S → (∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) →
  HyperbolicModuloInternal S Δ → 0 < e → (∀ i, (b i).IsHomogeneous e) → (∀ i, (a₀ i).IsHomogeneous e') →
  (∀ y ∈ C.aux_decl_300, ∃ a : Fin M → MvPolynomial (Fin N) ℂ, (fun i => MvPolynomial.eval y (a i)) ∈ S ∧
    ∀ z ∈ C.aux_sym_8060, ∀ i j, MvPolynomial.eval z (a i * a₀ j) = MvPolynomial.eval z (a j * a₀ i)) →
  (∀ y ∈ C.aux_sym_8060, ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a₀ i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.aux_decl_300, MvPolynomial.eval y h ≠ 0 → (fun i => MvPolynomial.eval y (a₀ i)) ∉ Δ →
    ∃ D, ∀ᶠ x in 𝓝 y, C.derivDef x D

def aux_sym_71 {A : Type} [CommRing A] {r N P : ℕ} (l : Fin N → (Fin r → Fin P) → A) (y : Fin N → A)
    (B : Fin r → Fin P → A) : A := ∑ i, ∑ α, l i α * (y i * aux_sym_14 B α)

structure AuxNs804 {M n : ℕ} (C : Pair (M + 1) n) (Z : aux_sym_280 n) where
  num : Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)
  lift : Fin n → Fin C.R → Polynomial (MvPolynomial (Fin n) ℂ)
  coeff : Fin (M + 1) → (Fin (n + 1) → Fin C.P) → ℂ
  num_zero : num 0 = Polynomial.C (Z.aux_sym_8326 ^ 1)
  basis : ∀ p ∈ Z.aux_sym_8060, Z.aux_sym_177 num 1 p ∈ C.aux_decl_300 ∧ C.AuxNs146 (Z.aux_sym_177 num 1 p) fun j => Z.aux_sym_177 (lift j) 1 p
  aux_sym_3864 : ∀ U t, Z.auxDef_2664 U t → ∀ ξ ∈ U, ∀ j, fderiv ℂ (fun ζ => Z.aux_sym_177 num 1 (ζ, t ζ)) ξ (aux_decl_1015 j) =
    aux_decl_119 C.field (Z.aux_sym_177 num 1 (ξ, t ξ)) (Z.aux_sym_177 (lift j) 1 (ξ, t ξ))
  compare : ∃ B : ℝ, ∀ p ∈ Z.aux_sym_8060, ∀ W, W = C.aux_sym_77 (Z.aux_sym_177 num 1 p) (fun j => Z.aux_sym_177 (lift j) 1 p) →
    aux_sym_1914 (Z.aux_sym_177 num 1 p) * aux_decl_156 W ≤ B * (‖aux_sym_71 coeff (Z.aux_sym_177 num 1 p) W‖ ^ 2 * (1 + aux_sym_1914 p.1)) ∧
    ‖aux_sym_71 coeff (Z.aux_sym_177 num 1 p) W‖ ^ 2 * (1 + aux_sym_1914 p.1) ≤ B * (aux_sym_1914 (Z.aux_sym_177 num 1 p) * aux_decl_156 W)

def mvpolyComplexNormDef_8 : Prop := ∀ (M n e m j : ℕ) (C : Pair (M + 1) n) (Z : aux_sym_280 n) (u : AuxNs804 C Z)
  (A B : MvPolynomial (Fin (M + 1)) ℂ) (δ c : ℝ), A.IsHomogeneous e → B.IsHomogeneous e → 0 < m →
  (j : ℝ) ≤ (1 + δ) * m → (∀ y ∈ C.aux_sym_8060, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.aux_sym_8060, y = y 0 • Z.aux_sym_177 u.num 1 p) →
  (∀ p ∈ Z.aux_sym_8060, ‖MvPolynomial.eval (Z.aux_sym_177 u.num 1 p) A‖ ^ 2 * aux_sym_1914 (Z.aux_sym_177 u.num 1 p) ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
    c * ‖MvPolynomial.eval (Z.aux_sym_177 u.num 1 p) B‖ ^ 2 * (1 + aux_sym_1914 p.1) ^ j) →
  ∀ p ∈ Z.aux_sym_8060, MvPolynomial.eval (Z.aux_sym_177 u.num 1 p) (A * B) ≠ 0 → C.AuxNs337 δ (Z.aux_sym_177 u.num 1 p)

def mvpolyComplexEventuallyDef_11 : Prop := ∀ (M n : ℕ) (C : Pair (M + 1) n) (Z : aux_sym_280 n) (u : AuxNs804 C Z) (δ : ℝ),
  0 < n → 0 ≤ δ → (∀ p ∈ Z.aux_sym_8060, ∃ D, ∀ᶠ x in 𝓝 (Z.aux_sym_177 u.num 1 p), C.derivDef x D) →
  (∀ δ' > δ, ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.aux_sym_8060, MvPolynomial.eval p.1 h ≠ 0 →
    C.AuxNs337 δ' (Z.aux_sym_177 u.num 1 p)) →
  ∃ (w : AuxStruct22 n × ℂ → ℝ) (A : ℝ), Z.complexDistDef_25 w ∧ ∀ p ∈ Z.aux_sym_8060, w p ≤ A + (1 + δ) * Real.log (1 + aux_sym_1914 p.1) -
    ((n + 1) * (C.k + 1) + 1 : ℕ) * Real.log (aux_sym_1914 (Z.aux_sym_177 u.num 1 p))

end aux_sym_5167.AuxNs5459.AuxNs376
