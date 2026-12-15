module
public import Mathlib

@[expose] public section

namespace Arithmetic2.V.MatrixLinearNs2526

section Defs
variable {K : Type} [Field K] [CharZero K]

def IsPolynomialRingsMemPred (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x ∈ κ

def IsPolynomialRingsEqZeroPred8 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x = 0

noncomputable def matrixDetDef_90 {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) : K :=
  (Matrix.of fun i j => d j (u i) / u i).det

def TorusFourierNs6 (κ : IntermediateField ℚ K) {ι : Type} [DecidableEq ι] (D : ι → Derivation ℚ K K) (T : ι → K) : Prop :=
  (∀ i, IsPolynomialRingsEqZeroPred8 κ (D i)) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0
end Defs

def PolynomialRingsStruct130 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (ι : Type) [DecidableEq ι]
  (T : ι → K), IsTranscendenceBasis κ T → ∃ D : ι → Derivation ℚ K K, TorusFourierNs6 κ D T

def PolynomialRingsStruct226 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (L : Type) [Field L] [CharZero L]
  [Algebra K L] (ι : Type) (T : ι → K), IsTranscendenceBasis κ T → ∀ d : Derivation ℚ K L, (∀ x ∈ κ, d x = 0) →
  (∀ i, d (T i) = 0) → d = 0

def PolynomialRingsStruct358 : Prop := ∀ (K : Type) [Field K] [CharZero K] (v : Valuation K (WithZero (Multiplicative ℤ)))
  (R B : Subalgebra ℚ K), R ≤ B → (∀ b ∈ B, v b ≤ 1) → (∀ b ∈ B, IsIntegral R b) →
  (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) → ∀ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) →
  (∃ N, ∀ b ∈ B, v (d b) ≤ N) → ∀ q : K, q ≠ 0 → v q < 1 → d q = 0 → ∀ x : K, v (d x / x) ≤ 1

def PolynomialRingsNs292 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ A : Subalgebra κ K, A.FG → ∀ ρ : K, ¬ IsIntegral A ρ →
  ∃ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T ∧ (∀ a ∈ A, IsIntegral (Algebra.adjoin κ (Set.range T)) a) ∧
    ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ

def MvpolyPolyPrimeStruct40 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T → ∀ ρ : K,
  ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ →
  ∃ (q : MvPolynomial (Fin s) κ) (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (e : Finset K),
    Prime q ∧ 1 < v ρ ∧ v (MvPolynomial.aeval T q) < 1 ∧
    (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a) ∧
    (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧ (∀ b ∈ B, v b ≤ 1) ∧
    ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a

def PolynomialRingsStruct376 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ A : Subalgebra κ K, A.FG → ∀ ρ : K, ¬ IsIntegral A ρ →
  ∃ O : ValuationSubring K, (∀ a ∈ A, a ∈ O) ∧ ρ ∉ O ∧
    ∀ δ, IsPolynomialRingsMemPred κ δ → ∃ E, IsPolynomialRingsEqZeroPred8 κ E ∧ ∀ x : K, (δ - E) x / x ∈ O

def SubmoduleStruct4 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (c s : ℕ) (δ : Fin c → Derivation ℚ K K) (D : Fin s → Derivation ℚ K K),
  (∀ a, IsPolynomialRingsMemPred κ (δ a)) → (∀ E, IsPolynomialRingsEqZeroPred8 κ E → E ∈ Submodule.span K (Set.range D)) →
  ∀ (ξ : Fin c ⊕ Fin s → K) (B₀ : Fin s → Fin c ⊕ Fin s), matrixDetDef_90 D (ξ ∘ B₀) ≠ 0 →
  IsIntegral (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      matrixDetDef_90 D (ξ ∘ B) / matrixDetDef_90 D (ξ ∘ B₀)))
    (matrixDetDef_90 (Sum.elim δ D) ξ / matrixDetDef_90 D (ξ ∘ B₀))

def PolynomialRingsStruct286 : Prop := ∀ (K : Type) [Field K] [CharZero K] (c s : ℕ) (δ : Fin c → Derivation ℚ K K)
  (D : Fin s → Derivation ℚ K K) (ξ : Fin c ⊕ Fin s → K), matrixDetDef_90 (Sum.elim δ D) ξ ≠ 0 →
  ∃ B₀ : Fin s → Fin c ⊕ Fin s, matrixDetDef_90 D (ξ ∘ B₀) ≠ 0

def CoreArithmeticNs220 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (K₀ : Type) [Field K₀]
  [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → κ.FG → ∀ (ι : K₀ →+* K) (n s : ℕ)
  (deriv_sum_eq_of_coeff_lem : Module.Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T : Fin s → K₀) (D : Fin s → Derivation ℚ K K),
  IsTranscendenceBasis κ (ι ∘ T) → TorusFourierNs6 κ D (ι ∘ T) →
  ∃ (c : ℕ) (e : Fin c ⊕ Fin s ≃ Fin n) (δ : Fin c → Derivation ℚ K K) (ψ : K), ψ ≠ 0 ∧ (∀ a, IsPolynomialRingsMemPred κ (δ a)) ∧
    ∀ u : Fin n → K₀, matrixDetDef_90 (Sum.elim δ D) (ι ∘ u ∘ e) = ψ * ι (matrixDetDef_90 deriv_sum_eq_of_coeff_lem u)

def CoreArithmeticNs2708 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (ι : Type) (y : ι → K) (ρ : K),
  IsIntegral (Algebra.adjoin κ (Set.range y)) ρ →
  ∃ (S : Finset K) (N : ℕ), (∀ c ∈ S, c ∈ κ) ∧ ∀ A : Subring K, (∀ c ∈ S, c ∈ A) → ∀ (hy : ∀ i, y i ∈ A) (hρ : ρ ∈ A)
    (F : Type) [Field F] (φ : A →+* F) (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m →
    (∀ c : A, (c : K) ∈ S → w (φ c) ≤ m) → (∀ i, w (φ ⟨y i, hy i⟩) ≤ 1) →
    w (φ ⟨ρ, hρ⟩) ≤ N * m ∧ (IsNonarchimedean w → w (φ ⟨ρ, hρ⟩) ≤ m)

def PolynomialRingsStruct414 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (K₀ : Type) [Field K₀]
  [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → κ.FG → (⊤ : IntermediateField κ K).FG → ∀ (ι : K₀ →+* K) (n s : ℕ)
  (deriv_sum_eq_of_coeff_lem : Module.Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T : Fin s → K₀) (D : Fin s → Derivation ℚ K K),
  IsTranscendenceBasis κ (ι ∘ T) → TorusFourierNs6 κ D (ι ∘ T) → ∀ (β : Type) [Finite β] (u : β → Fin n → K₀),
  ∃ (ψ : K) (S G : Finset K) (N : ℕ), ψ ≠ 0 ∧ (∀ c ∈ S, c ∈ κ) ∧ S ⊆ G ∧
    ∀ A : Subring K, (∀ g ∈ G, g ∈ A) → ∀ (F : Type) [Field F] (φ : A →+* F) (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m →
      (∀ c : A, (c : K) ∈ S → w (φ c) ≤ m) → ∀ a, matrixDetDef_90 deriv_sum_eq_of_coeff_lem (u a) ≠ 0 → ∃ (B : Fin s → Fin n) (x y : A),
        (x : K) = ψ * ι (matrixDetDef_90 deriv_sum_eq_of_coeff_lem (u a)) ∧ (y : K) = matrixDetDef_90 D (ι ∘ u a ∘ B) ∧ φ y ≠ 0 ∧
        w (φ x) ≤ N * m * w (φ y) ∧ (IsNonarchimedean w → w (φ x) ≤ m * w (φ y))

def IsPolynomialRingsEqPred1248 : Prop := PolynomialRingsStruct130 → PolynomialRingsStruct358 → PolynomialRingsNs292 → MvpolyPolyPrimeStruct40 → PolynomialRingsStruct376

def IsPolynomialRingsEqPred930 : Prop := PolynomialRingsStruct376 → SubmoduleStruct4

def IsPolynomialRingsEqPred1200 : Prop := PolynomialRingsStruct130 → PolynomialRingsStruct226 → CoreArithmeticNs220

def IsPolynomialRingsEqPred1214 : Prop := PolynomialRingsStruct226 → SubmoduleStruct4 → PolynomialRingsStruct286 → CoreArithmeticNs220 → CoreArithmeticNs2708 → PolynomialRingsStruct414

theorem polynomial_rings_prop_lem_1610 (dual : PolynomialRingsStruct130) (ext : PolynomialRingsStruct226) (loc : PolynomialRingsStruct358) (norm : PolynomialRingsNs292)
    (pole : MvpolyPolyPrimeStruct40) (minor : PolynomialRingsStruct286) (root : CoreArithmeticNs2708) (place : IsPolynomialRingsEqPred1248) (h_step_hyp_19878 : IsPolynomialRingsEqPred930)
    (contraction : IsPolynomialRingsEqPred1200) (frames : IsPolynomialRingsEqPred1214) : PolynomialRingsStruct414 :=
  frames ext (h_step_hyp_19878 (place dual loc norm pole)) minor (contraction dual ext) root

end Arithmetic2.V.MatrixLinearNs2526
