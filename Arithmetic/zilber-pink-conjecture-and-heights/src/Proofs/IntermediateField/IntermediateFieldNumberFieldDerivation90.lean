import Proofs.Scheme.SchemeIntermediateFieldNumberField5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54 NumberField
abbrev AuxStruct297 := IntermediateField ℚ ℂ
variable (D : AuxStruct54) {κ : Type} [Fintype κ]

def complexNormFinsetDef_15 (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) (y : aux_sym_3583 D.n ℝ) : ℝ := ∑ T ∈ 𝒯, ∏ i ∈ T, ‖θ y i‖ / ‖θ y‖
def aux_sym_192 (α : aux_sym_5046 D.n ℚ) (y : aux_sym_3583 D.n ℝ) : aux_sym_3583 D.n ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def aux_sym_8996 (q : ℕ) (α : aux_sym_5046 D.n ℚ) : Prop := D.AuxNs199 D α ∧ ∀ i j, (α i j).den ∣ q

def aux_sym_10314 (S : aux_sym_10109) : Prop := ∀ D : AuxStruct54, ∃ (k : ℕ) (B₀ : aux_sym_2504 D.L D.y₀), 0 < k ∧ AuxNs564 D.L D.y₀ D.y₀ B₀ ∧ ∀ γ ∈ D.aux_sym_5807 3, ∀ y ∈ D.X,
  ∀ g : aux_sym_5046 (aux_sym_3558 D.L D.y₀) ℂ, γ.1.map (Int.cast : ℤ → ℂ) * (D.e2 (D.co D.y₀ y) * of B₀) =
    D.e2 (D.co D.y₀ (aux_sym_47 γ y)) * of B₀ * g → (S.C D).θ 3 (aux_sym_47 γ y) = g.det ^ k • (S.C D).θ 3 y
def auxDef_5346 : Prop := ∀ (D : AuxStruct54) (κ : Type) [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ m : ℕ,
  ∃ (q : ℕ) (c : ℝ), 0 < q ∧ 0 < c ∧ ∀ y ∈ D.X, ∃ α, aux_sym_8996 D q α ∧ c * complexNormFinsetDef_15 D θ 𝒯 y ≤ complexNormFinsetDef_15 D θ 𝒯 (aux_sym_192 D α y) ^ m
def mvpolyComplexEvalDef_13 : Prop := auxDef_13075 fun D _ _ _ θ => ∀ W, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 θ) W → ∃ U y, ∃ B ⊆ W, y ∈ B ∧ D.AuxNs458 U y ∧
  B ⊆ D.aux_sym_179 U y ∧ (∀ f ∈ aux_sym_9078.F.aux_sym_4243 θ, (∀ x ∈ B, f x = 0) → ∀ x ∈ W, f x = 0) ∧ ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ x ∈ B, eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.aux_sym_179 U y, eval (D.co D.y₀ x) P = 0

def polyPrimeEvalDef_18 : Prop := ∀ f : Polynomial ℤ, f.Monic → 0 < f.natDegree → (f.map (Int.castRingHom ℚ)).Separable → ∃ c : ℕ,
  ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l : ℕ) (a : ℤ), l.Prime ∧ Z ≤ l ∧ ¬ (l : ℤ) ∣ N ∧
    |a| ≤ Z ^ c ∧ f.eval a ≠ 0 ∧ (l : ℤ) ∣ f.eval a
def auxDef_10968 : Prop := ∀ (σ A : Type) [Fintype σ] [DecidableEq σ] [CommRing A] (T : σ → A) (d : σ → Derivation ℤ A A) (𝔞 : Ideal A)
  (P : MvPolynomial σ ℤ) (ν : σ →₀ ℕ), (∀ i j, d i (T j) = if i = j then 1 else 0) → (∀ i, ∀ a ∈ 𝔞, d i a ∈ 𝔞) →
  aeval T P ∈ 𝔞 → ν.degree = P.totalDegree → (((∏ i, (ν i).factorial : ℕ) * P.coeff ν : ℤ) : A) ∈ 𝔞
def auxDef_1768 : Prop := ∀ (h : ℕ → ℝ) (H a b C : ℝ) (i J : ℕ), 0 < J → 0 ≤ C → -a ≤ h 0 → h (J * i) ≤ b →
  (∀ j < J, H ≤ C * (h ((j + 1) * i) - h (j * i))) → H ≤ C * (a + b) / J

variable {D} (C : D.AuxNs171)
def aux_sym_5618 (S : aux_sym_10109) : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l q : ℕ) (𝒜 : Set (aux_sym_5046 D.n ℚ)),
  l.Prime ∧ Z ≤ l ∧ ¬ (l : ℤ) ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ (∀ α ∈ 𝒜, aux_sym_8996 D q α ∧ ∀ γ ∈ D.aux_sym_5807 3, α * γ.1.map Int.cast ∈ 𝒜) ∧
  (∀ γ ∈ D.aux_sym_5807 3, (∀ α ∈ 𝒜, ∃ δ ∈ D.aux_sym_5807 3, α * γ.1.map Int.cast = δ.1.map Int.cast * α) → aux_sym_2711 l γ.1 1) ∧
  ∀ y ∈ D.X, ∀ i, ∃ (w : Fin ((S.C D).r 3) → ℕ) (e : ℕ) (P : Fin (e + 1) → MvPolynomial (Fin ((S.C D).r 3)) ℤ),
    (∀ j, w j ≤ Z ^ c) ∧ e ≤ Z ^ c ∧ (∀ j, (P j).IsHomogeneous (Z ^ c) ∧ ∀ ν, |(P j).coeff ν| ≤ 2 ^ Z ^ c) ∧
    aeval ((S.C D).θ 3 y) (P (Fin.last e)) ≠ 0 ∧ ∀ α ∈ 𝒜, ∀ x ∈ D.X, ∑ j : Fin (e + 1), aeval ((S.C D).θ 3 x) (P j) *
      (S.C D).θ 3 (aux_sym_192 D α x) i ^ (j : ℕ) * (∑ a, w a * (S.C D).θ 3 (aux_sym_192 D α x) a) ^ (e - j) = 0
def aux_sym_9380 (y : aux_sym_3583 D.n ℝ) (O : ValuationSubring ℂ) : Prop := ∃ c₀, (∀ i, C.θ 3 y i / C.θ 3 y c₀ ∈ O) ∧ C.θ 3 y c₀ ≠ 0 ∧
  ∀ T ∈ C.𝒯 3, O.valuation (∏ i ∈ T, C.θ 3 y i / C.θ 3 y c₀) < 1
def aux_sym_644 (k : AuxStruct297) [NumberField k] (y : aux_sym_3583 D.n ℝ) (R : ℝ) : Prop := ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧
  ((p : ℤ) ∣ discr k ∨ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ aux_sym_9380 C y O)) → ∑ p ∈ s, Real.log p ≤ R
def AuxStruct27 (k : AuxStruct297) (y : aux_sym_3583 D.n ℝ) : Prop := C.AuxStruct101 k y ∧ ∀ k', C.AuxStruct101 k' y → k ≤ k'
def aux_sym_7072 (S : aux_sym_10109) : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y (k : AuxStruct297) [NumberField k] (R : ℝ), (S.C D).AuxStruct101 k y → aux_sym_644 (S.C D) k y R →
  (S.C D).AuxNs211 k y ((Module.finrank ℚ k + 2) ^ c * (R + 1))
def numberFieldFinrankLogDef_56 (S : aux_sym_10109) : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y (k : AuxStruct297) [NumberField k] (N : ℕ) (η A : ℝ), AuxStruct27 (S.C D) k y → D.AuxStruct232 y N →
  (S.C D).AuxNs211 k y η → Module.finrank ℚ k + Real.log (3 * N) + 2 ≤ A → aux_sym_644 (S.C D) k y (η / A + A ^ c) ∨
    ∃ (U : aux_sym_5898 D.n) (X : ℕ), U ≠ ⊥ ∧ D.AuxNs458 U y ∧ U ≤ D.aux_decl_364 y ∧ D.AuxNs313 U X ∧ (X : ℝ) ≤ A ^ c
def auxDef_8482 : Prop := auxDef_12687 → auxDef_2420 → auxDef_4396 → auxDef_5492 → mvpolyComplexEvalDef_13 → polyPrimeEvalDef_18 → ∀ S, aux_sym_10314 S → aux_sym_5618 S
def auxDef_5894 : Prop := auxDef_12687 → auxDef_2420 → auxDef_4396 → auxDef_9491 → auxDef_5492 → mvpolyComplexEvalDef_13 → auxDef_5346 → auxDef_10968 → auxDef_1768 → ∀ S, aux_sym_10314 S → aux_sym_7072 S
def auxDef_11616 : Prop := auxDef_12687 → auxDef_2420 → auxDef_1901 → auxDef_4396 → aux_sym_122 → mvpolyComplexEvalDef_13 → auxDef_5492 → finrankDef_51 → auxDef_10968 → ∀ S, aux_sym_5618 S → auxDef_37 S → numberFieldFinrankLogDef_56 S
def auxDef_3133 : Prop := ∀ S, aux_sym_7072 S → numberFieldFinrankLogDef_56 S → aux_sym_6091 S
end aux_sym_6671.H
