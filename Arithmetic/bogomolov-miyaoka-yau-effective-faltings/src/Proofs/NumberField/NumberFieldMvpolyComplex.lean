module
public import Proofs.NumberField.NumberFieldMvpolyFinset

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302

open aux_sym_4157 aux_sym_5167.AuxNs1607 IsDedekindDomain NumberField Real Module Height MvPolynomial

def mvpolyDef_262 : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q

def AuxNs4723 : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q

def mvpolyDef_185 : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ), mvpolyCoeffSumDef_22 (homogeneousComponent n P) ≤ mvpolyCoeffSumDef_22 P

def mvpolyDef_17 : Prop :=
  ∀ {σ τ : Type} (G : MvPolynomial σ ℤ) (f : σ → MvPolynomial τ ℤ) (L : ℕ), 1 ≤ L →
    (∀ v, mvpolyCoeffSumDef_22 (f v) ≤ L) → mvpolyCoeffSumDef_22 (bind₁ f G) ≤ mvpolyCoeffSumDef_22 G * L ^ G.totalDegree

def AuxNs4289 : Prop := mvpolyDef_262 → AuxNs4723 → mvpolyDef_17

def AuxNs5848 : Prop :=
  ∀ {ι σ : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (g : ι → ℕ),
    (∀ i ∈ s, aux_sym_5167.V.aux_sym_7037.aux_sym_388 (g i) (f i)) →
      aux_sym_5167.V.aux_sym_7037.aux_sym_388 (∑ i ∈ s, g i) (∏ i ∈ s, f i)

def AuxNs5083 : Prop := AuxNs4723 → AuxNs5848

def mvpolyComplexNormDef : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (t : σ → ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖t i‖ ≤ R) →
    ‖aeval t P‖ ≤ mvpolyCoeffSumDef_22 P * R ^ P.totalDegree

def mvpolyComplexNormDef_11 : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ z : Fin n → ℂ, (∀ i, z i ^ M = 1) → ‖aeval z P‖ ≤ V) → ∀ m, (|P.coeff m| : ℝ) ≤ V

def mvpolyCoeffDef_12 : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ m, (|P.coeff m| : ℝ) ≤ V) → (mvpolyCoeffSumDef_22 P : ℝ) ≤ (M : ℝ) ^ n * V

def AuxNs3687 : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ), P ≠ 0 →
    ∃ z : Fin n → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ P.totalDegree) ∧ MvPolynomial.eval z P ≠ 0

end aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302
