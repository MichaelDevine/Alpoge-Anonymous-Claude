module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups ModularForm Manifold Classical

def auxDef_14281 {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e₁ e₂, weierstrassZmodDef_3 W₁ p e₁ ∧ weierstrassZmodDef_3 W₂ p e₂ ∧
    ∀ σ a b, aux_sym_5431 W₁ σ (e₁ a) = e₁ b → aux_sym_5431 W₂ σ (e₂ a) = e₂ b

def weierstrassPolyAevalDef_2 {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) : Prop :=
  ∃ (φ : auxDef_4766 W₁ →+ auxDef_4766 W₂) (f g : Polynomial F), Finite φ.ker ∧
    (∀ σ P, φ (aux_sym_5431 W₁ σ P) = aux_sym_5431 W₂ σ (φ P)) ∧ ∀ P, φ P ≠ 0 →
      Polynomial.aeval (P.xRep 0) g ≠ 0 ∧
        (φ P).xRep 0 * Polynomial.aeval (P.xRep 0) g = Polynomial.aeval (P.xRep 0) f

def weierstrassRingHomComplexDef_5 {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) : Prop :=
  ∃ (σ : F →+* ℂ) (L₁ L₂ : PeriodPair) (α : F), weierstrassComplexDef_10 (W₁.map σ) L₁ ∧
    weierstrassComplexDef_10 (W₂.map σ) L₂ ∧ α ≠ 0 ∧ ∀ ω ∈ L₁.lattice, σ α * ω ∈ L₂.lattice

def weierstrassNumberFieldDef_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    weierstrassRingHomComplexDef_5 W₁ W₂ → weierstrassPolyAevalDef_2 W₁ W₂

def weierstrassRingHomComplexDef_2 {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L₁ L₂ : PeriodPair), weierstrassComplexDef_10 (W₁.map σ) L₁ → weierstrassComplexDef_10 (W₂.map σ) L₂ →
    ∀ α : ℂ, (∀ ω ∈ L₁.lattice, α * ω ∈ L₂.lattice) → α = 0

def weierstrassNumberFieldFinrankDef_78 (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    p.Prime → weierstrassRingHomComplexDef_2 W₁ W₂ → auxDef_14281 W₁ W₂ p →
      (p : ℝ) ≤ c * (finrank ℚ F + ht (aux_sym_4971 W₁) + ht (aux_sym_4971 W₂)) ^ γ

def weierstrassRingHomComplexDef_4 {F : Type} [Field F] (W : WeierstrassCurve F) (σ : F →+* ℂ) : Prop :=
  ∀ L : PeriodPair, weierstrassComplexDef_10 (W.map σ) L → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def numberFieldDef_207 (F : Type) [Field F] [NumberField F] (κ c : ℝ) : Prop :=
  ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ κ * finrankIdealLogDef_6 x + c

noncomputable def aux_sym_1300 (d : ℕ) (D κ c : ℝ) : ℝ :=
  (10 ^ 50 * d ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2) ^ (640 * d)

def weierstrassNumberFieldFinrankDef_65 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → numberFieldDef_207 F κ c →
    ∀ (W : WeierstrassCurve F) (σ : F →+* ℂ) (p : ℕ), W.Δ ≠ 0 → weierstrassRingHomComplexDef_4 W σ → p.Prime →
      aux_sym_1300 (finrank ℚ F) |(NumberField.discr F : ℝ)| κ c < p → weierstrassMatrixZmodDef_4 W p

def weierstrassNumberFieldFinrankDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → numberFieldDef_207 F κ c →
    ∀ (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → p.Prime →
      aux_sym_1300 (finrank ℚ F) |(NumberField.discr F : ℝ)| κ c < p → auxDef_14281 W₁ W₂ p → weierstrassPolyAevalDef_2 W₁ W₂

noncomputable def auxDef_7125 (d : ℕ) (D h : ℝ) : ℝ :=
  (10 ^ 12 * d ^ 7 * 2 ^ d * 144 ^ (2 * d) * D ^ 8 * (h + 1) ^ 2) ^ (4 * d)

def weierstrassNumberFieldFinrankDef_41 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) (p : ℕ), W.Δ ≠ 0 →
    weierstrassRingHomComplexDef_4 W σ → p.Prime → ¬ weierstrassMatrixZmodDef_4 W p → (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ F *
      auxDef_7125 (finrank ℚ F) |(NumberField.discr F : ℝ)| (ht (aux_sym_4971 W)) * (ht (aux_sym_4971 W) + log p ^ 3)

def weierstrassNumberFieldFinrankDef_47 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ) (h : ℝ), W₁.Δ ≠ 0 →
    W₂.Δ ≠ 0 → weierstrassRingHomComplexDef_2 W₁ W₂ → p.Prime → auxDef_14281 W₁ W₂ p → h = ht (aux_sym_4971 W₁) + ht (aux_sym_4971 W₂) →
      (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ F *
        auxDef_7125 (finrank ℚ F) |(NumberField.discr F : ℝ)| h * (h + log p ^ 3)

noncomputable def aux_sym_10519 (τ : ℍ) : ℂ := ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ

def aux_sym_9908 (X : Matrix (Fin 2) (Fin 2) ℤ) (τ₁ τ₂ : ℍ) : Prop :=
  0 < X.det ∧ (X 0 0 : ℂ) * τ₁ + X 0 1 = (X 1 0 * τ₁ + X 1 1) * τ₂

def complexDistNormDef_8 (f : ℍ → ℍ → ℂ) (τ₁ τ₂ : ℍ) (μ : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ρ : ℝ), ρ < δ → dist z₁ τ₁ ≤ ρ → dist z₂ τ₂ ≤ ρ →
    ‖f z₁ z₂‖ ≤ C * ρ ^ μ

variable {p : ℕ} [Fact p.Prime]

def AuxNs3584 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (X : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (X.map ((↑) : ℤ → ZMod p) * ψ.adjugate).trace = 0 ∨ ∃ k : ZMod p, X.map ((↑) : ℤ → ZMod p) = k • ψ

def AuxNs1222 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (X : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  X.map ((↑) : ℤ → ZMod p) ≠ 0 ∧ 0 < X.det ∧
    ((X.map ((↑) : ℤ → ZMod p) * ψ.adjugate).trace = 0 ∧ X.det ^ 2 ≤ p ∨
    (∃ k : ZMod p, X.map ((↑) : ℤ → ZMod p) = k • ψ) ∧ X.det ^ 2 ≤ p ^ 3)

def AuxNs6518 (p A : ℕ) (f : ℍ → ℂ) (φ : ℕ → ℂ) : Prop :=
  MDiff f ∧ ∀ τ : ℍ, HasSum (fun n => φ n * Function.Periodic.qParam p τ ^ n)
    (Function.Periodic.qParam p τ ^ A * f τ)

structure AuxNs1031 (t : ZMod p) (N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → aux_sym_540 p) (n : ℕ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p)
    (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * N
  expansion : ∀ i, AuxNs6518 p A (b i) fun k => β i k
  fld_647 : ∀ (g : SL(2, ℤ)) i, ∃ i', ∀ τ, b i (g • τ) = b i' τ
  level : ∀ (g : SL(2, ℤ)) i, g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, b i (g • τ) = b i τ
  tensor : ∀ ψ τ₁ τ₂, ψ.det = t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂
  twist : ∀ σ : aux_sym_540 p ≃+* aux_sym_540 p, ∃ u : Equiv.Perm (Fin r),
    (∀ i k, σ (β i k) = β (u i) k) ∧ ∀ ψ, ψ.det = t → ∃ ψ', ψ'.det = t ∧ ∀ τ₁ τ₂,
      n * R ψ' τ₁ τ₂ = ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂
  aux_sym_7223 : ∀ ψ (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.det = t →
    R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
      R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂
  aux_sym_554 : ∀ ψ (s : Finset (ℕ × ZMod p × ℕ)), ψ.det = t →
    (∀ z ∈ s, AuxNs1222 ψ !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)]) →
    ∃ (ζ : aux_sym_540 p) (G : MvPowerSeries (Fin 2) (aux_sym_540 p)),
      (ζ : ℂ) = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ e : Fin 2 →₀ ℕ,
        ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * ∏ z ∈ s,
          (MvPowerSeries.X 1 ^ z.2.2 - MvPowerSeries.C (ζ ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ N)
  order : ∀ ψ (τ₁ τ₂ : ℍ) (s : Finset (Matrix (Fin 2) (Fin 2) ℤ)), ψ.det = t →
    (∀ X ∈ s, AuxNs1222 ψ X ∧ aux_sym_9908 X τ₁ τ₂ ∧ -X ∉ s) → ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ρ : ℝ), ρ < δ →
      dist z₁ τ₁ ≤ ρ → dist z₂ τ₂ ≤ ρ → ‖R ψ z₁ z₂‖ ≤ C * ρ ^ (N * s.card)
  ne_zero : ∀ ψ τ₁ τ₂, ψ.det = t → (∀ X, aux_sym_9908 X τ₁ τ₂ → AuxNs3584 ψ X →
    ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1) → R ψ τ₁ τ₂ ≠ 0
  size : ∀ ψ τ₁ τ₂, ψ.det = t → log ‖R ψ τ₁ τ₂‖ ≤
    10 ^ 30 * N * (log⁺ ‖aux_sym_10519 τ₁‖ + log⁺ ‖aux_sym_10519 τ₂‖ + log p ^ 3)

def AuxNs6016 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 37 ≤ p → t ≠ 0 → ∃ N A r b β n m R, AuxNs1031 t N A r b β n m R

end AuxNs3019
