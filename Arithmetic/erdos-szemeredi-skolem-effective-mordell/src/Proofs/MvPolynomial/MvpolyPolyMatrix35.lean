module
public import Proofs.Measure.MeasureIntermediateFieldNumberField
public import Proofs.NumberField.NumberFieldKaehlerMvpoly2
public import Proofs.MvPolynomial.MvpolyPolyMatrix77

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

def aux_sym_534 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ :=
  Sum.elim (s • aux_sym_5297 M τ) (t • fun c => aux_sym_3667 M τ z c)

open Classical in
def matrixComplexOptionDef_8 (M : ℕ) (I : Option (Fin g) → aux_sym_10374 g M)
    (x : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ) : ℂ :=
  if h : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      AuxNs1421 p.1 ∧ x = aux_sym_534 M p.1 p.2.1 p.2.2.1 p.2.2.2 then
    h.choose.2.2.1 ^ 2 * h.choose.2.2.2 ^ (g + 1) *
      (matrixDetComplexDef_71 M h.choose.1 h.choose.2.1 I / (2 * Real.pi * Complex.I) ^ g)
  else 0

def complexFinsetEvalDef_7 (g M : ℕ) : Set (aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ) :=
  {x | x ∈ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M) ∧
    (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧
      eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0) ∧ ∃ c, x (Sum.inr c) ≠ 0}

def matrixComplexOptionDef_14 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (I : Option (Fin g) → aux_sym_10374 g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), AuxNs1421 τ₁ → AuxNs1421 τ₂ →
      aux_sym_534 M τ₁ z₁ s₁ t₁ = aux_sym_534 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * matrixDetComplexDef_71 M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * matrixDetComplexDef_71 M τ₂ z₂ I

def continuousOptionDef : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ I : Option (Fin g) → aux_sym_10374 g M,
      ContinuousOn (matrixComplexOptionDef_8 M I) (complexFinsetEvalDef_7 g M)

def mvpolyMatrixComplexDef_9 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), AuxNs1421 τ →
      (∃ c, aux_sym_3667 M τ z₀ c ≠ 0) →
      ∃ (d : ℕ) (𝒢 : AuxNs6719 (aux_sym_10374 g M ⊕ aux_sym_10374 g M) d)
        (h : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ),
        𝒢.aux_decl_163 (mvpolyIdealComplexDef_17 g M) h ∧
        (∀ x ∈ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M), eval x h ≠ 0 → x ∈ complexFinsetEvalDef_7 g M) ∧
        eval (𝒢.aux_sym_313 (matrixComplexDef_45 M τ z₀)) 𝒢.aux_sym_8326 ≠ 0

def mvpolyPolyIdealDef_17 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : AuxNs6719 ι d), P.IsPrime → 𝒢.aux_decl_163 P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) →
      ContinuousOn w {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0} →
      ∃ A B : MvPolynomial ι ℂ, B ∉ P ∧ ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 →
        eval x B * w x = eval x A

def mvpolyPolyIdealDef_14 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : AuxNs6719 ι d), P.IsPrime → 𝒢.aux_decl_163 P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ) (A B : MvPolynomial ι ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) → B ∉ P →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 → eval x B * w x = eval x A) →
      ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 →
        eval x B ≠ 0 → eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ^ k * w x = eval x A'

def mvpolyIdealComplexDef_20 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : AuxNs6719 ι d) (B : MvPolynomial ι ℂ), P.IsPrime → 𝒢.aux_decl_163 P h → B ∉ P →
      zeroLocus ℂ P ⊆ closure {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 ∧ eval x B ≠ 0}

def auxDef_6691 : Prop :=
  ∀ g M : ℕ, 0 < M → (mvpolyIdealComplexDef_17 g M).IsPrime

def auxDef_3410 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → mvpolyPolyMatrixDef_8 g M) →
    matrixComplexOptionDef_14 → continuousOptionDef → mvpolyMatrixComplexDef_9 →
    mvpolyPolyIdealDef_17 → mvpolyPolyIdealDef_14 → auxDef_6691 → matrixComplexDef_109 →
    matrixComplexDef_198 → mvpolyIdealComplexDef_20 → matrixComplexFinsetDef → mvpolyMatrixComplexDef_32

end aux_sym_5167.aux_sym_6953
