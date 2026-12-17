import Proofs.General.AuxLemmas1343
import Proofs.NumberField.NumberFieldFinrankLog41
import Proofs.WittVector.WittNumberFieldMvpoly52
import Proofs.Submodule.FinrankSubmoduleZmod2
import Proofs.Measure.MeasureFilterNnreal5
import Proofs.WittVector.WittMvpolySubmodule34

noncomputable section

namespace aux_sym_4781

open NumberField Height Module aux_sym_4157

def aux_sym_10671 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (d : ι → Derivation ℚ K K) (u : ι → K) : K :=
  (Matrix.of fun a i => d a (u i) / u i).det

structure _root_.aux_sym_5167.V.AuxStruct13 (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def _root_.aux_sym_5167.V.AuxStruct13.val {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) (y : K) : F :=
  if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

open Classical in
def _root_.aux_sym_5167.V.aux_sym_5267 {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

structure IntermediateFieldDerivationStruct : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  fld_2344 : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] IntermediateFieldDerivationStruct.field IntermediateFieldDerivationStruct.charZero

def intermediateFieldDerivationDef_10 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
    IsTranscendenceBasis κ T → ∃ D : Fin s → Derivation ℚ K K, (∀ i, ∀ x ∈ κ, D i x = 0) ∧
      ∀ i j, D i (T j) = if i = j then 1 else 0

def intermediateFieldDerivationRingHomDef_6 : Prop :=
  ∀ (X : IntermediateFieldDerivationStruct) (K₀ : Type) [Field K₀] [CharZero K₀],
    (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ)
    (aux_sym_1508 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ →
    ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), (∀ a i, u a i ≠ 0) →
    (∀ a, aux_sym_10671 aux_sym_1508 (u a) ≠ 0) →
      ∃ (ψ : X.K) (S G : Finset X.K) (N : ℕ), (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ ψ ∈ G ∧
        ∀ (F : Type) [Field F] (z : aux_sym_5167.V.AuxStruct13 X.K F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
          ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) →
            ∀ a, ∃ e : Fin X.s → Fin n, z.val (aux_sym_10671 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
              w (z.val ψ * z.val (ι (aux_sym_10671 aux_sym_1508 (u a)))) ≤
                N * μ * w (z.val (aux_sym_10671 X.D (ι ∘ u a ∘ e))) ∧
              (IsNonarchimedean w → w (z.val ψ * z.val (ι (aux_sym_10671 aux_sym_1508 (u a)))) ≤
                μ * w (z.val (aux_sym_10671 X.D (ι ∘ u a ∘ e))))

def numberFieldMvpolyFinrankDef_29 (𝒟 : Set ℕ) : Prop :=
  ∀ (X : IntermediateFieldDerivationStruct), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β i, ξ β i ≠ 0) → (∀ β, aux_sym_10671 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧
      ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
          ∀ (z : aux_sym_5167.V.AuxStruct13 X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) →
            1 + Real.log |(discr F : ℝ)| ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
            (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
            δ * d * J ≤ aux_sym_5167.V.aux_sym_5267 (fun β => z.val (aux_sym_10671 X.D (ξ β)))
              (fun β i => z.val (ξ β i)) a b →
            ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧
              (∀ α, ht (H.coeff α) ≤ c * J) ∧ MvPolynomial.eval (fun i => z.val (X.T i)) H = 0

def numberFieldFinrankLogDef_105 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
    (∀ β i, u β i ≠ 0) → (∀ β, P.aux_sym_10671 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : aux_sym_5167.V.AuxStruct13 P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        aux_sym_5167.V.aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|)

def auxDef_4869 : Prop := auxDef_8874 → numberFieldMvpolyAevalDef_3

end aux_sym_4781
