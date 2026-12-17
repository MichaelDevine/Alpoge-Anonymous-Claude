module
public import Proofs.MvPolynomial.MvpolyMatrixCoeff2
public import Proofs.MvPolynomial.MvpolyMatrixDet161

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial Module Height AuxNs3151.AuxNs963

def AuxNs5860 : Prop :=
  ∀ (K : Type) [Field K] (κ : Type) [Fintype κ] (q : ℕ) (z : κ → K) (y : Fin q → κ → K),
    (∀ p, (aux_sym_4174 z y p).IsHomogeneous 1) ∧
      (LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K) →
        ∀ j, (X j : MvPolynomial (Fin q) K) ∈ Submodule.span K (Set.range (aux_sym_4174 z y)))

def AuxNs6257 : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (α : Type) [Finite α] (ω : α → MvPolynomial (Fin q) K),
    (∀ a, (ω a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) →
    ∃ N₀ : ℕ, ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N₀ → g ∈ Ideal.span (Set.range ω)

def mvpolyDetSubmoduleDef_2 : Prop :=
  ∀ (K : Type) [Field K] (q N : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) K), (∀ b, (e b).IsHomogeneous N) →
    (∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Submodule.span K (Set.range e)) →
    ∃ aux_sym_10991 : AuxNs3235 q N → β, (matrixCoeffDef_6 (e ∘ aux_sym_10991)).det ≠ 0

def AuxNs5722 : Prop :=
  ∀ (K : Type) [Field K] (q N : ℕ), finrank K (homogeneousSubmodule (Fin q) K N) = Fintype.card (AuxNs3235 q N) ∧
    ∀ (G : Matrix (Fin q) (Fin q) K) (e : AuxNs3235 q N → MvPolynomial (Fin q) K), (∀ k, (e k).IsHomogeneous N) →
      (matrixCoeffDef_6 fun k => subst G (e k)).det = LinearMap.det (auxDef_2944 G N) * (matrixCoeffDef_6 e).det

def mvpolyDetProdDef : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (q N : ℕ) (e : AuxNs3235 q N → MvPolynomial (Fin q) K),
    v (matrixCoeffDef_6 e).det ≤ ∏ k, coeffSumDef_11 v (e k) ∧
      (IsNonarchimedean v → v (matrixCoeffDef_6 e).det ≤ ∏ k, mvpolyCoeffISupDef v (e k))

def mvpolyFinsetProdDef_2 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (σ α : Type) (s : Finset α) (f : α → MvPolynomial σ K),
    coeffSumDef_11 v (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffSumDef_11 v (f i) ∧
      (IsNonarchimedean v → mvpolyCoeffISupDef v (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvpolyCoeffISupDef v (f i))

def AuxNs4478 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (κ : Type) (q : ℕ) (z : κ → K) (y : Fin q → κ → K) (b : κ),
    (∀ l, v (z l) ≤ v (z b)) → (∀ j l, v (y j l) ≤ v (z b)) → ∀ p,
      coeffSumDef_11 v (aux_sym_4174 z y p) ≤ 2 * q * v (z b) ^ 2 ∧
        (IsNonarchimedean v → mvpolyCoeffISupDef v (aux_sym_4174 z y p) ≤ v (z b) ^ 2)

def AuxNs4847 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (κ : Type) [Fintype κ] (q : ℕ) (z : κ → K) (y : Fin q → κ → K)
    (μ : κ → K) (b : κ), LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K) → (∀ l, μ l ≠ 0) → μ b = z b →
    ∃ (G : Matrix (Fin q) (Fin q) K) (c : Fin q → K), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ v (μ l)) ∧
      1 ≤ v G.det * ⨆ I : Fin (q + 1) → κ, v (AuxNs3151.matrixDetDef_6 z y I) / ∏ t, v (μ (I t))

def AuxNs5265 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (L : ℝ) (α β γ δ₁ δ₂ δ₃ : ℕ) (ι κ₁ κ₂ κ₃ : Type) [Fintype ι] [Fintype κ₁]
    [Fintype κ₂] [Fintype κ₃] (u w : F) (Z : ι → F) (P₁ : κ₁ → F) (P₂ : κ₂ → F) (P₃ : κ₃ → F), 1 ≤ L → u ≠ 0 →
    w ≠ 0 → Z ≠ 0 →
    (∀ v ∈ AdmissibleAbsValues.archAbsVal (K := F), v u ^ α * (⨆ i, v (Z i)) ^ β ≤
      L * v w ^ γ * (⨆ i, v (P₁ i)) ^ δ₁ * (⨆ i, v (P₂ i)) ^ δ₂ * (⨆ i, v (P₃ i)) ^ δ₃) →
    (∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F), v u ^ α * (⨆ i, v (Z i)) ^ β ≤
      v w ^ γ * (⨆ i, v (P₁ i)) ^ δ₁ * (⨆ i, v (P₂ i)) ^ δ₂ * (⨆ i, v (P₃ i)) ^ δ₃) →
    β * logHeight Z ≤ δ₁ * logHeight P₁ + δ₂ * logHeight P₂ + δ₃ * logHeight P₃ + finrank ℚ F * Real.log L

def AuxNs370 : Prop :=
  ∀ (q k m N₀ : ℕ) (h S K₁ K₂ : ℝ), 0 < m →
    (∀ a : ℕ, 0 < a → ((q + 1 : ℝ) + q * ((a * k : ℝ) - 2 * N₀) / (N₀ + a * m)) * h ≤
      S + q * a / (N₀ + a * m) * K₁ + q * N₀ / (N₀ + a * m) * K₂) →
    (q + 1 + q * k / m : ℝ) * h ≤ S + q / m * K₁

def AuxNs6359 : Prop :=
  ∀ n q m : ℕ, 0 < m → q ≤ n → m ≤ n → (q / m : ℝ) * Real.log ((2 * n + 1) ^ (2 * n) * q ^ m) ≤ 8 * (n + 1) ^ 3

end aux_sym_5167.AuxNs409.AuxNs952
