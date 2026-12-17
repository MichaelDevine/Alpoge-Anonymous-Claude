module
public import Proofs.NumberField.NumberFieldMvpolyPoly31
public import Proofs.NumberField.NumberFieldMvpolyPowerSeries3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.V.aux_sym_6479 (aux_sym_5179)
open Fintype (card)

structure AuxNs455 (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] AuxNs455.fintype

namespace AuxNs455
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : AuxNs455 σ r)

def AuxNs32 (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, aux_sym_388 g (𝓛.R i)) ∧ ∀ i, aux_sym_388 g (𝓛.ρ i)

def aux_decl_136 : ℝ := 1 + ∑ k, ht (𝓛.c k)

def auxDef_10386 (x v : σ ⊕ Fin r → ℚ) : Prop := ∀ i, ∑ l, aux_sym_636 𝓛.c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure aux_sym_6738 (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, aux_sym_636 𝓛.c x (𝓛.ρ i) = 0
  aeval_fld_4 : aeval x (aux_sym_343 fun i => subst 𝓛.c (𝓛.ρ i)) ≠ 0
  etale : mvpolyFinsetAevalDef_14 (Finset.univ.map 𝓛.e) (fun i => subst 𝓛.c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, 𝓛.auxDef_10386 x (V i)
  aux_sym_1516 : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  aux_sym_8078 : ∀ k, 𝓛.auxDef_10386 x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, aux_sym_636 𝓛.c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def AuxNs285 {r' : ℕ} (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
    (Λ : ℝ) : Prop :=
  (∀ b, 𝓛.auxDef_10386 x (ν b)) ∧ (∀ z : σ → ℚ, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m₀ m₁ : ℕ, 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ Λ ∧ ∀ w, ∃ B : Fin 𝓛.s → σ ⊕ Fin r,
      (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
        ∀ l, aux_sym_5179 w (m₀ * ((ν b + Matrix.vecMul y A) l / x l)) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

def matrixCardDef_9 (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → ℚ) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, AuxNs6360 g (Sum.elim c' x) (ν b l)) ∧ 𝓛.AuxNs285 x A ν Λ
end AuxNs455

variable (a : ℕ) (G : ℕ → ℕ)

def mvpolyCardSumDef : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : AuxNs455 σ r) (K k δ l y g Q : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.AuxNs32 g → 𝓛.aux_sym_6738 x V A → 𝓛.matrixCardDef_9 x A g Λ →
  (Q + 2) ^ G g * (𝓛.aux_decl_136 + Λ) ≤ J → ∑ l, Height.logHeight₁ (x l) ≤ K * J → matrixDetLogDef x V (J / k) →
    mvpolyDef_257 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def AuxNs5910 (Y : ℕ → ℕ) : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : AuxNs455 σ r) (g : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a → (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.AuxNs32 g →
  𝓛.aux_sym_6738 x V A → aux_sym_6190 (Y g) (x ∘ .inl) ∨ (mvpolyDef_257 (G g) (Y g * 𝓛.aux_decl_136) fun i => x (.inl (𝓛.e i))) ∨
    𝓛.matrixCardDef_9 x A (G g) (Y g * 𝓛.aux_decl_136)

end aux_sym_5167.V.AuxNs391
