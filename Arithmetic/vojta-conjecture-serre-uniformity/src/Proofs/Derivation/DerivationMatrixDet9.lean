module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479
open Module

def aux_sym_219 {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ) (A : ι → κ → F) : ℝ :=
  ⨆ f : κ → ι, w (Matrix.of fun b a => A (f b) a).det

open Classical in
def aux_decl_754 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (N : ℝ) : ℝ := if IsNonarchimedean w then 1 else N

def matrixDetDef_7 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ],
  ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F), 0 < aux_sym_219 w A →
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧ (∀ b α, w (c b α) ≤ aux_decl_754 w N) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ aux_sym_219 w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ aux_sym_219 w A * (w P.det * w R.det)

def matrixDetSumDef_2 : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ], ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : μ → τ → F)
    (l : τ → ι), 0 < aux_sym_219 w A → (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * aux_sym_219 w (fun α => A α ∘ .inl) ≤
      aux_decl_754 w N * aux_sym_219 w A

def matrixDetSumDef_5 : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ], ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F)
    (l r : τ → ι), 0 < aux_sym_219 w A → (∀ t, w (c t) ≤ 1) →
    (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det * aux_sym_219 w (fun α => A α ∘ .inl) ^ 2 ≤
      aux_decl_754 w N * aux_sym_219 w A ^ 2

def sumDef_106 : Prop := ∀ (ι ι' κ κ' μ : Type) [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ], ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F) (j : ι → ι') (m : κ → κ' → F), 0 < aux_sym_219 w A → 0 < aux_sym_219 w A' →
    (∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a') → (∀ α b, A' (j α) (.inr b) = A α (.inr b)) →
    aux_sym_219 w A * aux_sym_219 w (fun α => A' α ∘ .inl) ≤ aux_decl_754 w N * (aux_sym_219 w A' * aux_sym_219 w fun α => A α ∘ .inl)

def AuxNs1533 : Prop := ∀ (r : ℕ) (N : Seminorm ℝ (Fin r → ℝ)) (ε : ℝ), 0 < ε → (∀ x, N x = 0 → x = 0) →
  (∀ θ : Fin r → ℤ, θ ≠ 0 → ∃ x, N x ≤ 1 ∧ ε ≤ |∑ a, θ a * x a|) →
  ∃ e : Fin r → Fin r → ℤ, (Matrix.of e).det ≠ 0 ∧ ∀ b, N (fun a => e b a) ≤ 3 ^ r / ε

def matrixDetDef_34 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (M : Nat.Primes → Matrix κ κ ℚ),
  (Set.range M).Finite → (∀ q, (M q).det ≠ 0) → ∃ B : Matrix κ κ ℚ, B.det ≠ 0 ∧
    ∀ (q : Nat.Primes) a b, padicNorm q ((M q * B) a b) ≤ 1 ∧ padicNorm q ((M q * B)⁻¹ a b) ≤ 1

def matrixDetCardDef_4 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (M : Nat.Primes → Matrix κ κ ℚ)
  (M' : Matrix κ κ ℚ) (ε : ℝ), (Set.range M).Finite → (∀ q, (M q).det ≠ 0) → M'.det ≠ 0 → 0 < ε →
  (∃ θ : κ → ℚ, θ ≠ 0 ∧ (∀ (q : Nat.Primes) a, padicNorm q (Matrix.vecMul θ (M q)⁻¹ a) ≤ 1) ∧
    ∀ a, |((Matrix.vecMul θ M'⁻¹ a : ℚ) : ℝ)| ≤ ε) ∨
  ∃ e : Matrix κ κ ℚ, e.det ≠ 0 ∧ (∀ (q : Nat.Primes) a b, padicNorm q ((M q * e) a b) ≤ 1) ∧
    ∀ a b, |(((M' * e) a b : ℚ) : ℝ)| ≤ 3 ^ Fintype.card κ / ε

section
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
def aux_sym_6468 (f g : ι → K) (v : Derivation ℚ K K) : K := ∑ i, g i * (v (f i) / f i)
def derivationSumDef_16 (f g : ι → K) (v h : Derivation ℚ K K) : K :=
  ∑ i, (h (g i) * (v (f i) / f i) - v (g i) * (h (f i) / f i))
def derivationSubmoduleDef (W : Submodule K (Derivation ℚ K K)) : Prop := ∀ v ∈ W, ∀ h ∈ W, ⁅v, h⁆ ∈ W
end

def derivationDef_72 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (f g : ι → K) (v h : Derivation ℚ K K),
  aux_sym_6468 f g v = 0 → aux_sym_6468 f g h = 0 → aux_sym_6468 f g ⁅v, h⁆ = derivationSumDef_16 f g v h

def derivationMatrixDetDef_6 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (W : Submodule K (Derivation ℚ K K))
  (f g : ι → K), derivationSubmoduleDef W → (∃ i, g i = 1) → (∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i) →
  (∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) →
  ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K), r < Fintype.card ι ∧ c + 2 ≤ 2 * Fintype.card ι ∧
    LinearIndependent K b ∧ Submodule.span K (Set.range b) = W ∧
    derivationSubmoduleDef (Submodule.span K (Set.range fun a => b (.inl (.inl a)))) ∧ (∀ x, aux_sym_6468 f g (b (.inl x)) = 0) ∧
    aux_sym_6468 f g (b (.inr ())) ≠ 0 ∧ (∀ a x, aux_sym_6468 f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) ∧
    (Matrix.of fun a a' => aux_sym_6468 f g ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def AuxNs3951 : Prop := matrixDetDef_7 → matrixDetSumDef_2 ∧ matrixDetSumDef_5 ∧ sumDef_106
def auxDef_7444 : Prop := AuxNs1533 → matrixDetDef_34 → matrixDetCardDef_4
def auxDef_5653 : Prop := derivationDef_72 → derivationMatrixDetDef_6

end aux_sym_5167.V.aux_sym_6479
