module
public import Mathlib

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664
open Module

def combinatorics_graph_le_lem_16 {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ) (A : ι → κ → F) : ℝ :=
  ⨆ f : κ → ι, w (Matrix.of fun b a => A (f b) a).det

open Classical in
def matrixLinearDef_886 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (N : ℝ) : ℝ := if IsNonarchimedean w then 1 else N

def MatrixDetStruct2 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ],
  ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F), 0 < combinatorics_graph_le_lem_16 w A →
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧ (∀ b α, w (c b α) ≤ matrixLinearDef_886 w N) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ combinatorics_graph_le_lem_16 w A * (w P.det * w R.det)

def IsMatrixDetSumExistsPred4 : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ], ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : μ → τ → F)
    (l : τ → ι), 0 < combinatorics_graph_le_lem_16 w A → (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) ≤
      matrixLinearDef_886 w N * combinatorics_graph_le_lem_16 w A

def IsMatrixDetSumExistsPred6 : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ], ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F)
    (l r : τ → ι), 0 < combinatorics_graph_le_lem_16 w A → (∀ t, w (c t) ≤ 1) →
    (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) ^ 2 ≤
      matrixLinearDef_886 w N * combinatorics_graph_le_lem_16 w A ^ 2

def IsSumExistsPred58 : Prop := ∀ (ι ι' κ κ' μ : Type) [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ], ∃ N : ℝ, ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F) (j : ι → ι') (m : κ → κ' → F), 0 < combinatorics_graph_le_lem_16 w A → 0 < combinatorics_graph_le_lem_16 w A' →
    (∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a') → (∀ α b, A' (j α) (.inr b) = A α (.inr b)) →
    combinatorics_graph_le_lem_16 w A * combinatorics_graph_le_lem_16 w (fun α => A' α ∘ .inl) ≤ matrixLinearDef_886 w N * (combinatorics_graph_le_lem_16 w A' * combinatorics_graph_le_lem_16 w fun α => A α ∘ .inl)

def MatrixLinearNs590 : Prop := ∀ (r : ℕ) (N : Seminorm ℝ (Fin r → ℝ)) (ε : ℝ), 0 < ε → (∀ x, N x = 0 → x = 0) →
  (∀ θ : Fin r → ℤ, θ ≠ 0 → ∃ x, N x ≤ 1 ∧ ε ≤ |∑ a, θ a * x a|) →
  ∃ e : Fin r → Fin r → ℤ, (Matrix.of e).det ≠ 0 ∧ ∀ b, N (fun a => e b a) ≤ 3 ^ r / ε

def PadicNormMatrixDetStruct2 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (M : Nat.Primes → Matrix κ κ ℚ),
  (Set.range M).Finite → (∀ q, (M q).det ≠ 0) → ∃ B : Matrix κ κ ℚ, B.det ≠ 0 ∧
    ∀ (q : Nat.Primes) a b, padicNorm q ((M q * B) a b) ≤ 1 ∧ padicNorm q ((M q * B)⁻¹ a b) ≤ 1

def PadicNormMatrixDetStruct : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (M : Nat.Primes → Matrix κ κ ℚ)
  (M' : Matrix κ κ ℚ) (ε : ℝ), (Set.range M).Finite → (∀ q, (M q).det ≠ 0) → M'.det ≠ 0 → 0 < ε →
  (∃ θ : κ → ℚ, θ ≠ 0 ∧ (∀ (q : Nat.Primes) a, padicNorm q (Matrix.vecMul θ (M q)⁻¹ a) ≤ 1) ∧
    ∀ a, |((Matrix.vecMul θ M'⁻¹ a : ℚ) : ℝ)| ≤ ε) ∨
  ∃ e : Matrix κ κ ℚ, e.det ≠ 0 ∧ (∀ (q : Nat.Primes) a b, padicNorm q ((M q * e) a b) ≤ 1) ∧
    ∀ a b, |(((M' * e) a b : ℚ) : ℝ)| ≤ 3 ^ Fintype.card κ / ε

section
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
def sumDef_378 (f g : ι → K) (v : Derivation ℚ K K) : K := ∑ i, g i * (v (f i) / f i)
def submoduleSumDef_2 (f g : ι → K) (v h : Derivation ℚ K K) : K :=
  ∑ i, (h (g i) * (v (f i) / f i) - v (g i) * (h (f i) / f i))
def IsSubmoduleMemPred (W : Submodule K (Derivation ℚ K K)) : Prop := ∀ v ∈ W, ∀ h ∈ W, ⁅v, h⁆ ∈ W
end

def MatrixLinearStruct192 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (f g : ι → K) (v h : Derivation ℚ K K),
  sumDef_378 f g v = 0 → sumDef_378 f g h = 0 → sumDef_378 f g ⁅v, h⁆ = submoduleSumDef_2 f g v h

def LinIndepSubmoduleCardStruct2 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (W : Submodule K (Derivation ℚ K K))
  (f g : ι → K), IsSubmoduleMemPred W → (∃ i, g i = 1) → (∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i) →
  (∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) →
  ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K), r < Fintype.card ι ∧ c + 2 ≤ 2 * Fintype.card ι ∧
    LinearIndependent K b ∧ Submodule.span K (Set.range b) = W ∧
    IsSubmoduleMemPred (Submodule.span K (Set.range fun a => b (.inl (.inl a)))) ∧ (∀ x, sumDef_378 f g (b (.inl x)) = 0) ∧
    sumDef_378 f g (b (.inr ())) ≠ 0 ∧ (∀ a x, sumDef_378 f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) ∧
    (Matrix.of fun a a' => sumDef_378 f g ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def AbelianHeightsNs334 : Prop := MatrixDetStruct2 → IsMatrixDetSumExistsPred4 ∧ IsMatrixDetSumExistsPred6 ∧ IsSumExistsPred58
def IsMatrixLinearEqPred1028 : Prop := MatrixLinearNs590 → PadicNormMatrixDetStruct2 → PadicNormMatrixDetStruct
def IsMatrixLinearEqPred762 : Prop := MatrixLinearStruct192 → LinIndepSubmoduleCardStruct2

end Arithmetic2.V.MatrixLinearNs1664
