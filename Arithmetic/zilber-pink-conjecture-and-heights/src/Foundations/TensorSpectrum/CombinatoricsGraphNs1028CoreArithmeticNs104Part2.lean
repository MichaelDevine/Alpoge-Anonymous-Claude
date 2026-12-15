module
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028ProdEq388Part2

@[expose] public section

namespace CombinatoricsGraphNs1028
open Finset TensorSpectrum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

structure CoreArithmeticNs104 (W : Type) (z : ℕ) where
  s : ℕ
  A : ℕ
  S : ℕ
  enc : Fin z ↪ W
  hs : 1 ≤ s

variable {E W O : Type} [Field E] [Fintype W] [Inhabited W] [Inhabited O]
  {Λ Λ' ι α β X X' R R' N : Type} {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {Γ : CoreArithmeticNs104 W z}

def CoreArithmeticNs104.matrix_linear_le_lem_4 (Γ : CoreArithmeticNs104 W z) (c : ℕ) := 2 ^ c * (Γ.S + z ^ c)
def CoreArithmeticNs104.up (Γ : CoreArithmeticNs104 W z) (c : ℕ) : CoreArithmeticNs104 W z :=
  ⟨2 ^ c * Γ.s, Γ.A + c, Γ.matrix_linear_le_lem_4 c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
lemma core_arithmetic_eq_lem_192 (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := by
  exact Nat.pow_le_pow_right (by norm_num) h
lemma combinatorics_graph_le_lem_2542 (h : c ≤ c') : Γ.matrix_linear_le_lem_4 c ≤ Γ.matrix_linear_le_lem_4 c' := by
  have := hz.out
  unfold CoreArithmeticNs104.matrix_linear_le_lem_4
  gcongr <;> omega
lemma core_arithmetic_le_lem_4752 : z ^ c ≤ Γ.matrix_linear_le_lem_4 c :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
lemma core_arithmetic_le_lem_6694 (n) : n * Γ.matrix_linear_le_lem_4 c ≤ Γ.matrix_linear_le_lem_4 (n + c) := by
  have := hz.out
  unfold CoreArithmeticNs104.matrix_linear_le_lem_4
  rw [pow_add, ← mul_assoc]
  gcongr
  · exact Nat.lt_two_pow_self.le
  · omega
lemma core_arithmetic_le_lem_6606 {a b} (h : a ≤ Γ.matrix_linear_le_lem_4 c) (h' : b ≤ Γ.matrix_linear_le_lem_4 c') : a + b ≤ Γ.matrix_linear_le_lem_4 (2 + (c + c')) := by
  have h1 := combinatorics_graph_le_lem_2542 (Γ := Γ) (Nat.le_add_right c c')
  have h2 := combinatorics_graph_le_lem_2542 (Γ := Γ) (Nat.le_add_left c' c)
  have h3 := core_arithmetic_le_lem_6694 (Γ := Γ) (c := c + c') 2
  omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {h_step_hyp_57264 : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (h_step_hyp_57264 → O → W) → E} {PolynomialRingsNs1332 : (h_step_hyp_57264 ⊕ R → O → W) → (X → Λ → W) → E}

end
end CombinatoricsGraphNs1028
