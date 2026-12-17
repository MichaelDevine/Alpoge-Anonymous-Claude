module
public import Foundations.Finset.FinsetMod9

@[expose] public section

namespace aux_sym_10366
open Finset aux_sym_6343
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

structure aux_sym_190 (W : Type) (z : ℕ) where
  s : ℕ
  A : ℕ
  S : ℕ
  enc : Fin z ↪ W
  hs : 1 ≤ s

variable {E W O : Type} [Field E] [Fintype W] [Inhabited W] [Inhabited O]
  {Λ Λ' ι α β X X' R R' N : Type} {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {Γ : aux_sym_190 W z}

def aux_sym_190.aux_decl_53 (Γ : aux_sym_190 W z) (c : ℕ) := 2 ^ c * (Γ.S + z ^ c)
def aux_sym_190.up (Γ : aux_sym_190 W z) (c : ℕ) : aux_sym_190 W z :=
  ⟨2 ^ c * Γ.s, Γ.A + c, Γ.aux_decl_53 c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
lemma aux_decl_287 (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := by
  exact Nat.pow_le_pow_right (by norm_num) h
lemma aux_lem_27392 (h : c ≤ c') : Γ.aux_decl_53 c ≤ Γ.aux_decl_53 c' := by
  have := hz.out
  unfold aux_sym_190.aux_decl_53
  gcongr <;> omega
lemma aux_sym_7684 : z ^ c ≤ Γ.aux_decl_53 c :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
lemma aux_sym_10792 (n) : n * Γ.aux_decl_53 c ≤ Γ.aux_decl_53 (n + c) := by
  have := hz.out
  unfold aux_sym_190.aux_decl_53
  rw [pow_add, ← mul_assoc]
  gcongr
  · exact Nat.lt_two_pow_self.le
  · omega
lemma aux_lem_32305 {a b} (h : a ≤ Γ.aux_decl_53 c) (h' : b ≤ Γ.aux_decl_53 c') : a + b ≤ Γ.aux_decl_53 (2 + (c + c')) := by
  have h1 := aux_lem_27392 (Γ := Γ) (Nat.le_add_right c c')
  have h2 := aux_lem_27392 (Γ := Γ) (Nat.le_add_left c' c)
  have h3 := aux_sym_10792 (Γ := Γ) (c := c + c') 2
  omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {h_step_50681 : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (h_step_50681 → O → W) → E} {aux_sym_6097 : (h_step_50681 ⊕ R → O → W) → (X → Λ → W) → E}

end
end aux_sym_10366
