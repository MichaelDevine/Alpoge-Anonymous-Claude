module

public import Proofs.CoreArithmetic.PlaquetteModelsTendstoCardNcard

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.Place
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {O P Q G J J' : Type}

abbrev matrix_linear_eq_lem_120 [Fintype O] (φ : O → Option P) (v : O → F) (p : P) : F := IsSumEqZeroPred6 (fun _ => 1) φ v (some p)

def CoreArithmeticNs1640 (φ : O → Option P) : Prop := ∀ a b p, φ a = some p → φ b = some p → a = b

section
variable [Fintype O] {φ : O → Option P} {v : O → F} {p : P}

lemma sum_eq_lem_1126 (φ : O → Option P) (v : O → F) (p : P) : matrix_linear_eq_lem_120 φ v p = ∑ o, propIndicator (φ o = some p) * v o := by
  simp [matrix_linear_eq_lem_120, IsSumEqZeroPred6]

lemma core_arithmetic_eq_zero_lem_294 (h : CoreArithmeticNs1640 φ) {o : O} (e : φ o = some p) : matrix_linear_eq_lem_120 φ v p = v o := by
  rw [sum_eq_lem_1126, Fintype.sum_eq_single o fun o' n => by rw [core_arithmetic_eq_zero_lem_742 fun e' => n (h _ _ _ e' e), zero_mul]]
  simp [e]

lemma core_arithmetic_exists_lem_188 (e : ∀ o, φ o ≠ some p) : matrix_linear_eq_lem_120 φ v p = 0 := by
  rw [sum_eq_lem_1126]; exact sum_eq_zero fun o _ => by rw [core_arithmetic_eq_zero_lem_742 (e o), zero_mul]

lemma core_arithmetic_iff_lem_704 (e : matrix_linear_eq_lem_120 φ v p = 1) : ∃ o, φ o = some p := by
  by_contra h
  rw [core_arithmetic_exists_lem_188 fun o e => h ⟨o, e⟩] at e
  exact zero_ne_one e

lemma core_arithmetic_eq_lem_18080 {φ' : O → Option Q} {q : Q} (e : ∀ o, φ o = some p ↔ φ' o = some q) : matrix_linear_eq_lem_120 φ v p = matrix_linear_eq_lem_120 φ' v q := by
  simp only [sum_eq_lem_1126, e]

lemma core_arithmetic_eq_lem_25262 [Fintype P] (φ : O → Option P) (ψ : P → Option Q) (v : O → F) (q : Q) :
    matrix_linear_eq_lem_120 ψ (matrix_linear_eq_lem_120 φ v) q = matrix_linear_eq_lem_120 (fun o => (φ o).bind ψ) v q := by
  simp only [sum_eq_lem_1126, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  cases h : φ o with
  | none => simp
  | some p => simp [tensor_liouville_eq_lem_104]
end

def artin_galois_eq_lem_6632 (Ψ : O → Option (G × (J ⊕ P))) (o : O) : Option (G × J) :=
  (Ψ o).bind fun p => p.2.elim (fun s => some (p.1, s)) fun _ => none

lemma abs_iff_lem_54 {Ψ : O → Option (G × (J ⊕ P))} {o : O} {p : G × J} : artin_galois_eq_lem_6632 Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold artin_galois_eq_lem_6632
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma CoreArithmeticNs1640.artin_galois_eq_lem_6632 {Ψ : O → Option (G × (J ⊕ P))} (h : CoreArithmeticNs1640 Ψ) : CoreArithmeticNs1640 (artin_galois_eq_lem_6632 Ψ) := fun a b p e e' =>
  h a b _ (abs_iff_lem_54.1 e) (abs_iff_lem_54.1 e')

def val_mem_lem (Ψ : O → Option (G × (J ⊕ P))) (h_step_hyp_19362 : G × J → Option (G × Q)) (o : O) : Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p => p.2.elim (fun s => (h_step_hyp_19362 (p.1, s)).map (Prod.map id .inl)) fun j => some (p.1, .inr j)

section
variable {Ψ : O → Option (G × (J ⊕ P))} {h_step_hyp_19362 : G × J → Option (G × Q)} {o : O} {g : G}

lemma abs_iff_lem_200 {q : Q} : val_mem_lem Ψ h_step_hyp_19362 o = some (g, .inl q) ↔ (artin_galois_eq_lem_6632 Ψ o).bind h_step_hyp_19362 = some (g, q) := by
  unfold val_mem_lem artin_galois_eq_lem_6632
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma abs_iff_lem_46 {j : P} : val_mem_lem Ψ h_step_hyp_19362 o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold val_mem_lem
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma CoreArithmeticNs1640.val_mem_lem (h : CoreArithmeticNs1640 Ψ) (h' : CoreArithmeticNs1640 h_step_hyp_19362) : CoreArithmeticNs1640 (val_mem_lem Ψ h_step_hyp_19362) := by
  rintro a b ⟨g, q | j⟩ e e'
  · obtain ⟨p, e1, e2⟩ := Option.bind_eq_some_iff.1 (abs_iff_lem_200.1 e)
    obtain ⟨p', matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := Option.bind_eq_some_iff.1 (abs_iff_lem_200.1 e')
    obtain rfl := h' _ _ _ e2 matrix_linear_eq_lem_662
    exact h.artin_galois_eq_lem_6632 _ _ _ e1 matrix_linear_eq_lem_9940
  · exact h _ _ _ (abs_iff_lem_46.1 e) (abs_iff_lem_46.1 e')

lemma abs_ne_lem_30 (h : Ψ o ≠ none) (h' : ∀ p, artin_galois_eq_lem_6632 Ψ o = some p → h_step_hyp_19362 p ≠ none) : val_mem_lem Ψ h_step_hyp_19362 o ≠ none := by
  unfold val_mem_lem
  rcases e : Ψ o with _ | ⟨g, s | s⟩
  · exact absurd e h
  · simpa using h' (g, s) (abs_iff_lem_54.2 e)
  · simp

variable [Fintype O] [Fintype G] [Fintype J] (v : O → F)
lemma core_arithmetic_eq_lem_15066 (q : Q) : matrix_linear_eq_lem_120 (val_mem_lem Ψ h_step_hyp_19362) v (g, .inl q) = matrix_linear_eq_lem_120 h_step_hyp_19362 (matrix_linear_eq_lem_120 (artin_galois_eq_lem_6632 Ψ) v) (g, q) := by
  rw [core_arithmetic_eq_lem_25262]; exact core_arithmetic_eq_lem_18080 fun _ => abs_iff_lem_200
lemma core_arithmetic_eq_lem_23430 (j : P) : matrix_linear_eq_lem_120 (val_mem_lem Ψ h_step_hyp_19362) v (g, .inr j) = matrix_linear_eq_lem_120 Ψ v (g, .inr j) := core_arithmetic_eq_lem_18080 fun _ => abs_iff_lem_46
lemma core_arithmetic_eq_lem_24656 (p : G × J) : matrix_linear_eq_lem_120 (artin_galois_eq_lem_6632 Ψ) v p = matrix_linear_eq_lem_120 Ψ v (p.1, .inl p.2) := core_arithmetic_eq_lem_18080 fun _ => abs_iff_lem_54
end

def tac_step_26 {T : ℕ} (d : P → BitHypercube T) (φ : BitHypercube T → J → Option P) (o : BitHypercube T × J) : Option (BitHypercube T × P) :=
  (φ o.1 o.2).map fun p => (o.1 + d p, p)

section
variable {T : ℕ} {d : P → BitHypercube T} {φ : BitHypercube T → J → Option P}
lemma abelian_heights_eq_of_deriv_lem_2 {o : BitHypercube T × J} {p : BitHypercube T × P} : tac_step_26 d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1 + d p.2 = p.1 := by
  unfold tac_step_26
  cases φ o.1 o.2 with
  | none => simp
  | some s => simp only [Option.map_some, Option.some.injEq, Prod.ext_iff]; grind

lemma CoreArithmeticNs1640.tac_step_26 (h : ∀ g, CoreArithmeticNs1640 (φ g)) : CoreArithmeticNs1640 (tac_step_26 d φ) := by
  rintro ⟨g, a⟩ ⟨g', b⟩ p e e'
  obtain ⟨e1, e2⟩ := abelian_heights_eq_of_deriv_lem_2.1 e
  obtain ⟨matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := abelian_heights_eq_of_deriv_lem_2.1 e'
  obtain rfl : g = g' := add_right_cancel (e2.trans matrix_linear_eq_lem_662.symm)
  exact congrArg _ (h g a b _ e1 matrix_linear_eq_lem_9940)

lemma core_arithmetic_eq_lem_10730 [Fintype J] (v : BitHypercube T × J → F) (g : BitHypercube T) (p : P) :
    matrix_linear_eq_lem_120 (tac_step_26 d φ) v (g + d p, p) = matrix_linear_eq_lem_120 (φ g) (fun a => v (g, a)) p := by
  simp only [sum_eq_lem_1126, abelian_heights_eq_of_deriv_lem_2, Fintype.sum_prod_type, add_left_inj]
  rw [Fintype.sum_eq_single g fun g' n => by simp [n]]
  simp
end

end
end PlacedTensorLiouville.PlaquetteModels.Place
