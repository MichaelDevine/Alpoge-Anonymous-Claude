module

public import Proofs.General.EnnrealNnrealDefs
public import Proofs.Measure.MeasureMatrixFilterDefs5

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs5466
open aux_sym_279

variable {A : aux_sym_279} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem eq_of_matrix_lem_451 {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : matrixLogFinsetDef (q • g) = matrixLogFinsetDef g := by
  simp [matrixLogFinsetDef, hq]

theorem eq_of_matrix_lem_16 (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : matrixLogFinsetDef (g.submatrix f id) = matrixLogFinsetDef g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem eq_of_matrix_lem_752 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    matrixLogFinsetDef (Matrix.fromRows g g') = matrixLogFinsetDef g + matrixLogFinsetDef g' := by
  simp only [matrixLogFinsetDef, Fintype.sum_sum_type]; rfl

theorem matrix_eq_lem_336 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    matrixLogFinsetDef (Matrix.fromBlocks g 0 0 g') = matrixLogFinsetDef g + matrixLogFinsetDef g' := by
  simp [matrixLogFinsetDef, Finset.card_filter, Fintype.sum_sum_type]
  congr!

theorem matrix_log_eq_lem_2 [DecidableEq ι] : matrixLogFinsetDef (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have h (k : ι) : (Finset.univ.filter fun i => (1 : Matrix ι ι ℤ) k i ≠ 0) = {k} := by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [matrixLogFinsetDef, h, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two]
  simp

theorem matrix_injective_lem_15 [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec :=
  fun x y e => by simpa using e

structure AuxNs207 (A : aux_sym_279) : Type 1 where
  {ι : Type}
  {κ₁ : Type}
  {κ₂ : Type}
  [fin : Fintype ι]
  [aux_sym_4056 : Fintype κ₁]
  [aux_sym_2722 : Fintype κ₂]
  S : A.M.Sub ι
  word : A.AuxNs457 S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  R : ℕ
  one_le : 1 ≤ R
  bound : ∀ k i, (g k i).natAbs ≤ R
attribute [instance] AuxNs207.fin AuxNs207.aux_sym_4056 AuxNs207.aux_sym_2722

namespace AuxNs207
variable (p p' : AuxNs207 A)

theorem aux_lem_15226 : A.AuxNs457 (aux_sym_4418 p.g p.S) := of_matrix_lem_316 _ p.word
def auxDef_184 : AuxNs199 A := aux_sym_205 p.S p.word
def auxDef_179 : AuxNs199 A :=
  aux_sym_205 (aux_sym_8652 (aux_sym_4418 p.g p.S)) (of_matrix_lem_316 _ p.aux_lem_15226) + aux_sym_205 (flat (aux_sym_4418 p.g p.S)) (of_matrix_lem_107 _ p.aux_lem_15226)
def val : ℝ := A.aux_sym_358 p.g p.S + A.aux_sym_358 (aux_sym_2340 p.κ₁ p.κ₂) (aux_sym_4418 p.g p.S) - aux_sym_3844.aux_sym_6360 p.S * Real.log p.R - matrixLogFinsetDef p.g

def aux_sym_226 (q : ℕ) (hq : 1 ≤ q) : AuxNs207 A where
  S := p.S
  word := p.word
  g := (q : ℤ) • p.g
  inj x y h := p.inj (by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at h
    exact smul_right_injective _ (by omega) h)
  R := q * p.R
  one_le := Nat.mul_pos hq p.one_le
  bound k i := by
    rw [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left q (p.bound k i)

theorem aux_eq_lem_4117 (q : ℕ) (hq : 1 ≤ q) : (p.aux_sym_226 q hq).auxDef_179 = p.auxDef_179 := by
  have h : aux_sym_4418 ((q : ℤ) • p.g) p.S = aux_sym_4418 p.g p.S := eq_of_matrix_lem_485 (by omega) _ _
  exact congrArg₂ _ (aux_eq_lem_16480 (congrArg _ h) _ _) (aux_eq_lem_16480 (congrArg _ h) _ _)

theorem aux_eq_lem_4565 (q : ℕ) (hq : 1 ≤ q) : (p.aux_sym_226 q hq).val = p.val := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have hR := p.one_le
  change A.aux_sym_358 ((q : ℤ) • p.g) p.S + A.aux_sym_358 (aux_sym_2340 p.κ₁ p.κ₂) (aux_sym_4418 ((q : ℤ) • p.g) p.S) -
    aux_sym_3844.aux_sym_6360 p.S * Real.log (q * p.R : ℕ) - matrixLogFinsetDef ((q : ℤ) • p.g) = _
  rw [log_eq_of_matrix_lem hq p.inj p.word, eq_of_matrix_lem_485 hq', eq_of_matrix_lem_451 hq', Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), val]
  ring

abbrev aux_sym_6674 : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem aux_lem_18421 : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.aux_sym_6674 p').symm id).mulVec := by
  intro x y h
  have h' : (Matrix.fromBlocks p.g 0 0 p'.g).mulVec x = (Matrix.fromBlocks p.g 0 0 p'.g).mulVec y :=
    (p.aux_sym_6674 p').symm.surjective.injective_comp_right h
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h'
  rw [← Sum.elim_comp_inl_inr x, ← Sum.elim_comp_inl_inr y, p.inj (congrArg (· ∘ Sum.inl) h'),
    p'.inj (congrArg (· ∘ Sum.inr) h')]

def add (h : p'.R = p.R) : AuxNs207 A where
  S := aux_decl_764 p.S p'.S
  word := aux_lem_33532 p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.aux_sym_6674 p').symm id
  inj := p.aux_lem_18421 p'
  R := p.R
  one_le := p.one_le
  bound := by
    rintro ((k | k) | (k | k)) (i | i)
    exacts [p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _,
      p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _]

theorem aux_eq_lem_16578 (h : p'.R = p.R) :
    aux_sym_4418 (p.add p' h).g (p.add p' h).S = aux_decl_290 (p.aux_sym_6674 p') (aux_decl_764 (aux_sym_4418 p.g p.S) (aux_sym_4418 p'.g p'.S)) :=
  (eq_of_matrix_lem_444 _ _ _).trans (congrArg _ (matrix_eq_lem_195 _ _ _ _))

theorem aux_eq_lem_11336 (h : p'.R = p.R) : (p.add p' h).auxDef_179 = p.auxDef_179 + p'.auxDef_179 := by
  rw [auxDef_179, auxDef_179, auxDef_179, add_add_add_comm]
  refine congrArg₂ _ (aux_eq_lem_16480 ?_ _ _) (aux_eq_lem_16480 ?_ _ _)
  · rw [aux_eq_lem_16578]; exact aux_eq_lem_9592 _ _
  · rw [aux_eq_lem_16578]; exact aux_eq_lem_10357 _ _

theorem matrix_lem_16 : aux_sym_2340 (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (aux_sym_2340 p.κ₁ p.κ₂) 0 0 (aux_sym_2340 p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.aux_sym_6674 p').symm := by
  ext (i | i) ((j | j) | (j | j)) <;> simp [aux_sym_2340]
  all_goals congr 1; simp

theorem aux_lem_530 (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have h₁ : A.aux_sym_358 (p.add p' h).g (p.add p' h).S = A.aux_sym_358 p.g p.S + A.aux_sym_358 p'.g p'.S := by
    rw [← matrix_eq_lem_49 _ _ p.word p'.word, ← eq_of_matrix_lem_182 (.refl _) (p.aux_sym_6674 p'), aux_eq_lem_1975]; rfl
  have h₂ : A.aux_sym_358 (aux_sym_2340 _ _) (aux_sym_4418 (p.add p' h).g (p.add p' h).S) =
      A.aux_sym_358 (aux_sym_2340 _ _) (aux_sym_4418 p.g p.S) + A.aux_sym_358 (aux_sym_2340 _ _) (aux_sym_4418 p'.g p'.S) := by
    rw [aux_eq_lem_16578, ← matrix_eq_lem_49 _ _ p.aux_lem_15226 p'.aux_lem_15226, ← eq_of_matrix_lem_182 (p.aux_sym_6674 p') (.refl _), ← matrix_lem_16]; rfl
  have h₃ : aux_sym_3844.aux_sym_6360 (p.add p' h).S = aux_sym_3844.aux_sym_6360 p.S + aux_sym_3844.aux_sym_6360 p'.S := aux_sym_3844.aux_eq_lem_431 _ _
  have h₄ : matrixLogFinsetDef (p.add p' h).g = matrixLogFinsetDef p.g + matrixLogFinsetDef p'.g :=
    (eq_of_matrix_lem_16 _ _).trans (matrix_eq_lem_336 _ _)
  have h₅ : (p.add p' h).R = p.R := rfl
  rw [val, val, val, h₁, h₂, h₃, h₄, h₅, h]
  ring

end AuxNs207

def AuxNs231 (a b : AuxNs199 A) (v : ℝ) : Prop := ∃ p : AuxNs207 A, p.auxDef_184 = a ∧ p.auxDef_179 = b ∧ v ≤ p.val

theorem AuxNs231.mono {a b : AuxNs199 A} {v v' : ℝ} (h : AuxNs231 a b v) (aux_sym_6589 : v' ≤ v) : AuxNs231 a b v' := by
  obtain ⟨p, h₁, h₂, h₃⟩ := h
  exact ⟨p, h₁, h₂, aux_sym_6589.trans h₃⟩

theorem AuxNs231.add {a b a' b' : AuxNs199 A} {v v' : ℝ} (h : AuxNs231 a b v) (h' : AuxNs231 a' b' v') : AuxNs231 (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, h⟩ := h
  obtain ⟨p', rfl, rfl, h'⟩ := h'
  have hR : (p'.aux_sym_226 p.R p.one_le).R = (p.aux_sym_226 p'.R p'.one_le).R := mul_comm _ _
  refine ⟨(p.aux_sym_226 p'.R p'.one_le).add (p'.aux_sym_226 p.R p.one_le) hR, rfl, ?_, ?_⟩
  · rw [AuxNs207.aux_eq_lem_11336, AuxNs207.aux_eq_lem_4117, AuxNs207.aux_eq_lem_4117]
  · rw [AuxNs207.aux_lem_530, AuxNs207.aux_eq_lem_4565, AuxNs207.aux_eq_lem_4565]
    exact add_le_add h h'

theorem AuxNs231.aux_sym_4418 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.AuxNs457 S) :
    AuxNs231 (aux_sym_205 S h) (aux_sym_205 (aux_sym_4418 g S) (of_matrix_lem_316 _ h)) (A.aux_sym_358 g S - aux_sym_3844.aux_sym_6360 S * Real.log (aux_sym_109 g) - matrixLogFinsetDef g) := by
  set g' : Matrix (κ ⊕ Empty) ι ℤ := Matrix.fromRows g 0 with hg'
  have hp : aux_sym_2340 κ Empty * g' = g := by
    ext k i; simp [Matrix.mul_apply, aux_sym_2340, hg']
  refine ⟨⟨S, h, g', fun x y e => hg ?_, max 1 (aux_sym_109 g), le_max_left _ _, ?_⟩, rfl, ?_, ?_⟩
  · rw [← hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  · rintro (k | k) i
    · exact le_max_of_le_right (Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (k, i)))
    · exact k.elim
  · rw [AuxNs207.auxDef_179, aux_eq_zero_lem_1107 (S := flat _), add_zero]
    exact aux_eq_lem_16480 ((aux_eq_lem_5628 _ g' S).symm.trans (congrArg (aux_sym_279.aux_sym_4418 · S) hp)) _ _
  · have h₁ := le_of_matrix_lem_73 (aux_sym_2340 κ Empty) g' h
    have h₂ : Real.log (max 1 (aux_sym_109 g) : ℕ) = Real.log (aux_sym_109 g) := by
      rcases aux_sym_109 g with _ | n <;> simp
    have h₃ : matrixLogFinsetDef g' = matrixLogFinsetDef g := by rw [hg', eq_of_matrix_lem_752]; simp [matrixLogFinsetDef]
    rw [hp] at h₁
    change _ ≤ A.aux_sym_358 g' S + A.aux_sym_358 (aux_sym_2340 κ Empty) (aux_sym_279.aux_sym_4418 g' S) - aux_sym_3844.aux_sym_6360 S * Real.log (max 1 (aux_sym_109 g) : ℕ) -
      matrixLogFinsetDef g'
    rw [h₂, h₃]
    linarith

theorem AuxNs231.aux_sym_23 {S : A.M.Sub (ι ⊕ κ)} (h : A.AuxNs457 S) :
    AuxNs231 (aux_sym_205 S h) (aux_sym_205 (flat S) (of_matrix_lem_107 _ h) + aux_sym_205 (aux_sym_8652 S) (of_matrix_lem_316 _ h))
      (A.aux_sym_358 (aux_sym_2340 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  refine ⟨⟨S, h, 1, matrix_injective_lem_15, 1, le_rfl, fun k i => ?_⟩, rfl, ?_, ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · rw [AuxNs207.auxDef_179, add_comm]
    exact congrArg₂ _ (aux_eq_lem_16480 (congrArg _ (aux_eq_lem_16298 S)) _ _) (aux_eq_lem_16480 (congrArg _ (aux_eq_lem_16298 S)) _ _)
  · have h₁ := aux_le_lem_8962 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    change _ ≤ A.aux_sym_358 1 S + A.aux_sym_358 (aux_sym_2340 ι κ) (aux_sym_279.aux_sym_4418 1 S) - aux_sym_3844.aux_sym_6360 S * Real.log (1 : ℕ) - matrixLogFinsetDef 1
    rw [aux_eq_lem_16298, matrix_log_eq_lem_2, Nat.cast_one, Real.log_one]
    linarith

theorem AuxNs231.aux_sym_169 (c : AuxNs199 A) : ∃ w, AuxNs231 c c w := by
  classical
  induction c using AuxNs199.aux_sym_294 with | _ ι S h
  have h₁ := AuxNs231.aux_sym_4418 matrix_injective_lem_15 h
  exact ⟨_, aux_eq_lem_16480 (aux_eq_lem_16298 S) _ h ▸ h₁⟩

theorem AuxNs231.aux_sym_256 : AuxNs231 (0 : AuxNs199 A) 0 0 := by
  have h₁ := AuxNs231.aux_sym_23 (A := A) (ι := Empty) (κ := Empty) (S := ⊥) aux_sym_9692
  simp only [aux_eq_zero_lem_1107, add_zero] at h₁
  exact h₁.mono (by simpa using aux_le_lem_8962 _ aux_sym_9692)

theorem AuxNs231.aux_lem_143 {a b : AuxNs199 A} {v : ℝ} (h : AuxNs231 a b v) (n : ℕ) : AuxNs231 (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using AuxNs231.aux_sym_256
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add h

end aux_sym_4249.AuxNs5466
