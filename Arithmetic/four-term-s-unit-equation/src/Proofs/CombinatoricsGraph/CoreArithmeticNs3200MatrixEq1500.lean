module

public import Proofs.CoreArithmetic.CoreArithmeticNs3200ConvexMeasureNs4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs8

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3200
open MatrixLinearNs110

variable {A : MatrixLinearNs110} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem matrix_eq_lem_1500 {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : matrixLogPrimeDef (q • g) = matrixLogPrimeDef g := by
  simp [matrixLogPrimeDef, hq]

theorem matrix_eq_lem_60 (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : matrixLogPrimeDef (g.submatrix f id) = matrixLogPrimeDef g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem matrix_log_card_exists_lem (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    matrixLogPrimeDef (Matrix.fromRows g g') = matrixLogPrimeDef g + matrixLogPrimeDef g' := by
  simp only [matrixLogPrimeDef, Fintype.sum_sum_type]; rfl

theorem matrix_eq_lem_2924 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    matrixLogPrimeDef (Matrix.fromBlocks g 0 0 g') = matrixLogPrimeDef g + matrixLogPrimeDef g' := by
  simp [matrixLogPrimeDef, Finset.card_filter, Fintype.sum_sum_type]
  congr!

theorem matrix_log_card_ne_zero_lem [DecidableEq ι] : matrixLogPrimeDef (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have h (k : ι) : (Finset.univ.filter fun i => (1 : Matrix ι ι ℤ) k i ≠ 0) = {k} := by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [matrixLogPrimeDef, h, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two]
  simp

theorem matrix_inj_eq_lem_18 [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec :=
  fun x y e => by simpa using e

structure PolynomialRingsNs52 (A : MatrixLinearNs110) : Type 1 where
  {ι : Type}
  {κ₁ : Type}
  {κ₂ : Type}
  [fin : Fintype ι]
  [integrable_eq_fld_4 : Fintype κ₁]
  [integrable_eq_fld_2 : Fintype κ₂]
  S : A.M.Sub ι
  word : A.ConvexMeasureNs104 S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  R : ℕ
  one_le : 1 ≤ R
  bound : ∀ k i, (g k i).natAbs ≤ R
attribute [instance] PolynomialRingsNs52.fin PolynomialRingsNs52.integrable_eq_fld_4 PolynomialRingsNs52.integrable_eq_fld_2

namespace PolynomialRingsNs52
variable (p p' : PolynomialRingsNs52 A)

theorem combinatorics_graph_eq_lem_2802 : A.ConvexMeasureNs104 (IsAbsExistsPred156 p.g p.S) := matrix_eq_lem_2464 _ p.word
def coreArithmeticDef_66 : MatrixLinearNs62 A := IsSubmoduleIffPred p.S p.word
def combinatoricsGraphDef_28 : MatrixLinearNs62 A :=
  IsSubmoduleIffPred (core_arithmetic_eq_lem_20108 (IsAbsExistsPred156 p.g p.S)) (matrix_eq_lem_2464 _ p.combinatorics_graph_eq_lem_2802) + IsSubmoduleIffPred (flat (IsAbsExistsPred156 p.g p.S)) (matrix_eq_lem_860 _ p.combinatorics_graph_eq_lem_2802)
def val : ℝ := A.tau_2 p.g p.S + A.tau_2 (matrixDef_212 p.κ₁ p.κ₂) (IsAbsExistsPred156 p.g p.S) - ConvexMeasureNs826.matrixLinearDef_900 p.S * Real.log p.R - matrixLogPrimeDef p.g

def tensorLiouvilleDef_6 (q : ℕ) (hq : 1 ≤ q) : PolynomialRingsNs52 A where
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

theorem combinatorics_graph_eq_lem_1432 (q : ℕ) (hq : 1 ≤ q) : (p.tensorLiouvilleDef_6 q hq).combinatoricsGraphDef_28 = p.combinatoricsGraphDef_28 := by
  have h : IsAbsExistsPred156 ((q : ℤ) • p.g) p.S = IsAbsExistsPred156 p.g p.S := matrix_linear_eq_of_matrix_lem_754 (by omega) _ _
  exact congrArg₂ _ (core_arithmetic_eq_lem_25524 (congrArg _ h) _ _) (core_arithmetic_eq_lem_25524 (congrArg _ h) _ _)

theorem combinatorics_graph_ne_zero_lem_144 (q : ℕ) (hq : 1 ≤ q) : (p.tensorLiouvilleDef_6 q hq).val = p.val := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have hR := p.one_le
  change A.tau_2 ((q : ℤ) • p.g) p.S + A.tau_2 (matrixDef_212 p.κ₁ p.κ₂) (IsAbsExistsPred156 ((q : ℤ) • p.g) p.S) -
    ConvexMeasureNs826.matrixLinearDef_900 p.S * Real.log (q * p.R : ℕ) - matrixLogPrimeDef ((q : ℤ) • p.g) = _
  rw [log_abs_eq_of_matrix_lem hq p.inj p.word, matrix_linear_eq_of_matrix_lem_754 hq', matrix_eq_lem_1500 hq', Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), val]
  ring

abbrev polynomial_rings_eq_lem_4394 : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem matrix_linear_eq_zero_lem_930 : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.polynomial_rings_eq_lem_4394 p').symm id).mulVec := by
  intro x y h
  have h' : (Matrix.fromBlocks p.g 0 0 p'.g).mulVec x = (Matrix.fromBlocks p.g 0 0 p'.g).mulVec y :=
    (p.polynomial_rings_eq_lem_4394 p').symm.surjective.injective_comp_right h
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h'
  rw [← Sum.elim_comp_inl_inr x, ← Sum.elim_comp_inl_inr y, p.inj (congrArg (· ∘ Sum.inl) h'),
    p'.inj (congrArg (· ∘ Sum.inr) h')]

def add (h : p'.R = p.R) : PolynomialRingsNs52 A where
  S := matrix_linear_prop_lem_1388 p.S p'.S
  word := convex_measure_eq_lem_7706 p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.polynomial_rings_eq_lem_4394 p').symm id
  inj := p.matrix_linear_eq_zero_lem_930 p'
  R := p.R
  one_le := p.one_le
  bound := by
    rintro ((k | k) | (k | k)) (i | i)
    exacts [p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _,
      p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _]

theorem combinatorics_graph_eq_lem_6362 (h : p'.R = p.R) :
    IsAbsExistsPred156 (p.add p' h).g (p.add p' h).S = combinatoricsGraphDef_24 (p.polynomial_rings_eq_lem_4394 p') (matrix_linear_prop_lem_1388 (IsAbsExistsPred156 p.g p.S) (IsAbsExistsPred156 p'.g p'.S)) :=
  (matrix_linear_eq_of_matrix_lem_690 _ _ _).trans (congrArg _ (matrix_eq_lem_1736 _ _ _ _))

theorem matrix_eq_lem_2084 (h : p'.R = p.R) : (p.add p' h).combinatoricsGraphDef_28 = p.combinatoricsGraphDef_28 + p'.combinatoricsGraphDef_28 := by
  rw [combinatoricsGraphDef_28, combinatoricsGraphDef_28, combinatoricsGraphDef_28, add_add_add_comm]
  refine congrArg₂ _ (core_arithmetic_eq_lem_25524 ?_ _ _) (core_arithmetic_eq_lem_25524 ?_ _ _)
  · rw [combinatorics_graph_eq_lem_6362]; exact matrix_linear_eq_lem_8160 _ _
  · rw [combinatorics_graph_eq_lem_6362]; exact matrix_linear_eq_lem_8842 _ _

theorem matrix_eq_lem_344 : matrixDef_212 (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (matrixDef_212 p.κ₁ p.κ₂) 0 0 (matrixDef_212 p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.polynomial_rings_eq_lem_4394 p').symm := by
  ext (i | i) ((j | j) | (j | j)) <;> simp [matrixDef_212]
  all_goals congr 1; simp

theorem artin_galois_mem_lem_22 (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have h₁ : A.tau_2 (p.add p' h).g (p.add p' h).S = A.tau_2 p.g p.S + A.tau_2 p'.g p'.S := by
    rw [← matrix_eq_lem_386 _ _ p.word p'.word, ← matrix_linear_eq_of_matrix_lem_284 (.refl _) (p.polynomial_rings_eq_lem_4394 p'), matrix_linear_eq_lem_1576]; rfl
  have h₂ : A.tau_2 (matrixDef_212 _ _) (IsAbsExistsPred156 (p.add p' h).g (p.add p' h).S) =
      A.tau_2 (matrixDef_212 _ _) (IsAbsExistsPred156 p.g p.S) + A.tau_2 (matrixDef_212 _ _) (IsAbsExistsPred156 p'.g p'.S) := by
    rw [combinatorics_graph_eq_lem_6362, ← matrix_eq_lem_386 _ _ p.combinatorics_graph_eq_lem_2802 p'.combinatorics_graph_eq_lem_2802, ← matrix_linear_eq_of_matrix_lem_284 (p.polynomial_rings_eq_lem_4394 p') (.refl _), ← matrix_eq_lem_344]; rfl
  have h₃ : ConvexMeasureNs826.matrixLinearDef_900 (p.add p' h).S = ConvexMeasureNs826.matrixLinearDef_900 p.S + ConvexMeasureNs826.matrixLinearDef_900 p'.S := ConvexMeasureNs826.convex_measure_eq_lem_204 _ _
  have h₄ : matrixLogPrimeDef (p.add p' h).g = matrixLogPrimeDef p.g + matrixLogPrimeDef p'.g :=
    (matrix_eq_lem_60 _ _).trans (matrix_eq_lem_2924 _ _)
  have h₅ : (p.add p' h).R = p.R := rfl
  rw [val, val, val, h₁, h₂, h₃, h₄, h₅, h]
  ring

end PolynomialRingsNs52

def CoreArithmeticNs112 (a b : MatrixLinearNs62 A) (v : ℝ) : Prop := ∃ p : PolynomialRingsNs52 A, p.coreArithmeticDef_66 = a ∧ p.combinatoricsGraphDef_28 = b ∧ v ≤ p.val

theorem CoreArithmeticNs112.mono {a b : MatrixLinearNs62 A} {v v' : ℝ} (h : CoreArithmeticNs112 a b v) (core_arithmetic_eq_lem_15176 : v' ≤ v) : CoreArithmeticNs112 a b v' := by
  obtain ⟨p, h₁, h₂, h₃⟩ := h
  exact ⟨p, h₁, h₂, core_arithmetic_eq_lem_15176.trans h₃⟩

theorem CoreArithmeticNs112.add {a b a' b' : MatrixLinearNs62 A} {v v' : ℝ} (h : CoreArithmeticNs112 a b v) (h' : CoreArithmeticNs112 a' b' v') : CoreArithmeticNs112 (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, h⟩ := h
  obtain ⟨p', rfl, rfl, h'⟩ := h'
  have hR : (p'.tensorLiouvilleDef_6 p.R p.one_le).R = (p.tensorLiouvilleDef_6 p'.R p'.one_le).R := mul_comm _ _
  refine ⟨(p.tensorLiouvilleDef_6 p'.R p'.one_le).add (p'.tensorLiouvilleDef_6 p.R p.one_le) hR, rfl, ?_, ?_⟩
  · rw [PolynomialRingsNs52.matrix_eq_lem_2084, PolynomialRingsNs52.combinatorics_graph_eq_lem_1432, PolynomialRingsNs52.combinatorics_graph_eq_lem_1432]
  · rw [PolynomialRingsNs52.artin_galois_mem_lem_22, PolynomialRingsNs52.combinatorics_graph_ne_zero_lem_144, PolynomialRingsNs52.combinatorics_graph_ne_zero_lem_144]
    exact add_le_add h h'

theorem CoreArithmeticNs112.IsAbsExistsPred156 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) :
    CoreArithmeticNs112 (IsSubmoduleIffPred S h) (IsSubmoduleIffPred (IsAbsExistsPred156 g S) (matrix_eq_lem_2464 _ h)) (A.tau_2 g S - ConvexMeasureNs826.matrixLinearDef_900 S * Real.log (matrixMatrixDef_2 g) - matrixLogPrimeDef g) := by
  set g' : Matrix (κ ⊕ Empty) ι ℤ := Matrix.fromRows g 0 with hg'
  have hp : matrixDef_212 κ Empty * g' = g := by
    ext k i; simp [Matrix.mul_apply, matrixDef_212, hg']
  refine ⟨⟨S, h, g', fun x y e => hg ?_, max 1 (matrixMatrixDef_2 g), le_max_left _ _, ?_⟩, rfl, ?_, ?_⟩
  · rw [← hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  · rintro (k | k) i
    · exact le_max_of_le_right (Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (k, i)))
    · exact k.elim
  · rw [PolynomialRingsNs52.combinatoricsGraphDef_28, core_arithmetic_eq_zero_lem_534 (S := flat _), add_zero]
    exact core_arithmetic_eq_lem_25524 ((witt_subspace_eq_of_matrix_lem_54 _ g' S).symm.trans (congrArg (MatrixLinearNs110.IsAbsExistsPred156 · S) hp)) _ _
  · have h₁ := matrix_linear_le_of_matrix_lem_16 (matrixDef_212 κ Empty) g' h
    have h₂ : Real.log (max 1 (matrixMatrixDef_2 g) : ℕ) = Real.log (matrixMatrixDef_2 g) := by
      rcases matrixMatrixDef_2 g with _ | n <;> simp
    have h₃ : matrixLogPrimeDef g' = matrixLogPrimeDef g := by rw [hg', matrix_log_card_exists_lem]; simp [matrixLogPrimeDef]
    rw [hp] at h₁
    change _ ≤ A.tau_2 g' S + A.tau_2 (matrixDef_212 κ Empty) (MatrixLinearNs110.IsAbsExistsPred156 g' S) - ConvexMeasureNs826.matrixLinearDef_900 S * Real.log (max 1 (matrixMatrixDef_2 g) : ℕ) -
      matrixLogPrimeDef g'
    rw [h₂, h₃]
    linarith

theorem CoreArithmeticNs112.core_arithmetic_prop_lem_2 {S : A.M.Sub (ι ⊕ κ)} (h : A.ConvexMeasureNs104 S) :
    CoreArithmeticNs112 (IsSubmoduleIffPred S h) (IsSubmoduleIffPred (flat S) (matrix_eq_lem_860 _ h) + IsSubmoduleIffPred (core_arithmetic_eq_lem_20108 S) (matrix_eq_lem_2464 _ h))
      (A.tau_2 (matrixDef_212 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  refine ⟨⟨S, h, 1, matrix_inj_eq_lem_18, 1, le_rfl, fun k i => ?_⟩, rfl, ?_, ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · rw [PolynomialRingsNs52.combinatoricsGraphDef_28, add_comm]
    exact congrArg₂ _ (core_arithmetic_eq_lem_25524 (congrArg _ (matrix_eq_lem_2962 S)) _ _) (core_arithmetic_eq_lem_25524 (congrArg _ (matrix_eq_lem_2962 S)) _ _)
  · have h₁ := matrix_le_lem_216 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    change _ ≤ A.tau_2 1 S + A.tau_2 (matrixDef_212 ι κ) (MatrixLinearNs110.IsAbsExistsPred156 1 S) - ConvexMeasureNs826.matrixLinearDef_900 S * Real.log (1 : ℕ) - matrixLogPrimeDef 1
    rw [matrix_eq_lem_2962, matrix_log_card_ne_zero_lem, Nat.cast_one, Real.log_one]
    linarith

theorem CoreArithmeticNs112.core_arithmetic_eq_lem_114 (c : MatrixLinearNs62 A) : ∃ w, CoreArithmeticNs112 c c w := by
  classical
  induction c using MatrixLinearNs62.propIndicator with | _ ι S h
  have h₁ := CoreArithmeticNs112.IsAbsExistsPred156 matrix_inj_eq_lem_18 h
  exact ⟨_, core_arithmetic_eq_lem_25524 (matrix_eq_lem_2962 S) _ h ▸ h₁⟩

theorem CoreArithmeticNs112.mvpoly_poly_eq_lem_20 : CoreArithmeticNs112 (0 : MatrixLinearNs62 A) 0 0 := by
  have h₁ := CoreArithmeticNs112.core_arithmetic_prop_lem_2 (A := A) (ι := Empty) (κ := Empty) (S := ⊥) convex_measure_eq_lem_6724
  simp only [core_arithmetic_eq_zero_lem_534, add_zero] at h₁
  exact h₁.mono (by simpa using matrix_le_lem_216 _ convex_measure_eq_lem_6724)

theorem CoreArithmeticNs112.polynomial_rings_eq_zero_lem_4 {a b : MatrixLinearNs62 A} {v : ℝ} (h : CoreArithmeticNs112 a b v) (n : ℕ) : CoreArithmeticNs112 (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using CoreArithmeticNs112.mvpoly_poly_eq_lem_20
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add h

end PlacedTensorLiouville.CoreArithmeticNs3200
