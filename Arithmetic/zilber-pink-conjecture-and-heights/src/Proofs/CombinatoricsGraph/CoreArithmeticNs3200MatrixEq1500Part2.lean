module
public import Proofs.CoreArithmetic.CoreArithmeticNs3200ConvexMeasureNs4Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs8Part2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3200
open MatrixLinearNs110

variable {A : MatrixLinearNs110} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem matrix_eq_lem_1500 {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : matrixLogPrimeDef (q • g) = matrixLogPrimeDef g := by
  simp only [matrixLogPrimeDef, Matrix.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hq, false_or]

theorem matrix_eq_lem_60 (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : matrixLogPrimeDef (g.submatrix f id) = matrixLogPrimeDef g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem matrix_log_card_exists_lem (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    matrixLogPrimeDef (Matrix.fromRows g g') = matrixLogPrimeDef g + matrixLogPrimeDef g' := by
  simp only [matrixLogPrimeDef, Fintype.sum_sum_type]
  rfl

private theorem card_eq_lem_436 {p : ι ⊕ ι' → Prop} {q : ι → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hl : ∀ i, p (.inl i) ↔ q i) (hr : ∀ i, ¬ p (.inr i)) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  have e : @Finset.filter _ p dp Finset.univ = (@Finset.filter _ q dq Finset.univ).map Function.Embedding.inl := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, Finset.card_map]

private theorem card_eq_lem_416 {p : ι' ⊕ ι → Prop} {q : ι → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hl : ∀ i, ¬ p (.inl i)) (hr : ∀ i, p (.inr i) ↔ q i) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  have e : @Finset.filter _ p dp Finset.univ = (@Finset.filter _ q dq Finset.univ).map Function.Embedding.inr := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, Finset.card_map]

theorem matrix_eq_lem_2924 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    matrixLogPrimeDef (Matrix.fromBlocks g 0 0 g') = matrixLogPrimeDef g + matrixLogPrimeDef g' := by
  simp only [matrixLogPrimeDef, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · exact congrArg (fun n : ℕ => Real.log (1 + (n : ℝ)))
      (card_eq_lem_436 (fun i => by exact Iff.rfl) (fun i => by simp))
  · exact congrArg (fun n : ℕ => Real.log (1 + (n : ℝ)))
      (card_eq_lem_416 (fun i => by simp) (fun i => by exact Iff.rfl))

theorem matrix_log_card_ne_zero_lem [DecidableEq ι] : matrixLogPrimeDef (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have e : ∀ k : ι, ({i | (1 : Matrix ι ι ℤ) k i ≠ 0} : Finset ι) = {k} := fun k => by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [matrixLogPrimeDef, e, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

theorem matrix_inj_eq_lem_18 [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec := fun x y h => by
  simpa only [Matrix.one_mulVec] using h

omit [Fintype κ] [Fintype κ'] in
private theorem inj_prop_of_matrix_lem_26 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (f : κ' ≃ κ) :
    Function.Injective (g.submatrix f id).mulVec := fun x y h => hg <| funext fun k => by
  simpa [Matrix.mulVec, dotProduct] using congrFun h (f.symm k)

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
  inj x y h := p.inj <| smul_right_injective _ (show (q : ℤ) ≠ 0 by omega) <| by
    simpa only [Matrix.smul_mulVec] using h
  R := q * p.R
  one_le := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by have := p.one_le; omega))
  bound k i := by
    simpa only [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] using
      Nat.mul_le_mul_left q (p.bound k i)

private theorem combinatorics_graph_eq_lem_5630 {X : A.M.Sub (p.κ₁ ⊕ p.κ₂)} (e : IsAbsExistsPred156 p.g p.S = X) (h : A.ConvexMeasureNs104 X) :
    p.combinatoricsGraphDef_28 = IsSubmoduleIffPred (core_arithmetic_eq_lem_20108 X) (matrix_eq_lem_2464 _ h) + IsSubmoduleIffPred (flat X) (matrix_eq_lem_860 _ h) := by
  subst e; rfl

theorem combinatorics_graph_eq_lem_1432 (q : ℕ) (hq : 1 ≤ q) : (p.tensorLiouvilleDef_6 q hq).combinatoricsGraphDef_28 = p.combinatoricsGraphDef_28 :=
  ((p.tensorLiouvilleDef_6 q hq).combinatorics_graph_eq_lem_5630 (matrix_linear_eq_of_matrix_lem_754 (show (q : ℤ) ≠ 0 by omega) p.g p.S) p.combinatorics_graph_eq_lem_2802).trans rfl

theorem combinatorics_graph_ne_zero_lem_144 (q : ℕ) (hq : 1 ≤ q) : (p.tensorLiouvilleDef_6 q hq).val = p.val := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hR : (p.R : ℝ) ≠ 0 := by exact_mod_cast (show p.R ≠ 0 by have := p.one_le; omega)
  show A.tau_2 ((q : ℤ) • p.g) p.S + A.tau_2 (matrixDef_212 p.κ₁ p.κ₂) (IsAbsExistsPred156 ((q : ℤ) • p.g) p.S) -
      ConvexMeasureNs826.matrixLinearDef_900 p.S * Real.log ((q * p.R : ℕ) : ℝ) - matrixLogPrimeDef ((q : ℤ) • p.g) = p.val
  rw [log_abs_eq_of_matrix_lem hq p.inj p.word, matrix_linear_eq_of_matrix_lem_754 (show (q : ℤ) ≠ 0 by omega), matrix_eq_lem_1500 (show (q : ℤ) ≠ 0 by omega),
    Nat.cast_mul, Real.log_mul hq' hR, val]
  ring

abbrev polynomial_rings_eq_lem_4394 : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem matrix_linear_eq_zero_lem_930 : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.polynomial_rings_eq_lem_4394 p').symm id).mulVec := by
  intro x y h
  have h₁ := inj_prop_of_matrix_lem_26 (g := Matrix.fromBlocks p.g 0 0 p'.g) (fun x y h => ?_) (p.polynomial_rings_eq_lem_4394 p').symm h
  · exact h₁
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
  simp only [Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h
  have l : x ∘ Sum.inl = y ∘ Sum.inl := p.inj (funext fun k => congrFun h (Sum.inl k))
  have r : x ∘ Sum.inr = y ∘ Sum.inr := p'.inj (funext fun k => congrFun h (Sum.inr k))
  funext j
  cases j with
  | inl i => exact congrFun l i
  | inr i => exact congrFun r i

def add (h : p'.R = p.R) : PolynomialRingsNs52 A where
  S := matrix_linear_prop_lem_1388 p.S p'.S
  word := convex_measure_eq_lem_7706 p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.polynomial_rings_eq_lem_4394 p').symm id
  inj := p.matrix_linear_eq_zero_lem_930 p'
  R := p.R
  one_le := p.one_le
  bound k i := by
    simp only [Matrix.submatrix_apply, id]
    generalize (p.polynomial_rings_eq_lem_4394 p').symm k = k'
    rcases k' with k' | k' <;> rcases i with i | i
    · exact p.bound k' i
    · simp
    · simp
    · exact h ▸ p'.bound k' i

theorem combinatorics_graph_eq_lem_6362 (h : p'.R = p.R) :
    IsAbsExistsPred156 (p.add p' h).g (p.add p' h).S = combinatoricsGraphDef_24 (p.polynomial_rings_eq_lem_4394 p') (matrix_linear_prop_lem_1388 (IsAbsExistsPred156 p.g p.S) (IsAbsExistsPred156 p'.g p'.S)) := by
  show IsAbsExistsPred156 ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.polynomial_rings_eq_lem_4394 p').symm id) (matrix_linear_prop_lem_1388 p.S p'.S) = _
  rw [matrix_linear_eq_of_matrix_lem_690, matrix_eq_lem_1736]

theorem matrix_eq_lem_2084 (h : p'.R = p.R) : (p.add p' h).combinatoricsGraphDef_28 = p.combinatoricsGraphDef_28 + p'.combinatoricsGraphDef_28 := by
  have e₁ : core_arithmetic_eq_lem_20108 (IsAbsExistsPred156 (p.add p' h).g (p.add p' h).S) = matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 (IsAbsExistsPred156 p.g p.S)) (core_arithmetic_eq_lem_20108 (IsAbsExistsPred156 p'.g p'.S)) :=
    (congrArg core_arithmetic_eq_lem_20108 (p.combinatorics_graph_eq_lem_6362 p' h)).trans (matrix_linear_eq_lem_8160 _ _)
  have e₂ : flat (IsAbsExistsPred156 (p.add p' h).g (p.add p' h).S) = matrix_linear_prop_lem_1388 (flat (IsAbsExistsPred156 p.g p.S)) (flat (IsAbsExistsPred156 p'.g p'.S)) :=
    (congrArg flat (p.combinatorics_graph_eq_lem_6362 p' h)).trans (matrix_linear_eq_lem_8842 _ _)
  calc (p.add p' h).combinatoricsGraphDef_28
      = IsSubmoduleIffPred (matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 (IsAbsExistsPred156 p.g p.S)) (core_arithmetic_eq_lem_20108 (IsAbsExistsPred156 p'.g p'.S)))
          (convex_measure_eq_lem_7706 (matrix_eq_lem_2464 _ p.combinatorics_graph_eq_lem_2802) (matrix_eq_lem_2464 _ p'.combinatorics_graph_eq_lem_2802)) +
        IsSubmoduleIffPred (matrix_linear_prop_lem_1388 (flat (IsAbsExistsPred156 p.g p.S)) (flat (IsAbsExistsPred156 p'.g p'.S)))
          (convex_measure_eq_lem_7706 (matrix_eq_lem_860 _ p.combinatorics_graph_eq_lem_2802) (matrix_eq_lem_860 _ p'.combinatorics_graph_eq_lem_2802)) :=
        congrArg₂ (· + ·) (core_arithmetic_eq_lem_25524 e₁ _ _) (core_arithmetic_eq_lem_25524 e₂ _ _)
    _ = p.combinatoricsGraphDef_28 + p'.combinatoricsGraphDef_28 := by
        rw [core_arithmetic_eq_lem_15324 (matrix_eq_lem_2464 _ p.combinatorics_graph_eq_lem_2802) (matrix_eq_lem_2464 _ p'.combinatorics_graph_eq_lem_2802),
          core_arithmetic_eq_lem_15324 (matrix_eq_lem_860 _ p.combinatorics_graph_eq_lem_2802) (matrix_eq_lem_860 _ p'.combinatorics_graph_eq_lem_2802)]
        exact add_add_add_comm _ _ _ _

theorem matrix_eq_lem_344 : matrixDef_212 (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (matrixDef_212 p.κ₁ p.κ₂) 0 0 (matrixDef_212 p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.polynomial_rings_eq_lem_4394 p').symm := by
  ext i j
  rcases i with i | i <;> rcases j with (j | j) | (j | j) <;>
    simp [matrixDef_212, Equiv.sumSumSumComm, Matrix.fromBlocks] <;> split_ifs <;> simp_all

theorem artin_galois_mem_lem_22 (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have t₁ : A.tau_2 (p.add p' h).g (p.add p' h).S = A.tau_2 p.g p.S + A.tau_2 p'.g p'.S := by
    have e := matrix_linear_eq_of_matrix_lem_284 (Equiv.refl _) (p.polynomial_rings_eq_lem_4394 p') (Matrix.fromBlocks p.g 0 0 p'.g) (matrix_linear_prop_lem_1388 p.S p'.S)
    rw [matrix_linear_eq_lem_1576, matrix_eq_lem_386 _ _ p.word p'.word] at e
    exact e
  have t₂ : A.tau_2 (matrixDef_212 (p.add p' h).κ₁ (p.add p' h).κ₂) (IsAbsExistsPred156 (p.add p' h).g (p.add p' h).S) =
      A.tau_2 (matrixDef_212 p.κ₁ p.κ₂) (IsAbsExistsPred156 p.g p.S) + A.tau_2 (matrixDef_212 p'.κ₁ p'.κ₂) (IsAbsExistsPred156 p'.g p'.S) := by
    have e := matrix_linear_eq_of_matrix_lem_284 (p.polynomial_rings_eq_lem_4394 p') (Equiv.refl _)
      (Matrix.fromBlocks (matrixDef_212 p.κ₁ p.κ₂) 0 0 (matrixDef_212 p'.κ₁ p'.κ₂)) (matrix_linear_prop_lem_1388 (IsAbsExistsPred156 p.g p.S) (IsAbsExistsPred156 p'.g p'.S))
    rw [matrix_eq_lem_386 _ _ p.combinatorics_graph_eq_lem_2802 p'.combinatorics_graph_eq_lem_2802, ← matrix_eq_lem_344, ← combinatorics_graph_eq_lem_6362 p p' h] at e
    exact e
  have l : ConvexMeasureNs826.matrixLinearDef_900 (p.add p' h).S = ConvexMeasureNs826.matrixLinearDef_900 p.S + ConvexMeasureNs826.matrixLinearDef_900 p'.S := ConvexMeasureNs826.convex_measure_eq_lem_204 p.S p'.S
  have m : matrixLogPrimeDef (p.add p' h).g = matrixLogPrimeDef p.g + matrixLogPrimeDef p'.g :=
    (matrix_eq_lem_60 _ (p.polynomial_rings_eq_lem_4394 p').symm).trans (matrix_eq_lem_2924 _ _)
  have r : ((p.add p' h).R : ℝ) = p.R := rfl
  simp only [val, t₁, t₂, l, m, r, h]
  ring

end PolynomialRingsNs52

def CoreArithmeticNs112 (a b : MatrixLinearNs62 A) (v : ℝ) : Prop := ∃ p : PolynomialRingsNs52 A, p.coreArithmeticDef_66 = a ∧ p.combinatoricsGraphDef_28 = b ∧ v ≤ p.val

theorem CoreArithmeticNs112.mono {a b : MatrixLinearNs62 A} {v v' : ℝ} (h : CoreArithmeticNs112 a b v) (core_arithmetic_eq_lem_15176 : v' ≤ v) : CoreArithmeticNs112 a b v' :=
  let ⟨p, h₁, h₂, h₃⟩ := h
  ⟨p, h₁, h₂, core_arithmetic_eq_lem_15176.trans h₃⟩

theorem CoreArithmeticNs112.add {a b a' b' : MatrixLinearNs62 A} {v v' : ℝ} (h : CoreArithmeticNs112 a b v) (h' : CoreArithmeticNs112 a' b' v') : CoreArithmeticNs112 (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, core_arithmetic_eq_lem_15176⟩ := h
  obtain ⟨p', rfl, rfl, hv'⟩ := h'
  have hR : (p'.tensorLiouvilleDef_6 p.R p.one_le).R = (p.tensorLiouvilleDef_6 p'.R p'.one_le).R := Nat.mul_comm _ _
  refine ⟨(p.tensorLiouvilleDef_6 p'.R p'.one_le).add (p'.tensorLiouvilleDef_6 p.R p.one_le) hR, ?_, ?_, ?_⟩
  · exact core_arithmetic_eq_lem_15324 p.word p'.word _
  · rw [PolynomialRingsNs52.matrix_eq_lem_2084, PolynomialRingsNs52.combinatorics_graph_eq_lem_1432, PolynomialRingsNs52.combinatorics_graph_eq_lem_1432]
  · rw [PolynomialRingsNs52.artin_galois_mem_lem_22, PolynomialRingsNs52.combinatorics_graph_ne_zero_lem_144, PolynomialRingsNs52.combinatorics_graph_ne_zero_lem_144]
    linarith

private theorem log_abs_le_lem_168 (n : ℕ) : Real.log ((max 1 n : ℕ) : ℝ) = Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [max_eq_right hn]

theorem CoreArithmeticNs112.IsAbsExistsPred156 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) :
    CoreArithmeticNs112 (IsSubmoduleIffPred S h) (IsSubmoduleIffPred (MatrixLinearNs110.IsAbsExistsPred156 g S) (matrix_eq_lem_2464 _ h)) (A.tau_2 g S - ConvexMeasureNs826.matrixLinearDef_900 S * Real.log (matrixMatrixDef_2 g) - matrixLogPrimeDef g) := by
  let f : κ ⊕ Empty ≃ κ := Equiv.sumEmpty κ Empty
  let p : PolynomialRingsNs52 A :=
    { S := S
      word := h
      g := g.submatrix f id
      inj := inj_prop_of_matrix_lem_26 hg f
      R := max 1 (matrixMatrixDef_2 g)
      one_le := le_max_left _ _
      bound := fun k i => le_max_of_le_right
        (Finset.le_sup (f := fun q : κ × ι => (g q.1 q.2).natAbs) (Finset.mem_univ (f k, i))) }
  have hI : MatrixLinearNs110.IsAbsExistsPred156 p.g p.S = combinatoricsGraphDef_24 f.symm (MatrixLinearNs110.IsAbsExistsPred156 g S) := matrix_linear_eq_of_matrix_lem_690 g f.symm S
  have e₁ : core_arithmetic_eq_lem_20108 (MatrixLinearNs110.IsAbsExistsPred156 p.g p.S) = MatrixLinearNs110.IsAbsExistsPred156 g S := by
    rw [hI]
    refine submodule_matrix_sum_eq_lem fun y => ?_
    rw [abs_iff_lem_30]
    constructor
    · rintro ⟨z, hz⟩
      exact (matrix_linear_iff_lem_1054.1 hz : _)
    · intro hy
      exact ⟨isEmptyElim, matrix_linear_iff_lem_1054.2 hy⟩
  refine ⟨p, rfl, ?_, ?_⟩
  · show IsSubmoduleIffPred (core_arithmetic_eq_lem_20108 (MatrixLinearNs110.IsAbsExistsPred156 p.g p.S)) _ + IsSubmoduleIffPred (flat (MatrixLinearNs110.IsAbsExistsPred156 p.g p.S)) _ = _
    rw [core_arithmetic_eq_zero_lem_534 (matrix_eq_lem_860 _ p.combinatorics_graph_eq_lem_2802), add_zero, core_arithmetic_eq_lem_25524 e₁ _ (matrix_eq_lem_2464 _ h)]
  · have t : A.tau_2 p.g p.S = A.tau_2 g S := by
      have e := matrix_linear_eq_of_matrix_lem_284 (Equiv.refl ι) f.symm g S
      rw [matrix_linear_eq_lem_1576] at e
      exact e
    have hn : 0 ≤ A.tau_2 (matrixDef_212 κ Empty) (MatrixLinearNs110.IsAbsExistsPred156 p.g p.S) := matrix_le_lem_216 _ p.combinatorics_graph_eq_lem_2802
    show _ ≤ A.tau_2 p.g p.S + A.tau_2 (matrixDef_212 κ Empty) (MatrixLinearNs110.IsAbsExistsPred156 p.g p.S) - ConvexMeasureNs826.matrixLinearDef_900 S * Real.log ((max 1 (matrixMatrixDef_2 g) : ℕ) : ℝ) -
      matrixLogPrimeDef (g.submatrix f id)
    rw [t, log_abs_le_lem_168, matrix_eq_lem_60]
    linarith

theorem CoreArithmeticNs112.core_arithmetic_prop_lem_2 {S : A.M.Sub (ι ⊕ κ)} (h : A.ConvexMeasureNs104 S) :
    CoreArithmeticNs112 (IsSubmoduleIffPred S h) (IsSubmoduleIffPred (flat S) (matrix_eq_lem_860 _ h) + IsSubmoduleIffPred (core_arithmetic_eq_lem_20108 S) (matrix_eq_lem_2464 _ h))
      (A.tau_2 (matrixDef_212 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  let p : PolynomialRingsNs52 A :=
    { S := S
      word := h
      g := (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
      inj := matrix_inj_eq_lem_18
      R := 1
      one_le := le_rfl
      bound := fun k i => by
        rw [Matrix.one_apply]
        split_ifs <;> simp }
  have e : MatrixLinearNs110.IsAbsExistsPred156 p.g p.S = S := matrix_eq_lem_2962 S
  refine ⟨p, rfl, ?_, ?_⟩
  · rw [p.combinatorics_graph_eq_lem_5630 e h]
    exact add_comm _ _
  · have t := matrix_le_lem_216 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    show _ ≤ A.tau_2 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) S + A.tau_2 (matrixDef_212 ι κ) (MatrixLinearNs110.IsAbsExistsPred156 p.g p.S) -
      ConvexMeasureNs826.matrixLinearDef_900 S * Real.log ((1 : ℕ) : ℝ) - matrixLogPrimeDef (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
    rw [e, matrix_log_card_ne_zero_lem, Nat.cast_one, Real.log_one, mul_zero, sub_zero]
    linarith

theorem CoreArithmeticNs112.core_arithmetic_eq_lem_114 (c : MatrixLinearNs62 A) : ∃ w, CoreArithmeticNs112 c c w := by
  classical
  induction c using MatrixLinearNs62.propIndicator with
  | h ι S h =>
    have o := CoreArithmeticNs112.IsAbsExistsPred156 (matrix_inj_eq_lem_18 (ι := ι)) h
    rw [core_arithmetic_eq_lem_25524 (matrix_eq_lem_2962 S) _ h] at o
    exact ⟨_, o⟩

theorem CoreArithmeticNs112.mvpoly_poly_eq_lem_20 : CoreArithmeticNs112 (0 : MatrixLinearNs62 A) 0 0 := by
  have o := CoreArithmeticNs112.IsAbsExistsPred156 (g := (0 : Matrix Empty Empty ℤ)) (fun x y _ => Subsingleton.elim x y) (convex_measure_eq_lem_6724 (A := A))
  rw [core_arithmetic_eq_zero_lem_534 (matrix_eq_lem_2464 _ convex_measure_eq_lem_6724)] at o
  refine o.mono ?_
  have t := matrix_le_lem_216 (0 : Matrix Empty Empty ℤ) (convex_measure_eq_lem_6724 (A := A))
  simp only [matrixMatrixDef_2, matrixLogPrimeDef, Finset.univ_eq_empty, Finset.sup_empty, Finset.sum_empty, Nat.bot_eq_zero,
    Nat.cast_zero, Real.log_zero, mul_zero, sub_zero]
  exact t

theorem CoreArithmeticNs112.polynomial_rings_eq_zero_lem_4 {a b : MatrixLinearNs62 A} {v : ℝ} (h : CoreArithmeticNs112 a b v) (n : ℕ) : CoreArithmeticNs112 (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using (CoreArithmeticNs112.mvpoly_poly_eq_lem_20 : CoreArithmeticNs112 (0 : MatrixLinearNs62 A) 0 0)
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (ih.add h).mono (by push_cast; linarith)

end PlacedTensorLiouville.CoreArithmeticNs3200
