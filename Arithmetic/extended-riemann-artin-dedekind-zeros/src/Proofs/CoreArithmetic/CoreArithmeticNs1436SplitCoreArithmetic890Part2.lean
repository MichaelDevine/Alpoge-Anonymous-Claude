module

public import Proofs.CoreArithmetic.CoreArithmeticNs1436CoreArithmeticNs1386Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs1436MatrixEq430Part2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1436

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : CoreArithmeticNs760 C R)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
def coreArithmeticDef_890 (R : Type) (a : C) : CoreArithmeticNs1386 C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
def monoDef_8 (C : Type) (b : R) : CoreArithmeticNs1386 C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩

theorem mono_eq_lem_56 : Monotone (coreArithmeticDef_890 R : C → CoreArithmeticNs1386 C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c hc => by simp_all [single_apply], fun _ _ hg => by simp at hg,
    ?_, by simp [coreArithmeticDef_890]⟩
  ext c
  simp [coreArithmeticDef_890, vecMul, dotProduct, single_apply, ite_and] <;> grind

theorem mono_eq_lem_124 : Monotone (monoDef_8 C : R → CoreArithmeticNs1386 C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, fun c' c hc => by simp_all [one_apply],
    fun e' e he => by simp_all [single_apply], by simp [monoDef_8], ?_⟩
  ext k c
  simp [monoDef_8, mul_apply, single_apply, one_apply] <;> grind

theorem core_arithmetic_eq_zero_lem_550 (a : ι → C) : ArtinGaloisStruct12 r (coreArithmeticDef_890 R ∘ a) = 0 := by
  have : convex_measure_le_lem_46 (coreArithmeticDef_890 R ∘ a) = 0 := by ext x y; simp [convex_measure_le_lem_46, coreArithmeticDef_890]
  rw [ArtinGaloisStruct12, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def coreArithmeticDef_2378 : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (convex_measure_le_lem_46 (Sum.elim (coreArithmeticDef_890 R ∘ a) (monoDef_8 C ∘ b)))
    (core_arithmetic_eq_zero_lem_8 (Sum.elim (coreArithmeticDef_890 R ∘ a) (monoDef_8 C ∘ b)) (fromCols t 1))
def IsMatrixLePred24 : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (convex_measure_le_lem_46 (monoDef_8 C ∘ b)) (core_arithmetic_eq_zero_lem_8 (monoDef_8 C ∘ b) 1))

theorem core_arithmetic_le_lem_1736 : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (coreArithmeticDef_2378 a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (IsMatrixLePred24 (C := C) b t) := by
  classical
  refine tensor_liouville_le_lem_8 r (of fun x y => match x, y with
      | .inl (.inr k, e), .inl l => if l = k ∧ e = b k then -1 else 0
      | .inl (.inr k, e), .inr (.inr (l, f)) => if l = k ∧ e = b k ∧ f = e then 1 else 0
      | .inr (k, e), .inr (.inr (l, f)) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl j, c) => if i = j ∧ c = a j then 1 else 0
      | .inr (k, d), (.inl j, c) => if d = c ∧ c = a j then t k j else 0
      | .inr (k, d), (.inr l, c) => if k = l ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨_ | k, e⟩ | ⟨k, e⟩) (l | ⟨l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro (i | ⟨k, d⟩) ⟨_ | _, c⟩ h <;> simp_all
  · ext (⟨_ | k, e⟩ | ⟨k, e⟩) ⟨j | l, c⟩ <;>
      simp [coreArithmeticDef_2378, IsMatrixLePred24, convex_measure_le_lem_46, core_arithmetic_eq_zero_lem_8, coreArithmeticDef_890, monoDef_8, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem core_arithmetic_le_lem_238 : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (IsMatrixLePred24 (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (coreArithmeticDef_2378 a b t) := by
  classical
  refine tensor_liouville_le_lem_8 r (of fun x y => match x, y with
      | .inl k, .inr (l, e) => if l = k ∧ e = b k then 1 else 0
      | .inl k, .inl (.inr l, e) => if l = k ∧ e = b k then -1 else 0
      | .inr (.inl (k, e)), .inr (l, f) => if l = k ∧ f = e ∧ e = b k then 1 else 0
      | .inr (.inr (k, e)), .inr (l, f) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl j, c), .inl i => if j = i ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr l, d), .inr (k, c) => if l = k ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, e⟩ | ⟨k, e⟩) (⟨_ | l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro ⟨_ | _, c⟩ (i | ⟨k, d⟩) h <;> simp_all
  · ext (k | ⟨k, e⟩ | ⟨k, e⟩) (i | ⟨l, c⟩) <;>
      simp [coreArithmeticDef_2378, IsMatrixLePred24, convex_measure_le_lem_46, core_arithmetic_eq_zero_lem_8, coreArithmeticDef_890, monoDef_8, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem matrix_eq_lem_2364 : mvpolyPolySuppDef r (Sum.elim (coreArithmeticDef_890 R ∘ a) (monoDef_8 C ∘ b)) (fromCols t 1) =
    r.N b a t + mvpolyPolySuppDef r (monoDef_8 C ∘ b) (1 : Matrix κ κ ℚ) := by
  have e : coreArithmeticDef_8 r (Sum.elim (coreArithmeticDef_890 R ∘ a) (monoDef_8 C ∘ b)) (fromCols t 1) =
      r.N b a t + coreArithmeticDef_8 r (monoDef_8 C ∘ b) 1 :=
    ((core_arithmetic_le_lem_1736 r a b t).antisymm (core_arithmetic_le_lem_238 r a b t)).trans
      (r.block b _ a _ t _ 0).1
  rw [mvpolyPolySuppDef, mvpolyPolySuppDef, e, matrix_abs_lt_lem_30, core_arithmetic_eq_zero_lem_550, zero_add, add_tsub_assoc_of_le (matrix_le_lem_186 r _ _)]
end split

theorem core_arithmetic_eq_lem_12398 : Nonempty (CoreArithmeticNs1212 r) := by
  classical
  obtain ⟨M, U, hU, -, hM⟩ := (coreArithmeticDef_338 r).tendsto_surj_exists_lem
  have matrix_linear_eq_lem_3426 {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → CoreArithmeticNs1386 C R) (q : Matrix κ ι ℚ) :
      ConvexMeasureNs826.matrixLinearDef_900 (det_ne_zero_of_lin_indep_lem q (U ∘ τ)) = mvpolyPolySuppDef r τ q := by
    rw [det_ne_zero_of_lin_indep_lem, Finset.sup_univ_eq_iSup]
    exact hM τ q
  refine ⟨⟨M.toCoreArithmeticNs3872, U ∘ coreArithmeticDef_890 R, U ∘ monoDef_8 C, hU.comp mono_eq_lem_56, hU.comp mono_eq_lem_124,
    fun a b p q => ?_⟩⟩
  simp only [Function.comp_assoc]
  have e : ∀ K : _ → M.Sub Unit, polynomial_rings_eq_lem_4394 p K = (det_ne_zero_of_lin_indep_lem 1 K).tensorLiouvilleDef_10 p := fun K => by
    rw [matrix_eq_lem_2734, core_arithmetic_eq_of_matrix_lem_570, Matrix.one_mul]
  rw [e, ← CoreArithmeticNs3730.matrix_linear_eq_of_matrix_lem_10, matrix_eq_lem_430, ← CoreArithmeticNs3730.matrix_linear_eq_lem_12718,
    ← ENNReal.toReal_eq_toReal_iff' (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal,
    ConvexMeasureNs826.core_arithmetic_le_lem_3296 le_sup_right, ← core_arithmetic_eq_of_matrix_lem_666, ← Sum.comp_elim, matrix_linear_eq_lem_3426, matrix_linear_eq_lem_3426,
    matrix_eq_lem_2364]
  simp

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1436
