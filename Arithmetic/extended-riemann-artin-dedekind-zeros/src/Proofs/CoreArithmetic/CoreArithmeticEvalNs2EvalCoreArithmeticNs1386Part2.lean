module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
import Proofs.MatrixLinear.PlacedTensorLiouvilleActMatrixLinearEqPart2

@[expose] public section

open Matrix
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticEvalNs2
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
universe u

structure CoreArithmeticNs1386 (R A ι : Type) : Type 1 where
  {ν μ : Type}
  [val_fld_2982 : Fintype ν]
  [val_fld_1564 : Fintype μ]
  a : ν → A
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] CoreArithmeticNs1386.val_fld_2982 CoreArithmeticNs1386.val_fld_1564

namespace CoreArithmeticNs1386
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ] {M : CoreArithmeticNs170.{u} R}

def eval (d : CoreArithmeticNs1386 R A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  ((Sub.coreArithmeticDef_34 fun j => U (d.a j)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Prod.snd) ⊓ tensorLiouvilleDef_10 d.k ⊥).map d.p

def CoreArithmeticEvalNs (d : CoreArithmeticNs1386 R A ι) : Prop := ∀ y z, ∃ x, arithmeticAction R d.k x = y ∧ arithmeticAction R d.p x = z

def gen (a : A) : CoreArithmeticNs1386 R A Unit := ⟨fun _ : Unit => a, (0 : Matrix Empty Unit R), 1⟩
def IsWittSubspaceLePred2 (ι : Type) : CoreArithmeticNs1386 R A ι := ⟨(Empty.elim : Empty → A), (0 : Matrix Empty Empty R), 0⟩
open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : CoreArithmeticNs1386 R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : CoreArithmeticNs1386 R A ι) : CoreArithmeticNs1386 R A κ := ⟨d.a, d.k, t * d.p⟩
def abs_eq_lem_14 (d d' : CoreArithmeticNs1386 R A ι) : CoreArithmeticNs1386 R A ι := ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromCols d.p d'.p⟩
def convex_measure_eq_lem_4092 (d : CoreArithmeticNs1386 R A ι) (d' : CoreArithmeticNs1386 R A κ) : CoreArithmeticNs1386 R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
def IsMatrixIffPred12 (t : Matrix κ ι R) (d : CoreArithmeticNs1386 R A ι) (d' : CoreArithmeticNs1386 R A κ) : CoreArithmeticNs1386 R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
private theorem core_arithmetic_iff_lem_94 {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => funext fun i => by cases i <;> simp [hf, hg]⟩

variable (U : A → M.Sub Unit)

theorem core_arithmetic_iff_lem_114 {d : CoreArithmeticNs1386 R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ arithmeticAction M.W d.k x = 0 ∧ arithmeticAction M.W d.p x = y := by
  constructor
  · rintro ⟨x, ⟨hU, hk⟩, rfl⟩
    exact ⟨x, Sub.matrix_linear_iff_lem_6.1 (Sub.matrix_linear_iff_lem_450.1 hU), Sub.submodule_iff_lem_2.1 hk, rfl⟩
  · rintro ⟨x, hU, hk, rfl⟩
    exact ⟨x, ⟨Sub.matrix_linear_iff_lem_450.2 (Sub.matrix_linear_iff_lem_6.2 hU), Sub.submodule_iff_lem_2.2 hk⟩, rfl⟩

theorem matrix_eq_lem_812 (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  rw [core_arithmetic_iff_lem_114]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, fun _ => hy, matrix_eq_zero_lem_84 y, core_arithmetic_eq_lem_248 y⟩⟩
  have one : arithmeticAction M.W (gen a).p x = x := core_arithmetic_eq_lem_248 (ι := Unit) x
  rw [← e, one]
  exact hx ()

theorem core_arithmetic_eq_lem_2184 : (IsWittSubspaceLePred2 ι).eval U = ⊥ := Sub.ext fun y => by
  rw [core_arithmetic_iff_lem_114, Sub.submodule_iff_lem_2]
  exact ⟨fun ⟨x, _, _, e⟩ => e ▸ matrix_eq_zero_lem_84 x, fun e => ⟨0, nofun, matrix_eq_zero_lem_84 _, e ▸ matrix_eq_zero_lem_84 _⟩⟩

theorem matrix_eq_lem_18 (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  classical
  rw [core_arithmetic_iff_lem_114, Sub.submodule_iff_lem_6]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, hy, matrix_eq_zero_lem_84 y, core_arithmetic_eq_lem_248 y⟩⟩
  rw [← e, show arithmeticAction M.W (pow a ι).p x = x from core_arithmetic_eq_lem_248 x]; exact hx

theorem core_arithmetic_eq_of_matrix_lem_12 (t : Matrix κ ι R) (d : CoreArithmeticNs1386 R A ι) : (d.map t).eval U = (d.eval U).map t := (Sub.matrix_eq_lem_46 t d.p _).symm

theorem core_arithmetic_eq_lem_8768 (d d' : CoreArithmeticNs1386 R A ι) : (d.abs_eq_lem_14 d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [core_arithmetic_iff_lem_114, Sub.submodule_matrix_iff_lem, CoreArithmeticNs1386.abs_eq_lem_14, matrix_eq_lem_1444, matrix_eq_lem_122, matrix_eq_zero_lem_84, add_zero, zero_add,
    core_arithmetic_iff_lem_94]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk.1, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, rfl⟩

theorem core_arithmetic_eq_lem_15138 (d : CoreArithmeticNs1386 R A ι) (d' : CoreArithmeticNs1386 R A κ) : (d.convex_measure_eq_lem_4092 d').eval U = (d.eval U).convex_measure_eq_lem_4092 (d'.eval U) := Sub.ext fun y => by
  simp only [core_arithmetic_iff_lem_114, Sub.matrix_linear_iff_lem_678, CoreArithmeticNs1386.convex_measure_eq_lem_4092, matrix_eq_lem_1444, matrix_eq_zero_lem_84, add_zero, zero_add, core_arithmetic_iff_lem_94]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk.1, rfl⟩, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩⟩
  · rintro ⟨⟨x, hx, hk, e⟩, ⟨x', hx', hk', e'⟩⟩
    refine ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, funext fun i => ?_⟩
    cases i
    exacts [congrFun e _, congrFun e' _]

theorem core_arithmetic_eq_of_matrix_lem_824 (t : Matrix κ ι R) (d : CoreArithmeticNs1386 R A ι) (d' : CoreArithmeticNs1386 R A κ) :
    (d.IsMatrixIffPred12 t d').eval U = d.eval U ⊓ (d'.eval U).tensorLiouvilleDef_10 t := Sub.ext fun y => by
  simp only [Sub.matrix_linear_iff_lem_16, Sub.matrix_linear_iff_of_matrix_lem, core_arithmetic_iff_lem_114, CoreArithmeticNs1386.IsMatrixIffPred12, matrix_eq_lem_2080, matrix_eq_lem_1444, matrix_eq_lem_122,
    matrix_eq_zero_lem_84, add_zero, zero_add, core_arithmetic_iff_lem_94, polynomial_rings_eq_lem_5172, core_arithmetic_eq_lem_24950, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, ⟨_, fun j => hx (.inr j), hk', e.symm⟩⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, ⟨x', hx', hk', e⟩⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section CoreArithmeticEvalNs
theorem matrix_surj_eq_lem (a : A) : (gen a : CoreArithmeticNs1386 R A Unit).CoreArithmeticEvalNs := fun _ z => ⟨z, funext nofun, core_arithmetic_eq_lem_248 z⟩

omit [Fintype κ] in
theorem CoreArithmeticEvalNs.map {t : Matrix κ ι R} (ht : Function.Surjective (arithmeticAction R t)) {d : CoreArithmeticNs1386 R A ι} (h : d.CoreArithmeticEvalNs) :
    (d.map t).CoreArithmeticEvalNs := fun y z => by
  obtain ⟨w, rfl⟩ := ht z
  obtain ⟨x, hx, e⟩ := h y w
  exact ⟨x, hx, (core_arithmetic_eq_lem_24950 t d.p x).trans (congrArg _ e)⟩

omit [Fintype ι] [Fintype κ] in
theorem CoreArithmeticEvalNs.convex_measure_eq_lem_4092 {d : CoreArithmeticNs1386 R A ι} {d' : CoreArithmeticNs1386 R A κ} (h : d.CoreArithmeticEvalNs) (h' : d'.CoreArithmeticEvalNs) : (d.convex_measure_eq_lem_4092 d').CoreArithmeticEvalNs := by
  unfold CoreArithmeticNs1386.CoreArithmeticEvalNs CoreArithmeticNs1386.convex_measure_eq_lem_4092
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl i)) (fun i => z (.inl i))
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inr i)) (fun i => z (.inr i))
  refine ⟨Sum.elim x x', ?_, ?_⟩ <;> funext i <;> cases i <;> simp [matrix_eq_lem_1444, hx, hx', e, e']

theorem CoreArithmeticEvalNs.IsMatrixIffPred12 (t : Matrix κ ι R) {d : CoreArithmeticNs1386 R A ι} {d' : CoreArithmeticNs1386 R A κ} (h : d.CoreArithmeticEvalNs) (h' : d'.CoreArithmeticEvalNs) :
    (d.IsMatrixIffPred12 t d').CoreArithmeticEvalNs := by
  unfold CoreArithmeticNs1386.CoreArithmeticEvalNs CoreArithmeticNs1386.IsMatrixIffPred12
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl (.inl i))) z
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inl (.inr i))) (arithmeticAction R t z - fun i => y (.inr i))
  refine ⟨Sum.elim x x', funext fun i => ?_, ?_⟩
  · rcases i with (i | i) | i <;> simp [matrix_eq_lem_2080, matrix_eq_lem_1444, matrix_eq_lem_122, polynomial_rings_eq_lem_5172, core_arithmetic_eq_lem_24950, hx, hx', e, e']
  · simp [matrix_eq_lem_122, e]
end CoreArithmeticEvalNs

theorem polynomial_rings_exists_lem_2 (d : CoreArithmeticNs1386 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.CoreArithmeticEvalNs → Function.Surjective (arithmeticAction R (fromRows k p))) ∧ ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.coreArithmeticDef_34 (fun j => U (a j)) ⊓ tensorLiouvilleDef_10 k ⊥).map p := by
  let e := Fintype.equivFin d.ν
  let f := Fintype.equivFin d.μ
  let E : Unit × Fin _ ≃ d.ν := (Equiv.punitProd _).trans e.symm
  refine ⟨_, _, d.a ∘ e.symm, d.k.submatrix f.symm E, d.p.submatrix id E, fun h w => ?_, fun M U => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := h (fun i => w (.inl (f i))) (fun i => w (.inr i))
    refine ⟨x ∘ E, funext fun i => ?_⟩
    rcases i with i | i <;> simp [matrix_eq_lem_2080, matrix_linear_eq_of_matrix_lem_92, Function.comp_def, hx, hx']
  · refine Sub.ext fun y => ?_
    rw [core_arithmetic_iff_lem_114, Sub.polynomial_rings_iff_lem_6]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      refine ⟨x ∘ E, ⟨Sub.matrix_linear_iff_lem_6.2 fun j => hx _, Sub.submodule_iff_lem_2.2 ?_⟩, ?_⟩
      · ext i
        simp [matrix_linear_eq_of_matrix_lem_92, Function.comp_def, hk]
      · simp [matrix_linear_eq_of_matrix_lem_92, Function.comp_def]
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ E.symm, fun j => ?_, funext fun i => ?_, (matrix_linear_eq_of_matrix_lem_92 d.p id E x).symm⟩
      · have := Sub.matrix_linear_iff_lem_6.1 hx (e j)
        rw [Function.comp_apply, e.symm_apply_apply] at this
        exact this
      · simpa [matrix_linear_eq_of_matrix_lem_92] using congrFun (Sub.submodule_iff_lem_2.1 (Sub.matrix_linear_iff_of_matrix_lem.1 hk)) (f i)
end CoreArithmeticNs1386

theorem core_arithmetic_eq_of_matrix_lem_602 {R : Type} [CommRing R] (N : ConvexMeasureNs1682.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toCoreArithmeticNs170.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.convex_measure_eq_lem_7024 ((S ⊓ tensorLiouvilleDef_10 k ⊥).map p) = N.convex_measure_eq_lem_7024 (S.map (fromRows k p)) - N.convex_measure_eq_lem_7024 (S.map k) := by
  classical
  have e : (S.map (fromRows k p)).tensorLiouvilleDef_10 (fromRows (0 : Matrix κ ι R) 1) = (S ⊓ tensorLiouvilleDef_10 k ⊥).map p := by
    refine Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨x, ⟨hx, hk⟩, e⟩ => ⟨x, hx, ?_⟩⟩
    · rw [matrix_eq_lem_2080, matrix_eq_lem_2080, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248] at e
      exact ⟨x, ⟨hx, Sub.submodule_iff_lem_2.2 (funext fun i => congrFun e (.inl i))⟩, funext fun i => congrFun e (.inr i)⟩
    · rw [matrix_eq_lem_2080, matrix_eq_lem_2080, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, ← e, Sub.submodule_iff_lem_2.1 (Sub.matrix_linear_iff_of_matrix_lem.1 hk)]
  have key := N.convex_measure_eq_of_matrix_lem_136 (fromRows (0 : Matrix κ ι R) 1) (fromCols (1 : Matrix κ κ R) 0) (fromCols (0 : Matrix ι κ R) 1)
    (fromRows (1 : Matrix κ κ R) 0) (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]; simp [fromBlocks_one])
    (by simp [fromCols_mul_fromRows]) h
  rw [e, Sub.matrix_eq_lem_46, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero] at key
  linarith

theorem core_arithmetic_eq_of_matrix_lem_396 {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    ConvexMeasureNs826.matrixLinearDef_900 ((S ⊓ tensorLiouvilleDef_10 k ⊥).map p : M.Sub ι) =
      ConvexMeasureNs826.matrixLinearDef_900 (S.map (fromRows k p) : M.Sub _) - ConvexMeasureNs826.matrixLinearDef_900 (S.map k : M.Sub κ) := by
  have e₁ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 k S
  have e₂ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (fromRows k p) S
  have e₃ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 p (S ⊓ tensorLiouvilleDef_10 k ⊥)
  have : S ⊓ tensorLiouvilleDef_10 k ⊥ ⊓ tensorLiouvilleDef_10 p ⊥ = S ⊓ tensorLiouvilleDef_10 (fromRows k p) ⊥ := Sub.ext fun x => by
    simp only [Sub.matrix_linear_iff_lem_16, Sub.matrix_linear_iff_of_matrix_lem, Sub.submodule_iff_lem_2, matrix_eq_lem_2080, CoreArithmeticNs1386.core_arithmetic_iff_lem_94, and_assoc]
  rw [this] at e₃
  linarith

end PlacedTensorLiouville.CoreArithmeticEvalNs2
