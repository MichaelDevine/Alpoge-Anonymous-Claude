module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
import Proofs.MatrixLinear.PlacedTensorLiouvilleActMatrixLinearEq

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
variable (U : A → M.Sub Unit)

theorem core_arithmetic_iff_lem_114 {d : CoreArithmeticNs1386 R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ arithmeticAction M.W d.k x = 0 ∧ arithmeticAction M.W d.p x = y := by
  simp only [eval, polynomial_rings_iff_lem_6, matrix_linear_iff_lem_16, matrix_linear_iff_lem_6, matrix_linear_iff_of_matrix_lem, matrix_linear_eq_lem_7196, submodule_iff_lem_2, and_assoc]
  rfl

private theorem core_arithmetic_iff_lem_94 {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]

theorem matrix_eq_lem_812 (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  simp only [core_arithmetic_iff_lem_114, gen, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx (), fun hy => ⟨y, fun _ => hy, trivial, rfl⟩⟩

theorem core_arithmetic_eq_lem_2184 : (IsWittSubspaceLePred2 ι).eval U = ⊥ := matrix_abs_lt_lem_54 _

theorem matrix_eq_lem_18 (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  simp only [core_arithmetic_iff_lem_114, pow, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, submodule_iff_lem_6]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx, fun hy => ⟨y, hy, trivial, rfl⟩⟩

theorem core_arithmetic_eq_of_matrix_lem_12 (t : Matrix κ ι R) (d : CoreArithmeticNs1386 R A ι) : (d.map t).eval U = (d.eval U).map t :=
  (Sub.matrix_eq_lem_46 ..).symm

theorem core_arithmetic_eq_lem_8768 (d d' : CoreArithmeticNs1386 R A ι) : (d.abs_eq_lem_14 d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [submodule_matrix_iff_lem, core_arithmetic_iff_lem_114, abs_eq_lem_14, matrix_eq_lem_1444, matrix_eq_lem_122, matrix_eq_zero_lem_84, zero_add, add_zero, core_arithmetic_iff_lem_94]
  constructor
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩

theorem core_arithmetic_eq_lem_15138 (d : CoreArithmeticNs1386 R A ι) (d' : CoreArithmeticNs1386 R A κ) : (d.convex_measure_eq_lem_4092 d').eval U = (d.eval U).convex_measure_eq_lem_4092 (d'.eval U) :=
  Sub.ext fun y => by
    simp only [matrix_linear_iff_lem_678, core_arithmetic_iff_lem_114, convex_measure_eq_lem_4092, matrix_eq_lem_1444, matrix_eq_zero_lem_84, zero_add, add_zero, core_arithmetic_iff_lem_94]
    constructor
    · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
      exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', rfl⟩
    · rintro ⟨⟨x, hx, hk, e⟩, x', hx', hk', e'⟩
      exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, funext (Sum.forall.2 ⟨congrFun e, congrFun e'⟩)⟩

theorem core_arithmetic_eq_of_matrix_lem_824 (t : Matrix κ ι R) (d : CoreArithmeticNs1386 R A ι) (d' : CoreArithmeticNs1386 R A κ) :
    (d.IsMatrixIffPred12 t d').eval U = d.eval U ⊓ (d'.eval U).tensorLiouvilleDef_10 t := Sub.ext fun y => by
  simp only [matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, core_arithmetic_iff_lem_114, IsMatrixIffPred12, matrix_eq_lem_2080, matrix_eq_lem_1444, matrix_eq_lem_122, matrix_eq_zero_lem_84, polynomial_rings_eq_lem_5172,
    core_arithmetic_eq_lem_24950, zero_add, add_zero, core_arithmetic_iff_lem_94, add_neg_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section CoreArithmeticEvalNs
theorem matrix_surj_eq_lem (a : A) : (gen a : CoreArithmeticNs1386 R A Unit).CoreArithmeticEvalNs := fun _ z => ⟨z, funext Empty.rec, core_arithmetic_eq_lem_248 z⟩

omit [Fintype κ] in
theorem CoreArithmeticEvalNs.map {t : Matrix κ ι R} (ht : Function.Surjective (arithmeticAction R t)) {d : CoreArithmeticNs1386 R A ι} (h : d.CoreArithmeticEvalNs) :
    (d.map t).CoreArithmeticEvalNs := fun y z => by
  obtain ⟨z, rfl⟩ := ht z
  obtain ⟨x, hk, rfl⟩ := h y z
  exact ⟨x, hk, core_arithmetic_eq_lem_24950 ..⟩

omit [Fintype ι] [Fintype κ] in
theorem CoreArithmeticEvalNs.convex_measure_eq_lem_4092 {d : CoreArithmeticNs1386 R A ι} {d' : CoreArithmeticNs1386 R A κ} (h : d.CoreArithmeticEvalNs) (h' : d'.CoreArithmeticEvalNs) : (d.convex_measure_eq_lem_4092 d').CoreArithmeticEvalNs := by
  change ∀ y z, ∃ x, arithmeticAction R (fromBlocks d.k 0 0 d'.k) x = y ∧ arithmeticAction R (fromBlocks d.p 0 0 d'.p) x = z
  simp only [matrix_eq_lem_1444, matrix_eq_zero_lem_84, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h (y ∘ .inl) (z ∘ .inl)
  obtain ⟨x', hk', hp'⟩ := h' (y ∘ .inr) (z ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', Sum.elim_comp_inl_inr, and_self]

theorem CoreArithmeticEvalNs.IsMatrixIffPred12 (t : Matrix κ ι R) {d : CoreArithmeticNs1386 R A ι} {d' : CoreArithmeticNs1386 R A κ} (h : d.CoreArithmeticEvalNs) (h' : d'.CoreArithmeticEvalNs) :
    (d.IsMatrixIffPred12 t d').CoreArithmeticEvalNs := by
  change ∀ y z, ∃ x, arithmeticAction R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p))) x = y ∧
    arithmeticAction R (fromCols d.p (0 : Matrix ι d'.ν R)) x = z
  simp only [matrix_eq_lem_2080, matrix_eq_lem_1444, matrix_eq_lem_122, matrix_eq_zero_lem_84, polynomial_rings_eq_lem_5172, core_arithmetic_eq_lem_24950, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ .inl) z
  obtain ⟨x', hk', hp'⟩ := h' ((y ∘ .inl) ∘ .inr) (arithmeticAction R t z - y ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', neg_sub, add_sub_cancel, Sum.elim_comp_inl_inr, and_self]
end CoreArithmeticEvalNs

theorem polynomial_rings_exists_lem_2 (d : CoreArithmeticNs1386 R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.CoreArithmeticEvalNs → Function.Surjective (arithmeticAction R (fromRows k p))) ∧ ∀ (M : CoreArithmeticNs170.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.coreArithmeticDef_34 (fun j => U (a j)) ⊓ tensorLiouvilleDef_10 k ⊥).map p := by
  let a := (Fintype.equivFin d.ν).symm
  let b := (Fintype.equivFin d.μ).symm
  let e : Unit × Fin (Fintype.card d.ν) ≃ d.ν := (Equiv.uniqueProd _ _).trans a
  have back : ∀ {W : Type _} (x : d.ν → W), (x ∘ e) ∘ e.symm = x := fun x =>
    funext fun j => congrArg x (e.apply_symm_apply j)
  refine ⟨_, _, d.a ∘ a, d.k.submatrix b e, d.p.submatrix id e, fun h y => ?_, fun M U => Sub.ext fun y => ?_⟩
  · obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ b.symm) (y ∘ .inr)
    refine ⟨x ∘ e, ?_⟩
    simp only [matrix_eq_lem_2080, matrix_linear_eq_of_matrix_lem_92, Function.comp_assoc, e.self_comp_symm, b.symm_comp_self, hk, hp,
      Function.comp_id, Sum.elim_comp_inl_inr]
  · have kernel : ∀ z : d.μ → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
      ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
    simp only [core_arithmetic_iff_lem_114, polynomial_rings_iff_lem_6, matrix_linear_iff_lem_16, matrix_linear_iff_lem_6, matrix_linear_iff_of_matrix_lem, matrix_linear_eq_of_matrix_lem_92, submodule_iff_lem_2, kernel, Function.comp_id]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)
end CoreArithmeticNs1386

theorem core_arithmetic_eq_of_matrix_lem_602 {R : Type} [CommRing R] (N : ConvexMeasureNs1682.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toCoreArithmeticNs170.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.convex_measure_eq_lem_7024 ((S ⊓ tensorLiouvilleDef_10 k ⊥).map p) = N.convex_measure_eq_lem_7024 (S.map (fromRows k p)) - N.convex_measure_eq_lem_7024 (S.map k) := by
  classical
  have split := ConvexMeasureNs1682.convex_measure_eq_of_matrix_lem_136 (μ := ι) (κ := κ) (fromRows 0 1) (fromCols 1 0) (fromCols 0 1) (fromRows 1 0)
    (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols]; simp [fromBlocks_add])
    (by simp [fromCols_mul_fromRows]) h
  have sub : (S.map (fromRows k p)).tensorLiouvilleDef_10 (fromRows 0 1) = (S ⊓ tensorLiouvilleDef_10 k ⊥).map p := Sub.ext fun y => by
    simp only [matrix_linear_iff_of_matrix_lem, polynomial_rings_iff_lem_6, matrix_linear_iff_lem_16, submodule_iff_lem_2, matrix_eq_lem_2080, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, Sum.elim_eq_iff, and_assoc]
  rw [split, sub, Sub.matrix_eq_lem_46, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, add_sub_cancel_right]

theorem core_arithmetic_eq_of_matrix_lem_396 {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    ConvexMeasureNs826.matrixLinearDef_900 ((S ⊓ tensorLiouvilleDef_10 k ⊥).map p : M.Sub ι) =
      ConvexMeasureNs826.matrixLinearDef_900 (S.map (fromRows k p) : M.Sub _) - ConvexMeasureNs826.matrixLinearDef_900 (S.map k : M.Sub κ) := by
  have kernel : tensorLiouvilleDef_10 (fromRows k p) (⊥ : M.Sub _) = tensorLiouvilleDef_10 k ⊥ ⊓ tensorLiouvilleDef_10 p ⊥ := Sub.ext fun x => by
    simp [matrix_eq_lem_2080, funext_iff]
  have h₁ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 k S
  have h₂ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (fromRows k p) S
  have h₃ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 p (S ⊓ tensorLiouvilleDef_10 k ⊥)
  rw [kernel, ← inf_assoc] at h₂
  linarith

end PlacedTensorLiouville.CoreArithmeticEvalNs2
