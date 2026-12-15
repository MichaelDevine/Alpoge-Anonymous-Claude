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
  refine ⟨single a' a 1, 0, fun c' c e => ?_, by simp, ?_, by simp [coreArithmeticDef_890]⟩
  · obtain ⟨rfl, rfl⟩ : a' = c' ∧ a = c := by simpa [single_apply] using e
    exact h
  · ext c
    by_cases e : a = c <;> simp [coreArithmeticDef_890, vecMul, dotProduct, single_apply, e, eq_comm (a := c)]

theorem mono_eq_lem_124 : Monotone (monoDef_8 C : R → CoreArithmeticNs1386 C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, core_arithmetic_le_of_matrix_lem_24, fun k' k e => ?_, vecMul_one _, ?_⟩
  · obtain ⟨rfl, rfl⟩ : b' = k' ∧ b = k := by simpa [single_apply] using e
    exact h
  · ext k c
    by_cases e : k = b' <;> simp [monoDef_8, mul_apply, single_apply, one_apply, e, eq_comm]

theorem core_arithmetic_eq_zero_lem_550 (a : ι → C) : ArtinGaloisStruct12 r (coreArithmeticDef_890 R ∘ a) = 0 := by
  have : convex_measure_le_lem_46 (coreArithmeticDef_890 R ∘ a) = 0 := by
    ext x y
    simp [convex_measure_le_lem_46, coreArithmeticDef_890]
  rw [ArtinGaloisStruct12, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def coreArithmeticDef_2378 : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (convex_measure_le_lem_46 (Sum.elim (coreArithmeticDef_890 R ∘ a) (monoDef_8 C ∘ b))) (core_arithmetic_eq_zero_lem_8 (Sum.elim (coreArithmeticDef_890 R ∘ a) (monoDef_8 C ∘ b)) (fromCols t 1))
def IsMatrixLePred24 : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (convex_measure_le_lem_46 (monoDef_8 C ∘ b)) (core_arithmetic_eq_zero_lem_8 (monoDef_8 C ∘ b) 1))

theorem core_arithmetic_le_lem_1736 : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (coreArithmeticDef_2378 a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (IsMatrixLePred24 (C := C) b t) := by
  classical
  refine tensor_liouville_le_lem_8 r
    (of fun x y => match x, y with
      | .inl (.inr k, s), .inl k' => if k = k' ∧ s = b k then -1 else 0
      | .inl (.inr k, s), .inr (.inr z) => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr z, .inr (.inr z') => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl i', c) => if i = i' ∧ c = a i then 1 else 0
      | .inr (k, c'), (.inl i, c) => if c' = c ∧ c = a i then t k i else 0
      | .inr z, (.inr k, c) => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨i | k, s⟩ | z) (k' | z' | z') h <;> simp at h ⊢
    · simp [h.1 ▸ h.2]
    · simp [h.1]
    · simp [h]
  · rintro (i | ⟨k, c'⟩) ⟨i' | k', c⟩ h <;> simp at h ⊢
    · exact h.2.le
    · exact h.1.ge
    · exact h.2.ge
  · ext (⟨i | k, s⟩ | ⟨k, s⟩) ⟨i' | k', c⟩ <;>
      simp [coreArithmeticDef_2378, IsMatrixLePred24, mul_apply, convex_measure_le_lem_46, core_arithmetic_eq_zero_lem_8, coreArithmeticDef_890, monoDef_8, Fintype.sum_prod_type, one_apply, ite_and] <;>
      grind

theorem core_arithmetic_le_lem_238 : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (IsMatrixLePred24 (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (coreArithmeticDef_2378 a b t) := by
  classical
  refine tensor_liouville_le_lem_8 r
    (of fun x y => match x, y with
      | .inl k, .inl z => if z = (.inr k, b k) then -1 else 0
      | .inl k, .inr z => if z = (k, b k) then 1 else 0
      | .inr (.inl (k, s)), .inr z => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr (.inr z), .inr z' => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl i, c), .inl i' => if i = i' ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr k, c), .inr z => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, s⟩ | z) (z' | z') h <;> simp at h ⊢
    · simp [h]
    · simp [h]
    · simp [h.1]
    · simp [h]
  · rintro ⟨i | k, c⟩ (i' | z) h <;> simp at h ⊢
    · simp [h.2, h.1]
    · exact h.1.ge
    · simp [h]
  · ext (k | ⟨k, s⟩ | ⟨k, s⟩) (i' | ⟨k', c⟩) <;>
      simp [coreArithmeticDef_2378, IsMatrixLePred24, mul_apply, convex_measure_le_lem_46, core_arithmetic_eq_zero_lem_8, coreArithmeticDef_890, monoDef_8, Fintype.sum_prod_type, one_apply, ite_and]
    grind

theorem matrix_eq_lem_2364 : mvpolyPolySuppDef r (Sum.elim (coreArithmeticDef_890 R ∘ a) (monoDef_8 C ∘ b)) (fromCols t 1) =
    r.N b a t + mvpolyPolySuppDef r (monoDef_8 C ∘ b) (1 : Matrix κ κ ℚ) := by
  have h : coreArithmeticDef_8 r (Sum.elim (coreArithmeticDef_890 R ∘ a) (monoDef_8 C ∘ b)) (fromCols t 1) =
      r.N b a t + coreArithmeticDef_8 r (monoDef_8 C ∘ b) (1 : Matrix κ κ ℚ) :=
    (le_antisymm (core_arithmetic_le_lem_1736 r a b t) (core_arithmetic_le_lem_238 r a b t)).trans (r.block _ _ _ _ _ _ 0).1
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_add, matrix_eq_zero_lem_32, h, matrix_abs_lt_lem_30, core_arithmetic_eq_zero_lem_550, zero_add]
  ring
end split

theorem core_arithmetic_eq_lem_12398 : Nonempty (CoreArithmeticNs1212 r) := by
  classical
  obtain ⟨M, U, hU, -, hlg⟩ := (coreArithmeticDef_338 r).tendsto_surj_exists_lem
  have hcols : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → CoreArithmeticNs1386 C R) (t : Matrix κ ι ℚ),
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (det_ne_zero_of_lin_indep_lem t (U ∘ τ)) = mvpolyPolySuppDef r τ t := fun τ t => by
    rw [det_ne_zero_of_lin_indep_lem, Finset.sup_univ_eq_iSup]
    exact hlg τ t
  refine ⟨⟨M.toCoreArithmeticNs3872, U ∘ coreArithmeticDef_890 R, U ∘ monoDef_8 C, hU.comp mono_eq_lem_56, hU.comp mono_eq_lem_124, fun a b p q => ?_⟩⟩
  rw [← Matrix.one_mul p, ← core_arithmetic_eq_of_matrix_lem_570, ← matrix_eq_lem_2734, ← M.rel_map, matrix_eq_lem_430, Matrix.one_mul,
    ← ENNReal.toReal_eq_toReal_iff' (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) ENNReal.coe_ne_top, ConvexMeasureNs826.core_arithmetic_le_lem_3296 le_sup_right,
    ← core_arithmetic_eq_of_matrix_lem_666, Function.comp_assoc, Function.comp_assoc, ← Sum.comp_elim, hcols, hcols, matrix_eq_lem_2364]
  simp

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1436
