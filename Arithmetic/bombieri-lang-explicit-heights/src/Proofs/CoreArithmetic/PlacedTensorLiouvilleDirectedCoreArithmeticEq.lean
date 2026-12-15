module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZero
public import Proofs.CoreArithmetic.ConvexMeasureNs2026CoreArithmeticEq

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticDirectedNs
open CoreArithmeticNs170.Sub ConvexMeasureNs826 MatrixLinearNs254
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section Directed
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Nonempty J]

theorem core_arithmetic_eq_of_matrix_lem_540 (t : Matrix κ ι K) {A : J → M.Sub κ} (h : Directed (· ≤ ·) A) :
    tensorLiouvilleDef_10 t (⨆ j, A j : M.Sub κ) = (⨆ j, (A j).tensorLiouvilleDef_10 t : M.Sub ι) := by
  refine CoreArithmeticExtendNs4.convex_measure_eq_of_mono_lem_8 (L := M.Sub κ) (L' := M.Sub ι) (f := tensorLiouvilleDef_10 t) (fun _ _ => matrix_le_lem_8 t)
    (C := 1) (fun x y hxy => ?_) h
  rw [one_mul, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, ← core_arithmetic_le_lem_3296 hxy,
    ← core_arithmetic_le_lem_3296 (matrix_le_lem_8 t hxy)]
  exact ENNReal.toReal_mono (core_arithmetic_ne_of_matrix_lem _ _) (M.matrix_linear_le_of_matrix_lem_42 t x y)

theorem core_arithmetic_le_lem_4022 {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, matrixLinearDef_900 (A j) ≤ c) :
    matrixLinearDef_900 (⨆ j, A j : M.Sub ι) ≤ c :=
  (CoreArithmeticExtendNs4.convex_measure_eq_lem_2968 (L := M.Sub ι) h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive CoreArithmeticDirectedNs2 : K[X] → ℕ → Prop
  | one : CoreArithmeticDirectedNs2 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : CoreArithmeticDirectedNs2 q m → CoreArithmeticDirectedNs2 ((C α * X + C β) * q) (m + 1)

theorem CoreArithmeticDirectedNs2.nat_deg_abs_le_lem_2 {q : K[X]} {m : ℕ} (h : CoreArithmeticDirectedNs2 q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | cons _ _ ih => exact natDegree_mul_le.trans ((add_le_add (matrix_nat_deg_le_lem_12 _ _) ih).trans_eq (add_comm _ _))

theorem CoreArithmeticDirectedNs2.mul {q q' : K[X]} {m m' : ℕ} (h : CoreArithmeticDirectedNs2 q m) (h' : CoreArithmeticDirectedNs2 q' m') : CoreArithmeticDirectedNs2 (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => exact mul_assoc _ _ q' ▸ ih.cons h₀

theorem prod_prop_lem_34 {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    CoreArithmeticDirectedNs2 (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using CoreArithmeticDirectedNs2.one
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    exact (ih _ fun i => hl i.succ).cons (hl 0)

theorem CoreArithmeticDirectedNs2.prod_ne_zero_lem_8 {q : K[X]} {m : ℕ} (h : CoreArithmeticDirectedNs2 q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ _ _ _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, Fin.cases h₀ hl, by simp [Fin.prod_univ_succ]⟩

section ConvexMeasureImagesNs
variable {a : ConvexMeasureNs1988 M}

abbrev coreArithmeticDef_2506 (K : Type) [Field K] := {x : K[X] × ℕ // CoreArithmeticDirectedNs2 x.1 x.2}

instance : Nonempty (coreArithmeticDef_2506 K) := ⟨⟨(1, 0), .one⟩⟩

def convexMeasureDef_638 (a : ConvexMeasureNs1988 M) (e : ℕ) (x : coreArithmeticDef_2506 K) : M.Sub (Fin e) := (a (e + x.1.2)).tensorLiouvilleDef_10 (matrixCoeffDef_6 x.1.1 e (e + x.1.2))

theorem core_arithmetic_eq_lem_14254 (a : ConvexMeasureNs1988 M) (e : ℕ) : a.IsMatrixProdNeZeroPred e = ⨆ x, convexMeasureDef_638 a e x := by
  refine le_antisymm (iSup_le fun m => iSup₂_le fun l hl => le_iSup (convexMeasureDef_638 a e) ⟨(_, m), prod_prop_lem_34 l hl⟩)
    (iSup_le fun x => ?_)
  obtain ⟨l, hl, hx⟩ := x.2.prod_ne_zero_lem_8
  exact le_iSup_of_le x.1.2 (le_iSup₂_of_le l hl (by rw [convexMeasureDef_638, hx]))

theorem core_arithmetic_le_lem_5246 {q : K[X]} {m e e' : ℕ} (h : CoreArithmeticDirectedNs2 q m) (he : e' = e + m) :
    (a e').tensorLiouvilleDef_10 (matrixCoeffDef_6 q e e') ≤ a.IsMatrixProdNeZeroPred e := by
  subst he
  exact core_arithmetic_eq_lem_14254 a e ▸ le_iSup (convexMeasureDef_638 a e) ⟨(q, m), h⟩

theorem core_arithmetic_le_lem_6840 (a : ConvexMeasureNs1988 M) (e : ℕ) : a e ≤ a.IsMatrixProdNeZeroPred e := by
  simpa [matrix_coeff_nat_deg_lt_lem] using core_arithmetic_le_lem_5246 (a := a) (e := e) (e' := e) CoreArithmeticDirectedNs2.one rfl

theorem core_arithmetic_le_of_nat_deg_lem_4 (h : a.ConvexMeasureNs82) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').tensorLiouvilleDef_10 (matrixCoeffDef_6 q e e') ≤ (a e'').tensorLiouvilleDef_10 (matrixCoeffDef_6 (q' * q) e e'') := by
  rw [← core_arithmetic_eq_of_nat_deg_lem_4 q' hq, ← submodule_matrix_abs_lt_lem]
  exact matrix_le_lem_8 _ (matrix_iff_lem_18.1 (core_arithmetic_le_of_nat_deg_lem_2 h fun j hj => by omega))

theorem core_arithmetic_le_lem_5522 (h : a.ConvexMeasureNs82) (e : ℕ) : Directed (· ≤ ·) (convexMeasureDef_638 a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have d := hq.nat_deg_abs_le_lem_2
  have d' := hq'.nat_deg_abs_le_lem_2
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, core_arithmetic_le_of_nat_deg_lem_4 h ?_ ?_, ?_⟩
  · simp only at *
    omega
  · simp only at *
    omega
  · simp only [convexMeasureDef_638, mul_comm q' q] at *
    exact core_arithmetic_le_of_nat_deg_lem_4 h (by omega) (by omega)

theorem nat_deg_le_lem_22 (h : a.ConvexMeasureNs82) : a.IsMatrixProdNeZeroPred.IsSaturated := fun α β e h₀ => by
  have hl : (C α * X + C β).natDegree + e ≤ e + 1 := by
    have := matrix_nat_deg_le_lem_12 α β
    omega
  have lin : CoreArithmeticDirectedNs2 (C α * X + C β) 1 := by simpa using CoreArithmeticDirectedNs2.one.cons h₀
  rw [core_arithmetic_eq_lem_14254 a (e + 1), core_arithmetic_eq_of_matrix_lem_540 _ (core_arithmetic_le_lem_5522 h _)]
  simp only [convexMeasureDef_638, submodule_matrix_abs_lt_lem, matrix_coeff_eq_lem_4, core_arithmetic_eq_of_nat_deg_lem_4 _ hl]
  refine le_antisymm (iSup_le fun x => core_arithmetic_le_lem_5246 (x.2.mul lin) (add_assoc _ _ _)) ?_
  rw [core_arithmetic_eq_lem_14254]
  refine iSup_mono fun x => ?_
  have d := x.2.nat_deg_abs_le_lem_2
  have := matrix_nat_deg_le_lem_12 α β
  rw [mul_comm x.1.1]
  exact core_arithmetic_le_of_nat_deg_lem_4 h (by omega) (by omega)

end ConvexMeasureImagesNs

theorem core_arithmetic_prop_lem_1576 {J : Type} [Fintype J] (S : M.Sub Unit) : (sum_eq_of_has_deriv_lem fun _ : J => S) = S.pow J :=
  submodule_iff_lem_212 fun x => (matrix_linear_iff_lem_502 _ x).trans submodule_iff_lem_6.symm

theorem core_arithmetic_eq_lem_22792 (S : M.Sub Unit) : ConvexMeasureNs1988.IsSaturated fun e => sum_eq_of_has_deriv_lem fun _ : Fin e => S := fun α β e h₀ => by
  simp only [core_arithmetic_prop_lem_1576]
  refine le_antisymm ?_ (matrix_iff_lem_18.1 (sum_le_of_matrix_lem_28 _ S))
  obtain ⟨s, hs⟩ := matrix_eq_of_coprime_lem_2
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h₀)) e
  calc tensorLiouvilleDef_10 (matrixDef_328 α β e) (S.pow _) ≤ tensorLiouvilleDef_10 (matrixDef_328 α β e) (tensorLiouvilleDef_10 s (S.pow _)) :=
        matrix_le_lem_8 _ (matrix_iff_lem_18.1 (sum_le_of_matrix_lem_28 s S))
    _ = S.pow _ := by rw [submodule_matrix_abs_lt_lem, hs, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]

theorem core_arithmetic_eq_of_matrix_lem_860 (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    matrixDef_736 g (e + 1) * matrixDef_328 α β e =
      matrixDef_328 (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * matrixDef_736 g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * matrixMatrixDef_274 g 0 + C β * matrixMatrixDef_274 g 1 := by
    simp only [matrixMatrixDef_274, map_add, map_mul]
    ring
  rw [matrix_coeff_eq_lem_4 (α * g 0 0 + β * g 1 0), hl]
  refine Eq.trans ?_ (core_arithmetic_eq_of_nat_deg_lem_24 _ (nat_deg_lt_of_matrix_lem g) (e + 1)).symm
  ext i j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [core_arithmetic_eq_of_matrix_lem_266, matrixDef_736, det_ne_zero_of_lin_indep_lem, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem matrix_eq_lem_2570 (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrixDef_736 (γ : Matrix (Fin 2) (Fin 2) K) e) = A.tensorLiouvilleDef_10 (matrixDef_736 (γ⁻¹ : GL (Fin 2) K) e) :=
  matrix_linear_eq_of_matrix_lem_1352 (by rw [← polynomial_rings_eq_of_matrix_lem_104, Units.inv_mul, matrix_det_coeff_ne_zero_lem])
    (by rw [← polynomial_rings_eq_of_matrix_lem_104, Units.mul_inv, matrix_det_coeff_ne_zero_lem]) A

theorem matrix_eq_lem_548 (γ : GL (Fin 2) K) {a : ConvexMeasureNs1988 M} (h : a.IsSaturated) :
    ConvexMeasureNs1988.IsSaturated fun e => (a e).tensorLiouvilleDef_10 (matrixDef_736 (γ : Matrix (Fin 2) (Fin 2) K) e) := fun α β e h₀ => by
  rw [submodule_matrix_abs_lt_lem, core_arithmetic_eq_of_matrix_lem_860, ← submodule_matrix_abs_lt_lem, h]
  intro h₁
  have h₂ : Matrix.vecMul ![α, β] (γ : Matrix (Fin 2) (Fin 2) K) = 0 := by
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h₁
    ext i
    fin_cases i <;> simpa [Matrix.vecMul, dotProduct]
  have h₃ := Matrix.eq_zero_of_vecMul_eq_zero γ.det_ne_zero h₂
  exact h₀ (Prod.ext (congrFun h₃ 0) (congrFun h₃ 1))

theorem matrix_eq_lem_2166 (γ : GL (Fin 2) K) {a : ConvexMeasureNs1988 M} (h : a.IsSaturated) :
    ConvexMeasureNs1988.IsSaturated fun e => (a e).map (matrixDef_736 (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [matrix_eq_lem_2570] using matrix_eq_lem_548 γ⁻¹ h

end CoreArithmeticDirectedNs
end ConvexMeasureNs2026
end PlacedTensorLiouville
