module
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2
public import Proofs.CoreArithmetic.ConvexMeasureNs2026CoreArithmeticEqPart2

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
  refine CoreArithmeticExtendNs4.convex_measure_eq_of_mono_lem_8 (f := fun B : M.Sub κ => (B.tensorLiouvilleDef_10 t : M.Sub ι))
    (fun _ _ hxy => CoreArithmeticNs170.Sub.matrix_le_lem_8 t hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ENNReal.toReal_mono (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem x y) (M.matrix_linear_le_of_matrix_lem_42 t x y)
  rw [ConvexMeasureNs826.core_arithmetic_eq_lem_10086, ConvexMeasureNs826.core_arithmetic_eq_lem_10086] at h₁
  simp only [ConvexMeasureNs2062.rel, inf_eq_right.2 hxy, inf_eq_right.2 (CoreArithmeticNs170.Sub.matrix_le_lem_8 t hxy)] at h₁
  linarith

theorem core_arithmetic_le_lem_4022 {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, matrixLinearDef_900 (A j) ≤ c) :
    matrixLinearDef_900 (⨆ j, A j : M.Sub ι) ≤ c :=
  (CoreArithmeticExtendNs4.convex_measure_eq_lem_2968 h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive CoreArithmeticDirectedNs2 : K[X] → ℕ → Prop
  | one : CoreArithmeticDirectedNs2 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : CoreArithmeticDirectedNs2 q m → CoreArithmeticDirectedNs2 ((C α * X + C β) * q) (m + 1)

theorem CoreArithmeticDirectedNs2.nat_deg_abs_le_lem_2 {q : K[X]} {m : ℕ} (h : CoreArithmeticDirectedNs2 q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | @cons α β _ q m _ ih => exact natDegree_mul_le.trans (by have := matrix_nat_deg_le_lem_12 α β; omega)

theorem CoreArithmeticDirectedNs2.mul {q q' : K[X]} {m m' : ℕ} (h : CoreArithmeticDirectedNs2 q m) (h' : CoreArithmeticDirectedNs2 q' m') : CoreArithmeticDirectedNs2 (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => rw [mul_assoc, ← Nat.add_assoc]; exact ih.cons h₀

theorem prod_prop_lem_34 {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    CoreArithmeticDirectedNs2 (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using (CoreArithmeticDirectedNs2.one : CoreArithmeticDirectedNs2 (1 : K[X]) 0)
  | succ m ih => rw [Fin.prod_univ_succ]; exact CoreArithmeticDirectedNs2.cons (hl 0) (ih _ fun i => hl i.succ)

theorem CoreArithmeticDirectedNs2.prod_ne_zero_lem_8 {q : K[X]} {m : ℕ} (h : CoreArithmeticDirectedNs2 q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ q m _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, fun i => Fin.cases h₀ hl i, by simp [Fin.prod_univ_succ]⟩

section ConvexMeasureImagesNs
variable {a : ConvexMeasureNs1988 M}

abbrev coreArithmeticDef_2506 (K : Type) [Field K] := {x : K[X] × ℕ // CoreArithmeticDirectedNs2 x.1 x.2}

instance : Nonempty (coreArithmeticDef_2506 K) := ⟨⟨(1, 0), CoreArithmeticDirectedNs2.one⟩⟩

def convexMeasureDef_638 (a : ConvexMeasureNs1988 M) (e : ℕ) (x : coreArithmeticDef_2506 K) : M.Sub (Fin e) := (a (e + x.1.2)).tensorLiouvilleDef_10 (matrixCoeffDef_6 x.1.1 e (e + x.1.2))

theorem core_arithmetic_eq_lem_14254 (a : ConvexMeasureNs1988 M) (e : ℕ) : a.IsMatrixProdNeZeroPred e = ⨆ x, convexMeasureDef_638 a e x := by
  dsimp only [ConvexMeasureNs1988.IsMatrixProdNeZeroPred]
  refine le_antisymm (iSup_le fun m => iSup_le fun l => iSup_le fun hl => ?_) (iSup_le ?_)
  · exact le_iSup (convexMeasureDef_638 a e) ⟨(_, m), prod_prop_lem_34 l hl⟩
  · rintro ⟨⟨q, m⟩, hq⟩
    obtain ⟨l, hl, rfl⟩ := CoreArithmeticDirectedNs2.prod_ne_zero_lem_8 (q := q) (m := m) hq
    exact le_iSup_of_le m (le_iSup_of_le l (le_iSup_of_le hl le_rfl))

theorem core_arithmetic_le_lem_5246 {q : K[X]} {m e e' : ℕ} (h : CoreArithmeticDirectedNs2 q m) (he : e' = e + m) :
    (a e').tensorLiouvilleDef_10 (matrixCoeffDef_6 q e e') ≤ a.IsMatrixProdNeZeroPred e := by
  subst he
  rw [core_arithmetic_eq_lem_14254]
  exact le_iSup (convexMeasureDef_638 a e) ⟨(q, m), h⟩

theorem core_arithmetic_le_lem_6840 (a : ConvexMeasureNs1988 M) (e : ℕ) : a e ≤ a.IsMatrixProdNeZeroPred e := by
  have h := core_arithmetic_le_lem_5246 (a := a) (CoreArithmeticDirectedNs2.one (K := K)) (Nat.add_zero e).symm
  rwa [matrix_coeff_nat_deg_lt_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506] at h

theorem core_arithmetic_le_of_nat_deg_lem_4 (h : a.ConvexMeasureNs82) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').tensorLiouvilleDef_10 (matrixCoeffDef_6 q e e') ≤ (a e'').tensorLiouvilleDef_10 (matrixCoeffDef_6 (q' * q) e e'') := by
  rw [← core_arithmetic_eq_of_nat_deg_lem_4 q' hq e'', ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (core_arithmetic_le_of_nat_deg_lem_2 h fun j hj => by omega))

theorem core_arithmetic_le_lem_5522 (h : a.ConvexMeasureNs82) (e : ℕ) : Directed (· ≤ ·) (convexMeasureDef_638 a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have : q.natDegree ≤ m := hq.nat_deg_abs_le_lem_2
  have : q'.natDegree ≤ m' := hq'.nat_deg_abs_le_lem_2
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, ?_, ?_⟩ <;> dsimp only [convexMeasureDef_638]
  · exact core_arithmetic_le_of_nat_deg_lem_4 h (by omega) (by omega)
  · simp only [mul_comm q' q]
    exact core_arithmetic_le_of_nat_deg_lem_4 h (by omega) (by omega)

theorem nat_deg_le_lem_22 (h : a.ConvexMeasureNs82) : a.IsMatrixProdNeZeroPred.IsSaturated := by
  intro α β e h₀
  have hle : (C α * X + C β).natDegree + e ≤ e + 1 := by have := matrix_nat_deg_le_lem_12 α β; omega
  refine le_antisymm ?_ ?_
  · rw [core_arithmetic_eq_lem_14254 a (e + 1), core_arithmetic_eq_of_matrix_lem_540 _ (core_arithmetic_le_lem_5522 h (e + 1))]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    dsimp only [convexMeasureDef_638]
    rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, matrix_coeff_eq_lem_4, core_arithmetic_eq_of_nat_deg_lem_4 (e := e) (e' := e + 1) q hle (e + 1 + m), mul_comm q]
    exact core_arithmetic_le_lem_5246 (hq.cons h₀) (by omega)
  · rw [core_arithmetic_eq_lem_14254 a e]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    have := hq.nat_deg_abs_le_lem_2
    dsimp only [convexMeasureDef_638] at *
    refine le_trans ?_ (CoreArithmeticNs170.Sub.matrix_le_lem_8 (matrixDef_328 α β e) (core_arithmetic_le_lem_5246 (e := e + 1) hq rfl))
    rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, matrix_coeff_eq_lem_4, core_arithmetic_eq_of_nat_deg_lem_4 (e := e) (e' := e + 1) q hle (e + 1 + m), mul_comm q]
    exact core_arithmetic_le_of_nat_deg_lem_4 h (e' := e + m) (by omega) (by omega)

end ConvexMeasureImagesNs

theorem core_arithmetic_prop_lem_1576 {J : Type} [Fintype J] (S : M.Sub Unit) : (sum_eq_of_has_deriv_lem fun _ : J => S) = S.pow J :=
  CoreArithmeticNs170.Sub.ext fun x => (matrix_linear_iff_lem_502 _ x).trans CoreArithmeticNs170.Sub.submodule_iff_lem_6.symm

private theorem coprime_ne_zero_lem {α β : K} (h : (α, β) ≠ 0) : IsCoprime α β := by
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := fun hβ => h (by rw [hα, hβ]; rfl)
    exact ⟨0, β⁻¹, by simp [hβ]⟩
  · exact ⟨α⁻¹, 0, by simp [hα]⟩

theorem core_arithmetic_eq_lem_22792 (S : M.Sub Unit) : ConvexMeasureNs1988.IsSaturated fun e => sum_eq_of_has_deriv_lem fun _ : Fin e => S := by
  intro α β e h₀
  show (sum_eq_of_has_deriv_lem fun _ : Fin (e + 1) => S).tensorLiouvilleDef_10 (matrixDef_328 α β e) = sum_eq_of_has_deriv_lem fun _ : Fin e => S
  rw [core_arithmetic_prop_lem_1576, core_arithmetic_prop_lem_1576]
  obtain ⟨s, hs⟩ := matrix_eq_of_coprime_lem_2 (coprime_ne_zero_lem h₀) e
  refine le_antisymm ?_ (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 _ S))
  calc _ = ((S.pow (Fin (e + 1))).tensorLiouvilleDef_10 (matrixDef_328 α β e)).map (s * matrixDef_328 α β e) := by
        rw [hs, CoreArithmeticNs170.Sub.matrix_eq_lem]
    _ ≤ (S.pow (Fin (e + 1))).map s := by
        rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46]; exact CoreArithmeticNs170.Sub.matrix_le_lem_6 s (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 le_rfl)
    _ = S.pow (Fin e) := CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_14 hs S

theorem core_arithmetic_eq_of_matrix_lem_860 (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    matrixDef_736 g (e + 1) * matrixDef_328 α β e =
      matrixDef_328 (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * matrixDef_736 g e := by
  ext r i
  rw [core_arithmetic_eq_of_matrix_lem_266, matrix_coeff_eq_lem_4,
    show matrixDef_736 g e = det_ne_zero_of_lin_indep_lem (fun j : Fin e => matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (e - 1 - j)) e from rfl,
    core_arithmetic_eq_of_nat_deg_lem_24 _ (nat_deg_lt_of_matrix_lem g) (e + 1)]
  simp only [matrixDef_736, det_ne_zero_of_lin_indep_lem, Fin.val_succ, Fin.val_castSucc]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add]
  congr 2
  have hi := i.isLt
  obtain ⟨k, hk⟩ : ∃ k, e - 1 - (i : ℕ) = k := ⟨_, rfl⟩
  rw [show e + 1 - 1 - ((i : ℕ) + 1) = k by omega, show e + 1 - 1 - (i : ℕ) = k + 1 by omega, hk]
  simp only [matrixMatrixDef_274, C_add, C_mul]
  ring

theorem matrix_eq_lem_2570 (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrixDef_736 (γ : Matrix (Fin 2) (Fin 2) K) e) = A.tensorLiouvilleDef_10 (matrixDef_736 (γ⁻¹ : GL (Fin 2) K) e) :=
  CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (by rw [← polynomial_rings_eq_of_matrix_lem_104, Units.inv_mul, matrix_det_coeff_ne_zero_lem])
    (by rw [← polynomial_rings_eq_of_matrix_lem_104, Units.mul_inv, matrix_det_coeff_ne_zero_lem]) A

private theorem matrix_det_sum_ne_zero_lem_4 {g : Matrix (Fin 2) (Fin 2) K} (hd : g.det ≠ 0) {α β : K} (h : (α, β) ≠ 0) :
    (α * g 0 0 + β * g 1 0, α * g 0 1 + β * g 1 1) ≠ 0 := by
  rw [Matrix.det_fin_two] at hd
  rw [Ne, Prod.mk_eq_zero] at h ⊢
  rintro ⟨h₁, h₂⟩
  refine h ⟨(mul_eq_zero.1 ?_).resolve_right hd, (mul_eq_zero.1 ?_).resolve_right hd⟩
  · linear_combination g 1 1 * h₁ - g 1 0 * h₂
  · linear_combination g 0 0 * h₂ - g 0 1 * h₁

theorem matrix_eq_lem_548 (γ : GL (Fin 2) K) {a : ConvexMeasureNs1988 M} (h : a.IsSaturated) :
    ConvexMeasureNs1988.IsSaturated fun e => (a e).tensorLiouvilleDef_10 (matrixDef_736 (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  intro α β e h₀
  dsimp only
  rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, core_arithmetic_eq_of_matrix_lem_860, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
    h _ _ _ (matrix_det_sum_ne_zero_lem_4 (Matrix.isUnits_det_units γ).ne_zero h₀)]

theorem matrix_eq_lem_2166 (γ : GL (Fin 2) K) {a : ConvexMeasureNs1988 M} (h : a.IsSaturated) :
    ConvexMeasureNs1988.IsSaturated fun e => (a e).map (matrixDef_736 (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [matrix_eq_lem_2570] using matrix_eq_lem_548 γ⁻¹ h

end CoreArithmeticDirectedNs
end ConvexMeasureNs2026
end PlacedTensorLiouville
