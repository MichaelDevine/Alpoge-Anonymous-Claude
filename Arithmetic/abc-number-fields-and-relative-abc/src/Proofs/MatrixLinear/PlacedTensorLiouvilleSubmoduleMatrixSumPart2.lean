module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs110
namespace MatrixLinearNs2678
variable {A : MatrixLinearNs110} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem submodule_matrix_sum_eq_lem {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := Subtype.ext (Submodule.ext h)

omit [Fintype κ] in
theorem matrix_linear_ne_lem_76 (e : ι ≃ κ) (x : ι → A.M.W) : PlacedTensorLiouville.arithmeticAction A.M.W (matrixDef_274 ℚ e) x = x ∘ e.symm := by
  funext k
  classical
  simp [PlacedTensorLiouville.arithmeticAction, matrixDef_274, ← Equiv.eq_symm_apply]

theorem matrix_linear_eq_lem_9434 (x : ι ⊕ κ → A.M.W) : PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) x = x ∘ Sum.inl := by
  funext i
  simp [PlacedTensorLiouville.arithmeticAction, matrixDef_212]

omit [Fintype ι] in
theorem abs_lt_lem_460 (x : κ → A.M.W) : PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j
  cases j <;> simp [PlacedTensorLiouville.arithmeticAction, matrixDef_774, Sum.inr.injEq]

theorem submodule_iff_lem_2 {x : ι → A.M.W} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ

theorem matrix_linear_iff_lem_132 {S : A.M.Sub ι} {T : A.M.Sub κ} {x : ι ⊕ κ → A.M.W} :
    x ∈ (matrix_linear_prop_lem_1388 S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem matrix_linear_iff_lem_1054 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (combinatoricsGraphDef_24 e S).1 ↔ x ∘ e ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [matrix_linear_ne_lem_76]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [matrix_linear_ne_lem_76]; funext k; simp⟩

theorem matrix_linear_iff_lem_1040 {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [← abs_lt_lem_460]
  rfl

theorem abs_iff_lem_30 {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} : x ∈ (core_arithmetic_eq_lem_20108 S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ Sum.inr, ?_⟩
    rwa [matrix_linear_eq_lem_9434, Sum.elim_comp_inl_inr]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [matrix_linear_eq_lem_9434]; rfl⟩

theorem matrix_linear_iff_lem_2 {B : κ → A.M.Sub ι} {x : ι → A.M.W} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  classical
  have key : ∀ s : Finset κ, x ∈ (s.inf B).1 ↔ ∀ j ∈ s, x ∈ (B j).1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact iff_of_true Submodule.mem_top (by simp)
    | insert j s _ ih =>
      rw [Finset.inf_insert, Finset.forall_mem_insert, ← ih]
      exact Submodule.mem_inf
  rw [← Finset.inf_univ_eq_iInf, key]
  simp

theorem matrix_linear_iff_lem_502 {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [ConvexMeasureNs2026.sum_eq_of_has_deriv_lem, matrix_linear_iff_lem_2]
  refine forall_congr' fun j => ?_
  change PlacedTensorLiouville.arithmeticAction A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1
  classical
  funext u
  simp [PlacedTensorLiouville.arithmeticAction]

theorem matrix_linear_iff_lem_1030 {n : ℕ} {S : A.M.Sub ι} {x : ι × Fin n → A.M.W} :
    x ∈ (card_eq_lem_300 n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := by
  simp only [card_eq_lem_300, CoreArithmeticNs170.Sub.coreArithmeticDef_34, Submodule.mem_iInf]
  rfl

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem matrix_linear_eq_lem_1576 : combinatoricsGraphDef_24 (Equiv.refl ι) S = S := submodule_matrix_sum_eq_lem fun _ => matrix_linear_iff_lem_1054

theorem matrix_linear_eq_lem_7504 (e : ι ≃ κ) (f : κ ≃ μ) : combinatoricsGraphDef_24 (e.trans f) S = combinatoricsGraphDef_24 f (combinatoricsGraphDef_24 e S) :=
  submodule_matrix_sum_eq_lem fun _ => by simp only [matrix_linear_iff_lem_1054]; rfl

theorem matrix_linear_eq_lem_11524 {e : ι ≃ κ} (h : combinatoricsGraphDef_24 e S = T) : combinatoricsGraphDef_24 e.symm T = S := by
  rw [← h, ← matrix_linear_eq_lem_7504, Equiv.self_trans_symm, matrix_linear_eq_lem_1576]

theorem matrix_linear_eq_lem_11850 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    combinatoricsGraphDef_24 (e.sumCongr f) (matrix_linear_prop_lem_1388 S T) = matrix_linear_prop_lem_1388 (combinatoricsGraphDef_24 e S) (combinatoricsGraphDef_24 f T) :=
  submodule_matrix_sum_eq_lem fun _ => by simp only [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]; rfl

theorem matrix_linear_eq_lem_9454 : combinatoricsGraphDef_24 (Equiv.sumComm ι κ) (matrix_linear_prop_lem_1388 S T) = matrix_linear_prop_lem_1388 T S :=
  submodule_matrix_sum_eq_lem fun _ => by simp only [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]; exact and_comm

theorem matrix_linear_eq_lem_9680 : combinatoricsGraphDef_24 (Equiv.sumAssoc ι κ μ) (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 S T) V) = matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 T V) :=
  submodule_matrix_sum_eq_lem fun _ => by simp only [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]; exact and_assoc

def matrixLinearDef_1416 (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem matrix_linear_eq_lem_1404 : combinatoricsGraphDef_24 (matrixLinearDef_1416 ι κ μ) (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 T V)) = matrix_linear_prop_lem_1388 T (matrix_linear_prop_lem_1388 S V) :=
  submodule_matrix_sum_eq_lem fun _ => by simp only [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]; exact and_left_comm

theorem matrix_linear_eq_lem_10230 [IsEmpty κ] : combinatoricsGraphDef_24 (Equiv.sumEmpty ι κ) (matrix_linear_prop_lem_1388 S T) = S := by
  refine submodule_matrix_sum_eq_lem fun x => ?_
  rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, Subsingleton.elim (_ ∘ Sum.inr) (0 : κ → A.M.W)]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem matrix_linear_eq_lem_11300 [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := by
  refine submodule_matrix_sum_eq_lem fun x => ?_
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem matrix_linear_eq_lem_8098 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (Sum.elim U U') = matrix_linear_prop_lem_1388 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U') :=
  submodule_matrix_sum_eq_lem fun _ => by simp only [matrix_linear_iff_lem_132, matrix_linear_iff_lem_502, Sum.forall]; rfl

theorem matrix_linear_eq_lem_11688 (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : combinatoricsGraphDef_24 e (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (U ∘ e.symm) := by
  refine submodule_matrix_sum_eq_lem fun x => ?_
  simp only [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_502]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩

theorem matrix_linear_eq_lem_11104 (U : A.M.Sub Unit) : ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (fun _ : Unit => U) = U := by
  refine submodule_matrix_sum_eq_lem fun x => ?_
  rw [matrix_linear_iff_lem_502, Unique.forall_iff]

theorem matrix_linear_eq_lem_10586 : ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (fun _ : ι => (⊥ : A.M.Sub Unit)) = ⊥ := by
  refine submodule_matrix_sum_eq_lem fun x => ?_
  simp only [matrix_linear_iff_lem_502, submodule_iff_lem_2, funext_iff, Pi.zero_apply, forall_const]

def matrixLinearDef_714 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem matrix_linear_eq_lem_9776 (n : ℕ) : combinatoricsGraphDef_24 (matrixLinearDef_714 ι n) (matrix_linear_prop_lem_1388 S (card_eq_lem_300 n S)) = card_eq_lem_300 (n + 1) S :=
  submodule_matrix_sum_eq_lem fun _ => by simp only [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_1030, Fin.forall_fin_succ]; rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

theorem convex_measure_mem_lem_68 : flat (combinatoricsGraphDef_24 (Equiv.sumSumSumComm ι κ μ ν) (matrix_linear_prop_lem_1388 Q (matrix_linear_prop_lem_1388 V T'))) = matrix_linear_prop_lem_1388 (flat Q) T' := by
  refine submodule_matrix_sum_eq_lem fun x => ?_
  simp only [matrix_linear_iff_lem_1040, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]
  refine and_congr (iff_of_eq ?_) (and_iff_right V.1.zero_mem)
  congr 1
  funext j
  cases j <;> rfl

theorem matrix_linear_lt_lem_360 : core_arithmetic_eq_lem_20108 (combinatoricsGraphDef_24 (Equiv.sumSumSumComm ι κ μ ν) (matrix_linear_prop_lem_1388 Q (matrix_linear_prop_lem_1388 V T'))) = matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 Q) V := by
  refine submodule_matrix_sum_eq_lem fun x => ?_
  simp only [abs_iff_lem_30, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]
  constructor
  · rintro ⟨z, hQ, hV, -⟩
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, hV⟩
    convert hQ using 1
    funext j
    cases j <;> rfl
  · rintro ⟨⟨z, hQ⟩, hV⟩
    refine ⟨Sum.elim z 0, ?_, hV, T'.1.zero_mem⟩
    convert hQ using 1
    funext j
    cases j <;> rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem matrix_eq_lem_2370 : matrixDef_212 (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (matrixDef_212 ι κ) 0 0 (matrixDef_212 μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  classical
  ext (i | i) ((j | j) | (j | j)) <;> simp [matrixDef_212, Sum.inl.injEq, Sum.inr.injEq]

theorem matrix_eq_lem_266 [DecidableEq ι] (t : Matrix κ ι ℤ) :
    matrixDef_212 κ ι * Matrix.fromRows t (1 : Matrix ι ι ℤ) = t := by
  classical
  ext k i
  simp [matrixDef_212, Matrix.mul_apply]

end MatrixLinearNs2678
end MatrixLinearNs110
end PlacedTensorLiouville
