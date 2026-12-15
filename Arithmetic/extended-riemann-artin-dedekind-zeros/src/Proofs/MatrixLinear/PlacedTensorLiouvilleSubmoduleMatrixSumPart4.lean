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
theorem submodule_matrix_sum_eq_lem {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := CoreArithmeticNs170.Sub.ext h

omit [Fintype κ] in
theorem matrix_linear_ne_lem_76 (e : ι ≃ κ) (x : ι → A.M.W) : PlacedTensorLiouville.arithmeticAction A.M.W (matrixDef_274 ℚ e) x = x ∘ e.symm := by
  classical
  funext k; simp [matrix_sum_iff_lem_12, matrixDef_274, ← Equiv.eq_symm_apply]

theorem matrix_linear_eq_lem_9434 (x : ι ⊕ κ → A.M.W) : PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) x = x ∘ Sum.inl := by
  funext i; simp [matrix_sum_iff_lem_12, matrixMatrixDef_262, matrixDef_212]

omit [Fintype ι] in
theorem abs_lt_lem_460 (x : κ → A.M.W) : PlacedTensorLiouville.arithmeticAction A.M.W (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; rcases j with i | k <;> simp [matrix_sum_iff_lem_12, matrixMatrixDef_262, matrixDef_774]

theorem submodule_iff_lem_2 {x : ι → A.M.W} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem matrix_linear_iff_lem_132 {S : A.M.Sub ι} {T : A.M.Sub κ} {x : ι ⊕ κ → A.M.W} :
    x ∈ (matrix_linear_prop_lem_1388 S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem matrix_linear_iff_lem_1054 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (combinatoricsGraphDef_24 e S).1 ↔ x ∘ e ∈ S.1 := by
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  refine ⟨?_, fun h => ⟨x ∘ e, h, by rw [matrix_linear_ne_lem_76]; funext k; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [matrix_linear_ne_lem_76, Function.comp_def] using hy

theorem matrix_linear_iff_lem_1040 {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, abs_lt_lem_460]

theorem abs_iff_lem_30 {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} : x ∈ (core_arithmetic_eq_lem_20108 S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
  refine ⟨fun ⟨y, hy, h⟩ => ⟨y ∘ Sum.inr, ?_⟩, fun ⟨z, hz⟩ => ⟨_, hz, by rw [matrix_linear_eq_lem_9434 (A := A)]; exact Sum.elim_comp_inl x z⟩⟩
  rw [← h, matrix_linear_eq_lem_9434 (A := A) y, Sum.elim_comp_inl_inr]; exact hy

theorem matrix_linear_iff_lem_2 {B : κ → A.M.Sub ι} {x : ι → A.M.W} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  let C : A.M.Sub ι := ⟨⨅ j, (B j).1, A.M.toCoreArithmeticNs170.convex_measure_mem_lem_20 fun j => (B j).2⟩
  have hC : IsGLB (Set.range B) C := ⟨by rintro _ ⟨j, rfl⟩; exact (iInf_le (fun j => (B j).1) j : (⨅ j, (B j).1) ≤ (B j).1),
    fun D hD => (le_iInf fun j => hD ⟨j, rfl⟩ : D.1 ≤ ⨅ j, (B j).1)⟩
  rw [isGLB_iInf.unique hC]; exact Submodule.mem_iInf _

theorem matrix_linear_iff_lem_502 {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  classical
  rw [ConvexMeasureNs2026.sum_eq_of_has_deriv_lem, matrix_linear_iff_lem_2]; refine forall_congr' fun j => ?_
  change PlacedTensorLiouville.arithmeticAction A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1; funext u; simp [arithmeticAction]

theorem matrix_linear_iff_lem_1030 {n : ℕ} {S : A.M.Sub ι} {x : ι × Fin n → A.M.W} :
    x ∈ (card_eq_lem_300 n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem matrix_linear_eq_lem_1576 : combinatoricsGraphDef_24 (Equiv.refl ι) S = S := submodule_matrix_sum_eq_lem fun x => by rw [matrix_linear_iff_lem_1054]; rfl

theorem matrix_linear_eq_lem_7504 (e : ι ≃ κ) (f : κ ≃ μ) : combinatoricsGraphDef_24 (e.trans f) S = combinatoricsGraphDef_24 f (combinatoricsGraphDef_24 e S) := submodule_matrix_sum_eq_lem fun x => by rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_1054]; rfl

theorem matrix_linear_eq_lem_11524 {e : ι ≃ κ} (h : combinatoricsGraphDef_24 e S = T) : combinatoricsGraphDef_24 e.symm T = S := by
  subst h
  exact submodule_matrix_sum_eq_lem fun x => by
    rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_1054, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

theorem matrix_linear_eq_lem_11850 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    combinatoricsGraphDef_24 (e.sumCongr f) (matrix_linear_prop_lem_1388 S T) = matrix_linear_prop_lem_1388 (combinatoricsGraphDef_24 e S) (combinatoricsGraphDef_24 f T) := submodule_matrix_sum_eq_lem fun x => by
  rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_1054]
  rfl

theorem matrix_linear_eq_lem_9454 : combinatoricsGraphDef_24 (Equiv.sumComm ι κ) (matrix_linear_prop_lem_1388 S T) = matrix_linear_prop_lem_1388 T S := submodule_matrix_sum_eq_lem fun x => by
  rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132]
  exact and_comm

theorem matrix_linear_eq_lem_9680 : combinatoricsGraphDef_24 (Equiv.sumAssoc ι κ μ) (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 S T) V) = matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 T V) := submodule_matrix_sum_eq_lem fun x => by
  rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132, and_assoc]
  rfl

def matrixLinearDef_1416 (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem matrix_linear_eq_lem_1404 : combinatoricsGraphDef_24 (matrixLinearDef_1416 ι κ μ) (matrix_linear_prop_lem_1388 S (matrix_linear_prop_lem_1388 T V)) = matrix_linear_prop_lem_1388 T (matrix_linear_prop_lem_1388 S V) := submodule_matrix_sum_eq_lem fun x => by
  rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132]
  exact and_left_comm

theorem matrix_linear_eq_lem_10230 [IsEmpty κ] : combinatoricsGraphDef_24 (Equiv.sumEmpty ι κ) (matrix_linear_prop_lem_1388 S T) = S := submodule_matrix_sum_eq_lem fun x => by
  rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132]
  have h0 : (x ∘ ⇑(Equiv.sumEmpty ι κ)) ∘ Sum.inr = 0 := funext fun k => isEmptyElim k
  rw [h0]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem matrix_linear_eq_lem_11300 [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := submodule_matrix_sum_eq_lem fun x => by
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem matrix_linear_eq_lem_8098 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (Sum.elim U U') = matrix_linear_prop_lem_1388 (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U') := submodule_matrix_sum_eq_lem fun x => by
  rw [matrix_linear_iff_lem_502, matrix_linear_iff_lem_132, matrix_linear_iff_lem_502, matrix_linear_iff_lem_502, Sum.forall]
  rfl

theorem matrix_linear_eq_lem_11688 (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : combinatoricsGraphDef_24 e (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (U ∘ e.symm) := submodule_matrix_sum_eq_lem fun x => by
  rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_502, matrix_linear_iff_lem_502]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩

theorem matrix_linear_eq_lem_11104 (U : A.M.Sub Unit) : ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (fun _ : Unit => U) = U := submodule_matrix_sum_eq_lem fun x => by
  rw [matrix_linear_iff_lem_502]
  exact ⟨fun h => h (), fun h _ => h⟩

theorem matrix_linear_eq_lem_10586 : ConvexMeasureNs2026.sum_eq_of_has_deriv_lem (fun _ : ι => (⊥ : A.M.Sub Unit)) = ⊥ := submodule_matrix_sum_eq_lem fun x => by
  rw [matrix_linear_iff_lem_502, submodule_iff_lem_2]
  exact ⟨fun h => funext fun i => congrFun (submodule_iff_lem_2.1 (h i)) (), by rintro rfl j; exact submodule_iff_lem_2.2 rfl⟩

def matrixLinearDef_714 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem matrix_linear_eq_lem_9776 (n : ℕ) : combinatoricsGraphDef_24 (matrixLinearDef_714 ι n) (matrix_linear_prop_lem_1388 S (card_eq_lem_300 n S)) = card_eq_lem_300 (n + 1) S := submodule_matrix_sum_eq_lem fun x => by
  rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_1030, matrix_linear_iff_lem_1030, Fin.forall_fin_succ]
  rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

theorem convex_measure_mem_lem_68 : flat (combinatoricsGraphDef_24 (Equiv.sumSumSumComm ι κ μ ν) (matrix_linear_prop_lem_1388 Q (matrix_linear_prop_lem_1388 V T'))) = matrix_linear_prop_lem_1388 (flat Q) T' := submodule_matrix_sum_eq_lem fun x => by
  rw [matrix_linear_iff_lem_1040, matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132, matrix_linear_iff_lem_1040]
  have h1 : (Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inl =
      Sum.elim (0 : ι → A.M.W) (x ∘ Sum.inl) := by funext j; rcases j with i | k <;> rfl
  have h2 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inl = 0 :=
    funext fun _ => rfl
  have h3 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inr =
      x ∘ Sum.inr := funext fun _ => rfl
  rw [h1, h2, h3]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, V.1.zero_mem, h.2⟩⟩

theorem matrix_linear_lt_lem_360 : core_arithmetic_eq_lem_20108 (combinatoricsGraphDef_24 (Equiv.sumSumSumComm ι κ μ ν) (matrix_linear_prop_lem_1388 Q (matrix_linear_prop_lem_1388 V T'))) = matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 Q) V := submodule_matrix_sum_eq_lem fun x => by
  rw [abs_iff_lem_30, matrix_linear_iff_lem_132, abs_iff_lem_30]
  constructor
  · rintro ⟨z, hz⟩
    rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132] at hz
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, ?_⟩
    · convert hz.1 using 1
      funext j; rcases j with i | k <;> rfl
    · convert hz.2.1 using 1
      funext m; rfl
  · rintro ⟨⟨w, hw⟩, core_arithmetic_eq_lem_15176⟩
    refine ⟨Sum.elim w 0, ?_⟩
    rw [matrix_linear_iff_lem_1054, matrix_linear_iff_lem_132, matrix_linear_iff_lem_132]
    refine ⟨?_, ?_, ?_⟩
    · convert hw using 1
      funext j; rcases j with i | k <;> rfl
    · exact core_arithmetic_eq_lem_15176
    · convert T'.1.zero_mem using 1
      funext n; rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem matrix_eq_lem_2370 : matrixDef_212 (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (matrixDef_212 ι κ) 0 0 (matrixDef_212 μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  ext r c
  rcases r with i | m <;> rcases c with (i' | m') | (k' | n') <;>
    simp [matrixDef_212, Matrix.fromBlocks, Matrix.submatrix, Equiv.sumSumSumComm] <;> split_ifs <;> simp_all

theorem matrix_eq_lem_266 [DecidableEq ι] (t : Matrix κ ι ℤ) :
    matrixDef_212 κ ι * Matrix.fromRows t (1 : Matrix ι ι ℤ) = t := by
  ext k i
  simp [Matrix.mul_apply, matrixDef_212, Matrix.fromRows_apply_inl]

end MatrixLinearNs2678
end MatrixLinearNs110
end PlacedTensorLiouville
