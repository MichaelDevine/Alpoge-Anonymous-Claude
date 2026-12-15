module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDirectedCoreArithmeticEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoeffSum2Part2

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville

section Frame
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def IsCoreArithmeticIffPred90 (z : M.F) (c : ℤ) (e : ℕ) : M.Sub (Fin e) :=
  ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun i : Fin e => z.step ((c : ℝ) - (i : ℝ))

theorem core_arithmetic_mem_lem_1292 {z : M.F} {c : ℤ} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (IsCoreArithmeticIffPred90 z c e).1 ↔ ∀ j : Fin e, (fun _ : Unit => x j) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 :=
  ConvexMeasureNs2026.matrix_linear_iff_lem_502 _ _

theorem core_arithmetic_lt_lem_628 (α β : K) {e : ℕ} (x : Fin e → M.W) (i : Fin (e + 1)) :
    arithmeticAction M.W (ConvexMeasureNs2026.matrixDef_328 α β e) x i =
      (if h : 0 < (i : ℕ) then α • x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h : (i : ℕ) < e then β • x ⟨i, h⟩ else 0) := by
  rw [matrix_sum_iff_lem_12]
  simp only [ConvexMeasureNs2026.matrixDef_328, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · rw [if_pos (by simp; omega)]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨i, h⟩]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega

end Frame

section WittSubspaceNs138
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_mem_lem_916 {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u + w) ∈ S.1 :=
  S.1.add_mem hu hw

theorem core_arithmetic_mem_lem_1296 {S : M.Sub Unit} (c : K) {u : M.W} (hu : (fun _ : Unit => u) ∈ S.1) :
    (fun _ : Unit => c • u) ∈ S.1 :=
  S.1.smul_mem c hu

theorem core_arithmetic_mem_lem_936 {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u - w) ∈ S.1 :=
  S.1.sub_mem hu hw

theorem core_arithmetic_le_lem_2482 (S : M.Sub Unit) : (fun _ : Unit => (0 : M.W)) ∈ S.1 :=
  S.1.zero_mem

theorem core_arithmetic_mem_lem_1322 (z : M.F) {a b : ℝ} (h : a ≤ b) {u : M.W} (hu : (fun _ : Unit => u) ∈ (z.step b).1) :
    (fun _ : Unit => u) ∈ (z.step a).1 :=
  CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (z.anti h) hu

theorem core_arithmetic_le_lem_6420 (z : M.F) (c : ℤ) (e : ℕ) (α β : K) :
    IsCoreArithmeticIffPred90 z c e ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_328 α β e) (IsCoreArithmeticIffPred90 z c (e + 1)) := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  rw [core_arithmetic_mem_lem_1292] at hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, core_arithmetic_mem_lem_1292]
  intro i
  rw [core_arithmetic_lt_lem_628]
  apply core_arithmetic_mem_lem_916
  · split_ifs with h
    · apply core_arithmetic_mem_lem_1296
      refine core_arithmetic_mem_lem_1322 z ?_ (hx ⟨(i : ℕ) - 1, by omega⟩)
      simp only [Fin.val_mk]
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    · exact core_arithmetic_le_lem_2482 _
  · split_ifs with h
    · exact core_arithmetic_mem_lem_1296 β (hx ⟨i, h⟩)
    · exact core_arithmetic_le_lem_2482 _

theorem core_arithmetic_eq_lem_2942 (z : M.F) (c : ℤ) (e : ℕ) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_328 (1 : K) 0 e) (IsCoreArithmeticIffPred90 z (c + 1) (e + 1)) = IsCoreArithmeticIffPred90 z c e := by
  apply le_antisymm
  · rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, core_arithmetic_mem_lem_1292] at hx
    rw [core_arithmetic_mem_lem_1292]
    intro j
    have core_arithmetic_eq_lem_15176 : arithmeticAction M.W (ConvexMeasureNs2026.matrixDef_328 (1 : K) 0 e) x ⟨(j : ℕ) + 1, by omega⟩ = x j := by
      rw [core_arithmetic_lt_lem_628, dif_pos (by simp)]
      simp
    have h1 := hx ⟨(j : ℕ) + 1, by omega⟩
    rw [core_arithmetic_eq_lem_15176] at h1
    convert h1 using 3
    simp only [Fin.val_mk]
    push_cast
    ring
  · rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    rw [core_arithmetic_mem_lem_1292] at hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, core_arithmetic_mem_lem_1292]
    intro i
    rw [core_arithmetic_lt_lem_628]
    apply core_arithmetic_mem_lem_916
    · split_ifs with h
      · apply core_arithmetic_mem_lem_1296
        have h2 := hx ⟨(i : ℕ) - 1, by omega⟩
        convert h2 using 3
        simp only [Fin.val_mk]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      · exact core_arithmetic_le_lem_2482 _
    · split_ifs with h
      · rw [zero_smul]; exact core_arithmetic_le_lem_2482 _
      · exact core_arithmetic_le_lem_2482 _

end WittSubspaceNs138

section MatrixLinearNs2764
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_eq_lem_21684 (z : M.F) (c : ℤ) (e : ℕ) (α : K) {β : K} (hβ : β ≠ 0) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_328 α β e) (IsCoreArithmeticIffPred90 z c (e + 1)) = IsCoreArithmeticIffPred90 z c e := by
  refine le_antisymm ?_ (core_arithmetic_le_lem_6420 z c e α β)
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, core_arithmetic_mem_lem_1292] at hx
  rw [core_arithmetic_mem_lem_1292]
  have key : ∀ (j : ℕ) (hj : j < e), (fun _ : Unit => x ⟨j, hj⟩) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := hx ⟨0, by omega⟩
      rw [core_arithmetic_lt_lem_628, dif_neg (by simp), dif_pos (by simpa using hj), zero_add] at h1
      have h2 := core_arithmetic_mem_lem_1296 β⁻¹ h1
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h2
      simpa using h2
    | succ j ih =>
      intro hj
      have h1 := hx ⟨j + 1, by omega⟩
      rw [core_arithmetic_lt_lem_628, dif_pos (by simp), dif_pos (by simpa using hj)] at h1
      have h_le_hyp_6356 : (fun _ : Unit => α • x ⟨j, by omega⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        apply core_arithmetic_mem_lem_1296
        refine core_arithmetic_mem_lem_1322 z ?_ (ih (by omega))
        simp only [Fin.val_mk]
        push_cast
        linarith
      have h3 : (fun _ : Unit => β • x ⟨j + 1, hj⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        have h4 := core_arithmetic_mem_lem_936 h1 h_le_hyp_6356
        have matrix_linear_eq_lem_662 : (fun _ : Unit => β • x ⟨j + 1, hj⟩) =
            (fun _ : Unit => α • x ⟨j, by omega⟩ + β • x ⟨j + 1, hj⟩ - α • x ⟨j, by omega⟩) := by
          funext
          abel
        rw [matrix_linear_eq_lem_662]
        exact h4
      have h5 := core_arithmetic_mem_lem_1296 β⁻¹ h3
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h5
      simpa using h5
  intro j
  exact key j j.2

end MatrixLinearNs2764

section Transport
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_eq_of_matrix_det_lem_44 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (α β : K) (e : ℕ)
    (D : M.Sub (Fin (e + 1))) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_328 α β e) (CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_736 g (e + 1)) D) =
      CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_736 g e)
        (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_328 (α * g⁻¹ 0 0 + β * g⁻¹ 1 0) (α * g⁻¹ 0 1 + β * g⁻¹ 1 1) e) D) := by
  rw [ConvexMeasureNs2026.MatrixLinearNs2790.matrix_linear_eq_of_det_lem_10 hg, ConvexMeasureNs2026.MatrixLinearNs2790.matrix_linear_eq_of_det_lem_10 hg, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
    CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, ConvexMeasureNs2026.CoreArithmeticDirectedNs.core_arithmetic_eq_of_matrix_lem_860]

end Transport

end AnalyticZeroFree
