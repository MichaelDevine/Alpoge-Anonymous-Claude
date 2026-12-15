module
public import Proofs.MatrixLinear.AbelianHeightsSubmoduleExistsPred54

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

def combinatoricsGraphDef_102 (g M : ℕ) : Subalgebra ℚ (combinatoricsGraphDef_64 g) :=
  Algebra.adjoin ℚ (insert (algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M)) (insert (combinatoricsGraphDef_670 g)
    (Set.range fun p : Multiset (Fin g) × CoreArithmeticNs3768 g M => combinatoricsGraphDef_456 p.1 M p.2)))

private def combinatoricsGraphDef_308 (t : matrixDef_596 g) : ℂ := t.elim 1 fun _ => (2 * Real.pi * I)⁻¹

private def IsMatrixDetMemPred2 (t : matrixDef_596 g) : Derivation ℂ (combinatoricsGraphDef_64 g) (combinatoricsGraphDef_64 g) :=
  combinatoricsGraphDef_308 t • MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1)

private theorem det_mem_of_matrix_lem_20 {n : Type} [Fintype n] [DecidableEq n] {S : Subalgebra ℚ (combinatoricsGraphDef_64 g)}
    (A : Matrix n n (combinatoricsGraphDef_64 g)) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  have h := RingHom.map_det S.val.toRingHom (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S))
  have hm : S.val.toRingHom.mapMatrix (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S)) = A := by
    ext i j
    rfl
  rw [hm] at h
  rw [← h]
  exact Subtype.property _

private theorem combinatorics_graph_mem_lem_392 (M : ℕ) : combinatoricsGraphDef_670 g ∈ combinatoricsGraphDef_102 g M :=
  Algebra.subset_adjoin (Or.inr (Or.inl rfl))

private theorem combinatorics_graph_mem_lem_42 (s : Multiset (Fin g)) (M : ℕ) (c : CoreArithmeticNs3768 g M) :
    combinatoricsGraphDef_456 s M c ∈ combinatoricsGraphDef_102 g M :=
  Algebra.subset_adjoin (Or.inr (Or.inr ⟨(s, c), rfl⟩))

private theorem combinatorics_graph_mem_lem_194 {M : ℕ} (t : matrixDef_596 g) {F : combinatoricsGraphDef_64 g} (hF : F ∈ combinatoricsGraphDef_102 g M) :
    IsMatrixDetMemPred2 t F ∈ combinatoricsGraphDef_102 g M := by
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨⟨s, c⟩, rfl⟩
    · rw [IsMatrixDetMemPred2, Derivation.smul_apply, Derivation.map_algebraMap, smul_zero]
      exact zero_mem _
    · rw [IsMatrixDetMemPred2, Derivation.smul_apply, combinatorics_graph_eq_lem_1608]
      split_ifs with ht
      · subst ht
        rw [combinatoricsGraphDef_308, Option.elim_none, one_smul]
        exact one_mem _
      · rw [smul_zero]
        exact zero_mem _
    · cases t with
      | none =>
        rw [IsMatrixDetMemPred2, Derivation.smul_apply, combinatorics_graph_eq_zero_lem_424, smul_zero]
        exact zero_mem _
      | some p =>
        rw [IsMatrixDetMemPred2, Derivation.smul_apply, combinatorics_graph_eq_lem_2270, smul_smul, combinatoricsGraphDef_308,
          Option.elim_some, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
        exact combinatorics_graph_mem_lem_42 _ M c
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (combinatoricsGraphDef_64 g), Derivation.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem matrix_det_eq_lem_80 (G : matrixDef_596 g → combinatoricsGraphDef_64 g) :
    cardDef_72 G = combinatoricsGraphDef_670 g ^ (2 * g + 3) * (Matrix.of fun s t => IsMatrixDetMemPred2 t (G s)).det := by
  have hB : (Matrix.of fun s t => IsMatrixDetMemPred2 t (G s)) = Matrix.of fun s t =>
      (fun t => algebraMap ℂ (combinatoricsGraphDef_64 g) (combinatoricsGraphDef_308 t)) t *
        (Matrix.of fun s t => MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (G s)) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, IsMatrixDetMemPred2, Derivation.smul_apply,
      Algebra.smul_def]
  rw [hB, Matrix.det_mul_row, Fintype.prod_option, cardDef_72, MatrixLinearNs2920.matrixDetDerivDef]
  simp only [combinatoricsGraphDef_308, Option.elim_none, Option.elim_some, map_one, one_mul, Finset.prod_const,
    Finset.card_univ, ← map_pow, inv_pow, Algebra.smul_def]
  ring

theorem combinatorics_graph_le_lem_2118 (g M : ℕ) : IsAbsMemPred30 g M ≤ combinatoricsGraphDef_102 g M := by
  refine sInf_le ⟨Algebra.subset_adjoin (Set.mem_insert _ _), fun c => ?_, fun E => ?_, fun F hF f i => ?_⟩
  · exact mul_mem (combinatorics_graph_mem_lem_392 M) (combinatorics_graph_mem_lem_42 0 M c)
  · exact mul_mem (pow_mem (combinatorics_graph_mem_lem_392 M) _)
      (det_mem_of_matrix_lem_20 _ fun i j => combinatorics_graph_mem_lem_42 {j} M (E i))
  · have hG : ∀ s, Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i F s ∈ combinatoricsGraphDef_102 g M := by
      intro s
      rcases eq_or_ne s i with rfl | hs
      · rw [Function.update_self]
        exact hF
      · rw [Function.update_of_ne hs]
        exact mul_mem (combinatorics_graph_mem_lem_392 M) (combinatorics_graph_mem_lem_42 0 M (f s))
    rw [matrix_det_eq_lem_80]
    exact mul_mem (pow_mem (combinatorics_graph_mem_lem_392 M) _)
      (det_mem_of_matrix_lem_20 _ fun s t => combinatorics_graph_mem_lem_194 t (hG s))

end Arithmetic2.AbelianHeights
