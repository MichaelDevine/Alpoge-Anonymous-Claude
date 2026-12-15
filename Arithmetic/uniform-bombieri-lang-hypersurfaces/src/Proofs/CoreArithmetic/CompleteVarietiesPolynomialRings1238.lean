module
public import Proofs.SchemesCurves.CompleteVarietiesLogStruct14
import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section

namespace Arithmetic2.CompleteVarieties
open NumberField

namespace SchemesCurvesNormsNs
variable {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ}

private def polynomialRingsDef_1238 (𝒜 : V.MatrixLinearNs52 q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.CoreArithmeticNs62 F) (w : Place F) (i : Fin (q + 1)) : ℝ :=
  (insert 1 (Finset.univ.image fun j => w.norm (P.value_2 (𝒜.t i j)))).max'
    (Finset.insert_nonempty _ _)

private theorem core_arithmetic_le_lem_2490 (𝒜 : V.MatrixLinearNs52 q s) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F) (i : Fin (q + 1)) (j : Fin s) :
    w.norm (P.value_2 (𝒜.t i j)) ≤ polynomialRingsDef_1238 𝒜 P w i := by
  unfold polynomialRingsDef_1238
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)

private theorem core_arithmetic_le_lem_3176 (𝒜 : V.MatrixLinearNs52 q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.CoreArithmeticNs62 F) (w : Place F) (i : Fin (q + 1)) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ j, w.norm (P.value_2 (𝒜.t i j)) ≤ B) : polynomialRingsDef_1238 𝒜 P w i ≤ B := by
  unfold polynomialRingsDef_1238
  refine Finset.max'_le _ _ _ fun y hy => ?_
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hB
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact h j

private theorem core_arithmetic_exists_lem_534 (𝒜 : V.MatrixLinearNs52 q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.CoreArithmeticNs62 F) (w : Place F) : ∃ i, 𝒜.IsCoprimeLePred18 P w i := by
  classical
  obtain ⟨i₀, hi₀⟩ := 𝒜.covers P.pt
  obtain ⟨i, hi, artin_galois_exists_of_submodule_matrix_lem⟩ := (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1).exists_min_image
    (polynomialRingsDef_1238 𝒜 P w) ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB h j => ?_⟩
  exact (core_arithmetic_le_lem_2490 𝒜 P w i j).trans
    ((artin_galois_exists_of_submodule_matrix_lem i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)).trans (core_arithmetic_le_lem_3176 𝒜 P w i' hB h))

end SchemesCurvesNormsNs

open SchemesCurvesNormsNs in
theorem schemes_curves_eq_lem_478 : SchemesCurvesNormsNs := by
  intro h_eq_hyp_7470 h_step_hyp_36902 k _ _ V D
  obtain ⟨q, s, 𝒜, -, hf⟩ := h_eq_hyp_7470 k V Unit fun _ => D
  choose f hf using hf ()
  refine ⟨fun F _ _ _ P w => -Real.log (w.norm (P.value_2 (f (core_arithmetic_exists_lem_534 𝒜 P w).choose))),
    ?_⟩
  exact h_step_hyp_36902 k V q s 𝒜 D f _ hf fun F _ _ _ P w =>
    ⟨_, (core_arithmetic_exists_lem_534 𝒜 P w).choose_spec, rfl⟩

end Arithmetic2.CompleteVarieties
