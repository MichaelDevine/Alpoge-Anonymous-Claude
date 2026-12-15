module
public import Proofs.MatrixLinear.MatrixLinearNs12MatrixStruct98

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.ComplexAnalyticNs64

private def matrixLinearDef_146 (X : ComplexAnalyticNs64) : ComplexAnalyticNs64.ArtinGaloisDefsNs X X where
  j := RingHom.id X.K
  e := Function.Embedding.refl _
  coord _ := rfl
  const _ hx := hx
  size _ _ hx := hx
  val _ hx := ⟨hx, rfl⟩

private theorem matrix_linear_eq_zero_of_submodule_lem_48 {K ι : Type} [Field K] [CharZero K] {S : Set K}
    {v : ι → Derivation ℚ K K} (core_arithmetic_eq_lem_15176 : ∀ a, ∀ x ∈ S, v a x = 0) {u : Derivation ℚ K K}
    (hu : u ∈ Submodule.span K (Set.range v)) : ∀ x ∈ S, u x = 0 := by
  intro x hx
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact core_arithmetic_eq_lem_15176 a x hx
  | zero => exact Derivation.zero_apply x
  | add y z _ _ hy hz => rw [Derivation.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [Derivation.smul_apply, hy, smul_zero]

private theorem matrix_linear_prop_lem_654 (X : ComplexAnalyticNs64) (g r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
    (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v) : IsMatrixLinearPropPred90 (matrixLinearDef_146 X) v v := by
  intro u
  constructor
  · intro hu
    refine ⟨matrix_linear_eq_zero_of_submodule_lem_48 (S := (X.κ : Set X.K)) core_arithmetic_eq_lem_15176.1 hu, ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hu
    exact ⟨c, fun x => by simp [matrixLinearDef_146]⟩
  · rintro ⟨-, c, hc⟩
    have hu : u = ∑ a, c a • v a := by
      ext x
      have hx := hc x
      simp only [matrixLinearDef_146, RingHom.id_apply] at hx
      simp [hx]
    rw [hu]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem matrix_linear_eq_lem_706 : IsMatrixLinearEqPred984 := by
  intro G submodule_mem_lem_284 X E Φ Φ' r g v J hX hΦ h_step_hyp_48670 hsub core_arithmetic_eq_lem_15176
  exact submodule_mem_lem_284 X X (matrixLinearDef_146 X) E Φ Φ' r r g g v v J le_rfl hX hX hΦ h_step_hyp_48670
    (fun f hf => hsub hf) core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176 (matrix_linear_prop_lem_654 X g r v core_arithmetic_eq_lem_15176)

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
