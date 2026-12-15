import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2
import Proofs.WittSubspace.WittSubspaceNs652SuppCoeffEq
import Proofs.MatrixLinear.MatrixLinearNs270SuppCoeffEq

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120

open Arithmetic2.MilnorWood Arithmetic2.MilnorWood.Genus Arithmetic2.MilnorWood.CoreArithmeticNs2162
open WittSubspaceNs652 MatrixLinearNs270

theorem core_arithmetic_eq_lem_380 : IsCoreArithmeticEqPred2994 := by
  intro core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 h_step_hyp_40352 F _ _ g n A χ hg hA hχ
  obtain ⟨C, Φ, h_step_hyp_35444, hCe, h_le_hyp_2696, h_eq_hyp_7304, hΦ, hCA, -⟩ := core_arithmetic_eq_lem_11594.cells.val_fld_3540 F g A hg hA
  let κ : C.ring →ₐ[F] A := AlgHom.codRestrict ((Φ.symm : F⸨X⸩ →ₐ[F] F⸨X⸩).comp C.ring.val) A (fun x => by
    have hx : (x : F⸨X⸩) ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := by rw [hCA]; exact x.2
    obtain ⟨a, ha, hax⟩ := Subalgebra.mem_map.1 hx
    change Φ.symm x ∈ A
    rw [← hax]
    simpa using ha)
  have h_step_hyp_29028 : ∀ a : A, Φ a.1 ∈ C.ring := fun a => by
    rw [← hCA]
    exact Subalgebra.mem_map.2 ⟨a.1, a.2, rfl⟩
  have hκ : ∀ a : A, κ ⟨Φ a.1, h_step_hyp_29028 a⟩ = a := fun a => Subtype.ext (by simp [κ])
  choose p hp h_step_hyp_45388 using fun i => (core_arithmetic_eq_lem_4442 F g C h_step_hyp_35444).1 ((χ i).comp κ)
  have h_step_hyp_21146 : ∀ i (a : A), χ i a = value_2 (p i) (Φ a) := fun i a => by
    rw [← h_step_hyp_45388 i ⟨Φ a.1, h_step_hyp_29028 a⟩, AlgHom.comp_apply, hκ]
  have h_inj_hyp_126 : Function.Injective p := by
    intro i j hij
    refine hχ (AlgHom.ext fun a => ?_)
    rw [h_step_hyp_21146, h_step_hyp_21146, hij]
  refine ⟨⟨C, p⟩, ⟨⟨h_step_hyp_35444, hCe, h_le_hyp_2696, rfl⟩, h_step_hyp_35444, hp⟩, ?_, fun w hw => ?_, ?_⟩
  · intro L _ _ ρ
    refine ⟨fun _ => ⟨(h_eq_hyp_7304 L ρ).1 ⟨(), by simp⟩, fun i j hij => h_inj_hyp_126 ?_⟩, fun _ => ⟨(), by simp⟩⟩
    funext k
    exact ρ.injective (congrFun hij k)
  · exact witt_subspace_prop_of_fin_place_lem_4 core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 χ hg hA C Φ h_step_hyp_35444 hΦ hCA p hp h_step_hyp_21146 w hw
  · intro E _ _ D Ψ μ v hD hiso hμ hb
    exact matrix_linear_prop_lem_1782 core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 χ C Φ h_step_hyp_35444 hΦ hCA p hp h_step_hyp_21146 D Ψ μ v hD hiso hμ hb

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
