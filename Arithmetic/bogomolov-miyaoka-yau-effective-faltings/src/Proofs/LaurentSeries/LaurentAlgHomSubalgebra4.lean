import Proofs.General.AuxLemmas744
import Proofs.NumberField.NumberFieldPlacePowerSeries2
import Proofs.PowerSeries.PowerSeriesLaurentSubmodule

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109

open aux_sym_5167.aux_sym_7962 aux_sym_5167.aux_sym_7962.AuxNs3968 aux_sym_5167.aux_sym_7962.AuxNs3697
open NumberFieldPlaceNs22 PowerSeriesLaurentNs2

theorem aux_lem_694 : auxDef_13870 := by
  intro aux_sym_5141 aux_sym_2087 h_step_35618 F _ _ g n A χ hg hA hχ
  obtain ⟨C, Φ, h_step_31245, hCe, h_step_9951, h_step_41877, hΦ, hCA, -⟩ := aux_sym_5141.cells.aux_sym_5947 F g A hg hA
  let κ : C.ring →ₐ[F] A := AlgHom.codRestrict ((Φ.symm : F⸨X⸩ →ₐ[F] F⸨X⸩).comp C.ring.val) A (fun x => by
    have hx : (x : F⸨X⸩) ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := by rw [hCA]; exact x.2
    obtain ⟨a, ha, hax⟩ := Subalgebra.mem_map.1 hx
    change Φ.symm x ∈ A
    rw [← hax]
    simpa using ha)
  have h_step_25662 : ∀ a : A, Φ a.1 ∈ C.ring := fun a => by
    rw [← hCA]
    exact Subalgebra.mem_map.2 ⟨a.1, a.2, rfl⟩
  have hκ : ∀ a : A, κ ⟨Φ a.1, h_step_25662 a⟩ = a := fun a => Subtype.ext (by simp [κ])
  choose p hp h_step_40064 using fun i => (aux_sym_2087 F g C h_step_31245).1 ((χ i).comp κ)
  have h_step_18708 : ∀ i (a : A), χ i a = aux_sym_42 (p i) (Φ a) := fun i a => by
    rw [← h_step_40064 i ⟨Φ a.1, h_step_25662 a⟩, AlgHom.comp_apply, hκ]
  have h_step_20859 : Function.Injective p := by
    intro i j hij
    refine hχ (AlgHom.ext fun a => ?_)
    rw [h_step_18708, h_step_18708, hij]
  refine ⟨⟨C, p⟩, ⟨⟨h_step_31245, hCe, h_step_9951, rfl⟩, h_step_31245, hp⟩, ?_, fun w hw => ?_, ?_⟩
  · intro L _ _ ρ
    refine ⟨fun _ => ⟨(h_step_41877 L ρ).1 ⟨(), by simp⟩, fun i j hij => h_step_20859 ?_⟩, fun _ => ⟨(), by simp⟩⟩
    funext k
    exact ρ.injective (congrFun hij k)
  · exact of_number_field_place_lem_10 aux_sym_5141 aux_sym_2087 χ hg hA C Φ h_step_31245 hΦ hCA p hp h_step_18708 w hw
  · intro E _ _ D Ψ μ v hD hiso hμ hb
    exact laurent_alg_hom_exists_of_subalgebra_lem_3 aux_sym_5141 aux_sym_2087 χ C Φ h_step_31245 hΦ hCA p hp h_step_18708 D Ψ μ v hD hiso hμ hb

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
