import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_4927 : auxDef_6325 := by
  intro K h_step_46992 h_step_52087 hD h_step_2653 hH h_step_2179 h_step_2949 L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS ⟨β₀, n0, h0⟩
  have deg := K.degree L Ω F t hB X b S M hM.pre
  obtain ⟨E, S₁, M₁, e, new, hE, hq, h₁, R, hj⟩ := hH L Ω F t hB X b S M hM.pre (· = 0)
  obtain ⟨S₂, M₂, e', h₂, p1, p2, -⟩ := hD L Ω F t hB X b S₁ M₁ h₁ _ (h_step_2949 L Ω F S S₁ M M₁ e E new hE R hS hq)
  refine ⟨S₂, M₂, h₂, ?_, fun j ha h i' => ?_⟩
  · have h1 := h_step_2179 L S E (h_step_46992 L Ω F t hB hg X b S M hM) hS (by omega) hE
      (((hq β₀ n0).mpr h0).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩) fun β hβ => (hq β (hE β hβ).1).mp (.inl hβ)
    have h2 := (h_step_52087 L Ω F S S₁ M M₁ e E new hE R).2.1
    rw [Set.ncard_image_of_injective _ e.ι.injective] at p2
    omega
  · obtain ⟨π, ρ, h1, h2⟩ := h_step_2653 L Ω F t hB X b S M hM.pre j ha h
    obtain ⟨i₁, hi₁⟩ := hj j ha h (e'.ι i')
    obtain ⟨k, rfl⟩ := (p1 i₁).mp (by
      rintro ⟨_, ⟨γ, rfl, hγ⟩, rfl⟩
      obtain ⟨β, rfl⟩ := ρ.surjective γ
      have n1 : ρ β ∈ S.aux_decl_114 := hγ.elim (fun h => (hE _ h).1) fun h => S.aux_sym_1375.mp (hE _ h).1
      have aux_sym_6544 : β ∈ S.aux_decl_114 := S.aux_iff_lem_1779.mpr fun h => S.aux_iff_lem_1779.mp n1 (by rw [← (h2 β).2.1, h])
      have q := (hq _ n1).mp hγ
      rw [← (h2 β).2.1, (h2 _).1, (h2 _).1, (h1 _).1, (h1 _).1] at q
      refine (p1 _).mpr ⟨i', rfl⟩ ⟨_, ⟨β, rfl, (hq β aux_sym_6544).mpr q⟩, h₁.inj (Valuation.ext fun f => ?_)⟩
      rw [← hi₁, e.v, e.v, (h2 β).1, (h1 _).2])
    exact ⟨k, fun f => by rw [← e'.v, ← e'.v, hi₁]⟩

end aux_sym_5167.AuxNs6291.AuxNs2339
