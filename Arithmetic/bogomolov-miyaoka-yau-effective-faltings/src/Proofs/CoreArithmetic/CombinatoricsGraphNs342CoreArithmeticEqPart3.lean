import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_3782 : IsArtinGaloisEqPred1006 := by
  intro K h_eq_hyp_8192 h_step_hyp_58844 hD h_step_hyp_3070 hH h_le_hyp_604 h_le_hyp_810 L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS ⟨β₀, n0, h0⟩
  have deg := K.degree L Ω F t hB X b S M hM.pre
  obtain ⟨E, S₁, M₁, e, new, hE, hq, h₁, R, hj⟩ := hH L Ω F t hB X b S M hM.pre (· = 0)
  obtain ⟨S₂, M₂, e', h₂, p1, p2, -⟩ := hD L Ω F t hB X b S₁ M₁ h₁ _ (h_le_hyp_810 L Ω F S S₁ M M₁ e E new hE R hS hq)
  refine ⟨S₂, M₂, h₂, ?_, fun j ha h i' => ?_⟩
  · have h1 := h_le_hyp_604 L S E (h_eq_hyp_8192 L Ω F t hB hg X b S M hM) hS (by omega) hE
      (((hq β₀ n0).mpr h0).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩) fun β hβ => (hq β (hE β hβ).1).mp (.inl hβ)
    have h2 := (h_step_hyp_58844 L Ω F S S₁ M M₁ e E new hE R).2.1
    rw [Set.ncard_image_of_injective _ e.ι.injective] at p2
    omega
  · obtain ⟨π, ρ, h1, h2⟩ := h_step_hyp_3070 L Ω F t hB X b S M hM.pre j ha h
    obtain ⟨i₁, hi₁⟩ := hj j ha h (e'.ι i')
    obtain ⟨k, rfl⟩ := (p1 i₁).mp (by
      rintro ⟨_, ⟨γ, rfl, hγ⟩, rfl⟩
      obtain ⟨β, rfl⟩ := ρ.surjective γ
      have n1 : ρ β ∈ S.convexMeasureDef_14 := hγ.elim (fun h => (hE _ h).1) fun h => S.artin_galois_ne_zero_lem_92.mp (hE _ h).1
      have polynomial_rings_not_lem_24 : β ∈ S.convexMeasureDef_14 := S.inj_iff_lem_34.mpr fun h => S.inj_iff_lem_34.mp n1 (by rw [← (h2 β).2.1, h])
      have q := (hq _ n1).mp hγ
      rw [← (h2 β).2.1, (h2 _).1, (h2 _).1, (h1 _).1, (h1 _).1] at q
      refine (p1 _).mpr ⟨i', rfl⟩ ⟨_, ⟨β, rfl, (hq β polynomial_rings_not_lem_24).mpr q⟩, h₁.inj (Valuation.ext fun f => ?_)⟩
      rw [← hi₁, e.v, e.v, (h2 β).1, (h1 _).2])
    exact ⟨k, fun f => by rw [← e'.v, ← e'.v, hi₁]⟩

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
