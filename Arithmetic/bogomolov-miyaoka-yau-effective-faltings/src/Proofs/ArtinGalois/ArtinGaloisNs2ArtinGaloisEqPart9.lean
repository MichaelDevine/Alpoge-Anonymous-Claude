import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

theorem artin_galois_eq_lem_10414 : IsMatrixLinearEqPred478 := by
  intro k hA hF hC hM hS hB h_le_hyp_15198 hP hG L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE y n hy hex
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hb
  obtain ⟨⟨N₀, hN₀⟩, hy0⟩ := hy
  obtain ⟨N, j, hN, ha⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  refine hG L Ω t hb (MatrixLinearBaseNs Ω F ρ) N MatrixLinearBaseNs.matrix_linear_le_lem_2338 (fun γ => MatrixLinearBaseNs.matrix_linear_eq_lem_120 (j γ)) (fun b d => CoreArithmeticNs3170 L t E n b.1 d (y b))
    (fun b d i => CombinatoricsGraphNs12 b.1 d i) (fun i => ?_) (fun γ b b' d hm h => ?_) hex (fun b d h => ?_)
    (fun b d d' h => hM L Ω F t hb hg ρ r E η ξ hE b n d d' _ h)
    (fun b d c hc h => hS L Ω F t hb hg ρ r E η ξ hE b n d _ c hc h)
    fun b₀ b₁ d d' h h' => hB L Ω F t hb hg ρ r E η ξ hE b₀ n d d' h.1 h'.1.adm
  · choose lv hlv using ha.cont
    obtain ⟨N', -, h1, h2, -⟩ := schemes_curves_exists_of_scheme_lem_6 mvpolyPolySumDef_62 (Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}) lv N
      (insert i.c (Finset.univ.image i.e))
    refine ⟨N', fun γ γ' h => ?_⟩
    have e1 : ∀ f ∈ Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}, (j γ).σ f = (j γ').σ f :=
      fun f hf => hlv f γ γ' fun a ha' => h a (h1 f hf ha')
    have e2 : ∀ a ∈ insert i.c (Finset.univ.image i.e), (j γ).τ a = (j γ').τ a :=
      fun a ha' => by rw [ha.base, ha.base, h a (h2 a ha')]
    simp only [MatrixLinearBaseNs.matrix_linear_eq_lem_120, MatrixLinearBaseNs.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨funext fun m => e1 _ (by simp), e1 _ (by simp)⟩, e1 _ (by simp), funext fun m => e2 _ (by simp),
      e2 _ (by simp), e1 _ (by simp)⟩
  · have hm' : b.ConvexMeasureNs1152 (j γ).τ b' := fun a => by rw [ha.base, hm a]
    obtain ⟨h1, z, μ, 𝒱, h2, h3⟩ := h
    obtain ⟨p1, p2⟩ := hF L Ω F t hb hg ρ r E η ξ   hE _ (ha.fixed γ) b b' n d hm'
    obtain ⟨μ', prop_fld_496, core_arithmetic_ne_zero_lem_70, -⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ (ha.fixed γ) b b' n d μ 𝒱 z hm' h3
    have e : y b = y b' := hN₀ b b' fun a ha' => by
      rw [hm a]
      exact congrArg b.1 (γ.commutes ⟨a, hN ha'⟩).symm
    exact ⟨p1 h1, z, μ', prop_fld_496, e ▸ p2 z _ h2, core_arithmetic_ne_zero_lem_70⟩
  · refine matrix_linear_eq_lem_9138 (mvpolyPolySumDef_62.both _ _ hy0 (mvpolyPolySumDef_62.both _ _ (hP L Ω F t hb hg ρ r E η ξ hE b n d h.1)
      (h_le_hyp_15198 L Ω F t hb hg ρ r E η ξ hE n d h.1.adm))) fun b' ⟨h0, h1, _, h2, _, h3, _⟩ => ?_
    exact ⟨h1, 0, 0, ∅, h0 ▸ h2, h3⟩

end Arithmetic2.Parshin.ArtinGaloisNs2
