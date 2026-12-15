import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

theorem matrix_linear_eq_lem_2652 : IsMatrixLinearEqPred1618 := by
  intro k h_step_hyp_18290 L Ω F _ _ _ _ _ _ t hB C N ν W h_step_hyp_31524 h_step_hyp_56674 hG
  have hM := k.artin_galois_eq_lem_4804 hB
  obtain ⟨b₀⟩ := k.artin_galois_eq_lem_5900 hB
  obtain ⟨r, e, h_mem_hyp_2074, h_step_hyp_2712⟩ := h_step_hyp_31524 b₀
  have hli : LinearIndependent Ω e := h_step_hyp_2712.nat_deg_eq_of_lin_indep_deriv_lem
  have h_step_hyp_45142 : ∀ i, e i ∈ W := fun i => h_mem_hyp_2074 ▸ Submodule.subset_span ⟨i, rfl⟩
  choose ArtinGaloisNs452 h_le_hyp_4490 using fun i => C.cont (e i)
  have := C.N.2
  have := N.2
  have : ∀ i, FiniteDimensional L⟮t⟯ (ArtinGaloisNs452 i).1 := fun i => (ArtinGaloisNs452 i).2
  let N' : CoreArithmeticNs172 L t := ⟨C.N.1 ⊔ N.1 ⊔ ⨆ i, (ArtinGaloisNs452 i).1, inferInstance⟩
  refine ⟨h_step_hyp_31524, N', r, e, h_mem_hyp_2074, ?_, ?_⟩
  · intro γ b b' h_cont_hyp_126 a
    have hfix : ∀ c ∈ N'.1, γ c = c := fun c hc => γ.commutes ⟨c, hc⟩
    let γ' : Ω ≃ₐ[C.N.1] Ω := AlgEquiv.ofRingEquiv (f := (γ : Ω ≃+* Ω))
      (fun c => hfix _ ((le_sup_left.trans le_sup_left : C.N.1 ≤ N'.1) c.2))
    have hγ' : ∀ c, γ' c = γ c := fun _ => rfl
    have h_mem_hyp_234 : ∀ c ∈ N.1, γ' c = c := fun c hc =>
      (hγ' c).trans (hfix c ((le_sup_right.trans le_sup_left : N.1 ≤ N'.1) hc))
    have h_eq_hyp_5114 : b.ConvexMeasureNs1152 γ' b' := fun c => by rw [hγ']; exact h_cont_hyp_126 c
    have h_step_hyp_12360 : ∀ i, C.ρ γ' (e i) = e i := fun i => h_le_hyp_4490 i γ' fun c hc => (hγ' c).trans
      (hfix c (((le_iSup (fun j => (ArtinGaloisNs452 j).1) i).trans le_sup_right : (ArtinGaloisNs452 i).1 ≤ N'.1) hc))
    have hρ : C.ρ γ' (∑ i, a i • e i) = ∑ i, γ (a i) • e i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, C.mvpoly_poly_eq_lem_416, h_step_hyp_12360, hγ', Algebra.smul_def]
    have hmem : ∀ a' : Fin r → Ω, ∑ i, a' i • e i ∈ W := fun a' =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_step_hyp_45142 i)
    have h := h_step_hyp_56674 γ' b b' h_mem_hyp_234 h_eq_hyp_5114 _ (hmem a) (hρ ▸ hmem _)
    rw [h, hρ]
  · have hx : ∀ c, C.X.x ≠ algebraMap Ω F c := by
      intro c h
      have h1 := C.X.hD
      rw [h, Derivation.map_algebraMap] at h1
      exact zero_ne_one h1
    obtain ⟨a, ha, hab⟩ := hM.both _ _ hG (h_step_hyp_18290 L Ω F t hB C.X.x r e hx hli)
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨⟨w, hw, h_step_hyp_28500⟩, hw'⟩ := hab b hb
    intro a'
    rw [h_step_hyp_28500 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_step_hyp_45142 i))]
    exact hw' w hw a'

end Arithmetic2.Parshin.CoreArithmeticNs12
