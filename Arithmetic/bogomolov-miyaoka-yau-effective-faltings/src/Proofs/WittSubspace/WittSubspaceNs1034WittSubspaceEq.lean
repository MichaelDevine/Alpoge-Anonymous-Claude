module
public import Proofs.WittSubspace.WittSubspaceNs1034MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.V (abelianHeightsDef_36)

theorem witt_subspace_eq_lem_864 : IsWittSubspaceEqPred1274 := by
  intro hSA h_eq_hyp_8466 h_step_hyp_16080 h_log_sum_mem_hyp_16 d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := hSA d N n k a a' κ E hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨k₀, fun k' hk' γ α β σ μ _ _ _ _ den num e u mon τ γ' t s h_step_hyp_9052 F _ _ c x p _ ϕ mvpoly_poly_tot_deg_le_lem_206 IsPolyCoeffNatDegLePred6 h_step_hyp_18768 hrange hτ hs
    h_step_hyp_14332 h0 hj h_step_hyp_34084 => ?_⟩
  have h_eq_hyp_9734 : (fun q : (β ⊕ Bool ⊕ μ × μ) × Fin d => eval₂ ((WittVector.map C).comp (ϕ q.2))
      (fun l => threeSiteGhzOrWittVar p (fun _ : MvpolyPolyAbsStruct α β μ × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2))
      (mvpolyPolyAbsDef_8 (specialize c den) (fun l => specialize c (num l)) e u a E mon q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => threeSiteGhzOrWittVar p (fun _ : MvpolyPolyAbsStruct α β μ × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2))
        (mvpolyPolyAbsDef_8 (specialize (ϕ q.2 ∘ c) den) (fun l => specialize (ϕ q.2 ∘ c) (num l)) e u a E mon q.1) := by
    funext q
    rw [← MvPolynomial.eval₂_map, h_step_hyp_16080.1, h_step_hyp_16080.2, funext fun l => h_step_hyp_16080.2 _ _ _ _ (ϕ q.2) c (num l)]
  rw [h_eq_hyp_9734] at h_step_hyp_34084
  obtain ⟨i, hi⟩ := hk₀ k' hk' p (MatrixLinearNs370.AlgClosureLoc6 p) α β σ μ (fun i => specialize (ϕ i ∘ c) den)
    (fun i l => specialize (ϕ i ∘ c) (num l)) e u mon τ γ' t s h_step_hyp_9052 IsPolyCoeffNatDegLePred6 h_step_hyp_18768 hrange hτ hs h_step_hyp_14332 h0 hj
    (fun q => ϕ q.2 (x q.1)) h_step_hyp_34084
  by_contra h_dvd_hyp_104
  refine h_eq_hyp_8466 F d p ϕ _ mvpoly_poly_tot_deg_le_lem_206 h_dvd_hyp_104 i ?_
  rw [map_mul, map_mul, map_mul, RingHom.map_det, ← h_log_sum_mem_hyp_16]
  exact hi

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
