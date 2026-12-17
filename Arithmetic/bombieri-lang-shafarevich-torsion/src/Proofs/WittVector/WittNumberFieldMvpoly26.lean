module
public import Proofs.WittVector.WittNumberFieldMvpoly18

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309
open aux_sym_5167.V (aux_sym_636)

theorem aux_lem_8080 : auxDef_11368 := by
  intro hSA h_step_48370 h_step_14193 h_step_39188 d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := hSA d N n k a a' κ E hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨k₀, fun k' hk' γ α β σ μ _ _ _ _ den num e u mon τ γ' t s h_step_7962 F _ _ c x p _ ϕ aux_sym_8200 aux_sym_8921 h_step_16576 hrange hτ hs
    h_step_12634 h0 hj h_step_30039 => ?_⟩
  have h_step_55675 : (fun q : (β ⊕ Bool ⊕ μ × μ) × Fin d => eval₂ ((WittVector.map C).comp (ϕ q.2))
      (fun l => aux_sym_3790 p (fun _ : auxDef_117 α β μ × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q.2))
      (mvpolyDef_41 (specialize c den) (fun l => specialize c (num l)) e u a E mon q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => aux_sym_3790 p (fun _ : auxDef_117 α β μ × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q.2))
        (mvpolyDef_41 (specialize (ϕ q.2 ∘ c) den) (fun l => specialize (ϕ q.2 ∘ c) (num l)) e u a E mon q.1) := by
    funext q
    rw [← MvPolynomial.eval₂_map, h_step_14193.1, h_step_14193.2, funext fun l => h_step_14193.2 _ _ _ _ (ϕ q.2) c (num l)]
  rw [h_step_55675] at h_step_30039
  obtain ⟨i, hi⟩ := hk₀ k' hk' p (aux_sym_1256.aux_sym_7932 p) α β σ μ (fun i => specialize (ϕ i ∘ c) den)
    (fun i l => specialize (ϕ i ∘ c) (num l)) e u mon τ γ' t s h_step_7962 aux_sym_8921 h_step_16576 hrange hτ hs h_step_12634 h0 hj
    (fun q => ϕ q.2 (x q.1)) h_step_30039
  by_contra h_step_22107
  refine h_step_48370 F d p ϕ _ aux_sym_8200 h_step_22107 i ?_
  rw [map_mul, map_mul, map_mul, RingHom.map_det, ← h_step_39188]
  exact hi

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
