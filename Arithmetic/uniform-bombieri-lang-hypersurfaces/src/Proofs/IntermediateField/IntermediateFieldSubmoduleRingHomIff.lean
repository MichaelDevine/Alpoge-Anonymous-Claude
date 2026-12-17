import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly22
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly29

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs6254
open IntermediateField GT aux_sym_10583 Submodule Set
open AuxNs5946 (aux_sym_7787)

theorem aux_lem_3240 {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ aux_decl_375 φ G ↔ ∃ g ∈ G, (g, b) ∈ aux_sym_8744 φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, aux_lem_12392.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (aux_lem_12392.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem aux_sym_103 : aux_sym_9017.auxDef_1857 := by
  intro aux_sym_7649 aux_sym_1466 _ aux_sym_5807 aux_sym_7269 aux_sym_2918 model fin step Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s fg tb aux_sym_3308 aux_sym_6786 lo hc hs gt
  have := aux_sym_7755 aux_sym_7787 Ω
  have := aux_sym_7755 aux_sym_7787 (adjoin aux_sym_7787 (range s))
  have hc' := fun c => aux_lem_12392.2 (hc c)
  have hs' := fun j => aux_lem_12392.2 (hs j)
  obtain ⟨b, a, y', hy, b'⟩ := frames aux_sym_1466 fg tb aux_sym_3308 aux_sym_6786 hc' hs'
  obtain ⟨D, f, -⟩ := (aux_sym_7649 Ω L (fg.top Ω) κ y b).1
  obtain ⟨Δ, f', -⟩ := (aux_sym_7649 _ S gt.1 κ y' b').1
  obtain ⟨M, x', θ, e, N, aux_sym_5355⟩ := model _ S gt.1 κ y' Δ f' gt
  choose x hx using fun m => aux_sym_6786 (x' m)
  refine aux_decl_348 aux_sym_5807 aux_sym_7269 aux_sym_2918 fin f (fun m => (x m).1) (N + e * (Fintype.card κ + 1)) ((Fintype.card κ + 1) * e) fun J =>
    ⟨(Fintype.card κ * J + 1) * e, Nat.mul_pos (Nat.succ_pos _) aux_sym_5355.pos, by nlinarith [Nat.zero_le (Fintype.card κ * e), Nat.zero_le (e * J)], ?_⟩
  obtain ⟨g, li, m⟩ := aux_decl_413 (k := aux_sym_7787) (F := fun w => submoduleIInfDef_3 D w fun O => ht (fun m => (x m).1) O ^ (N + e * (Fintype.card κ + 1))) (aux_sym_4696 hc' hs')
    (fun _ _ h => aux_sym_299 hc' tb aux_sym_3308.2.1 hs' a h) b'.1 aux_sym_5355
    (fun c p => (aux_sym_363 (fun m => aux_lem_12392.2 ⟨(x m).2, hx m⟩) _ c p).imp fun _ q => ⟨aux_iff_lem_279.2 fun O _ => aux_sym_7083.2 (q.1 O), q.2⟩)
    (fun ρ w c h r p => (aux_lem_3240.1 (step Ω L S τ κ t y i O φ s y' D Δ fg tb aux_sym_3308 aux_sym_6786 lo hc hs (fun j => aux_lem_12392.1 (hy j)) f f' M _ x' ρ _ w c
      (fun r p => aux_lem_3240.2 ((h r p).imp fun _ q => ⟨aux_iff_lem_279.1 q.1, q.2⟩)) r p)).imp fun _ q => ⟨aux_iff_lem_279.2 q.1, q.2⟩) J
  exact ⟨g, li, fun α => aux_iff_lem_279.1 (m α)⟩
end aux_sym_9017.AuxNs6254
