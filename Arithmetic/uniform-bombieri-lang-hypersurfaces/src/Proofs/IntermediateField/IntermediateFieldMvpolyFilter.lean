import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndep3
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom5
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs2643
open Filter MvPolynomial Set IntermediateField GT aux_sym_9017.AuxNs2488

theorem aux_sym_1843 : aux_sym_9017.auxDef_10288 := by
  intro sub _ aux_sym_425 aux_sym_7690 aux_sym_6944 k K _ _ _ _ _ fg
  by_contra H
  obtain ⟨V, v, hV⟩ := aux_sym_7690 k K inferInstance fg
  obtain ⟨σ, _, ξ, top, le⟩ := aux_sym_1281 fg v
  obtain ⟨W, inj, aux_sym_3884, aux_sym_5737⟩ : ∃ W : ℕ → IntermediateField k K, W.Injective ∧ (∀ n, auxDef_13048 k (W n)) ∧ ∀ n, W n ≠ ⊥ := by
    have e := (Set.Infinite.diff H (finite_singleton ⊥)).natEmbedding
    exact ⟨fun n => e n, Subtype.val_injective.comp e.injective, fun n => (e n).2.1, fun n => (e n).2.2⟩
  choose a b ha hb aux_sym_3389 hW using fun n => (hV (W n) (aux_sym_3884 n)).elim fun E p => aux_sym_378 (p.1.trans le) p.2 (aux_sym_5737 n)
  obtain ⟨δ, d, T, hT, hξ⟩ := aux_lem_3649 (k := k) ξ
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, aux_sym_6553, h, hk, hy, top'⟩ := aux_lem_10969 k (B := fun _ => K) fun _ => ξ
  have aux_sym_4153 (n) (o : Option σ) : (o.elim 1 (a n)).totalDegree ≤ δ := by
    cases o
    exacts [totalDegree_one.trans_le δ.zero_le, (ha n _).trans d]
  have hb1 (n) := (hb n).trans d
  obtain ⟨η, hη⟩ := aux_sym_38 (B := fun _ => K) (ξ := fun _ => ξ) aux_sym_6553 ρ h aux_sym_4153 hb1 aux_sym_3389 hy
  have f := aux_sym_124 (B := fun _ => K) (ξ := fun _ => ξ) (Y := fun _ => {x | ∀ A ∈ T, eval x A = 0}) l ρ h (fun _ => hξ) (T := fun _ => T) (fun _ => hT) (fun _ => rfl) aux_sym_4153 hb1 aux_sym_3389 none
    (fun _ => rfl) hη
  have g := aux_lem_15459 (B := fun _ => K) sub aux_sym_425 l aux_sym_6553 ρ h hk hη f (fun i => .inr (some i)) hW aux_sym_3884
  obtain ⟨j, hj, fr⟩ := aux_eq_lem_10066 l aux_sym_6553 ρ h hk top hy top'
  obtain ⟨C, e⟩ := aux_sym_6944 k F E K j inferInstance fg fr _ g
  obtain ⟨C', e⟩ := aux_sym_1626 l aux_sym_6553 ρ h j hj (w := fun n i => aeval ξ (a n i) / aeval ξ (b n)) (fun i => hη (.inr (some i))) e
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m p n q => inj ?_) e
  exact (hW m).trans ((Eq.trans p (Eq.symm q)).trans (hW n).symm)
end aux_sym_9017.AuxNs2643
