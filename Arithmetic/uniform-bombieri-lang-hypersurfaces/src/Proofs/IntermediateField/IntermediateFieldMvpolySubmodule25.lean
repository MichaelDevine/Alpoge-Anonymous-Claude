import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe5

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs3352.W
open MvPolynomial IntermediateField Set Module aux_sym_9017
open AuxNs5946 (aux_sym_7787)
theorem aux_sym_3021 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (aux_sym_8860 : aux_sym_9017.auxDef_14185) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (aux_sym_5932 : AuxNs2186.cardDef_34) (aux_sym_5757 : AuxNs2186.W.complexDef_42) : AuxNs2186.W.auxDef_7942 := by
  obtain ⟨c, cc, h⟩ := aux_sym_5757
  refine ⟨c, fun s => AuxNs2186.W.aux_sym_5701.mono (cc s), fun s k _ _ aux_sym_8277 K _ _ ge n hn z D l u n0 f top ⟨P, P0, aux_sym_6279, aux_sym_5771⟩ ⟨aux_sym_7933, u0, aux_sym_9835, aux_sym_10069⟩ _ => ?_⟩
  have := aux_sym_7755 aux_sym_7787 k
  have : Countable aux_sym_7787 := AuxNs5290.aux_lem_27125 ℚ aux_sym_7787
  have : Countable k := by
    obtain ⟨T, hT⟩ := id aux_sym_8277
    have := AuxNs5290.aux_lem_15669 (F := aux_sym_7787) T.countable_toSet
    rw [hT] at this
    exact (topEquiv (F := aux_sym_7787) (E := k)).surjective.countable
  obtain ⟨e⟩ := AuxNs5290.aux_sym_240 k
  let _ := e.toAlgebra
  obtain ⟨L, _, _, _, _, j, fr⟩ := aux_sym_4751.2 k K f.fg ℂ
  have top' := aux_sym_2467 j fr.1 top
  obtain ⟨D', f', -⟩ := (aux_sym_7649 ℂ L ((congrArg IntermediateField.FG top').mp (fg_adjoin_of_finite (finite_range _))) (Fin n) _ (AuxNs572.aux_decl_19 fr.1 fr.2 f.tb)).1
  have up := fun (a : ℤ) m g => aux_lem_22532 (m := m) (g := g) (j : K →+* L) (fun c => ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c)⟩) f (AuxNs572.aux_sym_158 j f.tb f.dual f'.dual) z a
  refine h s L (aux_sym_4751.1 k ℂ L K j f.fg ge fr).1 n hn (j ∘ z) D' l (j u) n0 f' top' ⟨map (algebraMap k ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap k ℂ).injective)).2 P0,
    (Finset.sup_mono (support_map_subset _ _)).trans aux_sym_6279, ?_⟩ ⟨aux_sym_7933, (map_ne_zero j).2 u0, fun O d => ?_, fun b aux_sym_3389 => ?_⟩ fun _ m m0 => ?_
  · rw [aeval_map_algebraMap]
    exact (comp_aeval_apply z j P).symm.trans (by rw [aux_sym_5771, map_zero])
  · exact (up (-1) l u (fun O d => (aux_sym_9835 O d).mono (zpow_neg_one _).ge) O d).mono (zpow_neg_one _).le
  · rw [aux_sym_8860 k ℂ L K j ge fr (Fin n) _ D D' _ f f']
    exact (aux_sym_400 j _ (aux_sym_8551 k K f.fg (Fin n) _ D f _).1).trans (aux_sym_10069 b aux_sym_3389)
  · obtain ⟨g, aux_sym_6713, hg⟩ := aux_sym_5932 k K f.fg (Fin n) _ D f aux_sym_8277 l aux_sym_7933 ((Submodule.ne_bot_iff _).2 ⟨u, aux_iff_lem_279.2 fun O d => (aux_sym_9835 O d).mono (inv_le_one_of_one_le₀ (aux_le_lem_338 _ _)), u0⟩) m m0
    rw [Fintype.card_fin] at hg
    exact ⟨j g, (map_ne_zero j).2 aux_sym_6713, fun O d => (up (n + 1 : ℕ) m g (fun O d => (hg O d).mono
      ((pow_le_pow_left' (aux_lem_31587 (range_comp_subset_range _ _)) _).trans (zpow_natCast _ _).ge)) O d).mono (zpow_natCast _ _).le⟩
end AuxNs2186.AuxNs3352.W
