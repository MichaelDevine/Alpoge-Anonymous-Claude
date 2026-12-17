module
public import Proofs.Derivation.DerivationKaehlerMvpolyLt
public import Proofs.Derivation.DerivationMvpolyPolyLe2
public import Proofs.Submodule.SubmoduleIdealLocalizationNeZero
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

theorem aux_exists_lem_272 (hN : AuxNs109.mvpolyPolyIdealDef_21) (hN2 : AuxNs109.submoduleIdealFinsetDef)
    (hB : AuxNs109.idealAlgHomDef_7) (h_step_33053 : AuxNs109.idealAlgHomDef_5) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : AuxNs805 g c M) (hF : ∀ g' ≤ g, auxDef_1692 g' M) : ∃ T : AuxNs4691 g M, T.MvpolyPolyIdealStruct := by
  obtain ⟨hfin, aux_sym_6778, hgr, -, aux_sym_8683⟩ := hF g le_rfl
  have h_step_3470 := aux_lem_16847 hL hF
  obtain ⟨P⟩ := aux_nonempty_lem_93 hN hfin hgr
  obtain ⟨σ₀, n₂, h_step_36334, hn₂, h₀, h₂', hreg⟩ :=
    P.alg_hom_ne_zero_lem_31 hN2 h_step_3470 (AuxNs3551.ideal_alg_hom_le_lem_2 hB hg hL hF P)
  exact P.aux_exists_lem_179 h_step_33053 hL.aux_sym_233 hL.aux_sym_909 hfin aux_sym_6778 aux_sym_8683 h_step_3470 σ₀ n₂ h_step_36334 hn₂ h₀ h₂' hreg

theorem aux_nonempty_lem_45 (hN : AuxNs109.mvpolyPolyIdealDef_21) (hN2 : AuxNs109.submoduleIdealFinsetDef)
    (hB : AuxNs109.idealAlgHomDef_7) (h_step_33053 : AuxNs109.idealAlgHomDef_5) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : AuxNs805 g c M) (hF : ∀ g' ≤ g, auxDef_1692 g' M) : Nonempty (AuxNs4691 g M) :=
  let ⟨T, _⟩ := aux_exists_lem_272 hN hN2 hB h_step_33053 hg hL hF
  ⟨T⟩

theorem aux_lem_10858 (hN : AuxNs109.mvpolyPolyIdealDef_21) (hN2 : AuxNs109.submoduleIdealFinsetDef)
    (hB : AuxNs109.idealAlgHomDef_7) (h_step_33053 : AuxNs109.idealAlgHomDef_5) (hr : auxDef_358) (hf : auxDef_8410) :
    auxDef_13360 := by
  intro g hg
  obtain ⟨c, M₁, hL⟩ := aux_le_lem_2818 hr g
  choose M₂ hM₂ using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup M₂), fun M hM hle h4 => ?_⟩
  refine aux_nonempty_lem_45 hN hN2 hB h_step_33053 hg (hL M (le_trans (le_max_left _ _) hle) hM h4)
    fun g' hg' => hM₂ g' M hM ?_ h4
  exact le_trans (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))) (le_trans (le_max_right _ _) hle)

end aux_sym_5167.aux_sym_6953
