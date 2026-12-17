import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module
open scoped NNReal Classical

private theorem aux_sym_290 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (cl : AuxNs2638)
    (P : aux_sym_9762 k F) : P.val 0 = 0 := (P.aux_iff_lem_8 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem aux_ne_zero_lem_585 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    {P : aux_sym_9762 k F} {a : F} (h : P.aux_sym_61 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.aux_sym_210

theorem aux_lem_15169 : auxDef_4214 := by
  intro cl hK hC hS h_step_6948 _ hL L Ω F _ _ _ _ _ _ b S V hb hV X B f β hT hβ
  have K := hK L Ω F b S V hb hV
  have AuxStruct76 := hC L Ω F b S V hb hV f hT.full
  obtain ⟨a, aux_sym_8119, huniq⟩ := h_step_6948 L Ω F b S V hb hV X B f β hT hβ
  obtain ⟨aux_sym_8713, hsum⟩ := hL L Ω F b S V hb hV X B f β a hT hβ aux_sym_8119 huniq
  have ht : X.x - algebraMap Ω F a ≠ 0 := fun h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  obtain ⟨T, mem⟩ : ∃ T : Finset S.aux_sym_10325, ∀ γ, γ ∈ T ↔ V.AuxNs6868 Ω f β γ := ⟨_, fun γ => (AuxStruct76.fin β).mem_toFinset⟩
  have hnb : V.aux_sym_5 Ω f β = T.card := by
    rw [AuxStruct285.aux_sym_5, ← Set.ncard_coe_finset]
    congr 1
    exact Set.ext fun γ => (mem γ).symm
  have slope : ∀ g, g ≠ 0 → ∑ᶠ (x) (_ : V.aux_sym_995 b f β x), x.aux_sym_61 g = ∑ γ ∈ T, V.aux_sym_120 Ω γ g := fun g hg => by
    rw [hS L Ω F b S V hb hV f β g hT.full hβ hg, sum_eq_of_finset_lem_29 _ _ T fun y h _ => (mem y).2 h,
      Finset.filter_true_of_mem fun y hy => (mem y).1 hy]
  have h_step_45884 : β ∈ T := (mem β).2 (aux_lem_29850 V hβ)
  have hpos : 0 < T.card := Finset.card_pos.2 ⟨β, h_step_45884⟩
  have none : {y | V.aux_sym_995 b f β y ∧ y.aux_sym_61 (X.x - algebraMap Ω F a) ≠ 0}.ncard = 0 →
      (∀ y, V.aux_sym_995 b f β y → y.aux_sym_61 (X.x - algebraMap Ω F a) = 0) ∧ ∑ γ ∈ T, V.aux_sym_120 Ω γ (X.x - algebraMap Ω F a) = 0 := by
    intro h
    rw [Set.ncard_eq_zero (aux_lem_19470 cl _ ht), Set.eq_empty_iff_forall_notMem] at h
    have h' : ∀ y, V.aux_sym_995 b f β y → y.aux_sym_61 (X.x - algebraMap Ω F a) = 0 := fun y hy => by
      by_contra h0
      exact h y ⟨hy, h0⟩
    refine ⟨h', ?_⟩
    rw [← slope _ ht, sum_eq_of_finset_lem_29 _ _ ∅ fun y h h0 => absurd (h' y h) h0]
    simp
  have single : T.card = 1 → T = {β} := fun h => by
    obtain ⟨γ, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.mem_singleton.1 h_step_45884]
  rw [hsum, hnb]
  constructor
  · by_contra h
    have := (none (by omega)).2
    rw [single (by omega), Finset.sum_singleton] at this
    exact aux_sym_8119 β (aux_lem_29850 V hβ) this
  intro h
  by_cases h1 : T.card = 1
  · exact Or.inl fun γ hγ => by simpa [single h1] using (mem γ).2 hγ
  obtain ⟨h_step_26621, aux_sym_6647⟩ := none (by omega)
  obtain ⟨β', aux_sym_8036, rfl⟩ : ∃ β', β' ≠ β ∧ T = {β, β'} := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (by omega : T.card = 2)
    rcases Finset.mem_insert.1 h_step_45884 with rfl | h
    · exact ⟨y, hxy.symm, rfl⟩
    · obtain rfl := Finset.mem_singleton.1 h
      exact ⟨x, hxy, Finset.pair_comm _ _⟩
  have g1 := aux_lem_29850 (Ω := Ω) V hβ
  have g2 := (mem β').1 (by simp)
  rw [Finset.sum_pair aux_sym_8036.symm] at aux_sym_6647
  refine Or.inr ⟨β', aux_sym_8036, fun γ => by rw [← mem]; simp, ?_, a, h_step_26621, fun heq => ?_⟩
  · rw [aux_sym_8713 β g1, aux_sym_8713 β' g2]
    omega
  obtain ⟨c, hc⟩ := K.scale β.1 _ ht
  have hc' : V.v β'.1 (c • (X.x - algebraMap Ω F a)) = 1 := by rw [K.smul, ← heq, ← K.smul, hc]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have key : ∀ γ : S.aux_sym_10325, V.v γ.1 (c • (X.x - algebraMap Ω F a)) = 1 → V.aux_sym_120 Ω γ (X.x - algebraMap Ω F a) ≠ 0 →
      c • (X.x - algebraMap Ω F a) - 1 ≠ 0 ∧
        V.aux_sym_120 Ω γ (c • (X.x - algebraMap Ω F a) - 1) = min (V.aux_sym_120 Ω γ (X.x - algebraMap Ω F a)) 0 := by
    intro γ h hs
    rw [K.aux_sym_7887 γ _ c h] at hs ⊢
    have e := K.sub γ.1 _ 1 h.le (by simp)
    rw [K.one] at e
    have h0 : V.red γ.1 (c • (X.x - algebraMap Ω F a) - 1) ≠ 0 := fun h0 => by
      rw [sub_eq_zero.1 (e.symm.trans h0)] at hs
      exact hs (γ.2.aux_lem_603 cl.aux_sym_7194)
    have h1 := (hV.aux_iff_lem_2068 (hV.aux_le_lem_7799 h.le (by simp))).2 h0
    refine ⟨fun h => by simp [h] at h1, ?_⟩
    rw [K.aux_sym_7887 γ _ 1 (by rwa [one_smul]), one_smul, e, sub_eq_add_neg,
      γ.2.aux_eq_lem_2166 cl (aux_ne_zero_lem_585 hs) (by simp) (by rwa [γ.2.aux_eq_zero_lem_41 cl.aux_sym_7194]),
      γ.2.aux_eq_zero_lem_41 cl.aux_sym_7194]
  obtain ⟨aux_sym_5270, aux_sym_5336⟩ := key β hc (aux_sym_8119 β g1)
  have aux_sym_5555 := (key β' hc' (aux_sym_8119 β' g2)).2
  have aux_sym_3657 := aux_le_lem_10130 cl (V.aux_sym_995 b f β) aux_sym_5270 fun y hy => y.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120
    (Or.inr (by rw [Algebra.smul_def, y.alg_hom_eq_lem_51 cl.aux_sym_7194 cl.fld_124 hc0, h_step_26621 y hy]))
    (Or.inr (y.aux_lem_603 cl.aux_sym_7194).ge)
  rw [slope _ aux_sym_5270, Finset.sum_pair aux_sym_8036.symm, aux_sym_5336, aux_sym_5555] at aux_sym_3657
  have := aux_sym_8119 β g1
  omega

end aux_sym_5167.AuxNs6291.AuxNs6813
