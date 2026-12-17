import Proofs.Complex.SubgroupComplex
set_option autoImplicit false

namespace aux_sym_3620.X
open aux_sym_9078
variable {g : ℕ} {𝓕 : Set (aux_sym_3628 g → ℂ)} {Γ : Subgroup (aux_sym_5458 g)}

theorem aux_lem_20774 (h : auxDef_3 𝓕 Γ) (W : Set (aux_sym_3628 g)) : BddAbove (aux_decl_20 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by
    rintro _ ⟨c, c1, c2⟩
    refine ⟨c, c1, fun i => ⟨(c2 i).1, ?_⟩⟩
    obtain ⟨T, -, e⟩ := (c2 i).1.1
    rw [e]; exact Set.sep_subset _ _)

theorem aux_sym_6367 (h : auxDef_3 𝓕 Γ) (W W' : Set (aux_sym_3628 g)) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (aux_lem_20774 h W') fun _ ⟨c, c1, c2⟩ => ⟨c, c1, fun i => ⟨(c2 i).1, (c2 i).2.trans s⟩⟩

theorem aux_sym_5685 (h : auxDef_3 𝓕 Γ) (W W' : Set (aux_sym_3628 g)) (hW : auxDef_14139 𝓕 W) (hW' : auxDef_14139 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, c1, c2⟩ : dim 𝓕 W ∈ aux_decl_20 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨hW, subset_rfl⟩⟩ (aux_lem_20774 h W)
  refine le_csSup (aux_lem_20774 h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]; exact (c2 _).2.trans_ssubset s
    | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact c1 Fin.castSucc_lt_succ
  · induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ⟨hW', subset_rfl⟩
    | cast i => rw [Fin.snoc_castSucc]; exact ⟨(c2 i).1, (c2 i).2.trans s.subset⟩

theorem aux_le_lem_1577 {W T : Set (aux_sym_3628 g)} (hT : AuxNs5216 Γ T) (h_step_54597 : W ⊆ T) :
    aux_sym_3781 𝓕 Γ W ≤ (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  unfold aux_sym_3781
  have h : sInf {n | ∃ S, AuxNs5216 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, h_step_54597, rfl⟩
  omega

theorem aux_eq_lem_13573
    (hmono : ∀ W W', W ⊆ W' → dim 𝓕 W ≤ dim 𝓕 W')
    (h_step_26215 : ∀ W, auxDef_14139 𝓕 W → ∃ S, IsLeast {S | AuxNs5216 Γ S ∧ W ⊆ S} S) {W : Set (aux_sym_3628 g)}
    (hW : auxDef_14139 𝓕 W) :
    ∃ T, AuxNs5216 Γ T ∧ W ⊆ T ∧ (∀ T', AuxNs5216 Γ T' → W ⊆ T' → T ⊆ T') ∧
      aux_sym_3781 𝓕 Γ W = (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  obtain ⟨T, ⟨hT, h_step_54597⟩, aux_sym_8976⟩ := h_step_26215 W hW
  refine ⟨T, hT, h_step_54597, fun T' h₁ h₂ => aux_sym_8976 ⟨h₁, h₂⟩, ?_⟩
  unfold aux_sym_3781
  have aux_sym_8036 : ({n | ∃ S, AuxNs5216 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, h_step_54597, rfl⟩
  obtain ⟨S, hS, h_step_18403, hSn⟩ := Nat.sInf_mem aux_sym_8036
  have h₁ : sInf {n | ∃ S, AuxNs5216 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, h_step_54597, rfl⟩
  have h₂ : dim 𝓕 T ≤ dim 𝓕 S := hmono _ _ (aux_sym_8976 ⟨hS, h_step_18403⟩)
  have h₃ : sInf {n | ∃ S, AuxNs5216 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} = dim 𝓕 T := by omega
  rw [h₃]

theorem AuxNs334 (h : auxDef_3 𝓕 Γ) {S V : Set (aux_sym_3628 g)} (hS : AuxNs5216 Γ S) (h_step_20369 : V ⊆ S) :
    ∀ W, auxDef_552 𝓕 Γ S V W → ∃ Q, (auxDef_1201 𝓕 Γ V Q ∧ auxDef_552 𝓕 Γ S V Q) ∧ W ⊆ Q := by
  have hmono := aux_sym_6367 h
  have hlt := aux_sym_5685 h
  rintro W ⟨T, hT, -, h_step_53759, hdim⟩
  have hW : auxDef_14139 𝓕 W := h_step_53759.prop.1
  have hWV : W ⊆ V := fun x hx => (h_step_53759.prop.2 hx).1
  have h_step_54597 : W ⊆ T := fun x hx => (h_step_53759.prop.2 hx).2
  have h_step_35685 : aux_sym_3781 𝓕 Γ W < (dim 𝓕 S : ℤ) - dim 𝓕 V := by
    have := aux_le_lem_1577 (𝓕 := 𝓕) hT h_step_54597
    omega
  set D : Set ℕ := {d | ∃ W', auxDef_14139 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    aux_sym_3781 𝓕 Γ W' ≤ aux_sym_3781 𝓕 Γ W ∧ dim 𝓕 W' = d}
  have h_step_31870 : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have h_step_15088 : BddAbove D := ⟨dim 𝓕 V, by
    rintro _ ⟨W', -, -, h_step_17693, -, rfl⟩
    exact hmono _ _ h_step_17693⟩
  obtain ⟨U, hU, hWU, hUV, h_step_51827, hdU⟩ := Nat.sSup_mem h_step_31870 h_step_15088
  have h_step_45595 : auxDef_1201 𝓕 Γ V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' h_step_6186 => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, h_step_6186, hcon.trans h_step_51827, rfl⟩
    have h₁ := le_csSup h_step_15088 hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', h_step_26215, h_step_54378⟩ := aux_eq_lem_13573 hmono h.2.2.2 hU
  refine ⟨U, ⟨h_step_45595, T', hT', h_step_26215 S hS (hUV.trans h_step_20369),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, h_step_41497⟩ hUY
    by_contra h_step_711
    have hss : U ⊂ Y := ⟨hUY, h_step_711⟩
    have h₁ := h_step_45595.2.2 Y hY hss (h_step_41497.trans Set.inter_subset_left)
    have h₂ := aux_le_lem_1577 (𝓕 := 𝓕) hT'
      (h_step_41497.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

theorem of_subgroup_lem_3 {M κ : ℕ} {C : ℕ → ℕ → ℕ}
    (hs : ∀ Γ : Subgroup (aux_sym_5458 g), (∀ γ : aux_sym_5458 g, AuxNs1940 M γ.1 1 → γ ∈ Γ) → auxDef_3 (aux_sym_4531 Γ) Γ) (h : AuxNs203 g M C κ) :
    auxDef_7569 g M C κ := fun Γ hΓ S V hS hV h_step_20369 δ D e K he hK hc => by
  obtain ⟨f1, f2, aux_sym_2616⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨{Q | auxDef_1201 (aux_sym_4531 Γ) Γ V Q ∧ auxDef_552 (aux_sym_4531 Γ) Γ S V Q}, f1.subset fun _ a => a.1,
    le_trans (Nat.cast_le.2 (Set.ncard_le_ncard (fun _ a => a.1) f1)) f2, fun Q a => ⟨a.2, aux_sym_2616 Q a.1⟩,
    AuxNs334 (hs Γ hΓ) hS h_step_20369⟩

theorem aux_lem_21401 (aux_sym_5944 : auxDef_11364) (h : AuxNs2938) : auxDef_2826 := fun g M h0 h1 =>
  of_subgroup_lem_3 (fun Γ hΓ => (aux_sym_5944 g Γ ⟨M, h0, hΓ⟩).1) (h g M h0 h1)

end aux_sym_3620.X
