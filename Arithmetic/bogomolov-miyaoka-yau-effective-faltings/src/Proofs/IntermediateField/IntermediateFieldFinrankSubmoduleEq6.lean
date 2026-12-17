import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem aux_eq_lem_6651 (aux_sym_5944 : auxDef_9554) {x : F} (hx : x ≠ 0) :
    (auxDef_12060 k x).aux_sym_377 = (aux_decl_448 k x).aux_sym_5160 := by
  have hfin : (Function.support fun P : aux_sym_9762 k F => max 0 (-(P.aux_sym_61 x))).Finite := by
    refine (aux_sym_5944 k F x hx).subset fun P hP => ?_
    intro h0
    apply hP
    simp only [h0, neg_zero, max_self]
  have happ : ∀ P : aux_sym_9762 k F, auxDef_12060 k x P = max 0 (-(P.aux_sym_61 x)) := fun P =>
    AuxNs84.aux_eq_lem_7444 _ hfin P
  have hsub : (auxDef_12060 k x).support ⊆ (aux_decl_448 k x).support := by
    intro P hP
    rw [Finsupp.mem_support_iff] at hP ⊢
    rw [aux_sym_171 aux_sym_5944 hx]
    intro h0
    apply hP
    rw [happ, h0, neg_zero, max_self]
  unfold AuxNs84.aux_sym_377 AuxNs84.aux_sym_5160
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => rfl), Finsupp.sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [happ, aux_sym_171 aux_sym_5944 hx]

private theorem finrank_le_lem_38 (hM : auxDef_6758) (aux_sym_5944 : auxDef_9554) (hF : auxDef_3804)
    (hI : auxDef_4706) (A : AuxNs84 k F) {z : F} (hz : z ≠ 0) :
    Module.finrank k (aux_sym_2217 k (A - aux_decl_448 k z)) ≤ Module.finrank k (aux_sym_2217 k A) := by
  have := hF k F A
  have aux_sym_5060 : ∀ f ∈ aux_sym_2217 k (A - aux_decl_448 k z), LinearMap.mulLeft k z⁻¹ f ∈ aux_sym_2217 k A := by
    intro f hf
    rw [hI k F] at hf ⊢
    intro P
    have hf' := hf P
    rw [Finsupp.sub_apply, aux_sym_171 aux_sym_5944 hz] at hf'
    have hzi : P.aux_decl_218 (-(P.aux_sym_61 z)) z⁻¹ :=
      (P.aux_iff_lem_967 (inv_ne_zero hz)).mpr (le_of_eq (P.aux_eq_lem_15486 hM hz).symm)
    have h := P.aux_sym_1014 hM hzi hf'
    rw [show -P.aux_sym_61 z + -(A P - P.aux_sym_61 z) = -(A P) by ring] at h
    exact h
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.mulLeft k z⁻¹).restrict aux_sym_5060) ?_
  intro f g hfg
  apply Subtype.ext
  have h := congrArg Subtype.val hfg
  simp only [LinearMap.coe_restrict_apply, LinearMap.mulLeft_apply] at h
  exact mul_left_cancel₀ (inv_ne_zero hz) h

theorem aux_lem_24954 : auxDef_3435 := by
  intro hPL h_step_49761 h_step_3639 hF hS hI aux_sym_5944 hM _ _ _ _ k F _ _ _ _
  obtain ⟨x, hxt, -⟩ := AuxNs699.aux_sym_1031 (k := k) (F := F)
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    rintro c rfl
    exact hxt (isAlgebraic_algebraMap c)
  have hx0 : x ≠ 0 := by simpa using hnc 0
  obtain ⟨c, hc⟩ := hPL k F x hnc
  obtain ⟨hfd, hpd⟩ := h_step_49761 k F x hnc
  set n := Module.finrank (IntermediateField.adjoin k {x}) F with hn
  have hnpos : 0 < n := Module.finrank_pos
  have h_step_22057 : (auxDef_12060 k x).aux_sym_377 = n := by rw [aux_eq_lem_6651 aux_sym_5944 hx0, hpd]
  refine ⟨c + 1, fun E => ?_⟩
  set B := auxDef_12060 k x
  set A := E ⊔ 0
  have h_step_7257 : E ≤ A := le_sup_left
  have h_step_37854 : 0 ≤ A := le_sup_right
  set r : ℕ := (c + A.aux_sym_377 + 1).toNat
  have hr : c + A.aux_sym_377 + 1 ≤ (r : ℤ) * n := by
    have h1 : c + A.aux_sym_377 + 1 ≤ (r : ℤ) := Int.self_le_toNat _
    have h2 : (r : ℤ) ≤ (r : ℤ) * n := by
      have : (1 : ℤ) ≤ n := by exact_mod_cast hnpos
      nlinarith [Int.natCast_nonneg r]
    linarith
  have h_step_16523 : ((r : ℤ) • B).aux_sym_377 = (r : ℤ) * n := by rw [AuxNs84.aux_lem_9692, h_step_22057]
  have hsub : (r : ℤ) • B - A ≤ (r : ℤ) • B := sub_le_self _ h_step_37854
  have h2 := hS k F _ _ hsub
  rw [sub_sub_cancel] at h2
  have hpos : 0 < Module.finrank k (aux_sym_2217 k ((r : ℤ) • B - A)) := by
    have := hc r
    have : (0 : ℤ) < Module.finrank k (aux_sym_2217 k ((r : ℤ) • B - A)) := by linarith
    exact_mod_cast this
  obtain ⟨z, h_step_45742, h_step_18726⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := aux_sym_2217 k ((r : ℤ) • B - A))
    (by intro h; rw [h, finrank_bot] at hpos; exact lt_irrefl 0 hpos)
  have hle : A - aux_decl_448 k z ≤ (r : ℤ) • B := by
    intro P
    rw [hI k F] at h_step_45742
    have h := (P.aux_iff_lem_967 h_step_18726).mp (h_step_45742 P)
    rw [Finsupp.sub_apply, aux_sym_171 aux_sym_5944 h_step_18726]
    rw [Finsupp.sub_apply] at h
    linarith
  have h3 := hS k F _ _ hle
  have h1 := hS k F _ _ h_step_7257
  have h4 := finrank_le_lem_38 hM aux_sym_5944 hF hI A h_step_18726
  rw [AuxNs84.aux_lem_22815, AuxNs84.aux_lem_22815, h_step_3639 k F z h_step_18726, h_step_16523] at h3
  rw [AuxNs84.aux_lem_22815] at h1
  have := hc r
  have h_step_6129 : (Module.finrank k (aux_sym_2217 k (A - aux_decl_448 k z)) : ℤ) ≤ Module.finrank k (aux_sym_2217 k A) := by
    exact_mod_cast h4
  linarith

end aux_sym_5167.AuxNs6291
