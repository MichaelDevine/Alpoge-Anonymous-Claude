import Proofs.MvPolynomial.MvpolyPolyMatrix5
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix29
import Proofs.MvPolynomial.MvpolySubmoduleLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.U
open aux_sym_9078 Matrix Complex MvPolynomial aux_sym_5125
variable {g M : ℕ}

theorem aux_lem_31944 (f : aux_sym_4831) {𝒯} {𝔉 : aux_sym_3628 g → Prop} {c : ℝ} {b δ ω : ℕ} {C : ℕ → ℕ → ℕ} (hl : AuxNs5727 g M 𝒯) (hG : ringHomComplexDef_52 g M)
    (hA : complexDistDef_12 g M) (hb : 16 ≤ b) (hM : M ≤ b) (hm : M ^ (2 * g) ≤ b) (h_step_23599 : ∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, 𝔉 (aux_sym_47 γ.1 τ))
    (h_step_47793 : ∀ τ, 𝔉 τ → AuxNs143 c τ) (hS : AuxNs3778 g c b) (hX : auxDef_4024 g M b) (hC : complexDistFinsetDef_2 g M 𝔉 C)
    (hω : (aux_sym_8248 3 b * (C (δ + 1) (16 * b * 1) + 1)) ^ 8 ≤ ω) : complexDef_662 aux_sym_3382 g M δ ω := by
  intro V hV
  have aux_sym_3024 := f.fld_1549 g M 𝒯 hl
  have aux_sym_2720 := f.fld_438 g M 𝒯 hl hG
  have h_step_26491 : AuxNs6792 (aux_sym_5808 g) (aux_sym_9136 M) (⊥ : Subfield ℂ) δ V := hV.imp fun 𝒢 h => ⟨fun P hP => ⟨(h.1 P hP).1, fun m => by
    obtain ⟨q, hq⟩ := (h.1 P hP).2 m
    exact hq ▸ SubfieldClass.ratCast_mem (⊥ : Subfield ℂ) q⟩, h.2⟩
  have hK : aux_sym_8411.AuxNs2338 1 ⊥ := ⟨0, Fin.elim0, algebraicIndependent_empty_type, fun i => i.elim0, ⊥, inferInstance,
    IntermediateField.finrank_bot.le, (bot_le : (⊥ : Subfield ℂ) ≤ IntermediateField.toSubfield ⊥)⟩
  have aux_sym_7333 := hl.1
  have hz : 0 < 2 * M ^ 2 := by positivity
  have hζ : aux_sym_9820 M ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := by exact_mod_cast aux_sym_7333.ne'
    rw [aux_sym_9820, ex, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_two_pi_mul_I
    push_cast
    field_simp
  have hX' : ∀ d, ∀ p ∈ aux_sym_5808 g, F.AuxNs823 ⊥ d (aux_sym_9136 M p) → ∃ N ≤ b * d ^ b, auxDef_2384 M (aux_sym_3023 M p) N := fun d p hp hd => by
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hX d p hp hd
    exact ⟨n, h4, (((f.fld_2350 g _ 𝒯 hl).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩
  have hcard : Fintype.card (aux_sym_6119 g M) = M ^ (2 * g) := by simp [two_mul]
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, u4, h_step_45198, h_step_16111⟩ := aux_sym_7040.aux_decl_13 hb hM hm
  have aux_sym_989 : 0 < b := by omega
  obtain ⟨d₀, n₀, a1, -, a3, aux_sym_6438, aux_sym_6135⟩ := aux_sym_7040.aux_sym_10951 (C := (aux_sym_472 g M).index * C (δ + 1) (2 * (8 * 1 * b)) * b)
    (c := C (δ + 1) (16 * b * 1) + 1) aux_sym_989 one_pos one_pos hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * 1 * b) = 16 * b * 1 by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((aux_le_lem_3293 f.fld_1605 f.fld_1768 hl).trans u1) aux_sym_8753) (Nat.le_succ _)) aux_sym_10939 u4 h_step_45198
  have hO := aux_lem_2593 (δ := δ + 1) (n := 8 * 1 * b) f hl hA h_step_23599 h_step_47793 hS aux_sym_989 (by positivity) hC
  have h_step_45713 := aux_sym_8411.card_le_of_finset_lem_3 f aux_sym_3024 aux_sym_2720 hz hζ hK h_step_26491 aux_sym_989 hX' hO a3 a1 aux_sym_6438
  rw [hcard] at h_step_45713
  rw [pow_one, pow_one, mul_one (_ * _ ^ 5)] at aux_sym_6135
  have aux_sym_1912 := (aux_sym_6135.trans (aux_sym_7040.aux_le_lem_2152 h_step_16111 (Nat.succ_pos _))).trans hω
  have hfin : {W | aux_sym_4123 M V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := h_step_45713 s fun W hW => h1 hW
    omega
  refine ⟨hfin, ?_, fun W hW j => ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact ((h_step_45713 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans aux_sym_1912
  · obtain ⟨P, p1, p2, aux_sym_838⟩ := (aux_sym_8411.mvpoly_complex_ne_zero_lem_41 f aux_sym_3024 aux_sym_2720 hz hζ hK h_step_26491 aux_sym_989 hX' hO a3 hW rfl).1 j
    rw [hcard] at p2
    exact ⟨_, P, Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ (h_step_45713 {W} fun W' h => Finset.mem_singleton.1 h ▸ hW)).trans aux_sym_1912),
      p1, ⟨p2.1, fun _ => trivial⟩, aux_sym_838⟩

theorem aux_sym_555 (f : aux_sym_4831) {C : ℕ → ℕ} (hl : AuxNs34 g M) (h : ∀ δ, complexDef_662 Set.univ g M δ (C δ)) : AuxNs6479 g M fun δ => C δ ^ 2 := by
  intro Γ hΓ V hV δ h_step_26491
  classical
  obtain ⟨hl, hG⟩ := hl
  obtain ⟨hfin, hn, hd⟩ := h δ V h_step_26491
  have aux_sym_3024 := f.fld_1549 g M _ hl
  obtain ⟨-, -, hidx, -, aux_sym_446, hinv, -, -⟩ := f.fld_1605 g M _ hl
  have hq := fun W' => aux_sym_779.aux_eq_lem_1774 (a := fun (γ : aux_sym_5458 g) τ => aux_sym_47 γ.1 τ) (W' := W') (f.fld_2251 g M _ hl Γ hΓ) f.fld_1254
    (f.fld_1818 _ _ _ _ _ aux_sym_3024).1
    (fun τ hτ => ⟨aux_eq_lem_2299 f.fld_1768 τ, fun γ _ => ⟨aux_sym_9938 f.fld_1768 γ hτ, fun δ _ => aux_eq_lem_2185 f.fld_1768 δ γ hτ⟩⟩)
    (fun W hW => ⟨eq_of_subgroup_lem_24 f.fld_1768 hidx hinv Γ hW, fun γ _ => aux_sym_446 γ W hW⟩)
    (fun S hS γ _ => (f.fld_2350 g M _ hl).2.1 S hS γ) (iff_of_subgroup_finset_lem f.fld_1768 hl hΓ)
    (f.fld_2746 _ _ _ _ _ _ _ _ _ aux_sym_3024 (f.fld_438 g M _ hl hG)).1 hV
  have hsub : {W | auxDef_1201 (aux_sym_4531 Γ) Γ V W} ⊆ aux_sym_1032 Γ '' {W | aux_sym_4123 M V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, (((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans
    hn).trans (Nat.le_self_pow two_ne_zero _), fun W' hW' j => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset (Set (aux_sym_3628 g)), ∀ W, W ∈ s ↔ aux_sym_4123 M V W ∧ aux_sym_3558 M W = dim (aux_sym_4531 Γ) W' :=
    ⟨hfin.toFinset.filter fun W => aux_sym_3558 M W = dim (aux_sym_4531 Γ) W', fun W =>
      Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
  have hd' : ∀ W ∈ s, mvpolyComplexDef_10 Set.univ M (dim (aux_sym_4531 Γ) W') (C δ) W := fun W hW => ((hs W).1 hW).2 ▸ hd W ((hs W).1 hW).1
  choose! e P p0 p1 p2 aux_sym_838 using fun W hW => hd' W hW j
  choose! k aux_sym_5336 aux_sym_5555 using fun W hW => (p2 W hW).1
  refine ⟨_, ∏ W ∈ s, P W, le_rfl, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k aux_sym_5555⟩, fun _ => trivial⟩,
    fun τ hτ => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun W hW => (aux_sym_5336 W hW).trans (Nat.cast_le.1 (p0 W hW))).trans
      ((Nat.mul_le_mul_right _ (le_trans ?_ hn)).trans_eq (sq _).symm)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun W hW => ((hs W).1 hW).1) hfin
  · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
    rw [map_prod]
    exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (aux_sym_838 W ((hs W).2 ⟨h1, h3⟩) τ h2)

theorem aux_lem_32303 (f : aux_sym_4831) (hq : ∀ g M, 0 < M → ∀ T, T ∈ aux_sym_1465 g M ↔ aux_sym_6091.finsetCardDef_52 T) (good : auxDef_1748) (aux_sym_1650 : auxDef_8300) (aux_sym_1062 : auxDef_11985) (aux_sym_6077 : aux_sym_8464)
    (aux_sym_4293 : AuxNs539) (aux_sym_6827 : auxDef_13752) (eqn : auxDef_9641) (ht : auxDef_9219) (aux_sym_822 : auxDef_1058) : auxDef_13030 := by
  refine ⟨fun g M δ hM hd => ?_, fun g M C => aux_sym_555 f⟩
  have aux_sym_1573 := good g M hM hd
  generalize hb : E 20 M = b at aux_sym_1573
  have aux_sym_8675 := aux_sym_1573.aux_sym_7269
  obtain ⟨e1, e2⟩ := aux_sym_6827 g M b aux_sym_1573
  have lv : aux_sym_6091.AuxNs34 g M := ⟨dvd_trans ⟨4, rfl⟩ aux_sym_1573.dvd, ⟨_, aux_sym_1573.aux_sym_5190, hq g M hM⟩, aux_sym_1573.aux_sym_7594, _, e1⟩
  have h := ht g M _ lv ⟨aux_sym_1573.mono (aux_le_lem_6896 30 b), e1, (eqn g M b aux_sym_1573 lv).mono (up le_rfl)⟩
  rw [aux_eq_lem_9873] at h
  have c := aux_sym_822 g M _ (aux_sym_8675.E _) (aux_sym_8093 _ aux_sym_1573.aux_sym_1786) hM (aux_sym_8093 _ aux_sym_1573.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [aux_eq_lem_9873] at c
  have lo := aux_sym_1573.low.trans aux_sym_1573.le.1
  have t := aux_sym_6077 g M _ (aux_sym_8093 _ lo) (aux_sym_1062 g M b aux_sym_1573)
  rw [aux_eq_lem_9873] at t
  have aux_sym_5381 : (0 : ℝ) < N.aux_sym_27 g := by exact_mod_cast N.aux_lt_lem_743 g
  have k : E 74 b ≤ aux_sym_10288 M := by
    rw [← hb, aux_eq_lem_9873]
    exact (aux_le_lem_7764 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine ⟨⟨aux_sym_1573.aux_sym_5190, aux_sym_1573.aux_sym_7594⟩, (eqn g M b aux_sym_1573 lv).mono ((up le_rfl).trans k), aux_lem_31944 f aux_sym_1573.aux_sym_5190 aux_sym_1573.aux_sym_7594 aux_sym_1573.as
    (le_trans (by norm_num) (aux_sym_8675.E _)) (aux_sym_8093 _ aux_sym_1573.le.1) (aux_sym_8093 _ aux_sym_1573.le.2) aux_sym_1573.red.1 aux_sym_1573.red.2.1
    ((aux_sym_1650 g _ b aux_sym_8675 aux_sym_1573.aux_sym_1786 (one_div_pos.2 aux_sym_5381) (by rw [one_div, inv_inv]; exact_mod_cast aux_sym_1573.red.2.2)).mono (aux_le_lem_10282 le_rfl))
    c (aux_sym_4293 g M _ hM (aux_sym_8093 _ lo) t) ?_⟩
  unfold aux_sym_1797
  generalize aux_sym_10288 M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + 1 + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have aux_sym_9368 : E (1 + 2) b ≤ δ + 1 + κ := (up le_rfl).trans x1
  have aux_sym_9616 : δ ≤ δ + 1 + κ := by omega
  have aux_sym_647 : 1 ≤ δ + 1 + κ := by omega
  exact aux_sym_9560 _ ((aux_sym_8675.E _).mono x1) x1 aux_sym_9368 aux_sym_9616 aux_sym_647

end aux_sym_3620.U
