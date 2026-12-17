import Proofs.Scheme.SchemeIntermediateFieldMvpoly2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixExists2
import Proofs.Complex.SubgroupComplexIUnion2
import Proofs.General.AuxLeLemmas50

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620
open aux_sym_9078 Matrix Complex MvPolynomial aux_sym_5125
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem aux_sym_288 (f : aux_sym_4831) : auxDef_9597 := by
  intro g M 𝒯 𝔉 c b C hl hG hA hb hM hm hc h_step_23599 h_step_47793 hS hX hC Γ hΓ V hV
  classical
  have aux_sym_3024 := f.fld_1549 g M 𝒯 hl
  have aux_sym_2720 := f.fld_438 g M 𝒯 hl hG
  have hno := (f.fld_1818 _ _ _ _ _ aux_sym_3024).1
  refine ⟨aux_lem_28127 hno ((f.fld_2251 g M 𝒯 hl Γ hΓ V).1 hV).1, fun δ D e K he hK h_step_26491 => ?_⟩
  have hK' : aux_sym_8411.AuxNs2338 D K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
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
  have hnum := fun e (he : 0 < e) => aux_sym_7040.aux_sym_10951 (C := (aux_sym_472 g M).index * C (δ + 1) (2 * (8 * e * b)) * b)
    (c := C (δ + 1) (16 * b * e) + 1) aux_sym_989 he hK'.aux_sym_233 hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((aux_le_lem_3293 f.fld_1605 f.fld_1768 hl).trans u1) aux_sym_8753) (Nat.le_succ _)) aux_sym_10939 u4 h_step_45198
  have hO := fun e (he : 0 < e) => aux_lem_2593 (δ := δ + 1) (n := 8 * e * b) f hl hA h_step_23599 h_step_47793 hS aux_sym_989 (by positivity) hC
  obtain ⟨d₀, n₀, a1, -, a3, aux_sym_6438, aux_sym_6135⟩ := hnum e he
  obtain ⟨d₁, -, -, aux_sym_6691, aux_sym_5404, -⟩ := hnum 1 one_pos
  have h_step_45713 := aux_sym_8411.card_le_of_finset_lem_3 f aux_sym_3024 aux_sym_2720 hz hζ hK' h_step_26491 aux_sym_989 hX' (hO e he) a3 a1 aux_sym_6438
  rw [hcard] at h_step_45713
  have hω := aux_sym_7040.aux_le_lem_9371 he (aux_sym_6135.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (aux_sym_7040.aux_le_lem_2152 h_step_16111 (Nat.succ_pos _)) _)))
  have hfin : {W | F.auxDef_1201 (aux_sym_5808 g) (F.aux_sym_4243 (aux_sym_9136 M)) (AuxNs5216 (aux_sym_472 g M)) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := h_step_45713 s fun W hW => h1 hW
    omega
  obtain ⟨-, -, hidx, -, aux_sym_446, hinv, -, -⟩ := f.fld_1605 g M 𝒯 hl
  have hq := fun W' => aux_sym_779.aux_eq_lem_1774 (a := fun (γ : aux_sym_5458 g) τ => aux_sym_47 γ.1 τ) (W' := W') (f.fld_2251 g M 𝒯 hl Γ hΓ) f.fld_1254 hno
    (fun τ hτ => ⟨aux_eq_lem_2299 f.fld_1768 τ, fun γ _ => ⟨aux_sym_9938 f.fld_1768 γ hτ, fun δ _ => aux_eq_lem_2185 f.fld_1768 δ γ hτ⟩⟩)
    (fun W hW => ⟨eq_of_subgroup_lem_24 f.fld_1768 hidx hinv Γ hW, fun γ _ => aux_sym_446 γ W hW⟩)
    (fun S hS γ _ => (f.fld_2350 g M 𝒯 hl).2.1 S hS γ) (iff_of_subgroup_finset_lem f.fld_1768 hl hΓ)
    (f.fld_2746 _ _ _ _ _ _ _ _ _ aux_sym_3024 aux_sym_2720).1 hV
  have hsub : {W | auxDef_1201 (aux_sym_4531 Γ) Γ V W} ⊆ aux_sym_1032 Γ '' {W | F.auxDef_1201 (aux_sym_5808 g) (F.aux_sym_4243 (aux_sym_9136 M)) (AuxNs5216 (aux_sym_472 g M)) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, le_trans (Nat.cast_le.2 ?_) hω, fun W' hW' => ⟨fun j => ?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (h_step_45713 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (aux_sym_3628 g)), ∀ W, W ∈ s ↔ F.auxDef_1201 (aux_sym_5808 g) (F.aux_sym_4243 (aux_sym_9136 M)) (AuxNs5216 (aux_sym_472 g M)) V W ∧
        F.dim (aux_sym_5808 g) (F.aux_sym_4243 (aux_sym_9136 M)) W = dim (aux_sym_4531 Γ) W' :=
      ⟨hfin.toFinset.filter fun W => F.dim (aux_sym_5808 g) (F.aux_sym_4243 (aux_sym_9136 M)) W = dim (aux_sym_4531 Γ) W', fun W =>
        Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose! P p1 p2 aux_sym_838 using fun W hW =>
      (aux_sym_8411.mvpoly_complex_ne_zero_lem_41 f aux_sym_3024 aux_sym_2720 hz hζ hK' h_step_26491 aux_sym_989 hX' (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
    choose! k aux_sym_5336 aux_sym_5555 using fun W hW => (p2 W hW).1
    refine ⟨_, ∏ W ∈ s, P W, hω, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k aux_sym_5555⟩,
      aux_sym_122.coeff_prod_mem_of_mvpoly_lem (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
    · rw [hcard] at aux_sym_5336
      exact (Finset.sum_le_card_nsmul _ _ _ aux_sym_5336).trans (Nat.mul_le_mul_right _ (h_step_45713 s fun W hW => ((hs W).1 hW).1))
    · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (aux_sym_838 W ((hs W).2 ⟨h1, h3⟩) τ h2)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, aux_sym_10106⟩ := (aux_sym_8411.mvpoly_complex_ne_zero_lem_41 f aux_sym_3024 aux_sym_2720 hz hζ hK' h_step_26491 aux_sym_989 hX' (hO 1 one_pos) aux_sym_5404 h1 rfl).2
    refine ⟨_, h3 _ h4, of_subgroup_lem_26 f hl hΓ (fun τ hτ => (h_step_23599 τ hτ).imp fun _ => h_step_47793 _) hS aux_sym_10106 ?_⟩
    exact_mod_cast (aux_sym_7040.aux_le_lem_4442 aux_sym_989 hK'.aux_sym_233 (Nat.succ_pos _) aux_sym_8753 aux_sym_10939 aux_sym_6691 h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (aux_sym_7040.aux_le_lem_2152 h_step_16111 (Nat.succ_pos _))) _)

end aux_sym_3620
