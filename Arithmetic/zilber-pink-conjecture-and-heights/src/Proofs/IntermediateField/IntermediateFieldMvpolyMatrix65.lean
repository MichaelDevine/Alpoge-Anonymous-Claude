import Proofs.Scheme.SchemeIntermediateFieldMvpoly5
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe9

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.F
open aux_sym_6671 aux_sym_6671.AuxStruct23 Matrix MvPolynomial
open aux_sym_9078.F (aux_sym_4243)
open aux_sym_3620 (AuxNs6792 AuxNs781)
open aux_sym_3620.aux_sym_8411.K (aux_sym_4831)

open aux_sym_3620.aux_sym_7040 aux_sym_3620.aux_sym_779 aux_sym_3620.aux_sym_8411.K in
theorem aux_sym_7637 (f : aux_sym_4831) (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (aux_sym_10622 : auxDef_4396) (aux_sym_9982 : auxDef_13616) (ho : complexContinuousNormDef_2) (aux_sym_6886 : auxDef_11677) (fr : auxDef_12162) (aux_sym_6407 : auxDef_8176) : AuxNs6332.schemeCardDef := by
  intro D M κ _ θ 𝒯 M0 aux_sym_7414 B ζ b C aux_sym_3384 aux_sym_2720 aux_sym_10990 hX hb hm Γ l g V hV
  classical
  have aux_sym_3024 := B.model
  have hno := (f.fld_1818 _ _ _ _ _ aux_sym_3024).1
  have c := aux_sym_5928 lv aux_sym_9982 ho aux_sym_6886 M0 hno (aux_sym_10622 D M κ θ 𝒯 M0 aux_sym_7414 B) l g
  have e : aux_sym_223 D.L D.y₀ Γ = aux_sym_9078.F.aux_sym_223 D.X (aux_sym_3597 D Γ) := funext fun W => propext (fr D Γ g W)
  have aux_sym_5370 : auxDef_14139 D.L D.y₀ Γ = aux_sym_9078.F.auxDef_14139 D.X (aux_sym_3597 D Γ) := by unfold auxDef_14139; rw [e]; rfl
  have aux_sym_2833 : auxDef_1201 D.L D.y₀ Γ = aux_sym_9078.F.auxDef_1201 D.X (aux_sym_3597 D Γ) (AuxNs5216 D.L D.y₀ Γ) := by
    unfold auxDef_1201 aux_sym_3781 dim aux_decl_20; rw [aux_sym_5370]; rfl
  rw [e] at hV
  rw [aux_sym_2833]
  refine ⟨?_, fun δ d e K he hK hζ h_step_26491 => ?_⟩
  · obtain ⟨δ, d, K, k, 𝒢, a, h⟩ := aux_sym_3620.aux_lem_28127 hno ((c.cl V).1 hV).1
    exact ⟨δ, 𝒢, fun P u => ⟨(a P u).1, fun _ => trivial⟩, h⟩
  have hK' : aux_sym_3620.aux_sym_8411.AuxNs2338 d K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  obtain ⟨u, -, aux_sym_8753, aux_sym_10939, u4, h_step_45198, h_step_16111⟩ := aux_decl_13 (M := 1) hb (by omega) hm
  have aux_sym_989 : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => aux_sym_10951 (C := b * C (δ + 1) (2 * (8 * e * b)) * b) (c := C (δ + 1) (16 * b * e) + 1) aux_sym_989 he hK'.aux_sym_233
    one_pos (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul aux_sym_8753 aux_sym_8753) (Nat.le_succ _)) (by omega) u4 h_step_45198
  have hO := fun e (he : 0 < e) => aux_sym_6407 D M κ θ 𝒯 M0 aux_sym_7414 B b C (δ + 1) (8 * e * b) aux_sym_10990 (by positivity)
  obtain ⟨d₀, n₀, a1, -, a3, aux_sym_6438, aux_sym_6135⟩ := hnum e he
  obtain ⟨d₁, -, -, aux_sym_6691, aux_sym_5404, -⟩ := hnum 1 one_pos
  have h_step_45713 := card_le_of_finset_lem_3 f aux_sym_3024 aux_sym_2720 one_pos hζ hK' h_step_26491 aux_sym_989 hX (hO e he) a3 a1 aux_sym_6438
  have hfin : {W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_4243 θ) (auxDef_13998 D M) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) + 1)
    have := h_step_45713 s fun W hW => h1 hW
    omega
  have hq := fun W' => aux_eq_lem_1774 (W' := W') c.cl f.fld_1254 hno c.act c.aux_sym_6762 (aux_sym_1043 := auxDef_13998 D M) (h_step_11405 := AuxNs5216 D.L D.y₀ Γ) (by
      rintro _ ⟨U, a, b, rfl⟩ γ -
      obtain ⟨U', a', e⟩ := aux_eq_lem_7843 lv (g γ.2) a
      exact ⟨U', a', e ▸ b.image _, (aux_eq_lem_16542 (aux_sym_2804 lv) (g γ.2) _).trans (congrArg _ e)⟩)
    (fun S => by simpa only [aux_sym_4919] using aux_lem_31090 l S) (f.fld_2746 _ _ _ _ _ _ _ _ _ aux_sym_3024 aux_sym_2720).1 hV
  have hsub : {W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_3597 D Γ) (AuxNs5216 D.L D.y₀ Γ) V W} ⊆ _ '' {W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_4243 θ) (auxDef_13998 D M) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, _, aux_le_lem_9371 he (aux_sym_6135.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (aux_le_lem_2152 h_step_16111 (Nat.succ_pos _)) _))), ?_, fun W' hW' => ⟨?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (h_step_45713 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (aux_sym_3583 D.n ℝ)), ∀ W, W ∈ s ↔ aux_sym_9078.F.auxDef_1201 D.X (aux_sym_4243 θ) (auxDef_13998 D M) V W ∧
        aux_sym_9078.F.dim D.X (aux_sym_4243 θ) W = aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) W' :=
      ⟨hfin.toFinset.filter _, fun W => Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose Q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun j : Fin (aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) W' + 2) → κ => show ∃ Q, Q ≠ 0 ∧ AuxNs781 K.toSubfield
        (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) * ((Fintype.card κ + 1) * (1 * d₀) + 1)) Q ∧ ∀ τ ∈ W', eval (θ τ ∘ j) Q = 0 by
      choose! P p1 p2 aux_sym_838 using fun W hW => (mvpoly_complex_ne_zero_lem_41 f aux_sym_3024 aux_sym_2720 one_pos hζ hK' h_step_26491 aux_sym_989 hX (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
      choose! k aux_sym_5336 aux_sym_5555 using fun W hW => (p2 W hW).1
      refine ⟨∏ W ∈ s, P W, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, (Finset.sum_le_card_nsmul _ _ _ aux_sym_5336).trans (Nat.mul_le_mul_right _
        (h_step_45713 s fun W hW => ((hs W).1 hW).1)), IsHomogeneous.prod s P k aux_sym_5555⟩,
        aux_sym_3620.aux_sym_122.coeff_prod_mem_of_mvpoly_lem (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
      obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (aux_sym_838 W ((hs W).2 ⟨h1, h3⟩) τ h2)
    refine ⟨_, ?_, aux_subset_lem_65 hW'.1.1, fun j => ⟨Q j, aux_sym_1323 j, aux_sym_1492 j, aux_sym_4257 j⟩, fun Z aux_sym_7014 aux_sym_619 => ?_⟩
    · obtain ⟨τ, hτ⟩ := hW'.1.2.1
      obtain ⟨W, h1, -, h3⟩ := (hq W' hW').2 τ hτ
      refine h3.ge.trans (le_of_complex_eval_lem f aux_sym_3024 h1.1 fun j => ?_)
      obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by rw [Fintype.card_fin]; omega)
      exact ⟨MvPolynomial.X i - MvPolynomial.X i', 1, sub_ne_zero.2 fun z => n (X_injective z),
        (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ i'), fun τ _ => by simp [e]⟩
    rw [AuxNs5, aux_sym_5370]
    refine ⟨⟨hW'.1, aux_sym_7014⟩, fun Y' ⟨aux_sym_2778, y2⟩ le => by_contra fun z => ?_⟩
    have := aux_sym_5685 c.cl f.fld_1254 hno c.act c.aux_sym_6762 hW'.1 aux_sym_2778 ⟨le, z⟩
    obtain ⟨Y, y, rfl⟩ := aux_eq_lem_5853 c.cl f.fld_1254 hno c.act c.aux_sym_6762 aux_sym_2778
    have d1 := aux_eq_lem_3999 c.cl f.fld_1254 hno c.act c.aux_sym_6762 ((c.cl W').1 hW'.1.1).2.le
    have aux_sym_6682 : Y ⊆ aux_sym_9078.F.aux_decl_279 (fun γ : Γ => aux_sym_47 γ.1) ⊤ Y := fun τ h => ⟨1, trivial, τ, h, (aux_sym_122.aux_sym_324 τ).symm⟩
    have d2 := aux_eq_lem_2910 c.cl f.fld_1254 hno c.act c.aux_sym_6762 y
    rw [aux_sym_9078.F.dim, aux_eq_lem_3999 c.cl f.fld_1254 hno c.act c.aux_sym_6762 ((c.cl _).1 aux_sym_2778.1).2.le] at d2
    obtain ⟨ω', aux_sym_2634⟩ := aux_sym_619 Y (aux_sym_6682.trans y2) y
    exact ((congrArg sSup d1).trans_lt (this.trans_eq d2)).not_ge (le_of_complex_eval_lem (w := aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) W') f aux_sym_3024 y fun j =>
      let ⟨P, p0, ⟨⟨k, _, h⟩, _⟩, p⟩ := aux_sym_2634 j; ⟨P, k, p0, h, p⟩)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, aux_sym_10106⟩ := (mvpoly_complex_ne_zero_lem_41 f aux_sym_3024 aux_sym_2720 one_pos hζ hK' h_step_26491 aux_sym_989 hX (hO 1 one_pos) aux_sym_5404 h1 rfl).2
    obtain ⟨-, PP, c, -, re, aux_sym_2767⟩ := aux_sym_10990
    refine ⟨_, aux_sym_4919 Γ _ ▸ h3 _ h4, aux_decl_946 lv aux_sym_6849 l re (fun P h => (aux_sym_2767 P h).1) aux_sym_10106 ?_⟩
    exact_mod_cast (aux_le_lem_4442 aux_sym_989 hK'.aux_sym_233 (Nat.succ_pos _) aux_sym_8753 (by omega) aux_sym_6691 h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (aux_le_lem_2152 h_step_16111 (Nat.succ_pos _))) _)

end aux_sym_4729.F
