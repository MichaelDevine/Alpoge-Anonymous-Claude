import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

namespace IntermediateFieldFinrankNs11

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem finsupp_eq_lem_38 (Q : aux_sym_9762 k F) : AuxNs84.aux_sym_377 (Finsupp.single Q 1 : AuxNs84 k F) = 1 := by
  unfold AuxNs84.aux_sym_377
  exact Finsupp.sum_single_index rfl

private theorem finsupp_le_lem_33 (E : AuxNs84 k F) (Q : aux_sym_9762 k F) :
    E - Finsupp.single Q 1 ≤ E := by
  intro P
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  split_ifs <;> omega

private theorem finsupp_eq_lem_132 (E : AuxNs84 k F) (Q : aux_sym_9762 k F) :
    (E - Finsupp.single Q 1 : AuxNs84 k F) Q = E Q - 1 := by
  simp

private theorem finsupp_eq_lem_146 (E : AuxNs84 k F) {P Q : aux_sym_9762 k F} (h : P ≠ Q) :
    (E - Finsupp.single Q 1 : AuxNs84 k F) P = E P := by
  simp [Ne.symm h]

variable [AuxNs699 k F]

private theorem finsupp_mem_lem_8 (hN : finrankFinsuppDef) (hI : auxDef_4706) (E : AuxNs84 k F) (Q : aux_sym_9762 k F)
    (h : 2 * (aux_sym_2928 k F : ℤ) ≤ E.aux_sym_377) : ∃ f ∈ aux_sym_2217 k E, f ∉ aux_sym_2217 k (E - Finsupp.single Q 1) := by
  by_contra hc
  push Not at hc
  have h_step_12015 : aux_sym_2217 k E = aux_sym_2217 k (E - Finsupp.single Q 1) :=
    le_antisymm (fun f hf => hc f hf) (aux_le_lem_9854 hI (finsupp_le_lem_33 E Q))
  have := hN k F E Q h
  rw [← h_step_12015] at this
  omega

private theorem ne_zero_of_finsupp_lem (hI : auxDef_4706) {E : AuxNs84 k F} {Q : aux_sym_9762 k F} {f : F}
    (hf : f ∈ aux_sym_2217 k E) (hn : f ∉ aux_sym_2217 k (E - Finsupp.single Q 1)) :
    f ≠ 0 ∧ Q.aux_sym_61 f = -(E Q) := by
  rw [hI k F] at hf hn
  push Not at hn
  obtain ⟨P, hP⟩ := hn
  have hPQ : P = Q := by
    by_contra aux_sym_8036
    apply hP
    rw [finsupp_eq_lem_146 E aux_sym_8036]
    exact hf P
  subst hPQ
  have aux_sym_706 : f ≠ 0 := fun h0 => hP (Or.inl h0)
  refine ⟨aux_sym_706, ?_⟩
  have h1 := (P.aux_iff_lem_967 aux_sym_706).mp (hf P)
  have h2 : ¬ (-((E - Finsupp.single P 1 : AuxNs84 k F) P) ≤ P.aux_sym_61 f) := fun h => hP (Or.inr h)
  rw [finsupp_eq_lem_132] at h2
  omega

private theorem aux_lem_31664 (hN : finrankFinsuppDef) (hI : auxDef_4706) (hM : auxDef_6758) (E : AuxNs84 k F)
    (hE : 2 * (aux_sym_2928 k F : ℤ) + 1 ≤ E.aux_sym_377) {Q₁ Q₂ : aux_sym_9762 k F} (aux_sym_8036 : Q₁ ≠ Q₂) :
    ∃ q ∈ aux_sym_2217 k E, ∃ q' ∈ aux_sym_2217 k E, q ≠ 0 ∧ q' ≠ 0 ∧
      1 ≤ Q₁.aux_sym_61 (q / q') ∧ Q₂.aux_sym_61 (q / q') ≤ -1 := by
  have hd : ∀ Q : aux_sym_9762 k F, 2 * (aux_sym_2928 k F : ℤ) ≤ (E - Finsupp.single Q 1).aux_sym_377 := by
    intro Q
    rw [AuxNs84.aux_lem_22815, finsupp_eq_lem_38]
    omega
  obtain ⟨q, hq, aux_sym_5980⟩ := finsupp_mem_lem_8 hN hI (E - Finsupp.single Q₁ 1) Q₂ (hd Q₁)
  obtain ⟨q', hq', hqn'⟩ := finsupp_mem_lem_8 hN hI (E - Finsupp.single Q₂ 1) Q₁ (hd Q₂)
  obtain ⟨aux_sym_2439, aux_sym_5010⟩ := ne_zero_of_finsupp_lem hI hq aux_sym_5980
  obtain ⟨h_step_20504, h_step_36723⟩ := ne_zero_of_finsupp_lem hI hq' hqn'
  rw [finsupp_eq_lem_146 E (Ne.symm aux_sym_8036)] at aux_sym_5010
  rw [finsupp_eq_lem_146 E aux_sym_8036] at h_step_36723
  have aux_sym_1386 := (Q₁.aux_iff_lem_967 aux_sym_2439).mp (((hI k F _ q).mp hq) Q₁)
  have h_step_45152 := (Q₂.aux_iff_lem_967 h_step_20504).mp (((hI k F _ q').mp hq') Q₂)
  rw [finsupp_eq_lem_132] at aux_sym_1386 h_step_45152
  refine ⟨q, aux_le_lem_9854 hI (finsupp_le_lem_33 E Q₁) hq, q', aux_le_lem_9854 hI (finsupp_le_lem_33 E Q₂) hq',
    aux_sym_2439, h_step_20504, ?_, ?_⟩
  · rw [Q₁.aux_eq_lem_10546 hM aux_sym_2439 h_step_20504]
    omega
  · rw [Q₂.aux_eq_lem_10546 hM aux_sym_2439 h_step_20504]
    omega

private theorem aux_lem_14689 (h_step_49761 : intermediateFieldFinrankAlgHomDef_3) (aux_sym_5944 : auxDef_9554) (hM : auxDef_6758) (hA : auxDef_4433)
    (hC : algHomDef_173) : Infinite (aux_sym_9762 k F) := by
  obtain ⟨x, hx, -⟩ := (AuxNs699.aux_sym_1031 (k := k) (F := F))
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c h =>
    hx (h ▸ isAlgebraic_algebraMap c)
  have : IsAlgClosed k := AuxNs699.fld_78 (F := F)
  have aux_sym_6647 : ∀ c : k, ∃ P : aux_sym_9762 k F, P.aux_decl_218 1 (x - algebraMap k F c) := by
    intro c
    have aux_sym_8036 : x - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hxc c)
    have hy0 : (x - algebraMap k F c)⁻¹ ≠ 0 := inv_ne_zero aux_sym_8036
    have hyc : ∀ d : k, (x - algebraMap k F c)⁻¹ ≠ algebraMap k F d := by
      intro d hd
      apply hxc (d⁻¹ + c)
      have : x - algebraMap k F c = (algebraMap k F d)⁻¹ := by rw [← hd, inv_inv]
      rw [map_add, map_inv₀, ← this]
      ring
    obtain ⟨hfin, aux_sym_8921⟩ := h_step_49761 k F _ hyc
    have hpos : 0 < Module.finrank (IntermediateField.adjoin k {(x - algebraMap k F c)⁻¹}) F :=
      Module.finrank_pos
    have hsum : 0 < (aux_decl_448 k (x - algebraMap k F c)⁻¹).aux_sym_5160 := by
      rw [aux_sym_8921]
      exact_mod_cast hpos
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    have hz : (aux_decl_448 k (x - algebraMap k F c)⁻¹).aux_sym_5160 = 0 := by
      unfold AuxNs84.aux_sym_5160 Finsupp.sum
      apply Finset.sum_eq_zero
      intro P _
      have hP := aux_sym_3246 P
      rw [aux_sym_171 aux_sym_5944 hy0 P, P.aux_eq_lem_15486 hM aux_sym_8036]
      rw [P.aux_iff_lem_967 aux_sym_8036, not_le] at hP
      dsimp only
      omega
    omega
  choose g hg using aux_sym_6647
  refine Infinite.of_injective g fun c c' h => ?_
  have h1 := hg c
  have h2 := hg c'
  rw [h] at h1
  have h3 := (g c').aux_sym_3675 hM hA h1 h2
  have h4 : x - algebraMap k F c - (x - algebraMap k F c') = algebraMap k F (c' - c) := by
    rw [map_sub]
    ring
  rw [h4] at h3
  exact (sub_eq_zero.mp ((g c').eq_zero_of_alg_hom_lem_28 hC h3)).symm

end IntermediateFieldFinrankNs11

open IntermediateFieldFinrankNs11 in
theorem aux_lem_14320 : auxDef_3208 := by
  intro _ h_step_41128 _ hN hSub hSR h_step_16706 hH h_step_49761 hI aux_sym_5944 hM hA hC _ k F _ _ _ _ Φ n hn
  set L := IntermediateField.adjoin k
    {f : F | ∃ q ∈ Φ.R n 0, ∃ q' ∈ Φ.R n 0, q' ≠ 0 ∧ f = q / q'}
  have aux_sym_8921 : 2 * (aux_sym_2928 k F : ℤ) + 1 ≤ (n • Φ.K + 0).aux_sym_377 := by
    rw [add_zero, AuxNs84.aux_lem_9692, h_step_41128 k F Φ]
    rcases hn with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ <;> omega
  have : Infinite (aux_sym_9762 k F) := aux_lem_14689 h_step_49761 aux_sym_5944 hM hA hC
  have hsep : ∀ Q₁ Q₂ : aux_sym_9762 k F, Q₁ ≠ Q₂ →
      ∃ f ∈ L, f ≠ 0 ∧ 1 ≤ Q₁.aux_sym_61 f ∧ Q₂.aux_sym_61 f ≤ -1 := by
    intro Q₁ Q₂ aux_sym_8036
    obtain ⟨q, hq, q', hq', aux_sym_2439, h_step_20504, h1, h2⟩ := aux_lem_31664 hN hI hM _ aux_sym_8921 aux_sym_8036
    exact ⟨q / q', IntermediateField.subset_adjoin _ _ ⟨q, hq, q', hq', h_step_20504, rfl⟩,
      div_ne_zero aux_sym_2439 h_step_20504, h1, h2⟩
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty (aux_sym_9762 k F))
  obtain ⟨Q₁, hQ₁⟩ := Infinite.exists_notMem_finset ({Q₀} : Finset (aux_sym_9762 k F))
  have hbot : L ≠ ⊥ := by
    intro hb
    obtain ⟨f, h_step_29554, aux_sym_706, h1, -⟩ := hsep Q₁ Q₀ (by simpa using hQ₁)
    rw [hb, IntermediateField.mem_bot] at h_step_29554
    obtain ⟨c, rfl⟩ := h_step_29554
    have hc : c ≠ 0 := by
      rintro rfl
      exact aux_sym_706 (map_zero _)
    rw [hC k F Q₁ c hc] at h1
    omega
  by_contra htop
  obtain ⟨aux_sym_10160, hfin⟩ := hSub k F L hbot
  have := aux_sym_10160
  have := hfin
  obtain ⟨S, hS, -⟩ := hH k L F
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset S
  obtain ⟨T, hT, hsum⟩ := hSR k L F (Q.aux_sym_277 L)
  have h_step_49029 : Q ∈ T := (hT Q).1 rfl
  have h_step_5122 : Q.aux_sym_5212 L = 1 := hS Q hQ
  have hrank : 2 ≤ Module.finrank L F := by
    have h1 : 0 < Module.finrank L F := Module.finrank_pos
    have h2 : Module.finrank L F ≠ 1 := fun h =>
      htop (IntermediateField.finrank_eq_one_iff_eq_top.mp h)
    omega
  obtain ⟨Q₂, h_step_24580, aux_sym_8036⟩ : ∃ Q₂ ∈ T, Q₂ ≠ Q := by
    by_contra h
    push Not at h
    have aux_sym_9572 : T = {Q} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h_step_49029, h⟩
    rw [aux_sym_9572, Finset.sum_singleton, h_step_5122] at hsum
    omega
  obtain ⟨f, h_step_29554, aux_sym_706, h1, h2⟩ := hsep Q Q₂ aux_sym_8036.symm
  have h_step_14599 : (⟨f, h_step_29554⟩ : L) ≠ 0 := fun h => aux_sym_706 (congrArg Subtype.val h)
  have r1 := h_step_16706 k L F Q ⟨f, h_step_29554⟩ h_step_14599
  have r2 := h_step_16706 k L F Q₂ ⟨f, h_step_29554⟩ h_step_14599
  rw [(hT Q₂).2 h_step_24580] at r2
  have aux_sym_5060 : algebraMap L F ⟨f, h_step_29554⟩ = f := rfl
  rw [aux_sym_5060] at r1 r2
  rw [h_step_5122] at r1
  push_cast at r1
  have hr0 : (0 : ℤ) ≤ (Q₂.aux_sym_5212 L : ℤ) := Int.natCast_nonneg _
  nlinarith

end aux_sym_5167.AuxNs6291
