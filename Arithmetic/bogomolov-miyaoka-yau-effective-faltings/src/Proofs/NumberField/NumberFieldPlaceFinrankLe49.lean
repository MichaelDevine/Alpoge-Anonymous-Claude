module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace51

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.AuxNs3460

open NumberField Module
open scoped nonZeroDivisors

theorem AuxNs4416.aux_sym_189 {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E]
    [Module K E] (N : AuxNs4416 K E) (w : InfinitePlace K) (s : E) : 0 ≤ N.toFun w s := by
  have h0 : N.toFun w 0 = 0 := by
    have := N.smul w 0 0
    simpa using this
  have hneg : N.toFun w (-s) = N.toFun w s := by
    have h1 : w (-1 : K) = 1 := by rw [← InfinitePlace.norm_embedding_eq]; simp
    have := N.smul w (-1) s
    rw [h1, one_mul, neg_one_smul] at this
    exact this
  have := N.add_le w s (-s)
  rw [add_neg_cancel, h0, hneg] at this
  linarith

theorem le_of_number_field_lem_78 (K : Type*) [Field K] [NumberField K] :
    (1 : ℝ) ≤ ((discr K).natAbs : ℝ) := by
  have : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  exact_mod_cast this

theorem aux_lem_12583 (hP : intermediateFieldNumberFieldFinrankDef_7) (hR : intermediateFieldNumberFieldPlaceDef_8)
    (hW : intermediateFieldNumberFieldFinrankDef_25) (hA : intermediateFieldNumberFieldFinrankDef_24)
    (hS : numberFieldDef_161) (hC : finsetSumDef_148) : numberFieldFinrankDef_17 := by
  choose c hc using hC
  refine ⟨c, fun K _ _ => ?_⟩
  obtain ⟨θ, hθ, hH⟩ := hP K
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hW' := hW hR K θ _ hθ hH
  refine ⟨1 + ∑ i ∈ Finset.range (finrank ℚ K),
    ((2 : ℝ) ^ (finrank ℚ K + 1) * ((discr K).natAbs : ℝ)) ^ i, ?_, ?_, hW',
    hA hR K θ _ hθ hH, hS K _ hW'⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (finrank ℚ K),
        ((2 : ℝ) ^ (finrank ℚ K + 1) * ((discr K).natAbs : ℝ)) ^ i :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  · exact hc (finrank ℚ K) _ hD

theorem number_field_finrank_le_lem_11 (h_step_52766 : auxDef_138) (h_step_29834 : numberFieldFinrankDef_17) (hCD : numberFieldSubmoduleDef_2)
    (h_step_52900 : submoduleDef_107) (h_step_41930 : numberFieldSubmoduleDef_3) (h_step_41594 : numberFieldFinrankSubmoduleDef_2) (h_step_17581 : numberFieldSubmoduleDef_7)
    (h_step_52295 : numberFieldPlaceSubmoduleDef) (h_step_27821 : AuxNs4703) (h_step_35767 : numberFieldSubmoduleCardDef) (h_step_23094 : numberFieldSubmoduleOptionDef)
    (hCS : auxDef_4588) (m : ℕ) : ∀ d : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K = d → ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E], finrank K E = m →
      ∀ (N : AuxNs4416 K E) (M : Submodule (𝓞 K) E), M.FG →
      Submodule.span K (M : Set E) = ⊤ →
      ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι K E) (lam : ι → ℝ) (N₀ : ℕ) (C : ℝ),
        AuxStruct253 N M b lam N₀ C ∧ 1 ≤ C ∧
        (N₀ : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c ∧ C ≤ c * ((discr K).natAbs : ℝ) ^ c := by
  obtain ⟨h_step_21435, h_step_15435⟩ := h_step_29834
  induction m with
  | zero =>
    intro d
    refine ⟨1, fun K _ _ _ E _ _ _ _ _ hE N M _ _ => ?_⟩
    have hD := le_of_number_field_lem_78 K
    refine ⟨Fin 0, inferInstance, Module.finBasisOfFinrankEq K E hE, fun _ => 1, 1, 1,
      ⟨fun a => a.elim0, fun a => a.elim0, le_rfl, fun _ _ a => a.elim0, fun a => a.elim0,
        fun a => a.elim0⟩, le_rfl, ?_, ?_⟩ <;> simpa using hD
  | succ m ih =>
    intro d
    obtain ⟨c', hc'⟩ := ih d
    obtain ⟨c, hc⟩ := hCS d m (h_step_21435 d) c'
    refine ⟨c, fun K _ _ hd E _ _ _ _ _ hE N M hFG h_step_26873 => ?_⟩
    have hD := le_of_number_field_lem_78 K
    set D : ℝ := ((discr K).natAbs : ℝ) with h_step_7547
    have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; omega)
    obtain ⟨f, hfM, aux_sym_706, lam, aux_sym_6910, h_step_48416, aux_sym_2099⟩ := h_step_52900 hCD K E N M hFG h_step_26873 hnt
    obtain ⟨I, I₁, h_step_12905, hI₁, hnorm, hint⟩ := h_step_41930 hCD K E M f hFG hfM aux_sym_706
    obtain ⟨h_step_13677, h_step_43223⟩ := h_step_41594 h_step_52766 K E N M f lam I I₁ aux_sym_706 aux_sym_6910 h_step_12905 hnorm h_step_48416 aux_sym_2099
    obtain ⟨N', aux_sym_1386, aux_sym_5010⟩ := h_step_17581 K E N f
    have h_step_42058 : finrank K (E ⧸ Submodule.span K {f}) = m := by
      have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K {f})
      rw [finrank_span_singleton aux_sym_706, hE] at h1
      omega
    have h_step_14507 : (submoduleDef_65 M f).FG := hFG.map _
    have h_step_27437 :
        Submodule.span K (submoduleDef_65 M f : Set (E ⧸ Submodule.span K {f})) = ⊤ := by
      have hcoe : (submoduleDef_65 M f : Set (E ⧸ Submodule.span K {f})) =
          (Submodule.span K {f}).mkQ '' (M : Set E) := by
        simp [submoduleDef_65]
      rw [hcoe, Submodule.span_image, h_step_26873, Submodule.map_top, Submodule.range_mkQ]
    obtain ⟨ι, hι, b', h_step_53604, I', C', h_step_30032, h_step_17917, h_step_985, h_step_20286⟩ :=
      hc' K hd (E ⧸ Submodule.span K {f}) h_step_42058 N' (submoduleDef_65 M f) h_step_14507 h_step_27437
    obtain ⟨h_step_23617, h_step_4369, h_step_19429, hint', h_step_22125, h_step_665⟩ := h_step_30032
    obtain ⟨κ, h_step_9480, h_step_12081, h_step_28865, h_step_25723, -⟩ := h_step_15435 K
    rw [hd] at h_step_12081 h_step_25723
    have hcard : Fintype.card ι = m := by
      rw [← h_step_42058, Module.finrank_eq_card_basis b']
    obtain ⟨b, aux_sym_989, h_step_45519, h_step_43635, h_step_53266⟩ := h_step_27821 K E N M f κ N' b' h_step_28865 hfM aux_sym_706 aux_sym_5010 h_step_23617
    set Q : ℕ := ⌈8 * κ⌉₊ ^ d with hQ
    have aux_sym_8976 : ∀ a, lam ≤ 8 * Q * C' * h_step_53604 a := by
      intro a
      have h_step_35520 : b (some a) ∈ M := h_step_43635 _
      have hsn : b (some a) ∉ Submodule.span K {f} := by
        intro hmem
        have : (Submodule.span K {f}).mkQ (b (some a)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hmem
        rw [h_step_45519 a] at this
        exact b'.ne_zero a this
      choose t ht using fun w => aux_sym_5010 w (b (some a))
      obtain ⟨w, hw⟩ := h_step_52295 K E N M Q f lam h_step_25723 hfM h_step_48416 aux_sym_2099 (b (some a)) h_step_35520 hsn t
      have ht := ht w
      rw [h_step_45519 a] at ht
      have aux_sym_10764 := (h_step_22125 a w).2
      have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      nlinarith
    have h_step_54855 : (0 : ℝ) ≤ C' := by linarith
    have h_step_18868 : (0 : ℝ) ≤ κ := by linarith
    set C'' : ℝ := (2 + 8 * (Q : ℝ) * κ) * C' with hC''
    have h_step_6616 : 1 ≤ C'' := by
      have : (0 : ℝ) ≤ 8 * (Q : ℝ) * κ := by positivity
      nlinarith
    have hlift : ∀ a w, N.toFun w (b (some a)) ≤ C'' * h_step_53604 a := by
      intro a w
      have h1 := h_step_53266 a w
      have h2 := (h_step_22125 a w).2
      have h3 := h_step_48416 w
      have h4 := aux_sym_8976 a
      have hla := h_step_4369 a
      calc N.toFun w (b (some a)) ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f := h1
        _ ≤ 2 * (C' * h_step_53604 a) + κ * lam := by gcongr
        _ ≤ 2 * (C' * h_step_53604 a) + κ * (8 * Q * C' * h_step_53604 a) := by gcongr
        _ = C'' * h_step_53604 a := by rw [hC'']; ring
    set δ : ℝ := 2 ^ d * D with hδ
    have hδ1 : 1 ≤ δ := by
      have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    rw [hd] at h_step_13677 h_step_43223
    subst aux_sym_989
    have h_step_35907 := h_step_35767 K E N b N' b' h_step_53604 lam δ C' C'' aux_sym_1386 h_step_45519 h_step_4369 aux_sym_6910 h_step_54855 (by linarith)
      h_step_665 h_step_43223 hlift
    have h_step_893 := h_step_23094 K E M b b' I₁ I' h_step_43635 h_step_45519 (fun a ha => hint a ((h_step_12905 a).2 ha)) hint'
    rw [hcard] at h_step_35907
    set C : ℝ := δ * (1 + (m : ℝ) * C' * C'') with h_step_29206
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h_step_36035 : δ ≤ C := by
      have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
      nlinarith
    have aux_sym_9197 : 1 ≤ C := le_trans hδ1 h_step_36035
    have h_step_22777 : ∀ a : ι, C' * C'' ≤ C := by
      intro a
      have hm1 : (1 : ℝ) ≤ m := by
        have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
        rw [hcard] at this
        exact_mod_cast this
      have h1 : C' * C'' ≤ (m : ℝ) * C' * C'' := by
        have : 0 ≤ C' * C'' := by positivity
        nlinarith
      have h2 : (m : ℝ) * C' * C'' ≤ C := by
        have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
        nlinarith
      linarith
    have h_step_34807 : ∀ a : ι, C' ≤ C := fun a => by nlinarith [h_step_22777 a]
    have h_step_51910 : ∀ a : ι, C'' ≤ C := fun a => by nlinarith [h_step_22777 a]
    have hN := N.aux_sym_189
    refine ⟨Option ι, inferInstance, b, fun o => o.elim lam h_step_53604, I₁ * I', C,
      ⟨h_step_43635, ?_, ?_, ?_, ?_, ?_⟩, aux_sym_9197, ?_, ?_⟩
    · rintro (_ | a)
      · exact aux_sym_6910
      · exact h_step_4369 a
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · exact h_step_893
    · rintro (_ | a) w
      · refine ⟨?_, ?_⟩
        · change lam / C ≤ N.toFun w (b none)
          rw [div_le_iff₀ (by linarith)]
          have h1 := h_step_43223 w
          have h2 : δ * N.toFun w (b none) ≤ C * N.toFun w (b none) :=
            mul_le_mul_of_nonneg_right h_step_36035 (hN _ _)
          linarith
        · change N.toFun w (b none) ≤ C * lam
          have h1 := h_step_48416 w
          have h2 : lam ≤ C * lam := le_mul_of_one_le_left aux_sym_6910.le aux_sym_9197
          linarith
      · refine ⟨?_, ?_⟩
        · change h_step_53604 a / C ≤ N.toFun w (b (some a))
          have h1 := (h_step_22125 a w).1
          have h2 := aux_sym_1386 w (b (some a))
          rw [h_step_45519 a] at h2
          have h3 : h_step_53604 a / C ≤ h_step_53604 a / C' :=
            div_le_div_of_nonneg_left (h_step_4369 a).le (by linarith) (h_step_34807 a)
          linarith
        · change N.toFun w (b (some a)) ≤ C * h_step_53604 a
          exact le_trans (hlift a w) (mul_le_mul_of_nonneg_right (h_step_51910 a) (h_step_4369 a).le)
    · rintro (_ | a) w s
      · exact (h_step_35907 w s).1
      · change w (b.repr s (some a)) ≤ C * N.toFun w s / h_step_53604 a
        have h1 := (h_step_35907 w s).2 a
        have h2 : C' * N.toFun w s / h_step_53604 a ≤ C * N.toFun w s / h_step_53604 a :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h_step_34807 a) (hN w s)) (h_step_4369 a).le
        linarith
    · have h := (hc ((discr K).natAbs) (Int.natAbs_pos.mpr (discr_ne_zero K)) κ C' h_step_9480 h_step_12081 h_step_17917
        h_step_20286).2
      have h_step_35958 : (0 : ℝ) ≤ I₁ := Nat.cast_nonneg _
      have h_step_2860 : (0 : ℝ) ≤ I' := Nat.cast_nonneg _
      rw [Nat.cast_mul]
      exact le_trans (mul_le_mul h_step_13677 h_step_985 h_step_2860 (by positivity)) h
    · have h := (hc ((discr K).natAbs) (Int.natAbs_pos.mpr (discr_ne_zero K)) κ C' h_step_9480 h_step_12081 h_step_17917
        h_step_20286).1
      exact h

theorem aux_lem_8785 (h_step_52766 : auxDef_138) (h_step_29834 : numberFieldFinrankDef_17) (hCD : numberFieldSubmoduleDef_2)
    (h_step_52900 : submoduleDef_107) (h_step_41930 : numberFieldSubmoduleDef_3) (h_step_41594 : numberFieldFinrankSubmoduleDef_2) (h_step_17581 : numberFieldSubmoduleDef_7)
    (h_step_52295 : numberFieldPlaceSubmoduleDef) (h_step_27821 : AuxNs4703) (h_step_35767 : numberFieldSubmoduleCardDef) (h_step_23094 : numberFieldSubmoduleOptionDef)
    (hCS : auxDef_4588) : AuxNs1148 := by
  have aux_sym_446 := number_field_finrank_le_lem_11 h_step_52766 h_step_29834 hCD h_step_52900 h_step_41930 h_step_41594 h_step_17581 h_step_52295 h_step_27821 h_step_35767 h_step_23094 hCS
  choose c hc using aux_sym_446
  refine ⟨fun m d => c m d ^ 2 + 2 * c m d, fun K _ _ E _ _ _ _ _ N M hFG h_step_26873 => ?_⟩
  have hD := le_of_number_field_lem_78 K
  obtain ⟨ι, hι, b, lam, N₀, C, h_step_23599, aux_sym_9197, hN₀, hC⟩ :=
    hc (finrank K E) (finrank ℚ K) K rfl E rfl N M hFG h_step_26873
  obtain ⟨h_step_43635, aux_sym_6910, h_step_49735, hint, aux_sym_7917, h_step_35907⟩ := h_step_23599
  have hcard : Fintype.card ι = finrank K E := (Module.finrank_eq_card_basis b).symm
  let e : ι ≃ Fin (finrank K E) := Fintype.equivFinOfCardEq hcard
  set c₀ := c (finrank K E) (finrank ℚ K)
  have h_step_34892 : (c₀ : ℝ) * ((discr K).natAbs : ℝ) ^ c₀ ≤
      ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) := by
    have h1 : (c₀ : ℝ) ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by
      have : c₀ ≤ c₀ ^ 2 + 2 * c₀ := by nlinarith
      exact_mod_cast this
    have h2 : ((discr K).natAbs : ℝ) ^ c₀ ≤ ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) :=
      pow_le_pow_right₀ hD (by nlinarith)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  refine ⟨b.reindex e, fun a => C * lam (e.symm a), N₀, C ^ 2, fun a => ?_, fun a => ?_,
    by omega, fun s hs a => ?_, fun a w => ?_, fun a w s => ?_, le_trans hN₀ h_step_34892, ?_⟩
  · rw [Basis.reindex_apply]; exact h_step_43635 _
  · exact mul_pos (by linarith) (aux_sym_6910 _)
  · rw [Basis.repr_reindex_apply]; exact hint s hs _
  · rw [Basis.reindex_apply]; exact (aux_sym_7917 _ w).2
  · rw [Basis.repr_reindex_apply]
    have h := h_step_35907 (e.symm a) w s
    have hl := aux_sym_6910 (e.symm a)
    rw [le_div_iff₀ hl] at h
    have aux_sym_9176 : (0 : ℝ) ≤ C := by linarith
    calc w (b.repr s (e.symm a)) * (C * lam (e.symm a))
        = C * (w (b.repr s (e.symm a)) * lam (e.symm a)) := by ring
      _ ≤ C * (C * N.toFun w s) := mul_le_mul_of_nonneg_left h aux_sym_9176
      _ = C ^ 2 * N.toFun w s := by ring
  · have aux_sym_9176 : (0 : ℝ) ≤ C := by linarith
    have h1 : C ^ 2 ≤ ((c₀ : ℝ) *     ((discr K).natAbs : ℝ) ^ c₀) ^ 2 := pow_le_pow_left₀ aux_sym_9176 hC 2
    have h2 : ((c₀ : ℝ) * ((discr     K).natAbs : ℝ) ^ c₀) ^ 2 ≤
        ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ)   * ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) := by
      rw [mul_pow, ← pow_mul]
      have h3 : ((c₀ : ℝ)) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by push_cast; nlinarith
      have h4 : ((discr K).natAbs     : ℝ) ^ (c₀ * 2) ≤ ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) :=
        pow_le_pow_right₀ hD (by nlinarith)
      exact mul_le_mul h3 h4 (by positivity) (by positivity)
    exact le_trans h1 h2

end aux_sym_5167.aux_sym_3096.AuxNs3460
