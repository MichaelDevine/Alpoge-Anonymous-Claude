module
public import Proofs.ArtinGalois.MatrixLinearNs1396DiscrFinrankStruct

@[expose] public section

namespace Arithmetic2.CurveReduction.MatrixLinearNs1396

open NumberField Module
open scoped nonZeroDivisors

theorem WittSubspaceNs750.tensor_liouville_le_lem_6 {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E]
    [Module K E] (N : WittSubspaceNs750 K E) (w : InfinitePlace K) (s : E) : 0 ≤ N.toFun w s := by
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

theorem discr_le_lem_8 (K : Type*) [Field K] [NumberField K] :
    (1 : ℝ) ≤ ((discr K).natAbs : ℝ) := by
  have : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  exact_mod_cast this

theorem witt_subspace_prop_lem_364 (hP : DiscrFinrankStruct) (hR : InfPlaceFinrankSumStruct2)
    (hW : IsFinrankSumLePred4) (hA : IsFinrankSumLePred2)
    (hS : ArtinGaloisStruct458) (hC : IsSumExistsPred134) : IsDiscrFinrankExistsPred := by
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

theorem FinrankStruct62 (h_mem_hyp_4110 : InfPlaceIdealNormIdealStruct) (h_step_hyp_33862 : IsDiscrFinrankExistsPred) (hCD : SubmoduleStruct10)
    (h_mem_hyp_4116 : LinIndepSubmoduleNormStruct) (h_step_hyp_47430 : IsIdealNormIdealSubmoduleIffPred2) (h_step_hyp_47076 : IsIdealNormIdealSubmoduleIffPred) (h_le_hyp_4876 : SubmoduleStruct76)
    (h_eq_hyp_9128 : InfPlaceSubmoduleStruct) (h_log_hyp_276 : ArtinGaloisNs2164) (h_step_hyp_40508 : SubmoduleStruct12) (h_step_hyp_26126 : SubmoduleStruct16)
    (hCS : IsArtinGaloisExistsPred160) (m : ℕ) : ∀ d : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K = d → ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E], finrank K E = m →
      ∀ (N : WittSubspaceNs750 K E) (M : Submodule (𝓞 K) E), M.FG →
      Submodule.span K (M : Set E) = ⊤ →
      ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι K E) (lam : ι → ℝ) (N₀ : ℕ) (C : ℝ),
        ArtinGaloisNs2306 N M b lam N₀ C ∧ 1 ≤ C ∧
        (N₀ : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c ∧ C ≤ c * ((discr K).natAbs : ℝ) ^ c := by
  obtain ⟨h_eq_hyp_3782, h_mem_hyp_1262⟩ := h_step_hyp_33862
  induction m with
  | zero =>
    intro d
    refine ⟨1, fun K _ _ _ E _ _ _ _ _ hE N M _ _ => ?_⟩
    have hD := discr_le_lem_8 K
    refine ⟨Fin 0, inferInstance, Module.finBasisOfFinrankEq K E hE, fun _ => 1, 1, 1,
      ⟨fun a => a.elim0, fun a => a.elim0, le_rfl, fun _ _ a => a.elim0, fun a => a.elim0,
        fun a => a.elim0⟩, le_rfl, ?_, ?_⟩ <;> simpa using hD
  | succ m ih =>
    intro d
    obtain ⟨c', hc'⟩ := ih d
    obtain ⟨c, hc⟩ := hCS d m (h_eq_hyp_3782 d) c'
    refine ⟨c, fun K _ _ hd E _ _ _ _ _ hE N M hFG h_mem_hyp_2074 => ?_⟩
    have hD := discr_le_lem_8 K
    set D : ℝ := ((discr K).natAbs : ℝ) with h_step_hyp_8568
    have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; omega)
    obtain ⟨f, hfM, core_arithmetic_eq_zero_lem_46, lam, val_fld_4140, h_val_hyp_300, artin_galois_exists_of_submodule_matrix_lem⟩ := h_mem_hyp_4116 hCD K E N M hFG h_mem_hyp_2074 hnt
    obtain ⟨I, I₁, h_step_hyp_14648, hI₁, hnorm, hint⟩ := h_step_hyp_47430 hCD K E M f hFG hfM core_arithmetic_eq_zero_lem_46
    obtain ⟨h_step_hyp_15496, h_step_hyp_48842⟩ := h_step_hyp_47076 h_mem_hyp_4110 K E N M f lam I I₁ core_arithmetic_eq_zero_lem_46 val_fld_4140 h_step_hyp_14648 hnorm h_val_hyp_300 artin_galois_exists_of_submodule_matrix_lem
    obtain ⟨N', polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := h_le_hyp_4876 K E N f
    have h_exp_le_hyp_114 : finrank K (E ⧸ Submodule.span K {f}) = m := by
      have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K {f})
      rw [finrank_span_singleton core_arithmetic_eq_zero_lem_46, hE] at h1
      omega
    have h_step_hyp_16470 : (submoduleSubmoduleDef_8 M f).FG := hFG.map _
    have h_eq_hyp_4730 :
        Submodule.span K (submoduleSubmoduleDef_8 M f : Set (E ⧸ Submodule.span K {f})) = ⊤ := by
      have hcoe : (submoduleSubmoduleDef_8 M f : Set (E ⧸ Submodule.span K {f})) =
          (Submodule.span K {f}).mkQ '' (M : Set E) := by
        simp [submoduleSubmoduleDef_8]
      rw [hcoe, Submodule.span_image, h_mem_hyp_2074, Submodule.map_top, Submodule.range_mkQ]
    obtain ⟨ι, hι, b', h_step_hyp_60558, I', C', h_deg_eq_hyp, h_le_hyp_4982, h_le_hyp_274, h_step_hyp_22908⟩ :=
      hc' K hd (E ⧸ Submodule.span K {f}) h_exp_le_hyp_114 N' (submoduleSubmoduleDef_8 M f) h_step_hyp_16470 h_eq_hyp_4730
    obtain ⟨h_step_hyp_26692, h_norm_lt_hyp_6, h_step_hyp_21976, hint', h_step_hyp_24986, h_step_hyp_804⟩ := h_deg_eq_hyp
    obtain ⟨κ, h_le_hyp_2576, h_le_hyp_3310, h_step_hyp_32752, h_le_hyp_7178, -⟩ := h_mem_hyp_1262 K
    rw [hd] at h_le_hyp_3310 h_le_hyp_7178
    have hcard : Fintype.card ι = m := by
      rw [← h_exp_le_hyp_114, Module.finrank_eq_card_basis b']
    obtain ⟨b, polynomial_rings_eq_lem_496, h_step_hyp_51390, h_step_hyp_49306, h_step_hyp_60170⟩ := h_log_hyp_276 K E N M f κ N' b' h_step_hyp_32752 hfM core_arithmetic_eq_zero_lem_46 norm_le_lem_540 h_step_hyp_26692
    set Q : ℕ := ⌈8 * κ⌉₊ ^ d with hQ
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ a, lam ≤ 8 * Q * C' * h_step_hyp_60558 a := by
      intro a
      have h_step_hyp_40234 : b (some a) ∈ M := h_step_hyp_49306 _
      have hsn : b (some a) ∉ Submodule.span K {f} := by
        intro hmem
        have : (Submodule.span K {f}).mkQ (b (some a)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hmem
        rw [h_step_hyp_51390 a] at this
        exact b'.ne_zero a this
      choose t ht using fun w => norm_le_lem_540 w (b (some a))
      obtain ⟨w, hw⟩ := h_eq_hyp_9128 K E N M Q f lam h_le_hyp_7178 hfM h_val_hyp_300 artin_galois_exists_of_submodule_matrix_lem (b (some a)) h_step_hyp_40234 hsn t
      have ht := ht w
      rw [h_step_hyp_51390 a] at ht
      have mvpoly_poly_ideal_exists_lem_42 := (h_step_hyp_24986 a w).2
      have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      nlinarith
    have h_le_hyp_15100 : (0 : ℝ) ≤ C' := by linarith
    have h_le_hyp_5262 : (0 : ℝ) ≤ κ := by linarith
    set C'' : ℝ := (2 + 8 * (Q : ℝ) * κ) * C' with hC''
    have h_le_hyp_1762 : 1 ≤ C'' := by
      have : (0 : ℝ) ≤ 8 * (Q : ℝ) * κ := by positivity
      nlinarith
    have hlift : ∀ a w, N.toFun w (b (some a)) ≤ C'' * h_step_hyp_60558 a := by
      intro a w
      have h1 := h_step_hyp_60170 a w
      have h2 := (h_step_hyp_24986 a w).2
      have h3 := h_val_hyp_300 w
      have h4 := polynomial_rings_le_of_mvpoly_poly_lem_152 a
      have hla := h_norm_lt_hyp_6 a
      calc N.toFun w (b (some a)) ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f := h1
        _ ≤ 2 * (C' * h_step_hyp_60558 a) + κ * lam := by gcongr
        _ ≤ 2 * (C' * h_step_hyp_60558 a) + κ * (8 * Q * C' * h_step_hyp_60558 a) := by gcongr
        _ = C'' * h_step_hyp_60558 a := by rw [hC'']; ring
    set δ : ℝ := 2 ^ d * D with hδ
    have hδ1 : 1 ≤ δ := by
      have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    rw [hd] at h_step_hyp_15496 h_step_hyp_48842
    subst polynomial_rings_eq_lem_496
    have h_sum_hyp_218 := h_step_hyp_40508 K E N b N' b' h_step_hyp_60558 lam δ C' C'' polynomial_rings_eq_lem_774 h_step_hyp_51390 h_norm_lt_hyp_6 val_fld_4140 h_le_hyp_15100 (by linarith)
      h_step_hyp_804 h_step_hyp_48842 hlift
    have h_eq_hyp_138 := h_step_hyp_26126 K E M b b' I₁ I' h_step_hyp_49306 h_step_hyp_51390 (fun a ha => hint a ((h_step_hyp_14648 a).2 ha)) hint'
    rw [hcard] at h_sum_hyp_218
    set C : ℝ := δ * (1 + (m : ℝ) * C' * C'') with h_step_hyp_33144
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h_le_hyp_10128 : δ ≤ C := by
      have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
      nlinarith
    have val_fld_5610 : 1 ≤ C := le_trans hδ1 h_le_hyp_10128
    have h_step_hyp_25762 : ∀ a : ι, C' * C'' ≤ C := by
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
    have h_step_hyp_39392 : ∀ a : ι, C' ≤ C := fun a => by nlinarith [h_step_hyp_25762 a]
    have h_step_hyp_58638 : ∀ a : ι, C'' ≤ C := fun a => by nlinarith [h_step_hyp_25762 a]
    have hN := N.tensor_liouville_le_lem_6
    refine ⟨Option ι, inferInstance, b, fun o => o.elim lam h_step_hyp_60558, I₁ * I', C,
      ⟨h_step_hyp_49306, ?_, ?_, ?_, ?_, ?_⟩, val_fld_5610, ?_, ?_⟩
    · rintro (_ | a)
      · exact val_fld_4140
      · exact h_norm_lt_hyp_6 a
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · exact h_eq_hyp_138
    · rintro (_ | a) w
      · refine ⟨?_, ?_⟩
        · change lam / C ≤ N.toFun w (b none)
          rw [div_le_iff₀ (by linarith)]
          have h1 := h_step_hyp_48842 w
          have h2 : δ * N.toFun w (b none) ≤ C * N.toFun w (b none) :=
            mul_le_mul_of_nonneg_right h_le_hyp_10128 (hN _ _)
          linarith
        · change N.toFun w (b none) ≤ C * lam
          have h1 := h_val_hyp_300 w
          have h2 : lam ≤ C * lam := le_mul_of_one_le_left val_fld_4140.le val_fld_5610
          linarith
      · refine ⟨?_, ?_⟩
        · change h_step_hyp_60558 a / C ≤ N.toFun w (b (some a))
          have h1 := (h_step_hyp_24986 a w).1
          have h2 := polynomial_rings_eq_lem_774 w (b (some a))
          rw [h_step_hyp_51390 a] at h2
          have h3 : h_step_hyp_60558 a / C ≤ h_step_hyp_60558 a / C' :=
            div_le_div_of_nonneg_left (h_norm_lt_hyp_6 a).le (by linarith) (h_step_hyp_39392 a)
          linarith
        · change N.toFun w (b (some a)) ≤ C * h_step_hyp_60558 a
          exact le_trans (hlift a w) (mul_le_mul_of_nonneg_right (h_step_hyp_58638 a) (h_norm_lt_hyp_6 a).le)
    · rintro (_ | a) w s
      · exact (h_sum_hyp_218 w s).1
      · change w (b.repr s (some a)) ≤ C * N.toFun w s / h_step_hyp_60558 a
        have h1 := (h_sum_hyp_218 w s).2 a
        have h2 : C' * N.toFun w s / h_step_hyp_60558 a ≤ C * N.toFun w s / h_step_hyp_60558 a :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h_step_hyp_39392 a) (hN w s)) (h_norm_lt_hyp_6 a).le
        linarith
    · have h := (hc ((discr K).natAbs) (Int.natAbs_pos.mpr (discr_ne_zero K)) κ C' h_le_hyp_2576 h_le_hyp_3310 h_le_hyp_4982
        h_step_hyp_22908).2
      have h_le_hyp_10104 : (0 : ℝ) ≤ I₁ := Nat.cast_nonneg _
      have h_le_hyp_778 : (0 : ℝ) ≤ I' := Nat.cast_nonneg _
      rw [Nat.cast_mul]
      exact le_trans (mul_le_mul h_step_hyp_15496 h_le_hyp_274 h_le_hyp_778 (by positivity)) h
    · have h := (hc ((discr K).natAbs) (Int.natAbs_pos.mpr (discr_ne_zero K)) κ C' h_le_hyp_2576 h_le_hyp_3310 h_le_hyp_4982
        h_step_hyp_22908).1
      exact h

theorem witt_subspace_prop_lem_254 (h_mem_hyp_4110 : InfPlaceIdealNormIdealStruct) (h_step_hyp_33862 : IsDiscrFinrankExistsPred) (hCD : SubmoduleStruct10)
    (h_mem_hyp_4116 : LinIndepSubmoduleNormStruct) (h_step_hyp_47430 : IsIdealNormIdealSubmoduleIffPred2) (h_step_hyp_47076 : IsIdealNormIdealSubmoduleIffPred) (h_le_hyp_4876 : SubmoduleStruct76)
    (h_eq_hyp_9128 : InfPlaceSubmoduleStruct) (h_log_hyp_276 : ArtinGaloisNs2164) (h_step_hyp_40508 : SubmoduleStruct12) (h_step_hyp_26126 : SubmoduleStruct16)
    (hCS : IsArtinGaloisExistsPred160) : WittSubspaceNs172 := by
  have polynomial_rings_eq_lem_148 := FinrankStruct62 h_mem_hyp_4110 h_step_hyp_33862 hCD h_mem_hyp_4116 h_step_hyp_47430 h_step_hyp_47076 h_le_hyp_4876 h_eq_hyp_9128 h_log_hyp_276 h_step_hyp_40508 h_step_hyp_26126 hCS
  choose c hc using polynomial_rings_eq_lem_148
  refine ⟨fun m d => c m d ^ 2 + 2 * c m d, fun K _ _ E _ _ _ _ _ N M hFG h_mem_hyp_2074 => ?_⟩
  have hD := discr_le_lem_8 K
  obtain ⟨ι, hι, b, lam, N₀, C, h_step_hyp_26672, val_fld_5610, hN₀, hC⟩ :=
    hc (finrank K E) (finrank ℚ K) K rfl E rfl N M hFG h_mem_hyp_2074
  obtain ⟨h_step_hyp_49306, val_fld_4140, h_le_hyp_13734, hint, supp_coeff_le_of_mvpoly_poly_lem_80, h_sum_hyp_218⟩ := h_step_hyp_26672
  have hcard : Fintype.card ι = finrank K E := (Module.finrank_eq_card_basis b).symm
  let e : ι ≃ Fin (finrank K E) := Fintype.equivFinOfCardEq hcard
  set c₀ := c (finrank K E) (finrank ℚ K)
  have h_eq_hyp_6070 : (c₀ : ℝ) * ((discr K).natAbs : ℝ) ^ c₀ ≤
      ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) := by
    have h1 : (c₀ : ℝ) ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by
      have : c₀ ≤ c₀ ^ 2 + 2 * c₀ := by nlinarith
      exact_mod_cast this
    have h2 : ((discr K).natAbs : ℝ) ^ c₀ ≤ ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) :=
      pow_le_pow_right₀ hD (by nlinarith)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  refine ⟨b.reindex e, fun a => C * lam (e.symm a), N₀, C ^ 2, fun a => ?_, fun a => ?_,
    by omega, fun s hs a => ?_, fun a w => ?_, fun a w s => ?_, le_trans hN₀ h_eq_hyp_6070, ?_⟩
  · rw [Basis.reindex_apply]; exact h_step_hyp_49306 _
  · exact mul_pos (by linarith) (val_fld_4140 _)
  · rw [Basis.repr_reindex_apply]; exact hint s hs _
  · rw [Basis.reindex_apply]; exact (supp_coeff_le_of_mvpoly_poly_lem_80 _ w).2
  · rw [Basis.repr_reindex_apply]
    have h := h_sum_hyp_218 (e.symm a) w s
    have hl := val_fld_4140 (e.symm a)
    rw [le_div_iff₀ hl] at h
    have val_fld_5594 : (0 : ℝ) ≤ C := by linarith
    calc w (b.repr s (e.symm a)) * (C * lam (e.symm a))
        = C * (w (b.repr s (e.symm a)) * lam (e.symm a)) := by ring
      _ ≤ C * (C * N.toFun w s) := mul_le_mul_of_nonneg_left h val_fld_5594
      _ = C ^ 2 * N.toFun w s := by ring
  · have val_fld_5594 : (0 : ℝ) ≤ C := by linarith
    have h1 : C ^ 2 ≤ ((c₀ : ℝ) *     ((discr K).natAbs : ℝ) ^ c₀) ^ 2 := pow_le_pow_left₀ val_fld_5594 hC 2
    have h2 : ((c₀ : ℝ) * ((discr     K).natAbs : ℝ) ^ c₀) ^ 2 ≤
        ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ)   * ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) := by
      rw [mul_pow, ← pow_mul]
      have h3 : ((c₀ : ℝ)) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by push_cast; nlinarith
      have h4 : ((discr K).natAbs     : ℝ) ^ (c₀ * 2) ≤ ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) :=
        pow_le_pow_right₀ hD (by nlinarith)
      exact mul_le_mul h3 h4 (by positivity) (by positivity)
    exact le_trans h1 h2

end Arithmetic2.CurveReduction.MatrixLinearNs1396
