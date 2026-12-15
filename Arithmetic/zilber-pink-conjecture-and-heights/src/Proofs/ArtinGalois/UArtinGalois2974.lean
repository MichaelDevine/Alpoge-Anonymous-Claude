import Proofs.MatrixLinear.UIdealIdeal
import Proofs.ArtinGalois.CoreArithmeticNs1418Matrix10
import Proofs.MatrixLinear.CoreArithmeticNs1418Mono

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.U
open MatrixLinearNs2372 Matrix Complex MvPolynomial PolynomialRingsNs1114
variable {g M : ℕ}

theorem artin_galois_prop_lem_2974 (f : SchemesCurvesNs450) {𝒯} {𝔉 : ArtinGaloisNs1088 g → Prop} {c : ℝ} {b δ ω : ℕ} {C : ℕ → ℕ → ℕ} (hl : ConvexMeasureCellNs8 g M 𝒯) (hG : IsMatrixLinearExistsPred524 g M)
    (hA : IsMatrixLinearExistsPred248 g M) (hb : 16 ≤ b) (hM : M ≤ b) (hm : M ^ (2 * g) ≤ b) (h_step_hyp_26672 : ∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, 𝔉 (arithmeticAction γ.1 τ))
    (h_step_hyp_54000 : ∀ τ, 𝔉 τ → CombinatoricsGraphNs10 c τ) (hS : MatrixLinearNs1524 g c b) (hX : IsArtinGaloisExistsPred138 g M b) (hC : IsCardAbsExistsPred4 g M 𝔉 C)
    (hω : (absDef_436 3 b * (C (δ + 1) (16 * b * 1) + 1)) ^ 8 ≤ ω) : IsNcardAbsLePred38 ComplexAnalyticNs62 g M δ ω := by
  intro V hV
  have absDef_164 := f.val_fld_3482 g M 𝒯 hl
  have mvpoly_poly_submodule_exists_lem_6 := f.val_fld_952 g M 𝒯 hl hG
  have h_eq_hyp_4572 : PolynomialRingsNs2300 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (⊥ : Subfield ℂ) δ V := hV.imp fun 𝒢 h => ⟨fun P hP => ⟨(h.1 P hP).1, fun m => by
    obtain ⟨q, hq⟩ := (h.1 P hP).2 m
    exact hq ▸ SubfieldClass.ratCast_mem (⊥ : Subfield ℂ) q⟩, h.2⟩
  have hK : ArtinGaloisNs2422.ArtinGaloisNs1006 1 ⊥ := ⟨0, Fin.elim0, algebraicIndependent_empty_type, fun i => i.elim0, ⊥, inferInstance,
    IntermediateField.finrank_bot.le, (bot_le : (⊥ : Subfield ℂ) ≤ IntermediateField.toSubfield ⊥)⟩
  have prop_fld_1538 := hl.1
  have hz : 0 < 2 * M ^ 2 := by positivity
  have hζ : hasDerivDef_8 M ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := by exact_mod_cast prop_fld_1538.ne'
    rw [hasDerivDef_8, ex, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_two_pi_mul_I
    push_cast
    field_simp
  have hX' : ∀ d, ∀ p ∈ absDef_314 g, F.PolynomialRingsDegreesNs ⊥ d (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M p) → ∃ N ≤ b * d ^ b, IsMatrixLinearExistsPred94 M (matrixLinearDef_428 M p) N := fun d p hp hd => by
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hX d p hp hd
    exact ⟨n, h4, (((f.val_fld_5342 g _ 𝒯 hl).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩
  have hcard : Fintype.card (MatrixLinearNs1568 g M) = M ^ (2 * g) := by simp [two_mul]
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872, h_eq_hyp_2792⟩ := CoreArithmeticNs2614.coreArithmeticDef_6 hb hM hm
  have polynomial_rings_eq_lem_496 : 0 < b := by omega
  obtain ⟨d₀, n₀, a1, -, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := CoreArithmeticNs2614.core_arithmetic_le_lem_6802 (C := (artin_galois_exists_of_submodule_lem g M).index * C (δ + 1) (2 * (8 * 1 * b)) * b)
    (c := C (δ + 1) (16 * b * 1) + 1) polynomial_rings_eq_lem_496 one_pos one_pos hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * 1 * b) = 16 * b * 1 by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((sum_prop_of_witt_mvpoly_lem f.val_fld_3636 f.val_fld_4024 hl).trans u1) core_arithmetic_eq_lem_20322) (Nat.le_succ _)) wittMvpolyPolyDef_84 u4 h_lt_hyp_1872
  have hO := polynomial_rings_prop_lem_166 (δ := δ + 1) (n := 8 * 1 * b) f hl hA h_step_hyp_26672 h_step_hyp_54000 hS polynomial_rings_eq_lem_496 (by positivity) hC
  have h_step_hyp_51620 := ArtinGaloisNs2422.card_le_lem_94 f absDef_164 mvpoly_poly_submodule_exists_lem_6 hz hζ hK h_eq_hyp_4572 polynomial_rings_eq_lem_496 hX' hO a3 a1 polynomial_rings_le_lem_1128
  rw [hcard] at h_step_hyp_51620
  rw [pow_one, pow_one, mul_one (_ * _ ^ 5)] at polynomial_rings_le_lem_1056
  have polynomial_rings_exists_lem_148 := (polynomial_rings_le_lem_1056.trans (CoreArithmeticNs2614.combinatorics_graph_le_of_sum_lem_2 h_eq_hyp_2792 (Nat.succ_pos _))).trans hω
  have hfin : {W | OptimalWithin M V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := h_step_hyp_51620 s fun W hW => h1 hW
    omega
  refine ⟨hfin, ?_, fun W hW j => ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact ((h_step_hyp_51620 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans polynomial_rings_exists_lem_148
  · obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := (ArtinGaloisNs2422.mvpoly_poly_card_exists_lem_22 f absDef_164 mvpoly_poly_submodule_exists_lem_6 hz hζ hK h_eq_hyp_4572 polynomial_rings_eq_lem_496 hX' hO a3 hW rfl).1 j
    rw [hcard] at p2
    exact ⟨_, P, Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ (h_step_hyp_51620 {W} fun W' h => Finset.mem_singleton.1 h ▸ hW)).trans polynomial_rings_exists_lem_148),
      p1, ⟨p2.1, fun _ => trivial⟩, core_arithmetic_ne_zero_lem_70⟩

theorem abelian_heights_exists_lem_2 (f : SchemesCurvesNs450) {C : ℕ → ℕ} (hl : ConvexMeasureSitesNs g M) (h : ∀ δ, IsNcardAbsLePred38 Set.univ g M δ (C δ)) : OptimalBound g M fun δ => C δ ^ 2 := by
  intro Γ hΓ V hV δ h_eq_hyp_4572
  classical
  obtain ⟨hl, hG⟩ := hl
  obtain ⟨hfin, hn, hd⟩ := h δ V h_eq_hyp_4572
  have absDef_164 := f.val_fld_3482 g M _ hl
  obtain ⟨-, -, hidx, -, polynomial_rings_eq_lem_148, hinv, -, -⟩ := f.val_fld_3636 g M _ hl
  have hq := fun W' => CoreArithmeticNs388.core_arithmetic_exists_lem_146 (a := fun (γ : IsMultiplicativeSpectrumPoint g) τ => arithmeticAction γ.1 τ) (W' := W') (f.val_fld_5100 g M _ hl Γ hΓ) f.val_fld_2810
    (f.val_fld_4112 _ _ _ _ _ absDef_164).1
    (fun τ hτ => ⟨polynomial_rings_mem_lem_82 f.val_fld_4024 τ, fun γ _ => ⟨polynomial_rings_mem_lem_578 f.val_fld_4024 γ hτ, fun δ _ => polynomial_rings_eq_lem_878 f.val_fld_4024 δ γ hτ⟩⟩)
    (fun W hW => ⟨abs_exists_lem_272 f.val_fld_4024 hidx hinv Γ hW, fun γ _ => polynomial_rings_eq_lem_148 γ W hW⟩)
    (fun S hS γ _ => (f.val_fld_5342 g M _ hl).2.1 S hS γ) (polynomial_rings_iff_lem_408 f.val_fld_4024 hl hΓ)
    (f.val_fld_6206 _ _ _ _ _ _ _ _ _ absDef_164 (f.val_fld_952 g M _ hl hG)).1 hV
  have hsub : {W | Optimal (forms Γ) Γ V W} ⊆ abelian_heights_le_lem_94 Γ '' {W | OptimalWithin M V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, (((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans
    hn).trans (Nat.le_self_pow two_ne_zero _), fun W' hW' j => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset (Set (ArtinGaloisNs1088 g)), ∀ W, W ∈ s ↔ OptimalWithin M V W ∧ matrixLinearDef_510 M W = dim (forms Γ) W' :=
    ⟨hfin.toFinset.filter fun W => matrixLinearDef_510 M W = dim (forms Γ) W', fun W =>
      Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
  have hd' : ∀ W ∈ s, IsMvpolyPolyExistsPred94 Set.univ M (dim (forms Γ) W') (C δ) W := fun W hW => ((hs W).1 hW).2 ▸ hd W ((hs W).1 hW).1
  choose! e P p0 p1 p2 core_arithmetic_ne_zero_lem_70 using fun W hW => hd' W hW j
  choose! k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun W hW => (p2 W hW).1
  refine ⟨_, ∏ W ∈ s, P W, le_rfl, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k linear_recurrence_eq_lem_500⟩, fun _ => trivial⟩,
    fun τ hτ => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun W hW => (linear_recurrence_eq_lem_486 W hW).trans (Nat.cast_le.1 (p0 W hW))).trans
      ((Nat.mul_le_mul_right _ (le_trans ?_ hn)).trans_eq (sq _).symm)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun W hW => ((hs W).1 hW).1) hfin
  · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
    rw [map_prod]
    exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (core_arithmetic_ne_zero_lem_70 W ((hs W).2 ⟨h1, h3⟩) τ h2)

theorem artin_galois_prop_lem_3008 (f : SchemesCurvesNs450) (hq : ∀ g M, 0 < M → ∀ T, T ∈ IsCoreArithmeticIffPred24 g M ↔ ComplexAnalyticNs108.IsCardExistsPred94 T) (good : IsAbelianHeightsLtPred4) (abs_exists_lem_68 : IsAbelianHeightsLePred70) (core_arithmetic_eq_lem_1910 : IsAbelianHeightsEqPred984) (prod_eq_of_matrix_sum_lem : IsDiffOnDiffCardEqZeroPred)
    (card_le_of_mvpoly_poly_lem_20 : TensorLiouvilleNs22) (norm_le_lem_740 : IsAbelianHeightsEqPred1150) (eqn : IsAbelianHeightsEqPred796) (ht : IsAbelianHeightsEqPred770) (artinGaloisDef_132 : IsAbelianHeightsLePred10) : IsMatrixLinearLtPred68 := by
  refine ⟨fun g M δ hM hd => ?_, fun g M C => abelian_heights_exists_lem_2 f⟩
  have tac_step_4 := good g M hM hd
  generalize hb : E 20 M = b at tac_step_4
  have abs_lt_lem_418 := tac_step_4.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨e1, e2⟩ := norm_le_lem_740 g M b tac_step_4
  have lv : ComplexAnalyticNs108.ConvexMeasureSitesNs g M := ⟨dvd_trans ⟨4, rfl⟩ tac_step_4.dvd, ⟨_, tac_step_4.polynomial_rings_prop_lem_952, hq g M hM⟩, tac_step_4.galois_mem_lem_4, _, e1⟩
  have h := ht g M _ lv ⟨tac_step_4.mono (core_arithmetic_le_lem_4468 30 b), e1, (eqn g M b tac_step_4 lv).mono (up le_rfl)⟩
  rw [abs_le_lem_1444] at h
  have c := artinGaloisDef_132 g M _ (abs_lt_lem_418.E _) (core_arithmetic_le_lem_5026 _ tac_step_4.core_arithmetic_le_lem_1050) hM (core_arithmetic_le_lem_5026 _ tac_step_4.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [abs_le_lem_1444] at c
  have lo := tac_step_4.low.trans tac_step_4.le.1
  have t := prod_eq_of_matrix_sum_lem g M _ (core_arithmetic_le_lem_5026 _ lo) (core_arithmetic_eq_lem_1910 g M b tac_step_4)
  rw [abs_le_lem_1444] at t
  have IsMvpolyPolyCoeffEventuallyPred : (0 : ℝ) < N.zmodZmodDef g := by exact_mod_cast N.abelian_heights_lt_lem_88 g
  have k : E 74 b ≤ ackermannBound M := by
    rw [← hb, abs_le_lem_1444]
    exact (abs_le_lem_1778 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine ⟨⟨tac_step_4.polynomial_rings_prop_lem_952, tac_step_4.galois_mem_lem_4⟩, (eqn g M b tac_step_4 lv).mono ((up le_rfl).trans k), artin_galois_prop_lem_2974 f tac_step_4.polynomial_rings_prop_lem_952 tac_step_4.galois_mem_lem_4 tac_step_4.as
    (le_trans (by norm_num) (abs_lt_lem_418.E _)) (core_arithmetic_le_lem_5026 _ tac_step_4.le.1) (core_arithmetic_le_lem_5026 _ tac_step_4.le.2) tac_step_4.red.1 tac_step_4.red.2.1
    ((abs_exists_lem_68 g _ b abs_lt_lem_418 tac_step_4.core_arithmetic_le_lem_1050 (one_div_pos.2 IsMvpolyPolyCoeffEventuallyPred) (by rw [one_div, inv_inv]; exact_mod_cast tac_step_4.red.2.2)).mono (core_arithmetic_le_lem_6560 le_rfl))
    c (card_le_of_mvpoly_poly_lem_20 g M _ hM (core_arithmetic_le_lem_5026 _ lo) t) ?_⟩
  unfold towerBound
  generalize ackermannBound M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + 1 + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have core_arithmetic_le_lem_5742 : E (1 + 2) b ≤ δ + 1 + κ := (up le_rfl).trans x1
  have core_arithmetic_le_lem_5916 : δ ≤ δ + 1 + κ := by omega
  have core_arithmetic_le_lem_306 : 1 ≤ δ + 1 + κ := by omega
  exact matrix_linear_le_lem_2158 _ ((abs_lt_lem_418.E _).mono x1) x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306

end CoreArithmeticNs1418.U
