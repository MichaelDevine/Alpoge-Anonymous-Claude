import Proofs.ArtinGalois.ArtinGaloisNs2422ArtinGaloisNs1006
import Proofs.ArtinGalois.CoreArithmeticNs1418DerivExistsMvpoly
import Proofs.CoreArithmetic.CoreArithmeticNs388CoreArithmeticMem
import Proofs.CoreArithmetic.CoreArithmeticNs2614Exists2

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418
open MatrixLinearNs2372 Matrix Complex MvPolynomial PolynomialRingsNs1114
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem matrixDef_10 (f : SchemesCurvesNs450) : IsMvpolyPolyTotDegExistsPred28 := by
  intro g M 𝒯 𝔉 c b C hl hG hA hb hM hm hc h_step_hyp_26672 h_step_hyp_54000 hS hX hC Γ hΓ V hV
  classical
  have absDef_164 := f.val_fld_3482 g M 𝒯 hl
  have mvpoly_poly_submodule_exists_lem_6 := f.val_fld_952 g M 𝒯 hl hG
  have hno := (f.val_fld_4112 _ _ _ _ _ absDef_164).1
  refine ⟨deriv_exists_of_mvpoly_poly_lem_14 hno ((f.val_fld_5100 g M 𝒯 hl Γ hΓ V).1 hV).1, fun δ D e K he hK h_eq_hyp_4572 => ?_⟩
  have hK' : ArtinGaloisNs2422.ArtinGaloisNs1006 D K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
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
  have hnum := fun e (he : 0 < e) => CoreArithmeticNs2614.core_arithmetic_le_lem_6802 (C := (artin_galois_exists_of_submodule_lem g M).index * C (δ + 1) (2 * (8 * e * b)) * b)
    (c := C (δ + 1) (16 * b * e) + 1) polynomial_rings_eq_lem_496 he hK'.nat_deg_exists_lem_2 hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((sum_prop_of_witt_mvpoly_lem f.val_fld_3636 f.val_fld_4024 hl).trans u1) core_arithmetic_eq_lem_20322) (Nat.le_succ _)) wittMvpolyPolyDef_84 u4 h_lt_hyp_1872
  have hO := fun e (he : 0 < e) => polynomial_rings_prop_lem_166 (δ := δ + 1) (n := 8 * e * b) f hl hA h_step_hyp_26672 h_step_hyp_54000 hS polynomial_rings_eq_lem_496 (by positivity) hC
  obtain ⟨d₀, n₀, a1, -, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := hnum e he
  obtain ⟨d₁, -, -, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := hnum 1 one_pos
  have h_step_hyp_51620 := ArtinGaloisNs2422.card_le_lem_94 f absDef_164 mvpoly_poly_submodule_exists_lem_6 hz hζ hK' h_eq_hyp_4572 polynomial_rings_eq_lem_496 hX' (hO e he) a3 a1 polynomial_rings_le_lem_1128
  rw [hcard] at h_step_hyp_51620
  have hω := CoreArithmeticNs2614.core_arithmetic_le_lem_5948 he (polynomial_rings_le_lem_1056.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (CoreArithmeticNs2614.combinatorics_graph_le_of_sum_lem_2 h_eq_hyp_2792 (Nat.succ_pos _)) _)))
  have hfin : {W | F.Optimal (absDef_314 g) (F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) (WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M)) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := h_step_hyp_51620 s fun W hW => h1 hW
    omega
  obtain ⟨-, -, hidx, -, polynomial_rings_eq_lem_148, hinv, -, -⟩ := f.val_fld_3636 g M 𝒯 hl
  have hq := fun W' => CoreArithmeticNs388.core_arithmetic_exists_lem_146 (a := fun (γ : IsMultiplicativeSpectrumPoint g) τ => arithmeticAction γ.1 τ) (W' := W') (f.val_fld_5100 g M 𝒯 hl Γ hΓ) f.val_fld_2810 hno
    (fun τ hτ => ⟨polynomial_rings_mem_lem_82 f.val_fld_4024 τ, fun γ _ => ⟨polynomial_rings_mem_lem_578 f.val_fld_4024 γ hτ, fun δ _ => polynomial_rings_eq_lem_878 f.val_fld_4024 δ γ hτ⟩⟩)
    (fun W hW => ⟨abs_exists_lem_272 f.val_fld_4024 hidx hinv Γ hW, fun γ _ => polynomial_rings_eq_lem_148 γ W hW⟩)
    (fun S hS γ _ => (f.val_fld_5342 g M 𝒯 hl).2.1 S hS γ) (polynomial_rings_iff_lem_408 f.val_fld_4024 hl hΓ)
    (f.val_fld_6206 _ _ _ _ _ _ _ _ _ absDef_164 mvpoly_poly_submodule_exists_lem_6).1 hV
  have hsub : {W | Optimal (forms Γ) Γ V W} ⊆ abelian_heights_le_lem_94 Γ '' {W | F.Optimal (absDef_314 g) (F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) (WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M)) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, le_trans (Nat.cast_le.2 ?_) hω, fun W' hW' => ⟨fun j => ?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (h_step_hyp_51620 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (ArtinGaloisNs1088 g)), ∀ W, W ∈ s ↔ F.Optimal (absDef_314 g) (F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) (WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M)) V W ∧
        F.dim (absDef_314 g) (F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) W = dim (forms Γ) W' :=
      ⟨hfin.toFinset.filter fun W => F.dim (absDef_314 g) (F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) W = dim (forms Γ) W', fun W =>
        Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose! P p1 p2 core_arithmetic_ne_zero_lem_70 using fun W hW =>
      (ArtinGaloisNs2422.mvpoly_poly_card_exists_lem_22 f absDef_164 mvpoly_poly_submodule_exists_lem_6 hz hζ hK' h_eq_hyp_4572 polynomial_rings_eq_lem_496 hX' (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
    choose! k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun W hW => (p2 W hW).1
    refine ⟨_, ∏ W ∈ s, P W, hω, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k linear_recurrence_eq_lem_500⟩,
      WittSubspaceNs26.coeff_prod_mem_of_mvpoly_poly_lem (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
    · rw [hcard] at linear_recurrence_eq_lem_486
      exact (Finset.sum_le_card_nsmul _ _ _ linear_recurrence_eq_lem_486).trans (Nat.mul_le_mul_right _ (h_step_hyp_51620 s fun W hW => ((hs W).1 hW).1))
    · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (core_arithmetic_ne_zero_lem_70 W ((hs W).2 ⟨h1, h3⟩) τ h2)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, core_arithmetic_eq_lem_23628⟩ := (ArtinGaloisNs2422.mvpoly_poly_card_exists_lem_22 f absDef_164 mvpoly_poly_submodule_exists_lem_6 hz hζ hK' h_eq_hyp_4572 polynomial_rings_eq_lem_496 hX' (hO 1 one_pos) polynomial_rings_eq_lem_3516 h1 rfl).2
    refine ⟨_, h3 _ h4, artin_galois_prop_lem_2592 f hl hΓ (fun τ hτ => (h_step_hyp_26672 τ hτ).imp fun _ => h_step_hyp_54000 _) hS core_arithmetic_eq_lem_23628 ?_⟩
    exact_mod_cast (CoreArithmeticNs2614.core_arithmetic_le_lem_2922 polynomial_rings_eq_lem_496 hK'.nat_deg_exists_lem_2 (Nat.succ_pos _) core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 polynomial_rings_eq_lem_4406 h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (CoreArithmeticNs2614.combinatorics_graph_le_of_sum_lem_2 h_eq_hyp_2792 (Nat.succ_pos _))) _)

end CoreArithmeticNs1418
