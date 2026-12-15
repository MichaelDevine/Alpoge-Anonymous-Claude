import Proofs.ArtinGalois.TensorLiouvilleNs194ArtinGaloisNs2926
import Proofs.ArtinGalois.FArtinGaloisLePart2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F
open PureShimura PureShimura.AbelianHeightsNs16 Matrix MvPolynomial
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open CoreArithmeticNs1418 (PolynomialRingsNs2300 PolynomialRingsNs232)
open CoreArithmeticNs1418.ArtinGaloisNs2422.K (SchemesCurvesNs450)

open CoreArithmeticNs1418.CoreArithmeticNs2614 CoreArithmeticNs1418.CoreArithmeticNs388 CoreArithmeticNs1418.ArtinGaloisNs2422.K in
theorem matrix_linear_exists_lem_1044 (f : SchemesCurvesNs450) (lv : PureShimura.F.CanonicalHeights) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (matrixDef_896 : MvpolyPolyCoeffStruct26) (primeDef_258 : IsMatrixLinearLtPred70) (ho : IsAnalyticContNormExistsPred) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14) (fr : MvpolyPolyCoeffStruct60) (IsNormAbsLtPred : IsArtinGaloisLtPred54) : TensorLiouvilleNs194.IsCardLePred56 := by
  intro D M κ _ θ 𝒯 M0 LinearRecurrenceNs110 B ζ b C norm_abs_le_lem_50 mvpoly_poly_submodule_exists_lem_6 matrix_linear_eq_lem_14106 hX hb hm Γ l g V hV
  classical
  have absDef_164 := B.model
  have hno := (f.val_fld_4112 _ _ _ _ _ absDef_164).1
  have c := polynomial_rings_iff_lem_290 lv primeDef_258 ho mvpolyPolyIdealDef_138 M0 hno (matrixDef_896 D M κ θ 𝒯 M0 LinearRecurrenceNs110 B) l g
  have e : Closed2 D.L D.y₀ Γ = MatrixLinearNs2372.F.Closed2 D.X (matrixMatrixDef_114 D Γ) := funext fun W => propext (fr D Γ g W)
  have coreArithmeticDef_1410 : Subvariety D.L D.y₀ Γ = MatrixLinearNs2372.F.Subvariety D.X (matrixMatrixDef_114 D Γ) := by unfold Subvariety; rw [e]; rfl
  have matrix_linear_le_lem_604 : Optimal D.L D.y₀ Γ = MatrixLinearNs2372.F.Optimal D.X (matrixMatrixDef_114 D Γ) (WittSubspaceNs904 D.L D.y₀ Γ) := by
    unfold Optimal defect dim chains_2; rw [coreArithmeticDef_1410]; rfl
  rw [e] at hV
  rw [matrix_linear_le_lem_604]
  refine ⟨?_, fun δ d e K he hK hζ h_eq_hyp_4572 => ?_⟩
  · obtain ⟨δ, d, K, k, 𝒢, a, h⟩ := CoreArithmeticNs1418.deriv_exists_of_mvpoly_poly_lem_14 hno ((c.cl V).1 hV).1
    exact ⟨δ, 𝒢, fun P u => ⟨(a P u).1, fun _ => trivial⟩, h⟩
  have hK' : CoreArithmeticNs1418.ArtinGaloisNs2422.ArtinGaloisNs1006 d K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  obtain ⟨u, -, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872, h_eq_hyp_2792⟩ := coreArithmeticDef_6 (M := 1) hb (by omega) hm
  have polynomial_rings_eq_lem_496 : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => core_arithmetic_le_lem_6802 (C := b * C (δ + 1) (2 * (8 * e * b)) * b) (c := C (δ + 1) (16 * b * e) + 1) polynomial_rings_eq_lem_496 he hK'.nat_deg_exists_lem_2
    one_pos (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul core_arithmetic_eq_lem_20322 core_arithmetic_eq_lem_20322) (Nat.le_succ _)) (by omega) u4 h_lt_hyp_1872
  have hO := fun e (he : 0 < e) => IsNormAbsLtPred D M κ θ 𝒯 M0 LinearRecurrenceNs110 B b C (δ + 1) (8 * e * b) matrix_linear_eq_lem_14106 (by positivity)
  obtain ⟨d₀, n₀, a1, -, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := hnum e he
  obtain ⟨d₁, -, -, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := hnum 1 one_pos
  have h_step_hyp_51620 := card_le_lem_94 f absDef_164 mvpoly_poly_submodule_exists_lem_6 one_pos hζ hK' h_eq_hyp_4572 polynomial_rings_eq_lem_496 hX (hO e he) a3 a1 polynomial_rings_le_lem_1128
  have hfin : {W | MatrixLinearNs2372.F.Optimal D.X (polynomial_rings_iff_lem_218 θ) (artinGaloisDef_1598 D M) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) + 1)
    have := h_step_hyp_51620 s fun W hW => h1 hW
    omega
  have hq := fun W' => core_arithmetic_exists_lem_146 (W' := W') c.cl f.val_fld_2810 hno c.act c.polynomial_rings_eq_lem_4466 (PolynomialRingsNs272 := artinGaloisDef_1598 D M) (h_step_hyp_12926 := WittSubspaceNs904 D.L D.y₀ Γ) (by
      rintro _ ⟨U, a, b, rfl⟩ γ -
      obtain ⟨U', a', e⟩ := matrix_linear_exists_lem_714 lv (g γ.2) a
      exact ⟨U', a', e ▸ b.image _, (matrix_linear_eq_lem_14052 (norm_integral_eq_of_measurable_lem lv) (g γ.2) _).trans (congrArg _ e)⟩)
    (fun S => by simpa only [matrix_linear_le_lem_1054] using complex_analytic_prop_lem_118 l S) (f.val_fld_6206 _ _ _ _ _ _ _ _ _ absDef_164 mvpoly_poly_submodule_exists_lem_6).1 hV
  have hsub : {W | MatrixLinearNs2372.F.Optimal D.X (matrixMatrixDef_114 D Γ) (WittSubspaceNs904 D.L D.y₀ Γ) V W} ⊆ _ '' {W | MatrixLinearNs2372.F.Optimal D.X (polynomial_rings_iff_lem_218 θ) (artinGaloisDef_1598 D M) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, _, core_arithmetic_le_lem_5948 he (polynomial_rings_le_lem_1056.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (combinatorics_graph_le_of_sum_lem_2 h_eq_hyp_2792 (Nat.succ_pos _)) _))), ?_, fun W' hW' => ⟨?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (h_step_hyp_51620 _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (IsPolynomialRingsEqPred490 D.n ℝ)), ∀ W, W ∈ s ↔ MatrixLinearNs2372.F.Optimal D.X (polynomial_rings_iff_lem_218 θ) (artinGaloisDef_1598 D M) V W ∧
        MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) W = MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) W' :=
      ⟨hfin.toFinset.filter _, fun W => Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun j : Fin (MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) W' + 2) → κ => show ∃ Q, Q ≠ 0 ∧ PolynomialRingsNs232 K.toSubfield
        (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) * ((Fintype.card κ + 1) * (1 * d₀) + 1)) Q ∧ ∀ τ ∈ W', eval (θ τ ∘ j) Q = 0 by
      choose! P p1 p2 core_arithmetic_ne_zero_lem_70 using fun W hW => (mvpoly_poly_card_exists_lem_22 f absDef_164 mvpoly_poly_submodule_exists_lem_6 one_pos hζ hK' h_eq_hyp_4572 polynomial_rings_eq_lem_496 hX (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
      choose! k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun W hW => (p2 W hW).1
      refine ⟨∏ W ∈ s, P W, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, (Finset.sum_le_card_nsmul _ _ _ linear_recurrence_eq_lem_486).trans (Nat.mul_le_mul_right _
        (h_step_hyp_51620 s fun W hW => ((hs W).1 hW).1)), IsHomogeneous.prod s P k linear_recurrence_eq_lem_500⟩,
        CoreArithmeticNs1418.WittSubspaceNs26.coeff_prod_mem_of_mvpoly_poly_lem (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
      obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (core_arithmetic_ne_zero_lem_70 W ((hs W).2 ⟨h1, h3⟩) τ h2)
    refine ⟨_, ?_, core_arithmetic_subset_lem_24 hW'.1.1, fun j => ⟨Q j, witt_subspace_eq_lem_336 j, core_arithmetic_exists_lem_182 j, matrix_linear_ne_zero_lem_334 j⟩, fun Z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 => ?_⟩
    · obtain ⟨τ, hτ⟩ := hW'.1.2.1
      obtain ⟨W, h1, -, h3⟩ := (hq W' hW').2 τ hτ
      refine h3.ge.trans (artin_galois_le_lem_2368 f absDef_164 h1.1 fun j => ?_)
      obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by rw [Fintype.card_fin]; omega)
      exact ⟨MvPolynomial.X i - MvPolynomial.X i', 1, sub_ne_zero.2 fun z => n (X_injective z),
        (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ i'), fun τ _ => by simp [e]⟩
    rw [Comp2, coreArithmeticDef_1410]
    refine ⟨⟨hW'.1, matrix_linear_mem_lem_1776⟩, fun Y' ⟨core_arithmetic_le_lem_1694, y2⟩ le => by_contra fun z => ?_⟩
    have := core_arithmetic_lt_lem_440 c.cl f.val_fld_2810 hno c.act c.polynomial_rings_eq_lem_4466 hW'.1 core_arithmetic_le_lem_1694 ⟨le, z⟩
    obtain ⟨Y, y, rfl⟩ := core_arithmetic_exists_lem_490 c.cl f.val_fld_2810 hno c.act c.polynomial_rings_eq_lem_4466 core_arithmetic_le_lem_1694
    have d1 := core_arithmetic_eq_lem_6090 c.cl f.val_fld_2810 hno c.act c.polynomial_rings_eq_lem_4466 ((c.cl W').1 hW'.1.1).2.le
    have artin_galois_le_lem_2234 : Y ⊆ MatrixLinearNs2372.F.IsAbsExistsPred10 (fun γ : Γ => arithmeticAction γ.1) ⊤ Y := fun τ h => ⟨1, trivial, τ, h, (WittSubspaceNs26.core_arithmetic_eq_lem_248 τ).symm⟩
    have d2 := core_arithmetic_eq_lem_4272 c.cl f.val_fld_2810 hno c.act c.polynomial_rings_eq_lem_4466 y
    rw [MatrixLinearNs2372.F.dim, core_arithmetic_eq_lem_6090 c.cl f.val_fld_2810 hno c.act c.polynomial_rings_eq_lem_4466 ((c.cl _).1 core_arithmetic_le_lem_1694.1).2.le] at d2
    obtain ⟨ω', matrix_linear_mem_lem_616⟩ := matrix_linear_ne_zero_lem_38 Y (artin_galois_le_lem_2234.trans y2) y
    exact ((congrArg sSup d1).trans_lt (this.trans_eq d2)).not_ge (artin_galois_le_lem_2368 (w := MatrixLinearNs2372.F.dim D.X (matrixMatrixDef_114 D Γ) W') f absDef_164 y fun j =>
      let ⟨P, p0, ⟨⟨k, _, h⟩, _⟩, p⟩ := matrix_linear_mem_lem_616 j; ⟨P, k, p0, h, p⟩)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, core_arithmetic_eq_lem_23628⟩ := (mvpoly_poly_card_exists_lem_22 f absDef_164 mvpoly_poly_submodule_exists_lem_6 one_pos hζ hK' h_eq_hyp_4572 polynomial_rings_eq_lem_496 hX (hO 1 one_pos) polynomial_rings_eq_lem_3516 h1 rfl).2
    obtain ⟨-, PP, c, -, re, artin_galois_le_lem_820⟩ := matrix_linear_eq_lem_14106
    refine ⟨_, matrix_linear_le_lem_1054 Γ _ ▸ h3 _ h4, diff_prop_of_deriv_lem_2 lv complex_analytic_eq_lem_634 l re (fun P h => (artin_galois_le_lem_820 P h).1) core_arithmetic_eq_lem_23628 ?_⟩
    exact_mod_cast (core_arithmetic_le_lem_2922 polynomial_rings_eq_lem_496 hK'.nat_deg_exists_lem_2 (Nat.succ_pos _) core_arithmetic_eq_lem_20322 (by omega) polynomial_rings_eq_lem_4406 h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (combinatorics_graph_le_of_sum_lem_2 h_eq_hyp_2792 (Nat.succ_pos _))) _)

end PureShimuraBounds.F
