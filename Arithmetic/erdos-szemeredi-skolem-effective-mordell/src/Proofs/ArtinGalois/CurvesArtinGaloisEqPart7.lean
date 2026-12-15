module
public import Proofs.CombinatoricsGraph.CurvesValuesPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial IntermediateField Arithmetic2.V

open CombinatoricsGraphValuesNs8 in
theorem artin_galois_eq_lem_5916 : IsWittSubspaceEqPred166 := by
  intro core_arithmetic_exists_lem_630 k _ _ G G' ⟨E, _, _, t, y, s, w, hG, hG'⟩
  classical
  obtain ⟨P₁, Q₁, hQ₁, ht⟩ := polynomial_rings_exists_of_ideal_prime_lem_8 (show t ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₂, Q₂, hQ₂, hy⟩ := polynomial_rings_exists_of_ideal_prime_lem_8 (show y ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₃, Q₃, h_eq_hyp_7566, hs⟩ := polynomial_rings_exists_of_ideal_prime_lem_8 (show s ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  obtain ⟨P₄, Q₄, h_step_hyp_42660, hw⟩ := polynomial_rings_exists_of_ideal_prime_lem_8 (show w ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  have hl : aeval t G.leadingCoeff ≠ 0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hG.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG.natDegree_pos))
  have hl' : aeval s G'.leadingCoeff ≠ 0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hG'.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG'.natDegree_pos))
  have hd := poly_deriv_ne_zero_of_mvpoly_lem hG'
  obtain ⟨Γ₂, B₂, hB₂, -, h_step_hyp_28994⟩ := core_arithmetic_exists_lem_630 k E G' s w 0 hG'
    {t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹}
  obtain ⟨Γ₁, B₁, hB₁, -, h_step_hyp_43426⟩ := core_arithmetic_exists_lem_630 k E G t y 0 hG
    {t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹}
  refine ⟨Γ₁ ∪ Γ₂ ∪ (IsSuppCoeffMemPred6 G ∪ IsSuppCoeffMemPred6 G' ∪ IsSuppCoeffMemPred6 (derivative G') ∪ IsSuppCoeffMemPred6 (C G.leadingCoeff) ∪
    IsSuppCoeffMemPred6 (C G'.leadingCoeff) ∪ IsSuppCoeffMemPred6 P₁ ∪ IsSuppCoeffMemPred6 Q₁ ∪ IsSuppCoeffMemPred6 P₂ ∪ IsSuppCoeffMemPred6 Q₂ ∪ IsSuppCoeffMemPred6 P₃ ∪ IsSuppCoeffMemPred6 Q₃ ∪
    IsSuppCoeffMemPred6 P₄ ∪ IsSuppCoeffMemPred6 Q₄), ?_⟩
  intro F _ IsMatrixLinearExistsPred640 h_step_hyp_50860 K _ _ t₁ y₁ absDef_164
  have hc : ∀ P : k[X][X], (∀ c ∈ IsSuppCoeffMemPred6 P, c ∈ Γ₁ ∪ Γ₂ ∪ (IsSuppCoeffMemPred6 G ∪ IsSuppCoeffMemPred6 G' ∪ IsSuppCoeffMemPred6 (derivative G') ∪
      IsSuppCoeffMemPred6 (C G.leadingCoeff) ∪ IsSuppCoeffMemPred6 (C G'.leadingCoeff) ∪ IsSuppCoeffMemPred6 P₁ ∪ IsSuppCoeffMemPred6 Q₁ ∪ IsSuppCoeffMemPred6 P₂ ∪ IsSuppCoeffMemPred6 Q₂ ∪
      IsSuppCoeffMemPred6 P₃ ∪ IsSuppCoeffMemPred6 Q₃ ∪ IsSuppCoeffMemPred6 P₄ ∪ IsSuppCoeffMemPred6 Q₄)) → ∀ i j, (P.coeff i).coeff j ∈ IsMatrixLinearExistsPred640.A :=
    fun P hP => coeff_mem_lem_240 P fun c hc => h_step_hyp_50860.1 c (hP c hc)
  have cG := hc G (by intro c hc; simp [hc])
  have h_computable_hyp_64 := hc G' (by intro c hc; simp [hc])
  have cont_deriv_norm_eq_lem_4 := hc (derivative G') (by intro c hc; simp [hc])
  have cl : ∀ j, G.leadingCoeff.coeff j ∈ IsMatrixLinearExistsPred640.A := fun j => by
    simpa using hc (C G.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have h_mem_hyp_4370 : ∀ j, G'.leadingCoeff.coeff j ∈ IsMatrixLinearExistsPred640.A := fun j => by
    simpa using hc (C G'.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have c₁ := hc P₁ (by intro c hc; simp [hc])
  have d₁ := hc Q₁ (by intro c hc; simp [hc])
  have c₂ := hc P₂ (by intro c hc; simp [hc])
  have d₂ := hc Q₂ (by intro c hc; simp [hc])
  have c₃ := hc P₃ (by intro c hc; simp [hc])
  have d₃ := hc Q₃ (by intro c hc; simp [hc])
  have c₄ := hc P₄ (by intro c hc; simp [hc])
  have h_step_hyp_28846 := hc Q₄ (by intro c hc; simp [hc])
  obtain ⟨z, h_mem_hyp_1094, h_mem_hyp_2126, hzt, hzy, -⟩ := h_step_hyp_43426 K (push K IsMatrixLinearExistsPred640) ⟨fun g hg => h_step_hyp_50860.1 g (by simp [hg]), h_step_hyp_50860.2⟩ t₁ y₁
    (by rw [combinatorics_graph_eq_lem_4606, poly_eq_lem_362]; exact absDef_164.root)
    (by rw [coeff_eq_lem_922, eval_map, ← aeval_def]; exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 absDef_164.transcendental (schemes_curves_ne_zero_lem_176 IsMatrixLinearExistsPred640 hB₁))
  have zmodZmodDef_140 : ∀ x ∈ ({t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹} : Finset E), x ∈ z.A :=
    h_mem_hyp_1094.1
  set s₁ := z.val s with hs₁
  set w₁ := z.val w with hw₁
  have ev : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ IsMatrixLinearExistsPred640.A) → ∀ a b : E, a ∈ z.A → b ∈ z.A →
      _ := fun P hP a b ha hb => combinatorics_graph_mem_of_coeff_lem_4 h_mem_hyp_2126 P hP ha hb
  have ht₁ : t₁ = (spec IsMatrixLinearExistsPred640 P₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec IsMatrixLinearExistsPred640 Q₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₁ d₁ s w (zmodZmodDef_140 s (by simp)) (zmodZmodDef_140 w (by simp))
    rw [← hzt, polynomial_rings_mem_lem_6 z (zmodZmodDef_140 t (by simp)) hQ.1 (zmodZmodDef_140 _ (by simp)) hQ₁ ht,
      (ev P₁ c₁ s w (zmodZmodDef_140 s (by simp)) (zmodZmodDef_140 w (by simp))).2, hQ.2]
  have hy₁ : y₁ = (spec IsMatrixLinearExistsPred640 P₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec IsMatrixLinearExistsPred640 Q₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₂ d₂ s w (zmodZmodDef_140 s (by simp)) (zmodZmodDef_140 w (by simp))
    rw [← hzy, polynomial_rings_mem_lem_6 z (zmodZmodDef_140 y (by simp)) hQ.1 (zmodZmodDef_140 _ (by simp)) hQ₂ hy,
      (ev P₂ c₂ s w (zmodZmodDef_140 s (by simp)) (zmodZmodDef_140 w (by simp))).2, hQ.2]
  have h_le_hyp_9216 : s₁ = (spec IsMatrixLinearExistsPred640 P₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec IsMatrixLinearExistsPred640 Q₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₃ d₃ t y (zmodZmodDef_140 t (by simp)) (zmodZmodDef_140 y (by simp))
    rw [hs₁, polynomial_rings_mem_lem_6 z (zmodZmodDef_140 s (by simp)) hQ.1 (zmodZmodDef_140 _ (by simp)) h_eq_hyp_7566 hs,
      (ev P₃ c₃ t y (zmodZmodDef_140 t (by simp)) (zmodZmodDef_140 y (by simp))).2, hQ.2, hzt, hzy]
  have h_step_hyp_20478 : w₁ = (spec IsMatrixLinearExistsPred640 P₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec IsMatrixLinearExistsPred640 Q₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₄ h_step_hyp_28846 t y (zmodZmodDef_140 t (by simp)) (zmodZmodDef_140 y (by simp))
    rw [hw₁, polynomial_rings_mem_lem_6 z (zmodZmodDef_140 w (by simp)) hQ.1 (zmodZmodDef_140 _ (by simp)) h_step_hyp_42660 hw,
      (ev P₄ c₄ t y (zmodZmodDef_140 t (by simp)) (zmodZmodDef_140 y (by simp))).2, hQ.2, hzt, hzy]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (spec IsMatrixLinearExistsPred640 G').eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ = 0 := by
    rw [← (ev G' h_computable_hyp_64 s w (zmodZmodDef_140 s (by simp)) (zmodZmodDef_140 w (by simp))).2, hG'.root, artin_galois_eq_zero_lem_6]
  have hlc : aeval s₁ (suppCoeffSumDef_12 IsMatrixLinearExistsPred640 G'.leadingCoeff) ≠ 0 := by
    have h := combinatorics_graph_mem_of_coeff_lem_8 h_mem_hyp_2126 _ h_mem_hyp_4370 (zmodZmodDef_140 s (by simp))
    rw [← h.2]
    exact polynomial_rings_ne_zero_lem_4 z h.1 (zmodZmodDef_140 _ (by simp)) hl'
  have log_height_abs_le_lem : (spec IsMatrixLinearExistsPred640 G').natDegree = G'.natDegree :=
    nat_deg_eq_lem_26 IsMatrixLinearExistsPred640 fun h => hlc (by rw [h, map_zero])
  have h_step_hyp_21550 : (spec IsMatrixLinearExistsPred640 G').map (aeval s₁ : F[X] →ₐ[F] K).toRingHom ≠ 0 := combinatorics_graph_ne_zero_lem_96 IsMatrixLinearExistsPred640 _ hlc
  have h_mem_hyp_1764 : (spec IsMatrixLinearExistsPred640 G').map (combinatoricsGraphDef_652 s₁) ≠ 0 :=
    combinatorics_graph_ne_zero_lem_96 IsMatrixLinearExistsPred640 _ fun h => hlc (by rw [← inj_eq_lem_298, h]; rfl)
  have matrix_linear_mem_lem_1702 : Transcendental F s₁ :=
    combinatorics_graph_prop_lem_806 (spec IsMatrixLinearExistsPred640 G') (spec IsMatrixLinearExistsPred640 P₁) (spec IsMatrixLinearExistsPred640 Q₁) h_step_hyp_21550 witt_subspace_prop_of_mvpoly_poly_lem_138 (ht₁ ▸ absDef_164.transcendental)
  have hmem : ∀ x ∈ ({s₁, w₁} : Set K), x ∈ F⟮s₁, w₁⟯ := fun x hx => subset_adjoin F _ hx
  have hadj : F⟮s₁, w₁⟯ = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← absDef_164.adjoin_eq, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    have h1 := hmem s₁ (by simp)
    have h2 := hmem w₁ (by simp)
    exact ⟨ht₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _),
      hy₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _)⟩
  have hint := witt_subspace_prop_of_sum_lem_24 h_mem_hyp_1764 witt_subspace_prop_of_mvpoly_poly_lem_138
  refine ⟨s₁, w₁, matrix_linear_mem_lem_1702, hadj, witt_subspace_prop_of_mvpoly_poly_lem_138, log_height_abs_le_lem ▸ hG'.natDegree_pos, ?_⟩
  rw [finrank_matrix_eq_lem hadj hint]
  refine le_antisymm ?_ (nat_deg_le_of_deg_lem h_mem_hyp_1764 witt_subspace_prop_of_mvpoly_poly_lem_138)
  let ι := algebraMap K (AlgebraicClosure K)
  have h_step_hyp_39624 : ∀ c : F, ι (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c :=
    fun c => (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) c).symm
  have h_step_hyp_55250 : Transcendental F (ι s₁) := fun ⟨p, hp, h0⟩ =>
    matrix_linear_mem_lem_1702 ⟨p, hp, ι.injective (by rw [mvpoly_poly_eq_lem_6 ι h_step_hyp_39624, h0, map_zero])⟩
  have h_step_hyp_33908 : (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom (suppCoeffSumDef_12 IsMatrixLinearExistsPred640 G'.leadingCoeff) ≠ 0 := by
    change aeval (ι s₁) _ ≠ 0
    rw [← mvpoly_poly_eq_lem_6 ι h_step_hyp_39624]
    exact (_root_.map_ne_zero ι).mpr hlc
  have h_nat_deg_le_hyp_24 := natDegree_map_of_leadingCoeff_ne_zero (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom
    (show _ ≠ 0 by rw [leadingCoeff, log_height_abs_le_lem, supp_coeff_nat_deg_ne_zero_lem]; exact h_step_hyp_33908)
  rw [← h_nat_deg_le_hyp_24]
  refine (nat_deg_le_of_poly_deriv_lem (combinatorics_graph_ne_zero_lem_96 IsMatrixLinearExistsPred640 _ h_step_hyp_33908)
    (Polynomial.map_ne_zero (f := ι.comp (algebraMap F⟮s₁⟯ K)) (minpoly.ne_zero hint)) fun w' hw' => ?_).trans (natDegree_map_le)
  have hw'' : (spec IsMatrixLinearExistsPred640 G').eval₂ (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom w' = 0 := by
    rwa [IsRoot, eval_map] at hw'
  obtain ⟨z', h_step_hyp_29744, h_mem_hyp_1706, h_step_hyp_56870, h_step_hyp_6028, -⟩ := h_step_hyp_28994 (AlgebraicClosure K) (push _ IsMatrixLinearExistsPred640)
    ⟨fun g hg => h_step_hyp_50860.1 g (by simp [hg]), h_step_hyp_50860.2⟩ (ι s₁) w' (by rw [combinatorics_graph_eq_lem_4606, poly_eq_lem_362]; exact hw'')
    (by rw [coeff_eq_lem_922, eval_map, ← aeval_def]; exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 h_step_hyp_55250 (schemes_curves_ne_zero_lem_176 IsMatrixLinearExistsPred640 hB₂))
  have h_mem_hyp_1256 : ∀ x ∈ ({t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹} : Finset E), x ∈ z'.A := h_step_hyp_29744.1
  have matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ IsMatrixLinearExistsPred640.A) → ∀ a b : E, a ∈ z'.A → b ∈ z'.A →
      _ := fun P hP a b ha hb => combinatorics_graph_mem_of_coeff_lem_4 h_mem_hyp_1706 P hP ha hb
  set t' := z'.val t
  set y'' := z'.val y
  have h_mem_hyp_3442 : (spec IsMatrixLinearExistsPred640 G).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' = 0 := by
    rw [← (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 G cG t y (h_mem_hyp_1256 t (by simp)) (h_mem_hyp_1256 y (by simp))).2, hG.root, artin_galois_eq_zero_lem_6]
  have hlt : aeval t' (suppCoeffSumDef_12 IsMatrixLinearExistsPred640 G.leadingCoeff) ≠ 0 := by
    have h := combinatorics_graph_mem_of_coeff_lem_8 h_mem_hyp_1706 _ cl (h_mem_hyp_1256 t (by simp))
    rw [← h.2]
    exact polynomial_rings_ne_zero_lem_4 z' h.1 (h_mem_hyp_1256 _ (by simp)) hl
  have artin_galois_eq_lem_4258 : ι s₁ = (spec IsMatrixLinearExistsPred640 P₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec IsMatrixLinearExistsPred640 Q₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := matrix_linear_ne_zero_of_mvpoly_poly_lem_16 Q₃ d₃ t y (h_mem_hyp_1256 t (by simp)) (h_mem_hyp_1256 y (by simp))
    rw [← h_step_hyp_56870, polynomial_rings_mem_lem_6 z' (h_mem_hyp_1256 s (by simp)) hQ.1 (h_mem_hyp_1256 _ (by simp)) h_eq_hyp_7566 hs,
      (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 P₃ c₃ t y (h_mem_hyp_1256 t (by simp)) (h_mem_hyp_1256 y (by simp))).2, hQ.2]
  have hwv : w' = (spec IsMatrixLinearExistsPred640 P₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec IsMatrixLinearExistsPred640 Q₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := matrix_linear_ne_zero_of_mvpoly_poly_lem_16 Q₄ h_step_hyp_28846 t y (h_mem_hyp_1256 t (by simp)) (h_mem_hyp_1256 y (by simp))
    rw [← h_step_hyp_6028, polynomial_rings_mem_lem_6 z' (h_mem_hyp_1256 w (by simp)) hQ.1 (h_mem_hyp_1256 _ (by simp)) h_step_hyp_42660 hw,
      (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 P₄ c₄ t y (h_mem_hyp_1256 t (by simp)) (h_mem_hyp_1256 y (by simp))).2, hQ.2]
  have ht' : Transcendental F t' :=
    combinatorics_graph_prop_lem_806 (spec IsMatrixLinearExistsPred640 G) (spec IsMatrixLinearExistsPred640 P₃) (spec IsMatrixLinearExistsPred640 Q₃) (combinatorics_graph_ne_zero_lem_96 IsMatrixLinearExistsPred640 _ hlt) h_mem_hyp_3442 (artin_galois_eq_lem_4258 ▸ h_step_hyp_55250)
  let φ₀ : F⟮t₁⟯ →+* AlgebraicClosure K :=
    (algebraMap F⟮t'⟯ (AlgebraicClosure K)).comp (injDef_46 absDef_164.transcendental ht' : F⟮t₁⟯ →+* F⟮t'⟯)
  have hφ₀ : φ₀.comp (combinatoricsGraphDef_652 t₁) = (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom :=
    RingHom.ext fun p => by
      simp only [RingHom.comp_apply, φ₀, RingHom.coe_coe, combinatorics_graph_eq_lem_5694]
      exact inj_eq_lem_298 t' p
  have hz₀ : (minpoly F⟮t₁⟯ y₁).eval₂ φ₀ y'' = 0 := combinatorics_graph_eq_zero_lem_102 absDef_164 φ₀ y'' (by rw [eval₂_map, hφ₀]; exact h_mem_hyp_3442)
  set σ := extend_2 absDef_164 φ₀ y'' hz₀
  have h_le_hyp_18 : ∀ c : F, σ (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c := fun c => by
    rw [IsScalarTower.algebraMap_apply F F⟮t₁⟯ K, core_arithmetic_eq_lem_11648]
    simp [φ₀]
  have h_abs_lt_hyp_28 : σ t₁ = t' := by
    have h1 : t₁ = algebraMap F⟮t₁⟯ K (combinatoricsGraphDef_652 t₁ X) := by simp [combinatoricsGraphDef_652]
    rw [h1, core_arithmetic_eq_lem_11648, ← RingHom.comp_apply, hφ₀]
    simp
  have h_step_hyp_11542 : σ y₁ = y'' := combinatorics_graph_eq_lem_492 absDef_164 φ₀ y'' hz₀
  have h_ne_zero_hyp_1246 : σ s₁ = ι s₁ := by
    rw [artin_galois_eq_lem_4258, h_le_hyp_9216, map_div₀, map_eval₂ σ h_le_hyp_18, map_eval₂ σ h_le_hyp_18, h_abs_lt_hyp_28, h_step_hyp_11542]
  have h_step_hyp_43952 : σ w₁ = w' := by
    rw [hwv, h_step_hyp_20478, map_div₀, map_eval₂ σ h_le_hyp_18, map_eval₂ σ h_le_hyp_18, h_abs_lt_hyp_28, h_step_hyp_11542]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.derivative_map, eval_map, ← deriv_eq_of_coeff_lem IsMatrixLinearExistsPred640 G' h_computable_hyp_64, ← h_step_hyp_56870, ← h_step_hyp_6028,
      ← (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (derivative G') cont_deriv_norm_eq_lem_4 s w (h_mem_hyp_1256 s (by simp)) (h_mem_hyp_1256 w (by simp))).2]
    have h := matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (derivative G') cont_deriv_norm_eq_lem_4 s w (h_mem_hyp_1256 s (by simp)) (h_mem_hyp_1256 w (by simp))
    exact polynomial_rings_ne_zero_lem_4 z' h.1 (h_mem_hyp_1256 _ (by simp)) hd
  · have hcomp : ι.comp (algebraMap F⟮s₁⟯ K) = σ.comp (algebraMap F⟮s₁⟯ K) :=
      RingHom.ext fun c => (combinatorics_graph_eq_lem_5820 σ ι h_le_hyp_18 h_step_hyp_39624 h_ne_zero_hyp_1246 c.2).symm
    rw [IsRoot, eval_map, hcomp, ← h_step_hyp_43952, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

end Corollaries.Curves
