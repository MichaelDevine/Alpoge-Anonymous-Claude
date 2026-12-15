import Proofs.ArtinGalois.ConvexMeasureNs2086ArtinGaloisNe
import Proofs.MatrixLinear.CoreArithmeticNs2554MatrixLinearEq

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.ArtinGaloisNs2334

theorem matrix_linear_prop_lem_320 (dual : MatrixLinearNs2526.PolynomialRingsStruct130) (ext : MatrixLinearNs2526.PolynomialRingsStruct226)
    (pole : CompleteVarieties.CoreArithmeticNs2554.IsMvpolyPolyEqPred96) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (combinatorics_graph_eq_lem_5172 : NcardAbsStruct10 G)
    (alg : HeightTransfer.IsAbsMemPred12 G) (model : PolynomialRingsNs858.IsCardExistsPred66 G) {g e : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : IsWittSubspaceLePred70 g P T) (hT : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T) (he : e ≤ g) {f b : P.K}
    (hb : AlgOfSize g (P.x ∘ T) b) (matrix_linear_eq_lem_7622 : b ≠ 0) (O : ValuationSubring P.K) (hO : ∀ q : ℚ, (q : P.K) ∈ O)
    (hfb : f * b ∈ Submodule.span ℚ {a | AlgOfSize g (P.x ∘ T) a ∧ a ∈ O}) (hf : f ≠ 0)
    (log_height_le_lem_26 : ∀ O₁, IsDivisorial P.n O₁ → (∀ a ∈ O, AlgOfSize g (P.x ∘ T) a → a ∈ O₁) →
      ∃ u, O₁.valuation f ≤ O₁.valuation (P.matrixDetDef_90 u) ^ e) :
    ∃ u, (∀ l, AlgOfSize (G (G (G^[4] g))) (P.x ∘ T) (u l)) ∧ O.valuation f ≤ O.valuation (P.matrixDetDef_90 u) ^ e := by
  classical
  set α := algebraMap P.K (AlgebraicClosure P.K) with hα
  set matrixLinearDef_936 := G^[4] g with hg0
  have lv : ∀ i ≤ 4, G^[i] g ≤ matrixLinearDef_936 := fun i hi => combinatorics_graph_le_lem_1586 hG g hi
  have hgA : matrixLinearDef_936 ≤ G matrixLinearDef_936 := (hG.core_arithmetic_le_lem_36 _).le
  obtain ⟨hn, hM⟩ := abs_le_lem_20 hP
  have hng : g ≤ matrixLinearDef_936 := lv 0 (by norm_num)
  set E₀ := matrixLinearDef_1078 P T hP.2.1
  have h_card_le_hyp_378 : Fintype.card E₀.τ ≤ G (G matrixLinearDef_936) := by
    change Fintype.card (Fin P.n) ≤ _
    rw [Fintype.card_fin]
    exact hn.trans (hng.trans (hgA.trans (hG.core_arithmetic_le_lem_36 _).le))
  obtain ⟨h_finite_hyp_166, -⟩ := combinatorics_graph_eq_lem_5172 E₀ (G (G matrixLinearDef_936)) h_card_le_hyp_378
  have h_step_hyp_46074 : ∀ c, AlgOfSize matrixLinearDef_936 (P.x ∘ T) (P.x (T c)) ∧ AlgOfSize matrixLinearDef_936 (P.x ∘ T) (P.x (T c))⁻¹ :=
    fun c => ⟨PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 (matrix_linear_prop_lem_182 witt_subspace_eq_of_mvpoly_poly_lem_350 hP c).1 (lv 1 (by norm_num)),
      PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 (matrix_linear_prop_lem_182 witt_subspace_eq_of_mvpoly_poly_lem_350 hP c).2 (lv 2 (by norm_num))⟩
  have h_mem_hyp_1942 : ∀ c, P.x (T c) ∈ {a : P.K | AlgOfSize (G (G matrixLinearDef_936)) (P.x ∘ T) a} := fun c =>
    PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 (h_step_hyp_46074 c).1 (hgA.trans (hG.core_arithmetic_le_lem_36 _).le)
  have h_mem_hyp_3202 : P.matrixDetDef_90 (P.x ∘ T) ≠ 0 := by
    rw [prod_eq_lem_342 hT]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  obtain ⟨u, h_step_hyp_39884, hu0, h_matrix_hyp_8⟩ := val_le_lem_56 P O h_finite_hyp_166 h_mem_hyp_1942 h_mem_hyp_3202
  refine ⟨u, h_step_hyp_39884, ?_⟩
  rw [← map_pow, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (pow_ne_zero _ hu0))), ← map_div₀,
    O.valuation_le_one_iff]
  obtain ⟨O', h_eq_hyp_4800⟩ := PolynomialRingsNs858.CoreArithmeticNs2054.tensor_liouville_iff_lem_76 O
  rw [← h_eq_hyp_4800]
  have h_step_hyp_44922 := PolynomialRingsNs858.CoreArithmeticNs2054.schemes_curves_prop_lem_1384 hP
  let E : ArtinGaloisNs758 := ⟨AlgebraicClosure P.K, Fin P.n, α ∘ P.x ∘ T, h_step_hyp_44922.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = α q from (map_ratCast _ q).symm, h_eq_hyp_4800]
    exact hO q
  choose D hD using fun l => PolynomialRingsNs858.CoreArithmeticNs2054.schemes_curves_eq_lem_546
    (PolynomialRingsNs858.CoreArithmeticNs2054.sumDef_398 P u l)
  have prop_fld_2140 : ∀ l z, AlgOfSize (G matrixLinearDef_936) (α ∘ P.x ∘ T) z → D l z / z ∈ O' := fun l z hz =>
    artin_galois_prop_lem_1734 alg h_step_hyp_44922 O O' h_eq_hyp_4800 hO (hn.trans (hng.trans hgA))
      (hM.trans (hng.trans hgA))
      (fun m => PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 (hP.2.2.1 m) (hng.trans hgA)) _
      (fun a ha => h_matrix_hyp_8 l a ha) (D l) (hD l) z hz
  obtain ⟨ι, hfin, ξ, R, hξ, h_step_hyp_63358, h_step_hyp_45850, h_step_hyp_18912, h_mem_hyp_2030, h_step_hyp_38532⟩ :=
    model E O' matrixLinearDef_936 hQ' h_step_hyp_44922 (by change Fintype.card (Fin P.n) ≤ _; rw [Fintype.card_fin]; exact hn.trans hng)
  have := Fintype.ofFinite ι
  have h_card_le_hyp_66 : Fintype.card ι = Fintype.card (Fin P.n) := card_eq_lem_246 hξ h_step_hyp_44922
  let eqv : Fin P.n ≃ ι := (Fintype.equivOfCardEq h_card_le_hyp_66).symm
  obtain ⟨F, h_step_hyp_60260, h_sum_mem_hyp_122⟩ := sum_eq_lem_304 dual ext ξ hξ
  have h_step_hyp_53930 : ∀ j, (∀ r ∈ R, IsIntegral R (F j r)) ∧
      ∀ z ∈ (Set.univ : Set E.K), AlgOfSize matrixLinearDef_936 E.y z → IsIntegral R (F j z / z) := fun j =>
    h_step_hyp_38532 (F j) fun k => ⟨if j = k then 1 else 0, by rw [h_step_hyp_60260]; split_ifs <;> simp⟩
  have h_step_hyp_21846 : ∀ (a : P.K) (m : ℕ), m ≤ matrixLinearDef_936 → AlgOfSize m (P.x ∘ T) a → α a ∈ O' → α a ∈ R :=
    fun a m hm ha hmem => h_mem_hyp_2030 _ trivial
      ((PolynomialRingsNs858.CoreArithmeticNs2054.schemes_curves_iff_lem_208 _ _ _).2 (PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 ha hm)) hmem
  let h_eq_hyp_2100 : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) := fun k => F (eqv k)
  let h_step_hyp_11340 : Fin P.n → AlgebraicClosure P.K := fun k => ξ (eqv k)
  have h_sum_hyp_26 : ∀ l z, D l z = ∑ k, D l (h_step_hyp_11340 k) / h_step_hyp_11340 k * h_eq_hyp_2100 k z := fun l z => by
    rw [h_sum_mem_hyp_122 (D l) z]
    exact (Equiv.sum_comp eqv fun j => D l (ξ j) / ξ j * F j z).symm
  set X := matrixDef_412 (K := AlgebraicClosure P.K) D h_step_hyp_11340 with hX
  have h_step_hyp_8800 : X.det ∈ O' := det_card_mem_of_submodule_matrix_lem O' X fun k l => by
    simpa [hX, matrixDef_412] using prop_fld_2140 l (h_step_hyp_11340 k) (h_step_hyp_63358 (eqv k))
  set polynomial_rings_eq_lem_3844 := (matrixDef_412 h_eq_hyp_2100 (P.x ∘ T)).det with h_eq_hyp_4166
  have h_step_hyp_13274 : IsIntegral R polynomial_rings_eq_lem_3844 := det_prop_of_matrix_lem_10 R _ fun c j =>
    (h_step_hyp_53930 (eqv j)).2 _ trivial ((PolynomialRingsNs858.CoreArithmeticNs2054.schemes_curves_iff_lem_208 _ _ _).2 (h_step_hyp_46074 c).1)
  have hrel : α (P.matrixDetDef_90 (P.x ∘ T) / P.matrixDetDef_90 u) = polynomial_rings_eq_lem_3844 * X.det := by
    rw [← det_eq_lem_182 u hu0 D hD, artin_galois_eq_of_sum_lem_14 h_eq_hyp_2100 D h_step_hyp_11340 h_sum_hyp_26, Matrix.det_mul]
  have hcR : α (f * b) ∈ R := by
    refine Submodule.span_induction (p := fun a _ => α a ∈ R) ?_ ?_ ?_ ?_ hfb
    · exact fun a ha => h_step_hyp_21846 a g hng ha.1 ((h_eq_hyp_4800 _).2 ha.2)
    · simp
    · exact fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact R.add_mem h₁ h₂
    · exact fun q _ _ h => by rw [map_rat_smul]; exact R.smul_mem h q
  have h_step_hyp_45250 : α (P.matrixDetDef_90 (P.x ∘ T)) ≠ 0 := (map_ne_zero _).2 h_mem_hyp_3202
  have hb' : α b ≠ 0 := (map_ne_zero _).2 matrix_linear_eq_lem_7622
  set ρ := α (f * b) * α (b * P.matrixDetDef_90 (P.x ∘ T) ^ e)⁻¹ * polynomial_rings_eq_lem_3844 ^ e with hρ
  have h_step_hyp_55614 : ρ ∈ O' := by
    set ArtinGaloisNs3002 := b * P.matrixDetDef_90 (P.x ∘ T) ^ e with h_step_hyp_7586
    have h_ne_zero_hyp_1628 : ArtinGaloisNs3002 ≠ 0 := mul_ne_zero matrix_linear_eq_lem_7622 (pow_ne_zero _ h_mem_hyp_3202)
    have h_mem_hyp_1780 : polynomial_rings_eq_lem_3844 ∈ O' := PolynomialRingsNs858.ArtinGaloisNs12.artin_galois_mem_lem_1300 O' R h_step_hyp_18912 h_step_hyp_13274
    by_cases hψ : ArtinGaloisNs3002⁻¹ ∈ O
    · exact O'.mul_mem _ _ (O'.mul_mem _ _ (h_step_hyp_18912 _ hcR) ((h_eq_hyp_4800 _).2 hψ)) (O'.pow_mem h_mem_hyp_1780 e)
    have h_mem_hyp_2176 : ArtinGaloisNs3002 ∈ O := by
      simpa using (O.mem_or_inv_mem ArtinGaloisNs3002⁻¹).resolve_left hψ
    have h_step_hyp_54428 : AlgOfSize matrixLinearDef_936 (P.x ∘ T) ArtinGaloisNs3002 := by
      have h := prod_prop_lem_10 hG witt_subspace_eq_of_mvpoly_poly_lem_350 hP he hb
      rw [← prod_eq_lem_342 hT] at h
      exact PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 h (lv 3 (by norm_num))
    have h_mem_hyp_4030 : α ArtinGaloisNs3002 ∈ R := h_step_hyp_21846 ArtinGaloisNs3002 matrixLinearDef_936 le_rfl h_step_hyp_54428 ((h_eq_hyp_4800 _).2 h_mem_hyp_2176)
    have h_step_hyp_18036 : AlgOfSize matrixLinearDef_936 E.y (α ArtinGaloisNs3002) := (PolynomialRingsNs858.CoreArithmeticNs2054.schemes_curves_iff_lem_208 _ _ _).2 h_step_hyp_54428
    by_cases hint : IsIntegral R ρ
    · exact PolynomialRingsNs858.ArtinGaloisNs12.artin_galois_mem_lem_1300 O' R h_step_hyp_18912 hint
    exfalso
    have h_step_hyp_8886 : α ArtinGaloisNs3002 * ρ = α (f * b) * polynomial_rings_eq_lem_3844 ^ e := by
      have : α ArtinGaloisNs3002 ≠ 0 := (map_ne_zero _).2 h_ne_zero_hyp_1628
      rw [hρ, map_inv₀]
      field_simp
    have h_step_hyp_2784 : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      artin_galois_prop_lem_1364 h_step_hyp_44922 R fun c => by
        show α (P.x (T c)) ∈ R ∨ (α (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (α (P.x (T c))) with h | h
        · exact Or.inl (h_step_hyp_21846 _ matrixLinearDef_936 le_rfl (h_step_hyp_46074 c).1 h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (h_step_hyp_21846 _ matrixLinearDef_936 le_rfl (h_step_hyp_46074 c).2 h)
    obtain ⟨O₁, h_step_hyp_10438, h_step_hyp_63000, h_step_hyp_5844, hF₁⟩ := pole P.K (AlgebraicClosure P.K) ι P.n (P.x ∘ T) R F
      (α ArtinGaloisNs3002) ρ (artin_galois_prop_lem_1462 hP) (inf_place_fin_place_eq_zero_lem P) inferInstance h_step_hyp_2784 h_step_hyp_45850
      (fun j => (h_step_hyp_53930 j).1) h_mem_hyp_4030 ((map_ne_zero _).2 h_ne_zero_hyp_1628) (fun j => (h_step_hyp_53930 j).2 _ trivial h_step_hyp_18036)
      (h_step_hyp_8886 ▸ (isIntegral_algebraMap (x := (⟨_, hcR⟩ : R))).mul (h_step_hyp_13274.pow e)) hint
    obtain ⟨u', hu'⟩ := log_height_le_lem_26 _ h_step_hyp_10438 fun a ha h => h_step_hyp_63000 _ (h_step_hyp_21846 a g hng h ((h_eq_hyp_4800 _).2 ha))
    have h_lt_hyp_1466 : P.matrixDetDef_90 u' ^ e ≠ 0 := fun h0 => by
      rw [← map_pow, h0, map_zero, le_zero_iff, Valuation.zero_iff] at hu'
      exact hf hu'
    rw [← map_pow, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h_lt_hyp_1466)), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap] at hu'
    have h_det_mem_hyp_2 : (matrixDef_412 h_eq_hyp_2100 u').det ∈ O₁ := det_card_mem_of_submodule_matrix_lem O₁ _ fun a j => hF₁ (eqv j) (u' a)
    have h_prod_hyp_18 : ∏ c, α (P.x (T c)) = (α (P.matrixDetDef_90 (P.x ∘ T)))⁻¹ := by
      rw [prod_eq_lem_342 hT, map_prod, ← Finset.prod_inv_distrib]
      simp only [map_inv₀, inv_inv]
    have h_step_hyp_48280 : α (P.matrixDetDef_90 u') ^ e ≠ 0 := by
      rw [← map_pow]
      exact (map_ne_zero _).2 h_lt_hyp_1466
    have key : ρ = α (f / P.matrixDetDef_90 u' ^ e) * (matrixDef_412 h_eq_hyp_2100 u').det ^ e := by
      rw [det_prod_eq_lem_2 ext hP hT h_eq_hyp_2100 u', ← h_eq_hyp_4166, hρ, h_step_hyp_7586, ← hα, h_prod_hyp_18]
      simp only [map_inv₀, map_mul, map_pow, map_div₀, mul_pow, inv_pow]
      field_simp
    exact h_step_hyp_5844 (key ▸ O₁.mul_mem _ _ hu' (O₁.pow_mem h_det_mem_hyp_2 e))
  have h_supp_ne_hyp : α (P.matrixDetDef_90 u) ≠ 0 := (map_ne_zero _).2 hu0
  have key : α (f / P.matrixDetDef_90 u ^ e) = ρ * X.det ^ e := by
    rw [hρ, mul_assoc, ← mul_pow, ← hrel]
    simp only [map_inv₀, map_mul, map_pow, map_div₀, div_pow]
    field_simp
  rw [key]
  exact O'.mul_mem _ _ h_step_hyp_55614 (O'.pow_mem h_step_hyp_8800 e)

theorem matrix_linear_eq_lem_4206 : IsCoreArithmeticEqPred1292 := by
  intro dual ext pole G G' hL witt_subspace_eq_of_mvpoly_poly_lem_350 combinatorics_graph_eq_lem_5172 alg model s d m N X e hy he hm f hfe diff_on_diff_exists_lem_8 O hO
  have hG := hL.1
  have hs : s ≤ G (G s) := hG.core_arithmetic_le_lem_262 2 s
  have h₀ : MvPolynomial.aeval (X.y ∘ Fin.succ) (1 : MvPolynomial (Fin (d + 1)) ℤ) ≠ 0 := by simp
  have hP := X.artin_galois_eq_lem_8160 (MvPolynomial.isHomogeneous_one _ _) h₀ (s := G (G s))
    ⟨hy.1.trans hs, fun a => PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 (hy.2 a) hs⟩
    ⟨by simp, by simpa [MvPolynomial.support_one] using Nat.one_le_two_pow⟩
  have hn : X.n ≤ G' s := hL.le (i := 2) (abs_le_lem_20 hP).1 (by norm_num)
  by_cases hf : f = 0
  · exact ⟨X.τ, ⟨hn, fun i => PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 (hy.2 _) (hL.le (i := 0) le_rfl (by norm_num))⟩,
      by simp [ConvexMeasureNs2086.Le, hf]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hfe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (e i)
  have coreArithmeticDef_1336 : e i ≠ 0 := fun h0 => by
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    simp [h₁] at hi₀
  let E : ArtinGaloisNs758 := ⟨X.K, Fin X.n, X.τ, X.basis.1⟩
  obtain ⟨u, hu, hle⟩ := matrix_linear_prop_lem_320 dual ext pole hG witt_subspace_eq_of_mvpoly_poly_lem_350 combinatorics_graph_eq_lem_5172 alg model hP (X.matrixSumDef_8 _ h₀) (hm.trans hs)
    (b := (e i)⁻¹) (by simpa only [X.mvpoly_poly_ne_zero_lem_28] using
      PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 (witt_subspace_prop_lem_806 witt_subspace_eq_of_mvpoly_poly_lem_350 E (he.2 i)) (hG.core_arithmetic_le_lem_36 _).le)
    (inv_ne_zero coreArithmeticDef_1336) O hO (f := ∑ j, c j • e j) (by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, ← div_eq_mul_inv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
      · simpa only [X.mvpoly_poly_ne_zero_lem_28] using artin_galois_prop_lem_2760 hG witt_subspace_eq_of_mvpoly_poly_lem_350 E (he.2 j) (he.2 i)
      · rw [← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ (hi j) zero_le) hf
    (fun O₁ h _ => by simpa only [X.abelian_heights_eq_lem_1862, ConvexMeasureNs2086.Le] using diff_on_diff_exists_lem_8 O₁ h)
  refine ⟨u, ⟨hn, fun l => ?_⟩, by simpa only [X.abelian_heights_eq_lem_1862, ConvexMeasureNs2086.Le] using hle⟩
  simpa only [X.mvpoly_poly_ne_zero_lem_28] using PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 (hu l) (hL.le (i := 8) le_rfl (by norm_num))

end Arithmetic2.MilnorWood.PolynomialRingsNs966
