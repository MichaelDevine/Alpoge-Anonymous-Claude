module
public import Proofs.ArtinGalois.ArtinGaloisNs2334Le56
public import Proofs.MatrixLinear.ArtinGaloisNs2334CombinatoricsGraphLe
public import Proofs.ArtinGalois.ArtinGaloisNs2334Matrix412
public import Proofs.ArtinGalois.ArtinGaloisNs2334ArtinGalois1734

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
open AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768.HeightTransfer ArtinGaloisNs2334

private theorem matrix_linear_eq_lem_2312 {L : Type} [Field L] (x y z p d : L) (e : ℕ) (hy : y ≠ 0)
    (hz : z ^ e ≠ 0) : (x * p⁻¹ ^ e)⁻¹ * d ^ e = y / x * (z * p * d) ^ e * (y * z ^ e)⁻¹ := by
  have h₁ : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  have h₂ : z ^ e * (z ^ e)⁻¹ = 1 := mul_inv_cancel₀ hz
  calc (x * p⁻¹ ^ e)⁻¹ * d ^ e = x⁻¹ * p ^ e * d ^ e * (y * y⁻¹) * (z ^ e * (z ^ e)⁻¹) := by
        rw [h₁, h₂, inv_pow, mul_inv, inv_inv]
        ring
    _ = y / x * (z * p * d) ^ e * (y * z ^ e)⁻¹ := by ring

theorem matrix_linear_eq_lem_1660 : ArtinGaloisNs2334 := by
  classical
  intro dual ext pole G G' hL witt_subspace_eq_of_mvpoly_poly_lem_350 combinatorics_graph_eq_lem_5172 alg model g P T s nb e t b hP hT he ht hb polynomial_rings_eq_lem_496 log_height_le_lem_26 O hO
  have hG := hL.1
  set α := algebraMap P.K (AlgebraicClosure P.K) with hα
  set matrixLinearDef_936 := G^[4] g with hg0
  have lv : ∀ i ≤ 4, G^[i] g ≤ matrixLinearDef_936 := fun i hi => combinatorics_graph_le_lem_1586 hG g hi
  have h_step_hyp_2866 : G (G matrixLinearDef_936) ≤ G' g := (combinatorics_graph_le_lem_1586 hG g (by norm_num : 6 ≤ 99)).trans (hL.2 g)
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
  obtain ⟨i₀, hi₀⟩ := polynomial_rings_eq_lem_496
  have : Nonempty (Fin nb) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (b i)
  have matrix_linear_eq_lem_7622 : b i ≠ 0 := by
    intro h0
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hi₀ h₁
  refine ⟨u, i, fun l => PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 (h_step_hyp_39884 l) h_step_hyp_2866, hu0, ?_⟩
  have coeff_ne_zero_of_val_lem : b i * P.matrixDetDef_90 u ^ e ≠ 0 := mul_ne_zero matrix_linear_eq_lem_7622 (pow_ne_zero _ hu0)
  rw [Valuation.one_le_val_iff _ coeff_ne_zero_of_val_lem, O.valuation_le_one_iff]
  obtain ⟨O', h_eq_hyp_4800⟩ := PolynomialRingsNs858.CoreArithmeticNs2054.tensor_liouville_iff_lem_76 O
  rw [← h_eq_hyp_4800]
  have h_step_hyp_44922 := PolynomialRingsNs858.CoreArithmeticNs2054.schemes_curves_prop_lem_1384 hP
  let E : ArtinGaloisNs758 := ⟨AlgebraicClosure P.K, Fin P.n, α ∘ P.x ∘ T, h_step_hyp_44922.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = α q from (map_ratCast _ q).symm, h_eq_hyp_4800]
    exact hO.1 q
  choose D hD using fun l => PolynomialRingsNs858.CoreArithmeticNs2054.schemes_curves_eq_lem_546
    (PolynomialRingsNs858.CoreArithmeticNs2054.sumDef_398 P u l)
  have prop_fld_2140 : ∀ l z, AlgOfSize (G matrixLinearDef_936) (α ∘ P.x ∘ T) z → D l z / z ∈ O' := fun l z hz =>
    artin_galois_prop_lem_1734 alg h_step_hyp_44922 O O' h_eq_hyp_4800 hO.1 (hn.trans (hng.trans hgA))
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
  set ρ := α (b i * P.matrixDetDef_90 (P.x ∘ T) ^ e)⁻¹ * polynomial_rings_eq_lem_3844 ^ e with hρ
  have h_step_hyp_55614 : ρ ∈ O' := by
    set ArtinGaloisNs3002 := b i * P.matrixDetDef_90 (P.x ∘ T) ^ e with h_step_hyp_7586
    have h_ne_zero_hyp_1628 : ArtinGaloisNs3002 ≠ 0 := mul_ne_zero matrix_linear_eq_lem_7622 (pow_ne_zero _ h_mem_hyp_3202)
    have h_mem_hyp_1780 : polynomial_rings_eq_lem_3844 ∈ O' := PolynomialRingsNs858.ArtinGaloisNs12.artin_galois_mem_lem_1300 O' R h_step_hyp_18912 h_step_hyp_13274
    by_cases hψ : ArtinGaloisNs3002⁻¹ ∈ O
    · exact O'.mul_mem _ _ ((h_eq_hyp_4800 _).2 hψ) (O'.pow_mem h_mem_hyp_1780 e)
    have h_mem_hyp_2176 : ArtinGaloisNs3002 ∈ O := by
      simpa using (O.mem_or_inv_mem ArtinGaloisNs3002⁻¹).resolve_left hψ
    have h_step_hyp_54428 : AlgOfSize matrixLinearDef_936 (P.x ∘ T) ArtinGaloisNs3002 := by
      have h := prod_prop_lem_10 hG witt_subspace_eq_of_mvpoly_poly_lem_350 hP he (hb i)
      rw [← prod_eq_lem_342 hT] at h
      exact PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 h (lv 3 (by norm_num))
    have h_mem_hyp_4030 : α ArtinGaloisNs3002 ∈ R := h_step_hyp_21846 ArtinGaloisNs3002 matrixLinearDef_936 le_rfl h_step_hyp_54428 ((h_eq_hyp_4800 _).2 h_mem_hyp_2176)
    have h_step_hyp_18036 : AlgOfSize matrixLinearDef_936 E.y (α ArtinGaloisNs3002) :=
      (PolynomialRingsNs858.CoreArithmeticNs2054.schemes_curves_iff_lem_208 _ _ _).2 h_step_hyp_54428
    by_cases hint : IsIntegral R ρ
    · exact PolynomialRingsNs858.ArtinGaloisNs12.artin_galois_mem_lem_1300 O' R h_step_hyp_18912 hint
    exfalso
    have h_step_hyp_8886 : α ArtinGaloisNs3002 * ρ = polynomial_rings_eq_lem_3844 ^ e := by
      rw [hρ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h_ne_zero_hyp_1628, map_one, one_mul]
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
      (h_step_hyp_8886 ▸ h_step_hyp_13274.pow e) hint
    have hcont : SchemesCurvesSchemeNs (O₁.comap α) t := by
      refine ⟨fun q => ?_, fun j => ?_⟩
      · rw [ValuationSubring.mem_comap, map_ratCast]
        exact h_step_hyp_63000 _ (by simpa using R.algebraMap_mem q)
      · rw [ValuationSubring.mem_comap]
        exact h_step_hyp_63000 _ (h_step_hyp_21846 _ g hng (ht j) ((h_eq_hyp_4800 _).2 (hO.2 j)))
    obtain ⟨u', i', hu'⟩ := log_height_le_lem_26 _ h_step_hyp_10438 hcont
    set a' := b i' * P.matrixDetDef_90 u' ^ e with ha'
    have h_lt_hyp_2124 : a' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu'
      exact absurd hu' (by simp)
    have h_mem_hyp_4286 : α a'⁻¹ ∈ O₁ := by
      rw [Valuation.one_le_val_iff _ h_lt_hyp_2124, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.mem_comap] at hu'
      exact hu'
    have h_eq_hyp_4880 : α (b i' / b i) ∈ O₁ := by
      refine h_step_hyp_63000 _ (h_step_hyp_21846 _ (G (G g)) (lv 2 (by norm_num)) (artin_galois_prop_lem_2760 hG witt_subspace_eq_of_mvpoly_poly_lem_350 E₀ (hb i') (hb i))
        ((h_eq_hyp_4800 _).2 ?_))
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi i') zero_le
    have h_det_mem_hyp_2 : (matrixDef_412 h_eq_hyp_2100 u').det ∈ O₁ := det_card_mem_of_submodule_matrix_lem O₁ _ fun a j => hF₁ (eqv j) (u' a)
    have h_prod_hyp_18 : α (P.matrixDetDef_90 (P.x ∘ T)) = (∏ c, α (P.x (T c)))⁻¹ := by
      rw [prod_eq_lem_342 hT, map_prod, ← Finset.prod_inv_distrib]
      simp only [map_inv₀]
    have h_eq_hyp_3234 : α (b i') ≠ 0 := (map_ne_zero _).2 (left_ne_zero_of_mul h_lt_hyp_2124)
    have h_step_hyp_48280 : α (P.matrixDetDef_90 u') ^ e ≠ 0 := by
      rw [← map_pow]
      exact (map_ne_zero _).2 (right_ne_zero_of_mul h_lt_hyp_2124)
    have key : ρ = α (b i' / b i) * (matrixDef_412 h_eq_hyp_2100 u').det ^ e * α a'⁻¹ := by
      rw [det_prod_eq_lem_2 ext hP hT h_eq_hyp_2100 u', ← h_eq_hyp_4166, hρ, h_step_hyp_7586, ha']
      simp only [hα, map_inv₀, map_mul, map_pow, map_div₀] at h_prod_hyp_18 ⊢
      rw [h_prod_hyp_18]
      exact matrix_linear_eq_lem_2312 _ _ _ _ _ e h_eq_hyp_3234 h_step_hyp_48280
    exact h_step_hyp_5844 (key ▸ O₁.mul_mem _ _ (O₁.mul_mem _ _ h_eq_hyp_4880 (O₁.pow_mem h_det_mem_hyp_2 e)) h_mem_hyp_4286)
  have h_supp_ne_hyp : α (P.matrixDetDef_90 u) ≠ 0 := (map_ne_zero _).2 hu0
  have h_step_hyp_45250 : α (P.matrixDetDef_90 (P.x ∘ T)) ≠ 0 := (map_ne_zero _).2 h_mem_hyp_3202
  have h₁ : (α (P.matrixDetDef_90 u))⁻¹ = polynomial_rings_eq_lem_3844 * X.det / α (P.matrixDetDef_90 (P.x ∘ T)) := by
    rw [← hrel, map_div₀]
    field_simp
  have key : α (b i * P.matrixDetDef_90 u ^ e)⁻¹ = ρ * X.det ^ e := by
    rw [hρ, map_inv₀, map_inv₀, map_mul, map_mul, map_pow, map_pow, mul_inv, ← inv_pow, h₁, div_pow,
      mul_pow]
    ring
  rw [key]
  exact O'.mul_mem _ _ h_step_hyp_55614 (O'.pow_mem h_step_hyp_8800 e)

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
