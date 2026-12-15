module
public import Proofs.WittSubspace.CompleteVarietiesWittSubspace994
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry NumberField Module TopologicalSpace Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

namespace WittSubspaceNs1014

private theorem matrix_linear_ne_zero_of_matrix_lem {k : Type} [Field k] (V : SchemesCurvesPointsNs k)
    (hrank : Module.rank V.K Ω[V.K⁄k] = V.dim) {h_step_hyp_41136 : ⋀[V.K]^V.dim Ω[V.K⁄k]} (h₀ : h_step_hyp_41136 ≠ 0)
    (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : ∃ f : V.K, f • h_step_hyp_41136 = ω := by
  have : Module.Finite V.K Ω[V.K⁄k] := Module.finite_of_rank_eq_nat hrank
  have hfin : finrank V.K (⋀[V.K]^V.dim Ω[V.K⁄k]) = 1 := by
    rw [exteriorPower.finrank_eq, Module.finrank_eq_of_rank_eq hrank, Nat.choose_self]
  exact (finrank_eq_one_iff_of_nonzero' h_step_hyp_41136 h₀).1 hfin ω

private theorem log_supp_eq_lem_6 (hPL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F]
    {ι : Type} [Finite ι] [Nonempty ι] (x : ι → F) :
    (Function.support fun w : Place F => Real.log (⨆ i, w.norm (x i))).Finite := by
  refine (Set.finite_iUnion fun i : {i // x i ≠ 0} => ((hPL F).2.2.1 (x i) i.2).1).subset ?_
  intro w hw
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (x i))
  rw [Function.mem_support, ← hi] at hw
  have hx : x i ≠ 0 := fun h => hw (by rw [h, ((hPL F).1 w 0 0).2.2.2.1.2 rfl, Real.log_zero])
  exact Set.mem_iUnion.2 ⟨⟨i, hx⟩, fun h => hw (by rw [h, Real.log_one])⟩

private theorem log_supp_eq_lem_8 (hPL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F]
    (N : ℕ+) : (Function.support fun w : Place F => Real.log (w.bound N)).Finite := by
  refine ((hPL F).2.2.1 ((N : ℕ) : F) (Nat.cast_ne_zero.2 N.ne_zero)).1.subset ?_
  intro w hw h
  apply hw
  change Real.log (w.bound N) = 0
  rw [show w.bound N = 1 by simp only [Place.bound]; rw [h]; simp]
  exact Real.log_one

private theorem log_le_lem_502 (hPL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F]
    (w : Place F) (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg ((hPL F).2.1 w N N).1

private theorem sum_eq_of_supp_lem_8 {α : Type} {f g h e : α → ℝ} (c : ℝ) (hf : f.support.Finite)
    (hg : g.support.Finite) (hh : h.support.Finite) (he : e.support.Finite) :
    ∑ᶠ x, (f x + g x + c * h x + e x) = ∑ᶠ x, f x + ∑ᶠ x, g x + c * ∑ᶠ x, h x + ∑ᶠ x, e x := by
  have hch : (Function.support fun x => c * h x).Finite :=
    hh.subset fun x hx => right_ne_zero_of_mul hx
  have hfg : (Function.support fun x => f x + g x).Finite :=
    (hf.union hg).subset (Function.support_add _ _)
  rw [finsum_add_distrib ((hfg.union hch).subset (Function.support_add _ _)) he,
    finsum_add_distrib hfg hch, finsum_add_distrib hf hg, mul_finsum]

private theorem supp_eq_lem_28 {α : Type} {f g h e : α → ℝ} (c : ℝ) (hf : f.support.Finite)
    (hg : g.support.Finite) (hh : h.support.Finite) (he : e.support.Finite) :
    (Function.support fun x => f x + g x + c * h x + e x).Finite := by
  refine ((hf.union hg).union (hh.union he)).subset fun x hx => ?_
  by_contra hn
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
  exact hx (by simp [hn.1.1, hn.1.2, hn.2.1, hn.2.2])

end WittSubspaceNs1014

open WittSubspaceNs1014 in
theorem witt_subspace_eq_lem_2148 : WittSubspaceNs1014 := by
  intro hPL h_le_hyp_7008 h_le_hyp_2188 hCE hSB hHG h_det_ne_zero_hyp_60 h_le_hyp_3118 h_eq_hyp_4562 h_le_hyp_3870 h_eq_hyp_7050 h_mem_hyp_232 h_discr_finrank_eq_hyp_2 h_dvd_hyp_170 k _ _ V D hD a N ω hω r ε hε
  classical
  obtain ⟨-, K, h_step_hyp_41136, hK⟩ := hCE k (wittSubspaceDef_994 V)
  obtain ⟨D', h_step_hyp_29706, h_step_hyp_38982, h_step_hyp_50576⟩ := h_eq_hyp_4562 k (wittSubspaceDef_994 V) D hD
  obtain ⟨A, h_le_hyp_2816, h_step_hyp_42142⟩ := h_le_hyp_3870 k V
  obtain ⟨h_step_hyp_62784, h_eq_hyp_1922⟩ := h_le_hyp_7008 k (wittSubspaceDef_994 V) K
  obtain ⟨discrLogAbsDef_6, h_le_hyp_15032⟩ := h_le_hyp_7008 k (wittSubspaceDef_994 V) D'
  obtain ⟨abelianHeightsDef_64, h_step_hyp_25724⟩ := h_le_hyp_7008 k (wittSubspaceDef_994 V) A
  choose f hf using fun i => matrix_linear_ne_zero_of_matrix_lem (wittSubspaceDef_994 V) (h_le_hyp_3118 k _) hK.1 (ω i)
  have h_step_hyp_7254 : ∀ i x, PolynomialRingsNs314 x (f i * (K.eqn x * D'.eqn x * A.eqn x ^ a)) := fun i =>
    h_mem_hyp_232 k V D K D' A h_step_hyp_41136 a (f i) hK h_step_hyp_29706 h_le_hyp_2816 (by rw [hf i]; exact hω i)
  have h_step_hyp_48716 : ∀ i : {i // f i ≠ 0}, ∃ (Z : Closeds V.X) (M : ℕ+), Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : (wittSubspaceDef_994 V).CoreArithmeticNs62 F)
        (w : Place F), P.pt ∉ Z → Real.log (w.norm (P.value_2 (f i))) ≤
          h_step_hyp_62784 F P w + discrLogAbsDef_6 F P w + a * abelianHeightsDef_64 F P w + Real.log (w.bound M) := by
    intro i
    obtain ⟨Z, M, IsConvexMeasureExistsPred82, hb⟩ := hSB k (wittSubspaceDef_994 V) (Fin 3) ![K, D', A] ![h_step_hyp_62784, discrLogAbsDef_6, abelianHeightsDef_64]
      ![1, 1, (a : ℤ)] (f i) (by intro j; fin_cases j; exacts [h_eq_hyp_1922, h_le_hyp_15032, h_step_hyp_25724]) i.2
      (by
        intro x
        rw [Fin.prod_univ_three]
        change PolynomialRingsNs314 x (f i * (K.eqn x ^ (1 : ℤ) * D'.eqn x ^ (1 : ℤ) * A.eqn x ^ (a : ℤ)))
        rw [zpow_one, zpow_one, zpow_natCast]
        exact h_step_hyp_7254 i x)
    refine ⟨Z, M, IsConvexMeasureExistsPred82, fun F _ _ _ P w hP => ?_⟩
    have hbw := hb F P w hP
    rw [Fin.sum_univ_three] at hbw
    refine hbw.trans_eq ?_
    change ((1 : ℤ) : ℝ) * h_step_hyp_62784 F P w + ((1 : ℤ) : ℝ) * discrLogAbsDef_6 F P w + ((a : ℤ) : ℝ) * abelianHeightsDef_64 F P w + _ = _
    push_cast
    ring
  choose PolynomialRingsNs988 ArtinGaloisNs2070 h_le_hyp_12500 hMs using h_step_hyp_48716
  obtain ⟨val_fld_4958, polynomial_rings_le_lem_644, h_lt_hyp_20⟩ := h_det_ne_zero_hyp_60 k (wittSubspaceDef_994 V)
  obtain ⟨matrixDef_674, h_step_hyp_21332, hu⟩ := val_fld_4958 ((Set.range fun i : {i // f i ≠ 0} => f i) ∪
      Set.range fun i => V.coord i / V.coord 0) ((Set.finite_range _).union (Set.finite_range _))
    (by
      rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact i.2 hi
      · exact div_ne_zero (V.core_arithmetic_ne_zero_lem_780 i) (V.core_arithmetic_ne_zero_lem_780 0) hi)
  obtain ⟨h_step_hyp_57438, h_eq_hyp_4722, hKs⟩ := polynomial_rings_le_lem_644 K
  obtain ⟨wittSubspaceDef_422, h_mem_hyp_714, hAs⟩ := polynomial_rings_le_lem_644 A
  obtain ⟨IsMvpolyPolyMvpolyEqZeroPred4, ConvexMeasureNs918, h_disjoint_hyp_40, hB⟩ := h_discr_finrank_eq_hyp_2 k V D D' discrLogAbsDef_6 hD h_step_hyp_29706 h_le_hyp_15032
  have hAx : ∀ x : V.X, ∃ b, x ∈ (V.artin_galois_eq_lem_7100 b).1 ∧
      IsUnitAt (V := wittSubspaceDef_994 V) x ((V.coord 0 / V.coord b) / A.eqn x) := fun x =>
    let ⟨b, hb⟩ := V.prop_fld_1276 x
    ⟨b, hb, h_le_hyp_2816 b x hb⟩
  have h_step_hyp_43652 : ∀ (x : V.X) (b i : Fin (V.M + 1)), V.coord i / V.coord 0 * A.eqn x =
      V.coord i / V.coord b * ((V.coord 0 / V.coord b) / A.eqn x)⁻¹ := by
    intro x b i
    have := V.core_arithmetic_ne_zero_lem_780 0
    have := V.core_arithmetic_ne_zero_lem_780 b
    have := A.schemes_curves_ne_zero_lem_142 x
    field_simp
  obtain ⟨IsPolynomialRingsExistsPred32, IsSubmoduleIffPred60, PolynomialRingsMapsNs, h_step_hyp_13196, hH⟩ := hHG k (wittSubspaceDef_994 V) A abelianHeightsDef_64 (V.M + 1)
    (fun i => V.coord i / V.coord 0) h_step_hyp_25724
    (fun i x => by
      obtain ⟨b, hb, hu⟩ := hAx x
      rw [pow_one, h_step_hyp_43652 x b i]
      exact (localRing x).mul_mem ((V.mvpoly_poly_eq_lem_1330 b x).1 hb i) hu.2.2)
    (fun x => by
      obtain ⟨b, hb, hu⟩ := hAx x
      refine ⟨b, ?_⟩
      rw [h_step_hyp_43652 x b b, div_self (V.core_arithmetic_ne_zero_lem_780 b), one_mul]
      exact hu.core_arithmetic_eq_lem_90)
  obtain ⟨h_step_hyp_28148, h_step_hyp_33336, h_step_hyp_34966⟩ := h_lt_hyp_20 {i // f i ≠ 0} PolynomialRingsNs988 h_le_hyp_12500
  obtain ⟨IsPolynomialRingsMemPred8, h_step_hyp_16490, h_step_hyp_45640⟩ := h_dvd_hyp_170 k (wittSubspaceDef_994 V) K A 1 (fun _ => D') ⟨h_step_hyp_41136, hK⟩ h_step_hyp_42142
    (fun _ => h_step_hyp_38982) r ε hε
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_prod_le_hyp_14⟩ := h_lt_hyp_20 (Fin 7) ![IsPolynomialRingsMemPred8, h_step_hyp_28148, matrixDef_674, h_step_hyp_57438, wittSubspaceDef_422, IsMvpolyPolyMvpolyEqZeroPred4, IsPolynomialRingsExistsPred32]
    (by intro i; fin_cases i; exacts [h_step_hyp_16490, h_step_hyp_33336, h_step_hyp_21332, h_eq_hyp_4722, h_mem_hyp_714, h_disjoint_hyp_40, h_step_hyp_13196])
  obtain ⟨C₁, hC₁⟩ := h_step_hyp_45640 h_step_hyp_62784 abelianHeightsDef_64 (fun _ => discrLogAbsDef_6) h_eq_hyp_1922 h_step_hyp_25724 (fun _ => h_le_hyp_15032)
  refine ⟨Z, C₁ + 2 * finrank ℚ k * (Real.log ((∏ i, ArtinGaloisNs2070 i : ℕ+) : ℕ) + Real.log (ConvexMeasureNs918 : ℕ)) +
    (a + ε) * PolynomialRingsMapsNs, IsConvexMeasureExistsPred82, ?_⟩
  intro F _ _ _ hr P h_le_hyp_2190 h_step_hyp_56208 y z hy hz
  have hnot : ∀ i, P.pt ∉ ![IsPolynomialRingsMemPred8, h_step_hyp_28148, matrixDef_674, h_step_hyp_57438, wittSubspaceDef_422, IsMvpolyPolyMvpolyEqZeroPred4, IsPolynomialRingsExistsPred32] i := fun i h => h_le_hyp_2190 (h_prod_le_hyp_14 i h)
  obtain ⟨P', h_step_hyp_26244, hP'⟩ := h_eq_hyp_7050 k V F P
  have h_step_hyp_10226 : P'.pt ∉ IsPolynomialRingsMemPred8 := h_step_hyp_26244 ▸ hnot 0
  have h_step_hyp_55824 : P'.pt ∉ h_step_hyp_28148 := h_step_hyp_26244 ▸ hnot 1
  have h_val_hyp_196 : P'.pt ∉ matrixDef_674 := h_step_hyp_26244 ▸ hnot 2
  have hPK : P'.pt ∉ h_step_hyp_57438 := h_step_hyp_26244 ▸ hnot 3
  have h_step_hyp_15192 : P'.pt ∉ wittSubspaceDef_422 := h_step_hyp_26244 ▸ hnot 4
  have h_le_hyp_15198 : P'.pt ∉ IsMvpolyPolyMvpolyEqZeroPred4 := h_step_hyp_26244 ▸ hnot 5
  have h_step_hyp_35220 : P'.pt ∉ IsPolynomialRingsExistsPred32 := h_step_hyp_26244 ▸ hnot 6
  obtain ⟨c, hc, hyc⟩ := hP' (Fin (V.M + 1)) V.K (V.coord 0) (fun i => V.coord i / V.coord 0) y
    (V.core_arithmetic_ne_zero_lem_780 0) (fun i => Or.inr (hu _ (hnot 2) _ (Or.inr ⟨i, rfl⟩)))
    (by
      convert hy using 1
      funext i
      rw [smul_eq_mul, div_mul_cancel₀ _ (V.core_arithmetic_ne_zero_lem_780 0)])
  obtain ⟨c', hc', deriv_card_coeff_prop_lem⟩ := hP' (Fin (N + 1)) _ h_step_hyp_41136 f z hK.1
    (fun i => by
      by_cases h : f i = 0
      exacts [Or.inl h, Or.inr (hu _ (hnot 2) _ (Or.inl ⟨⟨i, h⟩, rfl⟩))])
    (by
      convert hz using 1
      funext i
      exact hf i)
  have h_step_hyp_21172 : z ≠ 0 := by
    obtain ⟨-, b, -, -, ⟨i, hi⟩, hzb⟩ := hz
    intro h0
    have h1 := congr_fun h0 i
    rw [hzb i] at h1
    exact (hi.map (P.iso.toRingHom.comp (V.X.residue P.pt).hom)).ne_zero h1
  have hx0 : (fun i => P'.value_2 (f i)) ≠ 0 := fun h => h_step_hyp_21172 (by
    rw [deriv_card_coeff_prop_lem]
    exact (congrArg (c' • ·) h).trans (smul_zero c'))
  have h_step_hyp_8582 : P'.value_2 0 = 0 := by simpa using P'.artin_galois_eq_lem_1346 0
  have h_lt_hyp_842 : (0 : ℝ) < finrank k F := by
    have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact_mod_cast Module.finrank_pos
  have h_step_hyp_3190 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have hsK := h_le_hyp_2188 k _ K h_step_hyp_62784 h_eq_hyp_1922 F P' fun h => hPK (hKs h)
  have h_eq_hyp_5872 := h_le_hyp_2188 k _ D' discrLogAbsDef_6 h_le_hyp_15032 F P' (by rw [h_step_hyp_50576, h_step_hyp_26244]; exact h_step_hyp_56208)
  have hsA := h_le_hyp_2188 k _ A abelianHeightsDef_64 h_step_hyp_25724 F P' fun h => h_step_hyp_15192 (hAs h)
  have h_step_hyp_15528 : ∀ (w : Place F) (j : {i // f i ≠ 0}),
      Real.log (w.bound (ArtinGaloisNs2070 j)) ≤ Real.log (w.bound (∏ i, ArtinGaloisNs2070 i)) := by
    intro w j
    rw [← Finset.mul_prod_erase Finset.univ ArtinGaloisNs2070 (Finset.mem_univ j), ((hPL F).2.1 w _ _).2.1]
    have h1 := ((hPL F).2.1 w (ArtinGaloisNs2070 j) 1).1
    have h2 := ((hPL F).2.1 w (∏ i ∈ Finset.univ.erase j, ArtinGaloisNs2070 i) 1).1
    exact Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) h2)
  have h_step_hyp_14294 : ∀ w : Place F, Real.log (⨆ i, w.norm (P'.value_2 (f i))) ≤
      h_step_hyp_62784 F P' w + discrLogAbsDef_6 F P' w + a * abelianHeightsDef_64 F P' w + Real.log (w.bound (∏ i, ArtinGaloisNs2070 i)) := by
    intro w
    obtain ⟨i, hi⟩ : ∃ i, w.norm (P'.value_2 (f i)) = ⨆ j, w.norm (P'.value_2 (f j)) :=
      exists_eq_ciSup_of_finite
    rw [← hi]
    have h_eq_hyp_7176 : P'.value_2 (f i) ≠ 0 := by
      intro h0
      apply hx0
      funext j
      change P'.value_2 (f j) = 0
      have hle : w.norm (P'.value_2 (f j)) ≤ w.norm (P'.value_2 (f i)) := by
        rw [hi]
        exact le_ciSup (Set.finite_range fun j => w.norm (P'.value_2 (f j))).bddAbove j
      rw [h0, ((hPL F).1 w 0 0).2.2.2.1.2 rfl] at hle
      exact ((hPL F).1 w _ 0).2.2.2.1.1 (le_antisymm hle ((hPL F).1 w _ 0).2.2.1)
    have hfi : f i ≠ 0 := fun h => h_eq_hyp_7176 (by rw [h, h_step_hyp_8582])
    exact (hMs ⟨i, hfi⟩ F P' w fun h => h_step_hyp_55824 (h_step_hyp_34966 ⟨i, hfi⟩ h)).trans
      (by linarith [h_step_hyp_15528 w ⟨i, hfi⟩])
  have hsN := log_supp_eq_lem_8 hPL (F := F) (∏ i, ArtinGaloisNs2070 i)
  have e1 : Height.logHeight z = ∑ᶠ w : Place F, Real.log (⨆ i, w.norm (P'.value_2 (f i))) := by
    rw [deriv_card_coeff_prop_lem, Height.logHeight_smul_eq_logHeight _ hc']
    exact (hPL F).2.2.2.2 _ _ hx0
  have e2 : ∑ᶠ w : Place F, Real.log (⨆ i, w.norm (P'.value_2 (f i))) ≤ ∑ᶠ w, h_step_hyp_62784 F P' w +
      ∑ᶠ w, discrLogAbsDef_6 F P' w + a * ∑ᶠ w, abelianHeightsDef_64 F P' w +
        2 * finrank ℚ F * Real.log ((∏ i, ArtinGaloisNs2070 i : ℕ+) : ℕ) := by
    rw [← (hPL F).2.2.2.1 (∏ i, ArtinGaloisNs2070 i), ← sum_eq_of_supp_lem_8 (a : ℝ) hsK h_eq_hyp_5872 hsA hsN]
    exact finsum_le_finsum (log_supp_eq_lem_6 hPL fun i => P'.value_2 (f i))
      (supp_eq_lem_28 _ hsK h_eq_hyp_5872 hsA hsN) h_step_hyp_14294
  obtain ⟨h_step_hyp_23680, h_mem_hyp_2510⟩ := hB F P' c h_le_hyp_15198 hc
  let T : Finset (Place F) :=
    Finset.univ.image Sum.inl ∪ h_step_hyp_23680.toFinset.image fun v => Sum.inr (FinitePlace.mk v)
  have h_le_hyp_10528 : ∑ w ∈ T, w.logNorm = ∑ v ∈ h_step_hyp_23680.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨v, -, h⟩ := Finset.mem_image.1 h2
        exact Sum.inr_ne_inl h),
      Finset.sum_eq_zero (fun w hw => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hw
        rfl),
      zero_add, Finset.sum_image fun v _ v' _ h => FinitePlace.mk_eq_iff.1 (Sum.inr_injective h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    change Real.log (Ideal.absNorm (FinitePlace.mk v).maximalIdeal.asIdeal) = _
    rw [FinitePlace.maximalIdeal_mk]
  have htc : V.idealDef_112 D y =
      (∑ v ∈ h_step_hyp_23680.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank k F := by
    rw [SchemesCurvesNs610.idealDef_112, hyc]
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum _ h_step_hyp_23680
  have h_le_hyp_3478 : ∀ w, discrLogAbsDef_6 F P' w ≤ (T : Set (Place F)).indicator (discrLogAbsDef_6 F P') w +
      Real.log (w.bound ConvexMeasureNs918) := by
    intro w
    by_cases hw : w ∈ T
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hw)]
      linarith [log_le_lem_502 hPL w ConvexMeasureNs918]
    · rw [Set.indicator_of_notMem (fun h => hw (Finset.mem_coe.1 h)), zero_add]
      rcases w with w | w
      · exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))) hw
      · refine h_mem_hyp_2510 w fun h_step_hyp_26672 => hw (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨w.maximalIdeal, h_step_hyp_23680.mem_toFinset.2 h_step_hyp_26672, ?_⟩))
        rw [FinitePlace.mk_maximalIdeal]
  have h_step_hyp_59778 : (Function.support ((T : Set (Place F)).indicator (discrLogAbsDef_6 F P'))).Finite :=
    T.finite_toSet.subset Set.support_indicator_subset
  have h_eq_hyp_3062 := log_supp_eq_lem_8 hPL (F := F) ConvexMeasureNs918
  have matrix_linear_eq_lem_9940 : ∑ᶠ w, discrLogAbsDef_6 F P' w ≤ ∑ w ∈ T, discrLogAbsDef_6 F P' w + 2 * finrank ℚ F * Real.log (ConvexMeasureNs918 : ℕ) := by
    rw [← (hPL F).2.2.2.1 ConvexMeasureNs918, ← finsum_mem_coe_finset, finsum_mem_def,
      ← finsum_add_distrib h_step_hyp_59778 h_eq_hyp_3062]
    exact finsum_le_finsum h_eq_hyp_5872 ((h_step_hyp_59778.union h_eq_hyp_3062).subset (Function.support_add _ _)) h_le_hyp_3478
  have matrix_linear_eq_lem_662 : (∑ᶠ w, h_step_hyp_62784 F P' w) / finrank k F + (∑ w ∈ T, discrLogAbsDef_6 F P' w - ∑ w ∈ T, w.logNorm) /
      finrank k F ≤ discrFinrankLogDef_2 k F + ε * ((∑ᶠ w, abelianHeightsDef_64 F P' w) / finrank k F) + C₁ := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort T]
    exact hC₁ F hr P' h_step_hyp_10226 T fun _ => 0
  have matrix_linear_eq_lem_8308 : (∑ᶠ w, abelianHeightsDef_64 F P' w) / finrank k F ≤ Height.logHeight y / finrank k F + PolynomialRingsMapsNs := by
    have h := (abs_le.1 (hH F P' h_step_hyp_35220).2).2
    unfold SchemesCurvesNs790.height_2 at h
    rw [hyc, Height.logHeight_smul_eq_logHeight _ hc]
    linarith
  unfold discrFinrankLogDef_2 at matrix_linear_eq_lem_662
  rw [htc, e1, ← h_le_hyp_10528]
  have key : (∑ᶠ w : Place F, Real.log (⨆ i, w.norm (P'.value_2 (f i)))) / finrank k F ≤
      (∑ᶠ w, h_step_hyp_62784 F P' w) / finrank k F + (∑ w ∈ T, discrLogAbsDef_6 F P' w) / finrank k F +
        a * ((∑ᶠ w, abelianHeightsDef_64 F P' w) / finrank k F) + 2 * finrank ℚ k *
          (Real.log ((∏ i, ArtinGaloisNs2070 i : ℕ+) : ℕ) + Real.log (ConvexMeasureNs918 : ℕ)) := by
    rw [div_le_iff₀ h_lt_hyp_842, add_mul, add_mul, add_mul, div_mul_cancel₀ _ h_lt_hyp_842.ne',
      div_mul_cancel₀ _ h_lt_hyp_842.ne', mul_assoc (a : ℝ), div_mul_cancel₀ _ h_lt_hyp_842.ne']
    rw [h_step_hyp_3190] at e2 matrix_linear_eq_lem_9940
    nlinarith
  have core_arithmetic_eq_lem_18972 : (a + ε) * ((∑ᶠ w, abelianHeightsDef_64 F P' w) / finrank k F) ≤
      (a + ε) * (Height.logHeight y / finrank k F) + (a + ε) * PolynomialRingsMapsNs := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left matrix_linear_eq_lem_8308 (by positivity)
  rw [sub_div] at matrix_linear_eq_lem_662
  linarith

end Arithmetic2.CompleteVarieties
