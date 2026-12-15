import Proofs.MatrixLinear.AbelianHeightsNs112MatrixLinearLe
import Proofs.WittSubspace.WittSubspaceLawsNs2PrimeSpectrumIdeal

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112

open Module CoreArithmeticNs3662 NumberField DynamicalSetting WittSubspaceNs2 IsDedekindDomain
open scoped Classical

theorem fin_place_finrank_log_ne_zero_lem (pl : WittSubspaceNs188) {E E' : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] [Field E'] [NumberField E']
    [Algebra E' ArtinGaloisStruct462] {T : Ext E'} (D : Below E T) (R : FinitePlace E →₀ ℝ) {M : ℕ} (hM : M ≠ 0) :
    ∃ S : Finset (FinitePlace E'), (∀ v ∈ S, R (D.fin v) ≠ 0) ∧
      finrank ℚ E' * (R.sum (fun l k => k * val_iff_lem_8 l) - finrank ℚ E * Real.log M) ≤
        finrank ℚ E * ∑ v ∈ S, (D.t v * (R (D.fin v) * val_iff_lem_8 (D.fin v)) + Real.log (v M)) := by
  have hfin : (D.fin ⁻¹' (R.support : Set _)).Finite := R.support.finite_toSet.preimage' fun l _ => D.fibre l
  have hmem : ∀ v, v ∈ hfin.toFinset ↔ R (D.fin v) ≠ 0 := fun v => by simp
  refine ⟨hfin.toFinset, fun v core_arithmetic_eq_lem_15176 => (hmem v).1 core_arithmetic_eq_lem_15176, ?_⟩
  have hs : Function.support (fun l => R l * val_iff_lem_8 l) ⊆ R.support := fun l hl => by
    simpa using left_ne_zero_of_mul hl
  have h1 := D.finrank_sum_eq_of_fin_place_lem _ (R.support.finite_toSet.subset hs)
  rw [finsum_eq_sum_of_support_subset _ hs, finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun v core_arithmetic_eq_lem_15176 =>
    (hmem v).2 (left_ne_zero_of_mul (right_ne_zero_of_mul core_arithmetic_eq_lem_15176))] at h1
  obtain ⟨h2, h3⟩ := (pl.plain E').2.2.2.2 M hM
  have h4 : -(finrank ℚ E' * Real.log M) ≤ ∑ v ∈ hfin.toFinset, Real.log (v M) := by
    rw [← h3, finsum_eq_sum_of_support_subset (s := hfin.toFinset ∪ h2.toFinset) _ fun v core_arithmetic_eq_lem_15176 => by
      simp only [Finset.coe_union, Set.Finite.coe_toFinset]; exact .inr core_arithmetic_eq_lem_15176]
    refine Finset.sum_le_sum_of_subset_of_nonpos' Finset.subset_union_left fun v _ _ => ?_
    refine Real.log_nonpos (apply_nonneg _ _) ?_
    exact IsNonarchimedean.apply_natCast_le_one (f := v.1) (by simp) (map_one _) (FinitePlace.add_le v)
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
  rw [Finset.sum_add_distrib, Finsupp.sum]
  linarith

theorem mvpoly_poly_eq_lem_28 (pl : WittSubspaceNs188) (h_exists_hyp_322 : WittSubspaceLawsNs2.Base) (h_step_hyp_15928 : WittSubspaceLawsNs2.ArtinGaloisDefsNs) (hF : AbelianHeightsStruct180)
    (hSP : ∀ g, 2 ≤ g → SmoothCurve.IsMvpolyPolyFinrankExistsPred72 g) (hM : IsMatrixLinearExistsPred40) (hS : IsLogExistsPred30) (hL : IsFinPlaceIdealLogNeZeroPred) (hD : CombinatoricsGraphDegreesNs) :
    IsPrimeSpectrumIdealNormIdealExistsPred28 fun g _ _ _ C _ e => PrimeSpectrumIdealNormIdealStruct6 C ((2 * g + 1) / (g - 1) * (degree_2 C 2 - degree_2 C 1) + e) ∧
      4 * (g - 1) * degree_2 C 1 ≤ g * (degree_2 C 2 - degree_2 C 1) + e := by
  intro g d ε hg hε
  obtain ⟨n, h_step_hyp_8084, mvpoly_poly_submodule_exists_lem_6⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hm⟩ := hM g n hg
  obtain ⟨M, prop_fld_1538, hs⟩ := hS g N₀
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (|A₀| + 1) * (|h_step_hyp_8084| + 1) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨η, hη, h_step_hyp_33820⟩ : ∃ η : ℝ, 0 < η ∧ (2 * g + 2) * (η * c) = ε :=
    ⟨ε / ((2 * g + 2) * c), by positivity, by field_simp⟩
  obtain ⟨A, hm⟩ := hm η hη
  have hN := Nat.le_self_pow two_ne_zero N₀
  obtain ⟨A₁, h₁⟩ := hD N₀ (33 * N₀ ^ 2) 1 g η hη (by omega) one_pos hg
  obtain ⟨A₂, h₂⟩ := hD N₀ (33 * N₀ ^ 2) 2 g η hη (by omega) two_pos hg
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have MvpolyPolyCardStruct14 := Real.log_natCast_nonneg M
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = d * (|A| + |A₁| + |A₂| + Real.log M) := ⟨_, rfl⟩
  refine ⟨ε * (1 + d) + (8 * g + 2) * B, fun F _ _ C S N hd hgen h_step_hyp_58940 hNe => ?_⟩
  obtain ⟨z, G, matrix_linear_eq_lem_8968, h_eq_hyp_7622⟩ := mvpoly_poly_submodule_exists_lem_6 F C S hd hgen h_step_hyp_58940
  obtain ⟨K, _, _, _, _, j, P, h_step_hyp_61474, h_step_hyp_43076, hH, h_ne_zero_hyp_280, log_height_finrank_le_lem_62⟩ := h_exists_hyp_322 F C n z G matrix_linear_eq_lem_8968
  have hg' : genus ArtinGaloisStruct462 K = g := h_step_hyp_43076.trans hgen
  obtain ⟨X, s, b, V₁, V₂, Z, h_step_hyp_59480, hb, v1, v2, polynomial_rings_eq_lem_5442, hlo⟩ := hm F K P hg'
  obtain ⟨a1, -⟩ := h₁ F K C j h_step_hyp_61474 n P X s b V₁ hg' log_height_finrank_le_lem_62 h_step_hyp_59480 v1
  obtain ⟨-, a2⟩ := h₂ F K C j h_step_hyp_61474 n P X s b V₂ hg' log_height_finrank_le_lem_62 h_step_hyp_59480 v2
  have e1 : degree_2 C 1 ≤ _ := csInf_le (hF F C 1 (hgen ▸ hg) one_pos).2 a1
  have e2 : _ ≤ degree_2 C 2 := le_csInf (hF F C 2 (hgen ▸ hg) two_pos).1 fun h hh => sub_le_iff_le_add.2 (a2 h hh)
  have h_eq_hyp_4166 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_finrank_le_hyp_144 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have h_le_hyp_4022 : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD0 := WittSubspaceLawsNs2.discr_log_abs_le_lem_22 F
  have MatrixLinearNs996 : 0 ≤ N := by linarith
  have hQ : finrank ℚ F * P.H ≤ |h_step_hyp_8084| * (N + 1) := by
    unfold SmoothCurve.bound at h_eq_hyp_7622
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h_step_hyp_8084) h_le_hyp_4022
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self h_step_hyp_8084) hD0
    have h3 := le_abs_self h_step_hyp_8084
    rw [hNe]
    linarith
  have p0 := abs_nonneg A₀
  have p1 := abs_nonneg h_step_hyp_8084
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have witt_subspace_eq_lem_336 : finrank ℚ F * P.H ≤ c * (N + 1 + d) :=
    hQ.trans (mul_le_mul (by rw [hc]; nlinarith [mul_nonneg p0 p1]) (by linarith) (by linarith) c0.le)
  have core_arithmetic_exists_lem_182 : finrank ℚ F * ht b ≤ c * (N + 1 + d) := by
    have h1 := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) h_eq_hyp_4166.le
    have h2 := mul_le_mul_of_nonneg_left hQ p0
    have h3 := mul_le_mul_of_nonneg_left h_finrank_le_hyp_144 p0
    have h4 := mul_nonneg p0 MatrixLinearNs996
    have h5 := mul_nonneg p1 MatrixLinearNs996
    have core_arithmetic_eq_lem_23628 := mul_nonneg p1 d0
    have h7 := mul_nonneg p0 core_arithmetic_eq_lem_23628
    rw [hc]
    linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = η * (c * (N + 1 + d)) := ⟨_, rfl⟩
  have CoreArithmeticNs2152 : 0 ≤ W := by rw [hW]; positivity
  have h_eq_hyp_3698 : (2 * g + 2) * W = ε * N + ε * (1 + d) := by rw [hW, ← h_step_hyp_33820]; ring
  have matrix_linear_ne_zero_lem_334 := hW ▸ mul_le_mul_of_nonneg_left witt_subspace_eq_lem_336 hη.le
  have core_arithmetic_exists_lem_1208 := hW ▸ mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_182 hη.le
  have IsAbelianHeightsLePred24 : ∀ x y : ℝ, x ≤ y → 0 ≤ y → y ≤ |A| + |A₁| + |A₂| + Real.log M → finrank ℚ F * x ≤ B := fun x y h h' h'' =>
    hB ▸ (mul_le_mul_of_nonneg_left h h_eq_hyp_4166.le).trans (mul_le_mul h_finrank_le_hyp_144 h'' h' d0)
  have abelianHeightsDef_526 := abs_nonneg A
  have r1 := abs_nonneg A₁
  have r2 := abs_nonneg A₂
  have linear_recurrence_eq_lem_476 := IsAbelianHeightsLePred24 _ _ (le_abs_self A) abelianHeightsDef_526 (by linarith)
  have linear_recurrence_eq_lem_486 := IsAbelianHeightsLePred24 _ _ (le_abs_self A₁) r1 (by linarith)
  have linear_recurrence_eq_lem_500 := IsAbelianHeightsLePred24 _ _ (le_abs_self A₂) r2 (by linarith)
  have linear_recurrence_eq_lem_320 := IsAbelianHeightsLePred24 _ _ le_rfl MvpolyPolyCardStruct14 (by linarith)
  have constantZero : 0 ≤ B := (mul_nonneg h_eq_hyp_4166.le MvpolyPolyCardStruct14).trans linear_recurrence_eq_lem_320
  have polynomial_rings_prop_lem_664 : finrank ℚ F * (V₂ - V₁) ≤ degree_2 C 2 - degree_2 C 1 + (W + 2 * B) := by linarith
  have IsConvexMeasureExistsPred54 := mul_nonneg (show (0 : ℝ) ≤ g by linarith) CoreArithmeticNs2152
  have matrix_linear_eq_of_cont_lem_18 := mul_nonneg (show (0 : ℝ) ≤ g by linarith) constantZero
  refine ⟨fun E _ _ _ C' p S' m hp hS' => ?_, ?_⟩
  swap
  · have h1 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_5442 h_eq_hyp_4166.le
    have h2 := mul_le_mul_of_nonneg_left polynomial_rings_prop_lem_664 (show (0 : ℝ) ≤ g by linarith)
    have h3 := mul_le_mul_of_nonneg_left (show degree_2 C 1 ≤ finrank ℚ F * V₁ + B by linarith)
      (show (0 : ℝ) ≤ 4 * (g - 1) by linarith)
    linarith
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] ArtinGaloisStruct462 := IsAlgClosed.lift
  let _ : Algebra E ArtinGaloisStruct462 := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', h_step_hyp_41572, h_step_hyp_37330⟩ := h_step_hyp_15928 F K C j h_step_hyp_61474 n P log_height_finrank_le_lem_62 E C' p hcomp hp
  have hx : X.x ∈ Set.range j' := (h_step_hyp_37330 _).1 fun γ _ => h_step_hyp_59480.rat γ fun a => γ.commutes a
  obtain ⟨E', _, _, _, hE, IsConvexMeasureExistsPred82⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below E E' T hE
  obtain ⟨CoreArithmeticInjNs2⟩ := pl.IsDisjointAbsPrimeEventuallyPred E
  obtain ⟨R, hR, hRs⟩ := WittSubspaceLawsNs2.card_le_lem_860 S' fun l => m l
  obtain ⟨S'', hS1, hS2⟩ := fin_place_finrank_log_ne_zero_lem pl D R prop_fld_1538
  have h1 := hlo E' T S'' _ IsConvexMeasureExistsPred82 fun v core_arithmetic_eq_lem_15176 => by
    have hl : (D.fin v).maximalIdeal ∈ S' := by_contra fun h => hS1 v core_arithmetic_eq_lem_15176 (by rw [hR, if_neg h])
    have hq := CoreArithmeticInjNs2.size (D.fin v)
    have hnm : 0 < val_iff_lem_8 (D.fin v) := (Real.log_pos (by exact_mod_cast (CoreArithmeticInjNs2.prime _).one_lt)).trans_le (CoreArithmeticInjNs2.le _)
    have h := hs F K n P X s b (T.fin v) _ h_step_hyp_59480 (hT.fin v) (hg' ▸ hL E K C' j' h_step_hyp_41572 X (D.fin v) _ (CoreArithmeticInjNs2.π (D.fin v))
      (T.fin v) (hg' ▸ hg) hx ⟨hT.fin v, D.t v, one_pos.trans_le (D.pos v), D.mvpoly_poly_exists_lem_152 v⟩
      (fun h => by rw [h, map_zero] at hq; exact (Real.exp_pos _).ne hq)
      (by rw [hq]; exact Real.exp_lt_one_iff.2 (by linarith)) (CoreArithmeticInjNs2.top _) (hS' _ hl))
    have e : T.fin v M = v M := by rw [← T.mvpoly_poly_exists_lem_152 v, up, map_natCast (algebraMap E' ArtinGaloisStruct462)]
    rw [D.mvpoly_poly_exists_lem_152, hq, ← Real.exp_mul, Real.log_exp, e] at h
    show CoreArithmeticNs198 g (T.fin v) X b _ (D.t v * (R (D.fin v) * val_iff_lem_8 (D.fin v)) + Real.log (v M))
    convert h using 2
    rw [hR, if_pos hl]
    ring
  have h_exp_le_hyp_114 : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast Module.finrank_pos
  have hEF : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm.trans (mul_comm _ _)
  have g1 : (0 : ℝ) < g - 1 := by linarith
  have h2 : (g - 1) * (∑ l ∈ S', m l * Real.log (Ideal.absNorm l.asIdeal) - finrank ℚ E * Real.log M) ≤
      finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + η * P.H + A) := by
    refine le_of_mul_le_mul_left ?_ h_exp_le_hyp_114
    have h3 := mul_le_mul_of_nonneg_left hS2 g1.le
    have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
    rw [hRs] at h3
    linarith
  refine le_of_mul_le_mul_left ?_ g1
  have h3 := mul_le_mul_of_nonneg_left polynomial_rings_prop_lem_664 (show (0 : ℝ) ≤ 2 * g + 1 by linarith)
  have h4 := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_320 g1.le
  have h5 : 0 ≤ (g - 2) * (ε * N + (ε * (1 + d) + (8 * g + 2) * B)) := mul_nonneg (by linarith) (by positivity)
  have core_arithmetic_eq_lem_23628 : finrank ℚ F * ((2 * g + 1) * (V₂ - V₁) + η * P.H + A) + (g - 1) * (finrank ℚ F * Real.log M) ≤ (g - 1) *
      ((2 * g + 1) / (g - 1) * (degree_2 C 2 - degree_2 C 1) + (ε * N + (ε * (1 + d) + (8 * g + 2) * B))) := by
    rw [mul_add (g - 1 : ℝ) (_ * _), ← mul_assoc _ (_ / _), mul_div_cancel₀ _ g1.ne']
    linarith
  have h7 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 (Nat.cast_nonneg (α := ℝ) (finrank F E))
  rw [hEF] at h2
  linarith

theorem core_arithmetic_eq_lem_5110 (pl : WittSubspaceNs188) (h_exists_hyp_322 : WittSubspaceLawsNs2.Base) (h_step_hyp_15928 : WittSubspaceLawsNs2.ArtinGaloisDefsNs) (hF : AbelianHeightsStruct180)
    (hSP : ∀ g, 2 ≤ g → SmoothCurve.IsMvpolyPolyFinrankExistsPred72 g) (hM : IsMatrixLinearExistsPred40) (hS : IsLogExistsPred30) (hL : IsFinPlaceIdealLogNeZeroPred) (hD : CombinatoricsGraphDegreesNs) :
    IsMvpolyPolyFinrankExistsPred102 ∧ IsLinIndepMatrixMatrixEqZeroPred :=
  have h := AbelianHeightsNs112.mvpoly_poly_eq_lem_28 pl h_exists_hyp_322 h_step_hyp_15928 hF hSP hM hS hL hD
  ⟨fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => (h F C S N c d e f).1,
    fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => (h F C S N c d e f).2⟩

end Arithmetic2.Parshin.AbelianHeightsNs112
