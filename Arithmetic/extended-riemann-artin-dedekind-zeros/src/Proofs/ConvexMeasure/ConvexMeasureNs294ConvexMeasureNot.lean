module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.CoreArithmetic.FieldDigitsZmodZmodLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs294
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : SchemesCurvesNs564 L)

theorem convex_measure_not_lem_2 {t t' : ℕ} (h : t ≠ t') {μ : ℝ} (h1 : μ ∈ E.g.absDef_114 t) (h2 : μ ∈ E.g.absDef_114 t') :
    False := by
  wlog hlt : t < t' generalizing t t'
  · exact this (Ne.symm h) h2 h1 (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h))
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at h1 h2
  have hη := E.g.val_fld_6058
  have hβ := E.g.val_fld_5168
  have hc : (t : ℝ) + 1 ≤ t' := by exact_mod_cast Nat.succ_le_of_lt hlt
  have : E.g.β * Real.exp ((t + 1) * E.g.η) ≤ E.g.β * Real.exp (t' * E.g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc hη.le)) hβ.le
  linarith [h1.2, h2.1]

theorem convex_measure_le_lem_268 {i j j' : ℕ} (h : i ∈ E.card_le_lem_4 j) (h' : i ∈ E.card_le_lem_4 j') : j = j' := by
  simp only [SchemesCurvesNs564.card_le_lem_4, Finset.mem_Ico] at h h'
  have key : ∀ a b : ℕ, i ∈ Finset.Ico (a * E.N₁) ((a + 1) * E.N₁ - 1) → b * E.N₁ ≤ i → ¬ a < b := by
    intro a b ha hb hab
    rw [Finset.mem_Ico] at ha
    have h3 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ hab
    exact lt_irrefl i (lt_of_lt_of_le (lt_of_lt_of_le ha.2 (Nat.sub_le _ _)) (h3.trans hb))
  rcases lt_trichotomy j j' with hl | he | hg
  · exact absurd hl (key j j' (Finset.mem_Ico.2 h) h'.1)
  · exact he
  · exact absurd hg (key j' j (Finset.mem_Ico.2 h') h.1)

theorem convex_measure_iff_lem_132 {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.absDef_114 i) : μ ∈ E.artinGaloisDef_566 j ↔ i ∈ E.card_le_lem_4 j := by
  simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    by_cases hti : t = i
    · exact hti ▸ ht
    · exact (convex_measure_not_lem_2 E hti hμt hμ).elim
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem convex_measure_not_lem {j j' : ℕ} (h : j ≠ j') {μ : ℝ} (h1 : μ ∈ E.artinGaloisDef_566 j) (h2 : μ ∈ E.artinGaloisDef_566 j') :
    False := by
  simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop] at h1
  obtain ⟨t, ht, hμ⟩ := h1
  exact h (convex_measure_le_lem_268 E ht ((convex_measure_iff_lem_132 E hμ).1 h2))

theorem measurable_lt_lem_2 (j : ℕ) : MeasurableSet (E.artinGaloisDef_566 j) :=
  Finset.measurableSet_biUnion _ fun t _ => by unfold CoreArithmeticNs2422.absDef_114; exact measurableSet_Ioc

theorem convex_measure_le_lem_3306 {t j : ℕ} (ht : t ∈ E.card_le_lem_4 j) (hj : j < E.CoreArithmeticNs2718) : t < E.g.K := by
  simp only [SchemesCurvesNs564.card_le_lem_4, Finset.mem_Ico] at ht
  have h3 : (j + 1) * E.N₁ ≤ E.CoreArithmeticNs2718 * E.N₁ := Nat.mul_le_mul_right _ hj
  rw [E.matrix_linear_eq_lem_10742, mul_comm]
  exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (Nat.sub_le _ _)) h3

theorem matrix_linear_ne_zero_lem_410 {j ideal_zmod_eventually_lem : ℕ} {μ : ℝ} (h0 : μ ∈ E.artinGaloisDef_566 ideal_zmod_eventually_lem) (hj : j ≠ ideal_zmod_eventually_lem) :
    (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ≥0) μ = 0 :=
  Set.indicator_of_notMem (fun h => convex_measure_not_lem E hj h h0) _

theorem convex_measure_eq_lem_5414 (v : ConvexMeasureNs1294 L) {τ : L ≃ₐ[ℚ] L} {k ideal_zmod_eventually_lem : ℕ} {μ : ℝ} (hj0 : ideal_zmod_eventually_lem < E.CoreArithmeticNs2718)
    (h0 : μ ∈ E.artinGaloisDef_566 ideal_zmod_eventually_lem) : E.convex_measure_ne_zero_lem_166 v τ k μ = v τ ideal_zmod_eventually_lem k := by
  unfold SchemesCurvesNs564.convex_measure_ne_zero_lem_166
  rw [Finset.sum_eq_single ideal_zmod_eventually_lem]
  · rw [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
  · intro j _ hj
    rw [matrix_linear_ne_zero_lem_410 E h0 hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hj0) h

theorem convex_measure_eq_zero_lem_384 (v : ConvexMeasureNs1294 L) {τ : L ≃ₐ[ℚ] L} {k : ℕ} {μ : ℝ} (h : ∀ j < E.CoreArithmeticNs2718, μ ∉ E.artinGaloisDef_566 j) :
    E.convex_measure_ne_zero_lem_166 v τ k μ = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [Set.indicator_of_notMem (h j (Finset.mem_range.1 hj)), mul_zero]

theorem convex_measure_lt_lem_32 (f : ArtinGaloisNs950 L) {τ : L ≃ₐ[ℚ] L} {k ideal_zmod_eventually_lem : ℕ} {μ : ℝ} (hj0 : ideal_zmod_eventually_lem < E.CoreArithmeticNs2718)
    (h0 : μ ∈ E.artinGaloisDef_566 ideal_zmod_eventually_lem) : E.IsSubmoduleIffPred f τ k μ = if k < f τ ideal_zmod_eventually_lem then 1 else 0 := by
  unfold SchemesCurvesNs564.IsSubmoduleIffPred
  rw [Finset.sum_eq_single ideal_zmod_eventually_lem]
  · by_cases hk : k < f τ ideal_zmod_eventually_lem
    · rw [if_pos hk, if_pos hk, Set.indicator_of_mem h0, Pi.one_apply]
    · rw [if_neg hk, if_neg hk]
  · intro j _ hj
    by_cases hk : k < f τ j
    · rw [if_pos hk, matrix_linear_ne_zero_lem_410 E h0 hj]
    · rw [if_neg hk]
  · intro h
    exact absurd (Finset.mem_range.2 hj0) h

theorem convex_measure_eq_zero_lem_172 (f : ArtinGaloisNs950 L) {τ : L ≃ₐ[ℚ] L} {k : ℕ} {μ : ℝ} (h : ∀ j < E.CoreArithmeticNs2718, μ ∉ E.artinGaloisDef_566 j) :
    E.IsSubmoduleIffPred f τ k μ = 0 :=
  Finset.sum_eq_zero fun j hj => by
    by_cases hk : k < f τ j
    · rw [if_pos hk, Set.indicator_of_notMem (h j (Finset.mem_range.1 hj))]
    · rw [if_neg hk]

theorem convex_measure_lt_lem_252 (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.CoreArithmeticNs2718) : E.IsLogExpLePred8 (τ, j) ∈ E.IsSumProdNeZeroPred := by
  classical
  unfold SchemesCurvesNs564.IsSumProdNeZeroPred
  exact Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩)

open Classical in
theorem artin_galois_eq_lem_5822 (f : ArtinGaloisNs950 L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.CoreArithmeticNs2718) (x : ℕ) :
    E.matrix_linear_eq_lem_60 (Function.update f τ (Function.update (f τ) j x)) + f τ j = E.matrix_linear_eq_lem_60 f + x := by
  have h1 : ∀ g : ArtinGaloisNs950 L, E.matrix_linear_eq_lem_60 g = (∑ j' ∈ Finset.range E.CoreArithmeticNs2718, g τ j') +
      ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.CoreArithmeticNs2718, g τ' j' :=
    fun g => (Finset.add_sum_erase _ _ (Finset.mem_univ τ)).symm
  have h2 : ∀ φ : ℕ → ℕ, ∑ j' ∈ Finset.range E.CoreArithmeticNs2718, φ j' = φ j + ∑ j' ∈ (Finset.range E.CoreArithmeticNs2718).erase j, φ j' :=
    fun φ => (Finset.add_sum_erase _ _ (Finset.mem_range.2 hj)).symm
  rw [h1 (Function.update f τ (Function.update (f τ) j x)), h1 f,
    h2 (Function.update f τ (Function.update (f τ) j x) τ), h2 (f τ)]
  have e1 : ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.CoreArithmeticNs2718,
      Function.update f τ (Function.update (f τ) j x) τ' j' =
      ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.CoreArithmeticNs2718, f τ' j' :=
    Finset.sum_congr rfl fun τ' hτ' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hτ')]
  have e2 : ∑ j' ∈ (Finset.range E.CoreArithmeticNs2718).erase j, Function.update f τ (Function.update (f τ) j x) τ j' =
      ∑ j' ∈ (Finset.range E.CoreArithmeticNs2718).erase j, f τ j' :=
    Finset.sum_congr rfl fun j' hj' => by
      rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj')]
  rw [e1, e2, Function.update_self, Function.update_self]
  ring

theorem card_le_lem_338 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z / 4 := by
  have hc : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card E.w.D := by
    rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis E.w.b]
  have h5 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have hP : (5 : ℝ) ^ Fintype.card E.w.D ≤ E.Z :=
    (pow_le_pow_left₀ (by norm_num) h5 _).trans E.pow_le
  have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 4) (Fintype.card E.w.D)
  norm_num at hb
  rw [hc]
  linarith

theorem convex_measure_le_lem_1506 : (E.CoreArithmeticNs2718 : ℝ) ≤ E.Z / 2 := by
  have h1 : 2 * E.CoreArithmeticNs2718 ≤ E.g.K := by
    rw [E.matrix_linear_eq_lem_10742]
    exact Nat.mul_le_mul_right _ E.prop_fld_1156
  have h2 : (2 * E.CoreArithmeticNs2718 : ℝ) ≤ E.g.K := by exact_mod_cast h1
  linarith [E.core_arithmetic_ne_lem_180]

theorem convex_measure_le_lem_1442 : (E.υ : ℝ) ≤ 1 + 2 * E.Z := by
  have h_diff_hyp : (0 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have h_step_hyp_29356 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have h_lt_hyp_200 : (0 : ℝ) < E.P := by linarith
  have h_log_le_hyp_12 : 1 ≤ Real.log E.P := by
    rw [Real.le_log_iff_exp_le h_lt_hyp_200]
    have := Real.exp_one_lt_d9
    linarith
  have deriv_coeff_nat_deg_le_lem_6 : (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.prop_fld_170
  have hpos : 0 < (E.P : ℝ) ^ E.υ := pow_pos h_lt_hyp_200 _
  have hlo : E.sc.lo ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at deriv_coeff_nat_deg_le_lem_6
    linarith
  have hl := Real.log_le_log hpos deriv_coeff_nat_deg_le_lem_6
  rw [Real.log_pow, Real.log_mul h_lt_hyp_200.ne' hlo, Real.log_pow] at hl
  have hs : Real.sqrt E.Z ≤ E.Z := by
    nlinarith [Real.sq_sqrt h_diff_hyp, Real.sqrt_nonneg E.Z, mul_self_nonneg (Real.sqrt E.Z - 1), E.prop_fld_1142]
  have h_step_hyp_56588 : Real.log E.sc.lo ≤ E.Z := E.log_sqrt_le_fld_2.trans hs
  by_contra hc
  push_neg at hc
  have h3 := mul_lt_mul_of_pos_right hc (lt_of_lt_of_le one_pos h_log_le_hyp_12)
  have h4 := mul_le_mul_of_nonneg_left h_log_le_hyp_12 h_diff_hyp
  push_cast at hl h3
  nlinarith

theorem convex_measure_le_lem_2822 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  exact Nat.cast_le.1 ((hr.trans (pow_le_pow_right₀ val_fld_588 (by norm_num))).trans (Nat.le_ceil _))

theorem zmod_eq_lem_760 (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound) (j : E.w.D) :
    E.tensor_liouville_le_lem_2 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, zmodDef_370, AnalyticZeroFree.Field.artin_galois_eq_lem_6138, Int.cast_natCast]

theorem convex_measure_eq_zero_of_disjoint_lem {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : E.top = E.P ^ r * E.artinGaloisDef_740 r := by
  unfold SchemesCurvesNs564.top SchemesCurvesNs564.artinGaloisDef_740
  rw [← pow_add, Nat.add_sub_cancel' (convex_measure_le_lem_2822 E hr)]

theorem artin_galois_prop_lem_566 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : towerBound → convexMeasureDef_696 E.w.D E.top)
    (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (h : MatrixLinearNs1134 (fun o => (X o, H o))) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E.tensor_liouville_le_lem_2 r X) H) := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have htop := convex_measure_eq_zero_of_disjoint_lem E hr
  have hres : E.tensor_liouville_le_lem_2 r X = fun o => IsZmodZmodLePred (E.P ^ r) (X o) := by
    funext o j
    rw [zmod_eq_lem_760]
    rfl
  have hbij := CoreArithmeticDigitsNs2.bij_eq_lem_44 E.w.D (E.P ^ r) (E.artinGaloisDef_740 r) htop
  have hf : Function.Bijective (fun p : convexMeasureDef_696 E.w.D E.top × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r) =>
      ((IsZmodZmodLePred (E.P ^ r) p.1, p.2), zmodDef_248 (E.P ^ r) (E.artinGaloisDef_740 r) p.1)) := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨h1, h2⟩, h3⟩ := he
      have hx : x = x' := hbij.1 (Prod.ext h1 h3)
      rw [hx, h2]
    · rintro ⟨⟨a, y⟩, t⟩
      obtain ⟨x, hx⟩ := hbij.2 (a, t)
      simp only [Prod.mk.injEq] at hx
      exact ⟨(x, y), by simp [hx.1, hx.2]⟩
  have hU := CoreArithmeticDigitsNs2.convex_measure_prop_of_bij_lem_12 h hf
  rw [hres]
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun o => (IsZmodZmodLePred (E.P ^ r) (X o), H o))
    (E' := fun o => zmodDef_248 (E.P ^ r) (E.artinGaloisDef_740 r) (X o)) hU

end ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs294

end

