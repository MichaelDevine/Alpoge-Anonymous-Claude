module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs2716ArtinGaloisLe
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1554
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart10
public import Proofs.ArtinGalois.SchemesCurvesNs564SumMem1200
public import Proofs.ConvexMeasure.ArtinGaloisNs2494ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs776CardLe50
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs948

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs3008

theorem artin_galois_le_lem_1772 (E : SchemesCurvesNs564 L) {v : SchemesCurvesNs564.ConvexMeasureNs1294 L} {s : ℝ} (hs : 0 < s)
    (core_arithmetic_eq_lem_15176 : ∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (E.A : ℝ) * (E.convex_measure_ne_zero_lem_166 v τ k μ : ℝ) ≤ s := by
  set v' : SchemesCurvesNs564.ConvexMeasureNs1294 L := fun τ j d => E.A * v τ j d / s.toNNReal with hv'
  have hs' : (0 : ℝ≥0) < s.toNNReal := Real.toNNReal_pos.mpr hs
  have h1 : ∀ τ j d, v' τ j d ≤ 1 := by
    intro τ j d
    rw [hv', div_le_one hs', ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hs.le]
    exact core_arithmetic_eq_lem_15176 τ j d
  have h2 : (E.convex_measure_ne_zero_lem_166 v' τ k μ : ℝ) ≤ 1 := by
    exact_mod_cast SchemesCurvesNs564.ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_le_lem_1066 E h1 τ k μ
  have h3 : (E.convex_measure_ne_zero_lem_166 v' τ k μ : ℝ) = (E.A : ℝ) / s * (E.convex_measure_ne_zero_lem_166 v τ k μ : ℝ) := by
    simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166, hv']
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.coe_toNNReal _ hs.le]
    ring
  rw [h3] at h2
  calc (E.A : ℝ) * (E.convex_measure_ne_zero_lem_166 v τ k μ : ℝ) = s * ((E.A : ℝ) / s * (E.convex_measure_ne_zero_lem_166 v τ k μ : ℝ)) := by
        field_simp
    _ ≤ s * 1 := mul_le_mul_of_nonneg_left h2 hs.le
    _ = s := mul_one s

theorem convex_measure_eq_lem_1926 (E : SchemesCurvesNs564 L) {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {M : ℕ} (h0 : ∀ τ u, 0 ≤ f τ u)
    (hM : ∀ τ u, f τ u ≤ M) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.flat a₀ f τ j ≤ M := by
  unfold SchemesCurvesNs564.flat
  apply Nat.floor_le_of_le
  by_cases coeff_ne_zero_of_val_lem : ((fun μ => f τ (Real.log (a₀ / μ))) '' E.artinGaloisDef_566 j).Nonempty
  · obtain ⟨y, hy⟩ := coeff_ne_zero_of_val_lem
    have hb : BddBelow ((fun μ => f τ (Real.log (a₀ / μ))) '' E.artinGaloisDef_566 j) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨μ, _, rfl⟩
      exact h0 _ _
    refine (csInf_le hb hy).trans ?_
    obtain ⟨μ, _, rfl⟩ := hy
    exact hM _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp coeff_ne_zero_of_val_lem, Real.sInf_empty]
    positivity

theorem artin_galois_eq_zero_lem_136 (E : SchemesCurvesNs564 L) {a₀ : ℝ} {f g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hg0 : ∀ τ u, 0 ≤ g τ u)
    (hd : ∀ τ u, f τ u = 0 ∨ g τ u = 0) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hf : E.flat a₀ f τ j ≠ 0) :
    E.flat a₀ g τ j = 0 := by
  unfold SchemesCurvesNs564.flat at hf ⊢
  have h1 : 1 ≤ sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.artinGaloisDef_566 j) :=
    Nat.floor_pos.mp (Nat.pos_of_ne_zero hf)
  have coeff_ne_zero_of_val_lem : ((fun μ => f τ (Real.log (a₀ / μ))) '' E.artinGaloisDef_566 j).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty] at h1
    norm_num at h1
  obtain ⟨_, μ₀, hμ₀, rfl⟩ := coeff_ne_zero_of_val_lem
  have core_arithmetic_eq_zero_lem_46 : f τ (Real.log (a₀ / μ₀)) ≠ 0 := by
    intro h0
    have hle : sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.artinGaloisDef_566 j) ≤ f τ (Real.log (a₀ / μ₀)) := by
      by_cases hb : BddBelow ((fun μ => f τ (Real.log (a₀ / μ))) '' E.artinGaloisDef_566 j)
      · exact csInf_le hb ⟨μ₀, hμ₀, rfl⟩
      · rw [Real.sInf_of_not_bddBelow hb, h0]
    rw [h0] at hle
    linarith
  have hg : g τ (Real.log (a₀ / μ₀)) = 0 := (hd τ _).resolve_left core_arithmetic_eq_zero_lem_46
  have hb : BddBelow ((fun μ => g τ (Real.log (a₀ / μ))) '' E.artinGaloisDef_566 j) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨μ, _, rfl⟩
    exact hg0 _ _
  have hle : sInf ((fun μ => g τ (Real.log (a₀ / μ))) '' E.artinGaloisDef_566 j) ≤ 0 := by
    rw [← hg]
    exact csInf_le hb ⟨μ₀, hμ₀, rfl⟩
  exact Nat.floor_of_nonpos hle

theorem artin_galois_eq_lem_8246 (E : SchemesCurvesNs564 L) {m q : ℕ} (h : E.IsArtinGaloisLePred72 m m q) : E.SchemesCurvesNs40 m (m / 2) q := by
  apply SchemesCurvesNs564.artin_galois_eq_lem_1920 (E := E)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, le_trans ?_ h2, h3⟩
  have hP : 1 ≤ E.P := le_trans (by norm_num) E.core_arithmetic_le_lem_6742
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hP (Nat.mul_div_le m 2))


theorem matrix_linear_le_lem_2140 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}
    (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) (hx : 3 ≤ ArtinGaloisNs846.x) (p : R.supp) (hp : p ∈ R.card_le_of_mvpoly_poly_lem_20) :
    1 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ∧ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ R.Z ∧ (ArtinGaloisNs846.I : ℝ) ≤ R.Z ∧ ((p.1.1.P : ℕ) : ℝ) ≤ R.Z ∧ 0 < ArtinGaloisNs846.card_le_lem_296 p.1 ∧
      ArtinGaloisNs846.card_le_lem_296 p.1 ≤ ((R.L' p).A : ℝ) ∧ (R.L' p).g.β ≤ ArtinGaloisNs846.card_le_lem_296 p.1 ∧
      (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ ≤ ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) := by
  have hx0 : (0 : ℝ) < ArtinGaloisNs846.x := by linarith
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ R.Z := R.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < R.Z := by linarith
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hq : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.two_le
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < R.q₀ := by linarith
  have ha : 0 ≤ a := R.prop_fld_306
  have h_step_hyp_58618 : (R.q₀ : ℝ) ^ 3 * ArtinGaloisNs846.x ^ (8 : ℕ) ≤ R.Z := by
    refine le_trans ?_ R.card_le_fld_14
    refine mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) ?_ (by positivity) (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_le_hyp_6580 : ArtinGaloisNs846.x ^ (8 : ℕ) ≤ R.Z :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))) h_step_hyp_58618
  have diff_on_diff_exists_lem_8 : 0 < Real.log ArtinGaloisNs846.x := Real.log_pos (by linarith)
  have h_log_hyp_370 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := Real.log_le_self hx0.le
  have hm1 : 1 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := Nat.ceil_pos.mpr (by positivity)
  have h_le_hyp_14712 : (1 : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by exact_mod_cast hm1
  have h_eq_hyp_6716 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ ArtinGaloisNs846.x ^ (8 : ℕ) := by
    have h1 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) < ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.log ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 2 := pow_le_pow_left₀ diff_on_diff_exists_lem_8.le h_log_hyp_370 2
    have h3 : ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ 2 := mul_le_mul_of_nonneg_left h2 hx0.le
    have h5 : (1 : ℝ) ≤ ArtinGaloisNs846.x ^ 3 := one_le_pow₀ hx1
    have core_arithmetic_eq_lem_23628 : (2 : ℝ) ≤ ArtinGaloisNs846.x ^ 5 := le_trans (by linarith) (le_self_pow₀ hx1 (by norm_num))
    have h_dvd_hyp_98 : ArtinGaloisNs846.x ^ 3 * 2 ≤ ArtinGaloisNs846.x ^ 3 * ArtinGaloisNs846.x ^ 5 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 (by positivity)
    have h7 : ArtinGaloisNs846.x ^ 8 = ArtinGaloisNs846.x ^ 3 * ArtinGaloisNs846.x ^ 5 := by ring
    have h_eq_hyp_32 : ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ 2 = ArtinGaloisNs846.x ^ 3 := by ring
    rw [h7]
    linarith
  have hPc : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.mp hp).2
  have h_eq_hyp_1520 : (p.1.1.P : ℕ) ≤ R.q₀ ^ 2 := by
    rcases (R.mem_supp p.1).mp p.2 with h | h
    · exact h.2
    · exfalso
      have := R.prop_fld_1034
      omega
  have h_step_hyp_29356 : (5 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (R.pl p.1 p.2).core_arithmetic_le_lem_6742
  have hP0 : (0 : ℝ) < ((p.1.1.P : ℕ) : ℝ) := by linarith
  have h_eq_hyp_1636 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
    have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast h_eq_hyp_1520
    exact this.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hh : 0 < ArtinGaloisNs846.h := lt_of_lt_of_le (by positivity) R.prop_fld_1728
  have ha0 : 0 < ArtinGaloisNs846.a₀ := mul_pos hh hx0
  have hβ : (R.L' p).g.β = ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 3 := (R.prop_fld_414 p.1 p.2).trans R.β_eq
  have h_eq_hyp_4822 : ArtinGaloisNs846.card_le_lem_296 p.1 = ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.a₀ / ((p.1.1.P : ℕ) : ℝ) := rfl
  have h_lt_hyp_404 : 0 < ArtinGaloisNs846.card_le_lem_296 p.1 := by rw [h_eq_hyp_4822]; exact div_pos (mul_pos (by linarith) ha0) hP0
  have hqm : (R.q₀ : ℝ) ^ 3 * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ≤ R.Z :=
    le_trans (mul_le_mul_of_nonneg_left h_eq_hyp_6716 (by positivity)) h_step_hyp_58618
  refine ⟨hm1, ?_, ?_, ?_, h_lt_hyp_404, ?_, ?_, ?_⟩
  · linarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ ArtinGaloisNs846.x ^ (8 : ℕ)) hq3]
  · refine le_trans ArtinGaloisNs846.matrix_linear_mem_lem_1192 (le_trans ?_ R.card_le_fld_14)
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : a ≤ 4 * (a + 30))) ?_
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  · linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3) (one_le_pow₀ hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x ^ (8 : ℕ))]
  · have hA : ((R.L' p).A : ℝ) = (R.L' p).g.β * R.Z :=
      Real.coe_toNNReal _ (by rw [hβ]; exact mul_nonneg (div_nonneg ha0.le (by positivity)) h_diff_hyp.le)
    rw [hA, hβ, h_eq_hyp_4822, div_mul_eq_mul_div, div_le_div_iff₀ hP0 (by positivity)]
    have h1 : ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.a₀ * (R.q₀ : ℝ) ^ 3 ≤ ArtinGaloisNs846.a₀ * R.Z := by nlinarith
    have h2 : ArtinGaloisNs846.a₀ * R.Z ≤ ArtinGaloisNs846.a₀ * R.Z * ((p.1.1.P : ℕ) : ℝ) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  · rw [hβ, h_eq_hyp_4822, div_le_div_iff₀ (by positivity) hP0]
    have h1 : ArtinGaloisNs846.a₀ * ((p.1.1.P : ℕ) : ℝ) ≤ ArtinGaloisNs846.a₀ * (R.q₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h_eq_hyp_1636 ha0.le
    have h3 : 0 ≤ ArtinGaloisNs846.a₀ * (R.q₀ : ℝ) ^ 3 := by positivity
    linarith [mul_le_mul_of_nonneg_right h_le_hyp_14712 h3]
  · have hr : ArtinGaloisNs846.x ^ (-8 : ℝ) = (ArtinGaloisNs846.x ^ (8 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hx0.le]
      congr 1
      exact_mod_cast Real.rpow_natCast ArtinGaloisNs846.x 8
    rw [hr, hβ, h_eq_hyp_4822, pow_one]
    show ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 3 * R.Z⁻¹ ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.a₀ / ((p.1.1.P : ℕ) : ℝ) * (ArtinGaloisNs846.x ^ (8 : ℕ))⁻¹
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((p.1.1.P : ℕ) : ℝ) * ArtinGaloisNs846.x ^ (8 : ℕ) ≤ (R.q₀ : ℝ) ^ 3 * R.Z :=
      mul_le_mul h_eq_hyp_1636 h_le_hyp_6580 (by positivity) (by positivity)
    have h2 : ArtinGaloisNs846.a₀ * (((p.1.1.P : ℕ) : ℝ) * ArtinGaloisNs846.x ^ (8 : ℕ)) ≤ ArtinGaloisNs846.a₀ * ((R.q₀ : ℝ) ^ 3 * R.Z) :=
      mul_le_mul_of_nonneg_left h1 ha0.le
    have h3 : 0 ≤ ArtinGaloisNs846.a₀ * ((R.q₀ : ℝ) ^ 3 * R.Z) := by positivity
    nlinarith

end ArtinGaloisNs3008

theorem artin_galois_prop_lem_662 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ v : R.supp → Fin ArtinGaloisNs846.I → SchemesCurvesNs564.ConvexMeasureNs1294 L, (∀ p b, (R.L' p).IsArtinGaloisExistsPred552 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.card_le_lem_296 p.1) (v p b)) →
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
      ∀ p ∈ R.card_le_of_mvpoly_poly_lem_20,
        (R.prop_fld_288 p.1).b (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) ≤
            ∑ b, ((R.L' p).A : ℝ) * sumDef_566 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) + ArtinGaloisNs846.card_le_lem_296 p.1 * R.logCardDef +
              (ArtinGaloisNs846.I + 1) * ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) ∧
          ArtinGaloisNs846.card_le_lem_296 p.1 * R.logCardDef - (ArtinGaloisNs846.I + 1) * ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) ≤
            (R.prop_fld_288 p.1).b (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  obtain ⟨artinGaloisDef_1328, hL⟩ := ArtinGaloisNs2716.matrixMatrixDef_8 hH β₀ A a K₀ Q cH
  obtain ⟨k', mvpoly_poly_coeff_le_lem_92, hC⟩ := SchemesCurvesNs564.artin_galois_prop_lem_1554 hH 9 1
  obtain ⟨h_le_hyp_6934, hU⟩ := SchemesCurvesNs564.artin_galois_le_lem_806 hH k'
  refine ⟨max (max cF artinGaloisDef_1328) (max mvpoly_poly_coeff_le_lem_92 h_le_hyp_6934), fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  have hcF : cF ≤ h_le_hyp_6298 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have prop_fld_2202 : artinGaloisDef_1328 ≤ h_le_hyp_6298 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_eq_zero_hyp_128 : mvpoly_poly_coeff_le_lem_92 ≤ h_le_hyp_6298 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hcU : h_le_hyp_6934 ≤ h_le_hyp_6298 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨x₁, hx₁⟩ := hF h_le_hyp_6298 hcF convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, hx₂⟩ := hL h_le_hyp_6298 prop_fld_2202 convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max (max x₁ x₂) 3, fun ArtinGaloisNs846 R hx v core_arithmetic_eq_lem_15176 X artinGaloisDef_1172 h_ideal_le_hyp_2 p hp => ?_⟩
  have hx1 : x₁ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (3 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  obtain ⟨matrix_linear_exists_of_mvpoly_poly_lem_80, h_step_hyp_10712, -, -, hadm, h_step_hyp_32942, h_step_hyp_15424, -, -, h_diff_hyp_96, hcard, h_step_hyp_31176⟩ := hx₁ ArtinGaloisNs846 R hx1
  have hflatten := hx₂ ArtinGaloisNs846 R hx2 v core_arithmetic_eq_lem_15176 X artinGaloisDef_1172 h_ideal_le_hyp_2 p hp
  obtain ⟨hm1, h_mem_hyp_2948, h_step_hyp_5958, h_le_hyp_2190, h_eq_hyp_4822, hsA, h_step_hyp_48522, h_sum_hyp_8⟩ := ArtinGaloisNs3008.matrix_linear_le_lem_2140 R hx3 p hp
  haveI := ArtinGaloisNs846.val_fld_724
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ R.Z := R.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ R.Z := by linarith
  have h_step_hyp_29356 : 5 ≤ (R.L' p).P := (R.pl p.1 p.2).core_arithmetic_le_lem_6742
  have h_le_hyp_814 : 0 < (R.L' p).Υ := pow_pos (by omega) _
  have hmn : ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ≤ (R.L' p).sc.n := by
    show ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ≤ R.sc'.n
    rw [R.n'_eq]
    exact Nat.cast_le.mp (h_mem_hyp_2948.trans (Nat.le_ceil _))
  have hr : ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) ≤ (R.L' p).Z ^ 3 :=
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (h_mem_hyp_2948.trans (le_self_pow₀ val_fld_588 (by norm_num)))
  have h_le_hyp_8332 : R.q' ≤ (R.L' p).top := le_trans (Nat.le_mul_of_pos_right _ h_le_hyp_814) (h_step_hyp_15424 p).2.2.1
  have h_log_le_hyp_586 : Real.log R.q' ≤ 2 * R.Z ^ 6 := by
    have h_ne_zero_hyp_1986 : (0 : ℝ) < R.q' := by exact_mod_cast NeZero.pos R.q'
    have h1 : Real.log R.q' ≤ Real.log ((R.L' p).top : ℝ) :=
      Real.log_le_log h_ne_zero_hyp_1986 (by exact_mod_cast h_le_hyp_8332)
    have h2 : Real.log ((R.L' p).top : ℝ) = (⌈R.Z ^ 5⌉₊ : ℝ) * Real.log ((R.L' p).P : ℝ) := by
      show Real.log (((R.L' p).P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ) = _
      push_cast
      rw [Real.log_pow]
    have h3 : (⌈R.Z ^ 5⌉₊ : ℝ) ≤ 2 * R.Z ^ 5 := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ R.Z ^ 5)
      have : (1 : ℝ) ≤ R.Z ^ 5 := one_le_pow₀ val_fld_588
      linarith
    have hP1 : (1 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast (le_trans (by norm_num) h_step_hyp_29356)
    have h4 : Real.log ((R.L' p).P : ℝ) ≤ R.Z := (Real.log_le_self (by positivity)).trans h_le_hyp_2190
    have h5 := mul_le_mul h3 h4 (Real.log_nonneg hP1) (by positivity)
    have core_arithmetic_eq_lem_23628 : 2 * R.Z ^ 5 * R.Z = 2 * R.Z ^ 6 := by ring
    linarith
  have h_le_hyp_1200 : ArtinGaloisNs846.q * (R.L' p).Υ ≤ (R.L' p).top := by
    have h1 := (h_step_hyp_15424 p).2.2.2
    have h2 : Real.exp (R.Z ^ 2) ≤ ((R.L' p).top : ℝ) := by
      show Real.exp (R.Z ^ 2) ≤ (((R.L' p).P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ)
      push_cast
      have e1 : R.Z ^ 2 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) :=
        (pow_le_pow_right₀ val_fld_588 (by norm_num)).trans (Nat.le_ceil _)
      have e2 : Real.exp 1 ≤ ((R.L' p).P : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (5 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast h_step_hyp_29356
        linarith
      calc Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.mpr e1
        _ = Real.exp 1 ^ ⌈R.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
        _ ≤ ((R.L' p).P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le e2 _
    exact_mod_cast h1.trans h2
  have h_le_hyp_13362 : (R.L' p).logCardDef_2 (Fin ArtinGaloisNs846.I) R.q' ≤ (R.L' p).Z ^ 9 := by
    unfold SchemesCurvesNs564.logCardDef_2
    rw [Fintype.card_fin]
    have hd : (Fintype.card (R.L' p).w.D : ℝ) ≤ R.Z := SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776.card_le_lem_50 (R.L' p)
    have hlq : 0 ≤ Real.log R.q' := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have h1 : (ArtinGaloisNs846.I : ℝ) * Fintype.card (R.L' p).w.D ≤ R.Z * R.Z :=
      mul_le_mul h_step_hyp_5958 hd (by positivity) (by positivity)
    have h2 := mul_le_mul h1 h_log_le_hyp_586 hlq (by positivity)
    have h3 : R.Z * R.Z * (2 * R.Z ^ 6) = 2 * R.Z ^ 8 := by ring
    have h4 : R.Z ^ 9 = R.Z * R.Z ^ 8 := by ring
    have h5 : 2 * R.Z ^ 8 ≤ R.Z * R.Z ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    show (ArtinGaloisNs846.I : ℝ) * Fintype.card (R.L' p).w.D * Real.log R.q' ≤ R.Z ^ 9
    linarith
  have hframe : (R.L' p).IsArtinGaloisPropPred136 9 R.absDef_362 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q R.q' X artinGaloisDef_1172 := by
    refine ⟨hm1, h_mem_hyp_2948, h_ideal_le_hyp_2, ?_, ?_, ?_, h_le_hyp_13362, hadm, h_step_hyp_32942, h_diff_hyp_96, h_le_hyp_1200, (h_step_hyp_15424 p).2.2.1⟩
    · rw [Fintype.card_fin]
      exact h_step_hyp_5958.trans (le_self_pow₀ val_fld_588 (by norm_num))
    · exact hcard.trans (le_self_pow₀ val_fld_588 (by norm_num))
    · exact h_step_hyp_31176.trans (le_self_pow₀ val_fld_588 (by norm_num))
  have h_mem_hyp_1824 : ∀ b, ConvexMeasureNs884.ArtinGaloisNs2186 (R.L' p).g ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) := fun b => (core_arithmetic_eq_lem_15176 p b).2.2.2.1
  have h_abs_mem_hyp_16 : ∀ b, (R.L' p).ArtinGaloisNs1166 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) ((R.L' p).Z ^ k')⁻¹ ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) := by
    intro b
    obtain ⟨f, hf1, hf2, h_step_hyp_44570⟩ := (core_arithmetic_eq_lem_15176 p b).2.2.2.2
    exact hU (R.L' p) (SchemesCurvesNs564.ConvexMeasureSitesNs2.mono hcU (R.prop_fld_1178 p.1 p.2)) ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) (v p b) f hm1 h_mem_hyp_2948 hmn hr
      hf1 (core_arithmetic_eq_lem_15176 p b).2.2.2.1 hf2 h_step_hyp_44570
  have h_mem_hyp_640 : ∀ b τ j μ, ((R.L' p).A : ℝ) * ((R.L' p).convex_measure_ne_zero_lem_166 (v p b) τ j μ : ℝ) ≤ ArtinGaloisNs846.card_le_lem_296 p.1 :=
    fun b τ j μ => ArtinGaloisNs3008.artin_galois_le_lem_1772 _ h_eq_hyp_4822 (core_arithmetic_eq_lem_15176 p b).2.2.1 τ j μ
  have h_log_height_sum_le_hyp_2 : ∀ k τ u, 0 ≤ R.S k τ u := fun k τ u => (matrix_linear_exists_of_mvpoly_poly_lem_80 p (R.absDef_362 k)).nonneg ⟨k, rfl⟩ τ u
  have h_le_hyp_13786 : ∀ k τ u, R.S k τ u ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2 := by
    intro k τ u
    have hsum := h_step_hyp_10712 p (R.absDef_362 k) τ u
    have core_arithmetic_prop_lem_2620 : k ∈ Finset.univ.filter (fun k' => R.absDef_362 k' = R.absDef_362 k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hnn : ∀ i : ℕ, ∀ k' ∈ Finset.univ.filter (fun k' => R.absDef_362 k' = R.absDef_362 k),
        0 ≤ R.S k' ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + (i : ℝ) * Real.log ((R.L' p).P : ℝ)) :=
      fun i k' hk' => (matrix_linear_exists_of_mvpoly_poly_lem_80 p (R.absDef_362 k)).nonneg ⟨k', (Finset.mem_filter.mp hk').2⟩ _ _
    have h1 := Finset.single_le_sum
      (f := fun k' => R.S k' ((R.L' p).MatrixLinearNs718 ^ (0 : ℕ) * τ) (u + ((0 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)))
      (hnn 0) core_arithmetic_prop_lem_2620
    have h2 := Finset.single_le_sum
      (f := fun i : ℕ => ∑ k' ∈ Finset.univ.filter (fun k' => R.absDef_362 k' = R.absDef_362 k),
        R.S k' ((R.L' p).MatrixLinearNs718 ^ i * τ) (u + (i : ℝ) * Real.log ((R.L' p).P : ℝ)))
      (fun i _ => Finset.sum_nonneg (hnn i))
      (Finset.mem_range.mpr (Nat.succ_pos _) : 0 ∈ Finset.range ((R.L' p).CoreArithmeticNs2718 + 1))
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero] at h1 h2
    linarith
  have h_val_hyp_300 : ∀ k τ j, (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k) τ j ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := fun k τ j =>
    ArtinGaloisNs3008.convex_measure_eq_lem_1926 _ (h_log_height_sum_le_hyp_2 k)
      (fun τ u => (h_le_hyp_13786 k τ u).trans (by linarith [(Nat.cast_nonneg ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : (0 : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106)])) τ j
  have hfdisj : ∀ k k', k ≠ k' → R.absDef_362 k = R.absDef_362 k' → ∀ τ j,
      (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k) τ j ≠ 0 → (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k') τ j = 0 :=
    fun k k' coeff_ne_zero_of_val_lem hb τ j hf => ArtinGaloisNs3008.artin_galois_eq_zero_lem_136 _ (h_log_height_sum_le_hyp_2 k')
      (fun τ u => (matrix_linear_exists_of_mvpoly_poly_lem_80 p (R.absDef_362 k)).lin_indep_submodule_disjoint_exists_lem ⟨k, rfl⟩ ⟨k', hb.symm⟩ τ u
        (fun h => coeff_ne_zero_of_val_lem (congrArg Subtype.val h))) τ j hf
  have h_eq_hyp_322 := hC (R.L' p) (SchemesCurvesNs564.ConvexMeasureSitesNs2.mono h_eq_zero_hyp_128 (R.prop_fld_1178 p.1 p.2)) R.absDef_362 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q R.q' X artinGaloisDef_1172 hframe
    (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) (fun b => (R.L' p).convex_measure_ne_zero_lem_166 (v p b)) (ArtinGaloisNs846.card_le_lem_296 p.1) h_mem_hyp_1824 h_abs_mem_hyp_16
    (ArtinGaloisNs3008.artin_galois_eq_lem_8246 _ (h_step_hyp_15424 p).1) (h_step_hyp_15424 p).2.1 hr h_mem_hyp_640 hsA h_step_hyp_48522
    (fun k => (R.L' p).flat ArtinGaloisNs846.a₀ (R.S k)) h_val_hyp_300 hfdisj
  have hI0 : 0 ≤ (ArtinGaloisNs846.I : ℝ) * ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_eq_hyp_4822.le) (Real.rpow_nonneg (by linarith) _)
  refine ⟨?_, ?_⟩
  · have artin_galois_eq_lem_6348 : (R.prop_fld_288 p.1).b
        ((haveI := ArtinGaloisNs846.val_fld_724
          core_arithmetic_prop_lem_1546 Finset.univ fun k => R.ℛ.matrix_linear_exists_lem_470 ((R.L' p).IsSubmoduleIffPred ((R.L' p).flat ArtinGaloisNs846.a₀ (R.S k))) ArtinGaloisNs846.q (X k)) ⊞₂
          R.CoreArithmeticNs1604 X artinGaloisDef_1172)
        ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) ≤
        ∑ b, ((R.L' p).A : ℝ) * sumDef_566 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ((R.L' p).convex_measure_ne_zero_lem_166 (v p b)) + ArtinGaloisNs846.card_le_lem_296 p.1 * R.logCardDef +
          (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ := h_eq_hyp_322.1
    linarith
  · have core_arithmetic_eq_of_matrix_lem_356 : ArtinGaloisNs846.card_le_lem_296 p.1 * R.logCardDef - (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ ≤
        (R.prop_fld_288 p.1).b (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ((R.prop_fld_288 p.1).nu_2 (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172)) := h_eq_hyp_322.2
    linarith

end ArtinDedekindLSeries.ArtinGaloisNs948

end
