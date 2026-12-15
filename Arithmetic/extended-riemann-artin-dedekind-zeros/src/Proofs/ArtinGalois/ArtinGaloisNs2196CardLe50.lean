module

public import Proofs.ArtinGalois.ArtinGaloisNs2196ZmodEq1040
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs2196
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150
open AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150.ArtinGaloisNs1440 ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : SchemesCurvesNs564 L)

theorem card_le_lem_50 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h2 : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast (E.p.1.P).2.two_le
  have h₁ : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by exact_mod_cast Nat.lt_two_pow_self
  have h₂ : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) h2 _
  linarith [E.pow_le]

theorem artin_galois_le_lem_2418 : 0 ≤ E.sc.Y := by
  obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := E.sc.ω.w) (by rw [E.sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  exact (Nat.cast_nonneg _).trans (E.sc.computable_exists_lem_38 P hP).2

theorem abs_le_lem_966 {m Q : ℕ} (hQ : E.SchemesCurvesNs40 m 0 Q) : Q ≤ E.top := by
  rcases hQ.2.2 with h | h
  · have h_le_hyp_814 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact (Nat.le_mul_of_pos_right Q h_le_hyp_814).trans h
  · exact h.le

theorem log_le_lem_190 {m Q : ℕ} [NeZero Q] (hQ : E.SchemesCurvesNs40 m 0 Q) :
    (Fintype.card E.w.D : ℝ) * Real.log Q ≤ 2 * E.Z ^ 6 := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hP : (1 : ℝ) ≤ E.P := by exact_mod_cast (E.p.1.P).2.one_lt.le
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_step_hyp_45786 : (Q : ℝ) ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have := abs_le_lem_966 E hQ
    unfold SchemesCurvesNs564.top at this
    exact_mod_cast this
  have h_log_hyp_64 : Real.log Q ≤ ⌈E.Z ^ 5⌉₊ * Real.log E.P := by
    rw [← Real.log_pow]; exact Real.log_le_log h_ne_zero_hyp_604 h_step_hyp_45786
  have h_log_card_le_hyp_24 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_zmod_ne_zero_hyp_6 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_le_hyp_7330 : 0 ≤ Real.log E.P := Real.log_nonneg hP
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hc0 : (0 : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := Nat.cast_nonneg _
  calc (Fintype.card E.w.D : ℝ) * Real.log Q ≤ Fintype.card E.w.D * (⌈E.Z ^ 5⌉₊ * Real.log E.P) :=
        mul_le_mul_of_nonneg_left h_log_hyp_64 core_arithmetic_exists_lem_828
    _ = ⌈E.Z ^ 5⌉₊ * (Fintype.card E.w.D * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hc (h_log_card_le_hyp_24.trans h_zmod_ne_zero_hyp_6) (by positivity) (by positivity)
    _ ≤ 2 * E.Z ^ 6 := by
        have h5 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
        nlinarith [show E.Z ^ 6 = E.Z ^ 5 * E.Z by ring]

theorem exp_card_le_lem_12 {ι : Type} [Fintype ι] [DecidableEq ι] {κ m Q : ℕ} {q : ι → ℕ} [∀ z, NeZero (q z)]
    {x y : ι} (hQ : E.SchemesCurvesNs40 m 0 Q) (hq : ∀ z, z ≠ x → q z = Q) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hZT : E.Z ^ (κ + 7) ≤ E.sc.T) :
    (Fintype.card (ArtinGaloisStruct256 E.w q x y) : ℝ) ≤ Real.exp E.sc.T := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have hfac : ∀ γ : CoreArithmeticNs706 x y, (Fintype.card (convexMeasureDef_696 E.w.D (q γ.1)) : ℝ) ≤ Real.exp (2 * E.Z ^ 6) := by
    intro γ
    have hQ' : NeZero Q := ⟨by rw [← hq γ.1 γ.2.1]; exact NeZero.ne _⟩
    have he : q γ.1 = Q := hq γ.1 γ.2.1
    refine exp_card_le_of_log_lem_4 ?_
    rw [he]
    exact log_le_lem_190 E hQ
  have h_prod_mem_hyp_4 : (Fintype.card (CoreArithmeticNs706 x y) : ℝ) ≤ E.Z ^ κ :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hι
  rw [Fintype.card_pi]
  push_cast
  calc (∏ γ : CoreArithmeticNs706 x y, (Fintype.card (convexMeasureDef_696 E.w.D (q γ.1)) : ℝ)) ≤ ∏ h_sum_hyp_148 : CoreArithmeticNs706 x y, Real.exp (2 * E.Z ^ 6) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun γ _ => hfac γ)
    _ = Real.exp (Fintype.card (CoreArithmeticNs706 x y) * (2 * E.Z ^ 6)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    _ ≤ Real.exp E.sc.T := by
        refine Real.exp_le_exp.mpr ?_
        calc (Fintype.card (CoreArithmeticNs706 x y) : ℝ) * (2 * E.Z ^ 6) ≤ E.Z ^ κ * (E.Z * E.Z ^ 6) :=
              mul_le_mul h_prod_mem_hyp_4 (by nlinarith [pow_pos (by linarith : (0:ℝ) < E.Z) 6]) (by positivity) (by positivity)
          _ = E.Z ^ (κ + 7) := by ring
          _ ≤ E.sc.T := hZT

theorem artin_galois_le_lem_3608 (j : ℕ) : E.g.β ≤ E.expDef_24 j := by
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  unfold SchemesCurvesNs564.expDef_24
  exact le_mul_of_one_le_right h_ne_zero_hyp_1696.le (Real.one_le_exp (mul_nonneg (by positivity) E.g.val_fld_6058.le))

theorem artin_galois_le_lem_1438 : 0 < E.artinGaloisDef_610 ∧ E.artinGaloisDef_610 ≤ 1 / 50 := by
  have hη := E.g.val_fld_6058
  have hN1 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.prop_fld_1156
  have h_le_hyp_7904 := E.prop_fld_1272
  unfold SchemesCurvesNs564.artinGaloisDef_610
  constructor
  · exact mul_pos (by linarith) hη
  · have : ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    linarith

theorem sum_le_lem_802 {j₁ : ℕ} (hj : j₁ < E.CoreArithmeticNs2718) (hZT : E.Z ≤ E.sc.T) :
    E.expDef_24 j₁ * Real.exp E.artinGaloisDef_610 ≤ E.g.β * E.sc.T ^ 2 := by
  have hη := E.g.val_fld_6058
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.artin_galois_le_lem_1846]
  have hK : (E.g.K : ℝ) = E.N₁ * E.CoreArithmeticNs2718 := by exact_mod_cast E.matrix_linear_eq_lem_10742
  have h_step_hyp_45132 : (j₁ : ℝ) + 1 ≤ E.CoreArithmeticNs2718 := by exact_mod_cast hj
  have val_fld_4070 : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have matrixLinearDef_1242 : (j₁ : ℝ) * E.N₁ + (E.N₁ - 1) ≤ E.N₁ * E.CoreArithmeticNs2718 := by nlinarith
  have matrix_linear_eq_lem_5150 : (j₁ : ℝ) * E.N₁ * E.g.η + E.artinGaloisDef_610 ≤ E.g.K * E.g.η := by
    unfold SchemesCurvesNs564.artinGaloisDef_610
    rw [hK]
    have := mul_le_mul_of_nonneg_right matrixLinearDef_1242 hη.le
    linarith
  have h_abs_le_hyp_20 : Real.exp (E.g.K * E.g.η) ≤ E.sc.T := E.exp_le_of_log_lem_10.trans hZT
  calc E.expDef_24 j₁ * Real.exp E.artinGaloisDef_610 = E.g.β * Real.exp ((j₁ : ℝ) * E.N₁ * E.g.η + E.artinGaloisDef_610) := by
        rw [SchemesCurvesNs564.expDef_24, Real.exp_add]; ring
    _ ≤ E.g.β * Real.exp (E.g.K * E.g.η) := by gcongr
    _ ≤ E.g.β * E.sc.T := by gcongr
    _ ≤ E.g.β * E.sc.T ^ 2 := by
        gcongr
        calc E.sc.T = E.sc.T * 1 := (mul_one _).symm
          _ ≤ E.sc.T * E.sc.T := by gcongr
          _ = E.sc.T ^ 2 := (sq _).symm

theorem exp_le_lem_356 {k : ℝ} (hk : 2 ≤ k) : Real.exp E.artinGaloisDef_610 ≤ k * (1 - 1 / E.sc.T) := by
  obtain ⟨h_ne_zero_hyp_608, val_fld_1682⟩ := artin_galois_le_lem_1438 E
  have hT := E.sc.artin_galois_le_lem_1846
  have he := Real.add_one_le_exp (-E.artinGaloisDef_610)
  have hep := Real.exp_pos E.artinGaloisDef_610
  have hmul : Real.exp E.artinGaloisDef_610 * Real.exp (-E.artinGaloisDef_610) = 1 := by rw [← Real.exp_add]; simp
  have h1 : Real.exp E.artinGaloisDef_610 ≤ 50 / 49 := by nlinarith
  have hTi : 1 / E.sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
  have h3 : 2 * (1 - 1 / E.sc.T) ≤ k * (1 - 1 / E.sc.T) := mul_le_mul_of_nonneg_right hk (by linarith)
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs2196

end
