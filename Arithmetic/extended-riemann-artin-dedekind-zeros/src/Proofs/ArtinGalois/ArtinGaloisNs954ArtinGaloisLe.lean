module
public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ConvexMeasure.ArtinGaloisNs2494ConvexMeasureLt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs954
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section h_step_hyp_16244

private theorem artin_galois_le_lem_920 (sc : CoreArithmeticNs3364) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
  linarith [(sc.computable_exists_lem_38 P hP).2]

private theorem artin_galois_ne_lem_102 {E : SchemesCurvesNs564 L} {τ : L ≃ₐ[ℚ] L} {i : ℕ} (hi : i + E.m₁ < E.CoreArithmeticNs2718) :
    (E.IsLogExpLePred8 (τ, i)).2 ≠ i := by
  have h1 := E.prop_fld_324
  have hk : 1 ≤ (E.CoreArithmeticNs2718 - 1 - i) / E.m₁ := by
    rw [Nat.one_le_div_iff (by omega)]
    omega
  have h2 : 1 * E.m₁ ≤ (E.CoreArithmeticNs2718 - 1 - i) / E.m₁ * E.m₁ := Nat.mul_le_mul_right _ hk
  simp only [SchemesCurvesNs564.IsLogExpLePred8]
  omega

private theorem artin_galois_le_lem_2328 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) (τ' : L ≃ₐ[ℚ] L) (j : ℕ) :
    (artinGaloisDef_1080 F.τ F.i F.f + artinGaloisDef_1080 F.V.1 F.V.2 F.r) τ' j ≤ F.m := by
  have coeff_ne_zero_of_val_lem : F.V.2 ≠ F.i := artin_galois_ne_lem_102 (E := E) (τ := F.τ) F.finrank_lt_of_prime_lem_2
  have hf := F.val_le_lem_24
  have hr := F.r_le
  simp only [Pi.add_apply, artinGaloisDef_1080]
  by_cases h1 : τ' = F.τ ∧ j = F.i
  · have h2 : ¬ (τ' = F.V.1 ∧ j = F.V.2) := fun h2 => coeff_ne_zero_of_val_lem (h2.2.symm.trans h1.2)
    rw [if_pos h1, if_neg h2]
    omega
  · rw [if_neg h1]
    split_ifs <;> omega

private theorem artin_galois_eq_lem_1854 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.y := by
  have hf := F.val_le_lem_24
  have hr := F.r_le
  refine ArtinGaloisNs1624.convex_measure_le_lem_3034 E fun τ' j => ?_
  simp only [artinGaloisDef_1080]
  split_ifs <;> omega

private theorem artin_galois_le_lem_3778 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.s :=
  ArtinGaloisNs1624.convex_measure_le_lem_3034 E fun τ' j => artin_galois_le_lem_2328 F τ' j

private theorem artin_galois_le_lem_440 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.IsArtinGaloisLtPred86 F.σ F.r F.V τ j k ≤ 1 := by
  unfold SchemesCurvesNs564.IsArtinGaloisLtPred86
  split_ifs
  · have h1 : F.σ k / (E.A : ℝ) ≤ 1 := div_le_one_of_le₀ (F.prop_fld_866 k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

private theorem artin_galois_lt_lem_172 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.mvpolyPolyDef_720 := by
  unfold ArtinGaloisNs3050.mvpolyPolyDef_720
  apply ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_prop_lem_1750 E
  · exact artin_galois_le_lem_440 F
  · intro τ j k
    unfold SchemesCurvesNs564.IsArtinGaloisLtPred86
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, Nat.lt_of_succ_lt hc.2⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.val_fld_1466 (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · intro τ j k hk
    have hr := F.r_le
    unfold SchemesCurvesNs564.IsArtinGaloisLtPred86
    rw [if_neg]
    rintro ⟨-, h⟩
    omega

private theorem artin_galois_eq_lem_3780 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m F.c := by
  unfold ArtinGaloisNs3050.c
  apply ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_prop_lem_1750 E
  · intro τ j k
    split_ifs
    · exact zero_le_one
    · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_le_lem_1258 E F.r (fun _ _ k => F.prop_fld_866 k) τ j k
  · intro τ j k
    split_ifs
    · exact le_rfl
    · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_le_lem_1038 E F.r (fun _ _ => F.val_fld_1466) τ j k
  · intro τ j k hk
    split_ifs
    · rfl
    · exact ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_eq_zero_lem_206 E _ (le_trans F.r_le hk) τ j

private theorem artin_galois_eq_lem_1042 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) : ConvexMeasureNs1540 E.w E.sc F.m F.q₁ := by
  obtain ⟨h1, h2⟩ := F.adm
  obtain ⟨hs, -, -⟩ := F.side
  have hY : (1 : ℝ) ≤ E.sc.Y ^ F.m := one_le_pow₀ (artin_galois_le_lem_920 E.sc)
  have h_lt_hyp_1586 : 0 < F.q₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_le_hyp_2472 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have h_lt_hyp_598 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hlo : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.prop_fld_1228
    unfold SchemesCurvesNs564.Υ
    push_cast
    exact this
  refine ⟨?_, ?_⟩
  · rcases Nat.lt_or_ge E.Υ 2 with h_le_hyp_814 | h_le_hyp_814
    · have h_le_hyp_11730 : E.Υ = 1 := by omega
      have hq : F.q₁ = F.q := by    rw [F.q₁_eq, h_le_hyp_11730, Nat.div_one]
      rw [hq]
      exact h1
    · have hu : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_hyp_814
      have hlt : F.q < (F.q₁ + 1) * E.Υ := by
        rw [F.q₁_eq]
        exact Nat.lt_div_mul_add h_lt_hyp_598 |>.trans_eq (by ring)
      have hlt' : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by exact_mod_cast hlt
      have h_le_hyp_7896 : E.sc.lo ≤ (E.Υ : ℝ) := by
        rcases le_or_gt E.sc.lo 1 with h | h
        · linarith
        · nlinarith
      have e1 : E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3 < (F.q₁ : ℝ) + 1 := by
        have h4 : (E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3) * (E.Υ : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by
          calc (E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3) * (E.Υ : ℝ) = E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 4 := by ring
            _ ≤ (F.q : ℝ) := hs
            _ < _ := hlt'
        exact lt_of_mul_lt_mul_right h4 (by positivity)
      have e2 : (E.Υ : ℝ) + 1 ≤ (E.Υ : ℝ) ^ 3 := by
        have hu0 : (0 : ℝ) ≤ E.Υ := by positivity
        have hsq : (4 : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
        have h3 : (E.Υ : ℝ) * 4 ≤ (E.Υ : ℝ) * (E.Υ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq hu0
        nlinarith
      have matrix_linear_eq_lem_9940 : E.sc.Y ^ F.m * E.sc.lo ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) :=
        mul_le_mul_of_nonneg_left h_le_hyp_7896 (by positivity)
      have matrix_linear_eq_lem_662 : E.sc.Y ^ F.m * ((E.Υ : ℝ) + 1) ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
      nlinarith
  · have diff_on_diff_exists_lem_8 : Real.log F.q₁ ≤ Real.log F.q :=
      Real.log_le_log (by exact_mod_cast h_lt_hyp_1586) (by exact_mod_cast h_le_hyp_2472)
    calc (Fintype.card E.w.D : ℝ) * Real.log F.q₁ ≤ (Fintype.card E.w.D : ℝ) * Real.log F.q :=
          mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
      _ ≤ E.sc.T := h2

end h_step_hyp_16244

theorem artin_galois_prop_lem_772 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    E.ArtinGaloisNs1154 F.m F.y F.q ∧ E.ArtinGaloisNs1154 F.m F.y F.q₁ ∧ E.ArtinGaloisNs1154 F.m F.mvpolyPolyDef_720 F.q ∧ E.ArtinGaloisNs1154 F.m F.s F.q₁ ∧ E.ArtinGaloisNs1154 F.m F.c F.q := by
  refine ⟨0, fun E _ F => ?_⟩
  have base : 1 ≤ F.m ∧ F.m ≤ E.sc.n ∧ (F.m : ℝ) ≤ E.Z := ⟨F.prop_fld_1336, F.m_le_n, F.prop_fld_72⟩
  exact ⟨⟨base.1, base.2.1, base.2.2, artin_galois_eq_lem_1854 F, F.adm⟩, ⟨base.1, base.2.1, base.2.2, artin_galois_eq_lem_1854 F, artin_galois_eq_lem_1042 F⟩,
    ⟨base.1, base.2.1, base.2.2, artin_galois_lt_lem_172 F, F.adm⟩, ⟨base.1, base.2.1, base.2.2, artin_galois_le_lem_3778 F, artin_galois_eq_lem_1042 F⟩,
    ⟨base.1, base.2.1, base.2.2, artin_galois_eq_lem_3780 F, F.adm⟩⟩

theorem artin_galois_le_lem_2908 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) : ∀ τ k μ, F.mvpolyPolyDef_720 τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [ArtinGaloisNs3050.mvpolyPolyDef_720, ArtinGaloisNs3050.s, SchemesCurvesNs564.convex_measure_ne_zero_lem_166, SchemesCurvesNs564.IsSubmoduleIffPred]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hc : (τ, j) = F.V ∧ k < F.r
  · have h_le_hyp_5810 := hc.2
    have hV : artinGaloisDef_1080 F.V.1 F.V.2 F.r τ j = F.r := by
      unfold artinGaloisDef_1080
      rw [if_pos ⟨congrArg Prod.fst hc.1, congrArg Prod.snd hc.1⟩]
    have h1 := artin_galois_le_lem_440 F τ j k
    split_ifs with hk
    · calc E.IsArtinGaloisLtPred86 F.σ F.r F.V τ j k * (E.artinGaloisDef_566 j).indicator 1 μ
          ≤ 1 * (E.artinGaloisDef_566 j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 (zero_le)
        _ = _ := one_mul _
    · exfalso
      apply hk
      simp only [Pi.add_apply, hV]
      omega
  · have h0 : E.IsArtinGaloisLtPred86 F.σ F.r F.V τ j k = 0 := by
      unfold SchemesCurvesNs564.IsArtinGaloisLtPred86
      rw [if_neg hc]
    rw [h0, zero_mul]
    exact zero_le

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs954

end
