module

public import Proofs.ArtinGalois.ArtinGaloisNs1214CoreArithmetic1216
public import Proofs.ArtinGalois.ArtinGaloisNs776ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs776ArtinGaloisEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs776SumExists14
public import Proofs.ArtinGalois.ArtinGaloisNs776CardLe50
public import Proofs.ArtinGalois.ArtinGaloisNs66SumLe4
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.ArtinGalois.QuantitativeMonoPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open ArtinGaloisNs776 in
theorem artin_galois_le_lem_2502 (hH : Quantitative.IsExpGaloisExistsPred L) : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ (F : E.ArtinGaloisNs662) (k : ℕ),
    k < F.r → dist (E.S.nu_2 (E.A • coreArithmeticDef_1216 F (k + 1))) (E.S.nu_2 (E.A • coreArithmeticDef_1216 F k)) ≤ E.g.β / E.sc.T := by
  classical
  obtain ⟨c₀, hc₀⟩ := ArtinDedekindLSeries.ArtinGaloisNs66.artin_galois_prop_lem_2790 hH
  refine ⟨c₀ + 10, ?_⟩
  intro E hE F k hk
  obtain ⟨hcR, hZc, -⟩ := hE
  have hr := F.r_eq
  have h_le_hyp_5810 : k < F.S.r := by omega
  have hm1 : 1 ≤ F.m' := F.prop_fld_1336.trans F.combinatorics_graph_le_lem_680
  have hn : (ArtinDedekindLSeries.CoreArithmeticNs3364.depth E.sc F.m').n = F.m' := ArtinDedekindLSeries.CoreArithmeticNs3364.artin_galois_eq_lem_5298 hm1 F.prop_fld_2122
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have h_le_hyp_13692 : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have h_le_hyp_7250 : E.Z ^ 10 ≤ E.sc.T := (pow_le_pow_right₀ val_fld_588 (by omega : 10 ≤ c₀ + 10)).trans hZc
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ val_fld_588 (by norm_num : (10 : ℕ) ≠ 0)).trans h_le_hyp_7250
  have h_eq_hyp_6304 := E.exp_eventually_lem_18.2.1
  have h_step_hyp_55652 : E.sc.T ^ E.matrixDef_284 ≤ E.g.β := h_eq_hyp_6304.2.2.1
  have hlo : (E.g.β * E.sc.T) ^ E.matrixDef_284 ≤ E.sc.lo := h_eq_hyp_6304.2.2.2.1
  have h_le_hyp_2972 : (1 : ℝ) ≤ E.g.β := (one_le_pow₀ (by linarith)).trans h_step_hyp_55652
  have h_mem_hyp_3552 : (1 : ℝ) ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 (by linarith)
  have h_step_hyp_38728 : E.g.β⁻¹ ≤ E.sc.τ := E.exp_eventually_lem_18.1.1.2
  have h_le_hyp_5408 : (E.g.β * E.sc.T) ^ 10 ≤ E.sc.lo := (pow_le_pow_right₀ h_mem_hyp_3552 (by omega)).trans hlo
  have h_le_hyp_15048 : (E.g.β * E.sc.T) ^ c₀ ≤ E.sc.lo := (pow_le_pow_right₀ h_mem_hyp_3552 (by omega)).trans hlo
  have h_exp_hyp_66 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ h_mem_hyp_3552 (by omega)).trans hlo
  have h_le_hyp_3136 : (1 : ℝ) ≤ E.sc.lo := (one_le_pow₀ h_mem_hyp_3552).trans h_le_hyp_5408
  have h_le_hyp_814 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    simp only [SchemesCurvesNs564.Υ, Nat.cast_pow]; exact E.prop_fld_1228
  have h_le_hyp_15214 : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ h_le_hyp_3136 (by norm_num)).trans h_le_hyp_814
  have h_le_hyp_6136 : E.sc.T ^ c₀ ≤ (E.Υ : ℝ) :=
    ((pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_le_hyp_2972) c₀).trans h_le_hyp_15048).trans h_le_hyp_15214
  have h_mem_hyp_2608 : 0 ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have h1 := E.sc.ω.artin_galois_eq_of_sum_lem_26
      rw [h0, Finset.sum_empty] at h1
      exact zero_ne_one h1
    have h2 := (E.sc.computable_exists_lem_38 P hP).2
    have h3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := card_le_lem_50 E
  have h_step_hyp_29356 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have h_le_hyp_2190 : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.CoreArithmeticNs2718 := by exact_mod_cast E.prop_fld_2270
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.IsConvexMeasureLePred64, E.matrix_linear_eq_lem_10742]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.val_fld_6058.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.exp_le_of_log_lem_10
  have h_step_hyp_50318 : ((E.p.1.P : ℕ) : ℝ) ≤ E.sc.T := h_le_hyp_2190.trans hZT
  have hSP : F.S.P = E.P := F.matrix_linear_eq_lem_6592
  have h_le_hyp_9864 : (F.S.N k : ℝ) = (E.P : ℝ) * E.Υ * F.S.N (k + 1) := by
    rw [F.S.core_arithmetic_eq_lem_19488 k h_le_hyp_5810, hSP, F.prop_fld_404]; push_cast [SchemesCurvesNs564.Υ]; ring
  have h_lin_indep_hyp_70 : (F.S.r : ℝ) ≤ E.Z := by rw [hr]; exact (Nat.cast_le.2 F.r_le).trans F.prop_fld_1690
  have h_card_hyp_56 : (Fintype.card (Option (Spec k F.S.r ⊕ Unit)) : ℝ) ≤ 2 * E.Z := by
    have h1 : Fintype.card (Option (Spec k F.S.r ⊕ Unit)) = F.S.r + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
    rw [h1]; push_cast; linarith
  have h_le_hyp_14548 : E.Z ^ 3 ≤ E.Z ^ 10 := pow_le_pow_right₀ val_fld_588 (by norm_num)
  have h_eq_hyp_4454 : 2 * E.Z ^ 2 ≤ E.Z ^ 3 := by
    have e : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h_le_hyp_11694 : E.Z ≤ E.Z ^ 2 := le_self_pow₀ val_fld_588 (by norm_num)
  have h_finrank_hyp_70 : (Fintype.card (Option (Spec k F.S.r ⊕ Unit)) : ℝ) ≤ E.sc.T := by
    linarith [h_card_hyp_56, h_eq_hyp_4454, h_le_hyp_14548, h_le_hyp_7250, h_le_hyp_11694]
  have hcard : (Fintype.card E.w.D : ℝ) * Fintype.card (Option (Spec k F.S.r ⊕ Unit)) ≤ E.sc.T := by
    calc _ ≤ E.Z * (2 * E.Z) := mul_le_mul hd h_card_hyp_56 (Nat.cast_nonneg _) (by linarith)
      _ = 2 * E.Z ^ 2 := by ring
      _ ≤ E.sc.T := (h_eq_hyp_4454.trans h_le_hyp_14548).trans h_le_hyp_7250
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos E.g.val_fld_5168 (by linarith)).le
  have h_step_hyp_36490 : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (convexMeasureDef_696 E.w.D q) : ℝ) = Real.exp ((Fintype.card E.w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [convexMeasureDef_696, Fintype.card_pi, ZMod.card]
  have h_step_hyp_20978 : ∀ (q : ℕ) [NeZero q], (Fintype.card (convexMeasureDef_696 E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [h_step_hyp_36490, ← Real.log_pow, Real.exp_log (pow_pos hq _)]
  have h_card_hyp_108 : (Fintype.card (convexMeasureDef_696 E.w.D (F.S.N (k + 1))) : ℝ) ≤ Real.exp E.sc.T := by
    rw [h_step_hyp_36490]; exact Real.exp_le_exp.2 (F.adm (k + 1) (by omega)).2
  have h_card_le_hyp_378 : (Fintype.card (ArtinGaloisStruct514 F k) : ℝ) ≤ Real.exp E.sc.T := exp_card_le_lem F hk h_le_hyp_7250
  have h_step_hyp_49448 : ∀ γ : Spec k F.S.r ⊕ Unit, E.sc.Y ^ (ArtinDedekindLSeries.CoreArithmeticNs3364.depth E.sc F.m').n * (E.g.β * E.sc.T) ^ c₀ ≤
      (AlgebraicNumbers F k γ : ℝ) ∧ (Fintype.card E.w.D : ℝ) * Real.log (AlgebraicNumbers F k γ) ≤ E.sc.T := by
    intro γ
    have ha := F.adm _ (core_arithmetic_le_lem_4280 F hk (some γ))
    rw [hn]
    exact ⟨(mul_le_mul_of_nonneg_left h_le_hyp_15048 (pow_nonneg h_mem_hyp_2608 _)).trans ha.1, ha.2⟩
  have h_step_hyp_5802 : (AlgebraicNumbers F k (.inr ()) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N k ∧
      (Fintype.card E.w.D : ℝ) * Real.log (F.S.N k) ≤ E.sc.T := by
    refine ⟨?_, (F.adm k hk.le).2⟩
    show (F.S.N (k + 1) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N k
    rw [h_le_hyp_9864]
    have val_fld_4070 : (0 : ℝ) ≤ F.S.N (k + 1) := Nat.cast_nonneg _
    have h_le_hyp_10734 : E.sc.T ^ c₀ ≤ (E.P : ℝ) * E.Υ := h_le_hyp_6136.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    calc (F.S.N (k + 1) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N (k + 1) * ((E.P : ℝ) * E.Υ) := mul_le_mul_of_nonneg_left h_le_hyp_10734 val_fld_4070
      _ = (E.P : ℝ) * E.Υ * F.S.N (k + 1) := by ring
  have h_ne_hyp_148 : 1 ≤ E.w.artinGaloisDef_1328 := by linarith [E.w.val_fld_6436.hundred]
  have h_le_hyp_15130 : E.w.artinGaloisDef_1328 ^ 3 ≤ E.Z := (pow_le_pow_right₀ h_ne_hyp_148 (by norm_num)).trans E.artin_galois_le_lem_1856
  have h4 : 4 * (Fintype.card E.w.D : ℝ) * E.w.artinGaloisDef_1328 ^ 3 * (F.S.P : ℝ) * F.S.N (k + 1) ≤ E.sc.τ * F.S.N k := by
    have h_step_hyp_35946 : 4 * (Fintype.card E.w.D : ℝ) * E.w.artinGaloisDef_1328 ^ 3 ≤ E.sc.τ * E.Υ := by
      have h1 : (Fintype.card E.w.D : ℝ) * E.w.artinGaloisDef_1328 ^ 3 ≤ E.Z * E.Z :=
        mul_le_mul hd h_le_hyp_15130 (by positivity) (by linarith)
      have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 10 ≤ E.sc.τ * E.Υ :=
        mul_le_mul h_step_hyp_38728 (h_le_hyp_5408.trans h_le_hyp_15214) (by positivity) (by linarith [E.sc.core_arithmetic_lt_lem_244])
      have h3 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 10 = E.g.β ^ 9 * E.sc.T ^ 10 := by
        have : E.g.β ≠ 0 := by linarith
        field_simp
      have h5 : E.sc.T ^ 10 ≤ E.g.β ^ 9 * E.sc.T ^ 10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h_le_hyp_2972)
      have core_arithmetic_eq_lem_23628 : 4 * (E.Z * E.Z) ≤ E.sc.T ^ 10 := by
        have e0 : E.Z * E.Z ≤ E.sc.T * E.sc.T := mul_le_mul hZT hZT (by linarith) (by linarith)
        have e1 : 4 * (E.Z * E.Z) ≤ E.sc.T * E.sc.T * E.sc.T := by
          calc 4 * (E.Z * E.Z) ≤ 4 * (E.sc.T * E.sc.T) := by linarith
            _ ≤ E.sc.T * (E.sc.T * E.sc.T) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = E.sc.T * E.sc.T * E.sc.T := by ring
        have e2 : E.sc.T * E.sc.T * E.sc.T = E.sc.T ^ 3 := by ring
        rw [e2] at e1
        exact e1.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      rw [h3] at h2
      linarith [h1, core_arithmetic_eq_lem_23628, h5, h2]
    rw [h_le_hyp_9864, show (F.S.P : ℝ) = (E.P : ℝ) by rw [hSP]]
    have hPN : (0 : ℝ) ≤ (E.P : ℝ) * F.S.N (k + 1) := by positivity
    calc 4 * (Fintype.card E.w.D : ℝ) * E.w.artinGaloisDef_1328 ^ 3 * (E.P : ℝ) * F.S.N (k + 1) =
          (4 * (Fintype.card E.w.D : ℝ) * E.w.artinGaloisDef_1328 ^ 3) * ((E.P : ℝ) * F.S.N (k + 1)) := by ring
      _ ≤ (E.sc.τ * E.Υ) * ((E.P : ℝ) * F.S.N (k + 1)) := mul_le_mul_of_nonneg_right h_step_hyp_35946 hPN
      _ = E.sc.τ * ((E.P : ℝ) * E.Υ * F.S.N (k + 1)) := by ring
  have h_eq_hyp_688 := artin_galois_eq_lem_598 F hk
  have h_step_hyp_7792 : MatrixLinearNs1134 (F.X.X k) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_eq_hyp_688
  have schemes_curves_mem_lem_272 : k + 1 ≤ F.S.r := by omega
  have h_step_hyp_4990 : MatrixLinearNs1134 (F.X.X' k) :=
    (convex_measure_iff_lem_316.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (F.X.matrix_linear_eq_of_zmod_lem_106 (k + 1) schemes_curves_mem_lem_272))).1 ⟨k, by omega⟩
  have hNames := inj_eq_lem_580 F hk
  have h_step_hyp_24086 : ∀ γ, MatrixLinearNs1134 (combinatoricsGraphDef_338 F k γ) := fun γ => (convex_measure_iff_lem_316.1 hNames).1 γ
  have h_step_hyp_15586 : ∀ α, MatrixLinearNs1134 (artinGaloisDef_864 F k (nat_deg_exists_lem_2 k F.S.r α)) := by
    rintro (_ | γ)
    · show MatrixLinearNs1134 (artinGaloisDef_864 F k k); rw [artin_galois_eq_lem_7946]; exact h_step_hyp_7792
    · exact h_step_hyp_24086 γ
  have h_step_hyp_41852 : ∀ α, MatrixLinearNs1134 (artinGaloisDef_864 F (k + 1) (nat_deg_exists_lem_2 k F.S.r α)) := by
    rintro (_ | γ)
    · show MatrixLinearNs1134 (artinGaloisDef_864 F (k + 1) k); rw [artin_galois_eq_lem_2110]; exact h_step_hyp_4990
    · rw [artin_galois_eq_lem_9040]; exact h_step_hyp_24086 γ
  have h_step_hyp_36928 : ∀ j, ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.prop_fld_2122, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, convex_measure_le_lem_2688 F j⟩
  have matrix_linear_mem_lem_1702 : ∀ IsCoreArithmeticLePred110, (IsCoreArithmeticLePred110 = k ∨ IsCoreArithmeticLePred110 = k + 1) → (∀ α, MatrixLinearNs1134 (artinGaloisDef_864 F IsCoreArithmeticLePred110 (nat_deg_exists_lem_2 k F.S.r α))) →
      E.w.ArtinGaloisNs2986 (ArtinDedekindLSeries.CoreArithmeticNs3364.depth E.sc F.m') (matrix_linear_le_lem_32 F k) (fun α => E.w.artinGaloisDef_1058 1 (artinGaloisDef_864 F IsCoreArithmeticLePred110 (nat_deg_exists_lem_2 k F.S.r α))) (coreArithmeticDef_1216 F IsCoreArithmeticLePred110) := by
    intro IsCoreArithmeticLePred110 h_le_hyp_916 hU
    have h := E.ℛ.prop_fld_2346 F.m' (fun α : Option (Spec k F.S.r ⊕ Unit) => F.e (nat_deg_exists_lem_2 k F.S.r α))
      (fun α => F.S.N (nat_deg_exists_lem_2 k F.S.r α)) (fun α => artinGaloisDef_864 F IsCoreArithmeticLePred110 (nat_deg_exists_lem_2 k F.S.r α)) (fun _ => 1) h_finrank_hyp_70
      (fun α => h_step_hyp_36928 _) (fun α => F.adm _ (core_arithmetic_le_lem_4280 F hk α)) hU (fun _ => le_rfl)
    simp only [one_smul] at h
    rw [artin_galois_eq_lem_7180 F hk h_le_hyp_916]
    exact h
  have hx1 := matrix_linear_mem_lem_1702 (k + 1) (Or.inr rfl) h_step_hyp_41852
  have hx0 := matrix_linear_mem_lem_1702 k (Or.inl rfl) h_step_hyp_15586
  have hV1 : (fun α : Option (Spec k F.S.r ⊕ Unit) => E.w.artinGaloisDef_1058 1 (artinGaloisDef_864 F (k + 1) (nat_deg_exists_lem_2 k F.S.r α))) =
      fun α => α.elim (E.w.artinGaloisDef_1058 1 (F.X.X' k)) fun γ => E.w.artinGaloisDef_1058 1 (combinatoricsGraphDef_338 F k γ) := by
    funext α
    rcases α with _ | γ
    · show E.w.artinGaloisDef_1058 1 (artinGaloisDef_864 F (k + 1) k) = E.w.artinGaloisDef_1058 1 (F.X.X' k)
      rw [artin_galois_eq_lem_2110]
    · show E.w.artinGaloisDef_1058 1 (artinGaloisDef_864 F (k + 1) (nat_deg_exists_lem_2 k F.S.r (some γ))) = E.w.artinGaloisDef_1058 1 (combinatoricsGraphDef_338 F k γ)
      rw [artin_galois_eq_lem_9040]; rfl
  have hV0 : (fun α : Option (Spec k F.S.r ⊕ Unit) => E.w.artinGaloisDef_1058 1 (artinGaloisDef_864 F k (nat_deg_exists_lem_2 k F.S.r α))) =
      fun α => α.elim (E.w.artinGaloisDef_1058 1 (F.X.X k)) fun γ => E.w.artinGaloisDef_1058 1 (combinatoricsGraphDef_338 F k γ) := by
    funext α
    rcases α with _ | γ
    · show E.w.artinGaloisDef_1058 1 (artinGaloisDef_864 F k k) = E.w.artinGaloisDef_1058 1 (F.X.X k)
      rw [artin_galois_eq_lem_7946]
    · rfl
  rw [hV1] at hx1
  rw [hV0] at hx0
  have h_mem_hyp_1340 : ∀ P ∈ (ArtinDedekindLSeries.CoreArithmeticNs3364.depth E.sc F.m').ω.S, ∃ h_mvpoly_poly_hyp_118 : (Spec k F.S.r ⊕ Unit) × (L ≃ₐ[ℚ] L) → towerBound →
      ZMod ((P : ℕ) ^ (ArtinDedekindLSeries.CoreArithmeticNs3364.depth E.sc F.m').n),
      E.w.IsPrimeZmodPropPred2 P (ArtinDedekindLSeries.CoreArithmeticNs3364.depth E.sc F.m').n ((ArtinDedekindLSeries.CoreArithmeticNs3364.depth E.sc F.m').τ / 4) h_mvpoly_poly_hyp_118 (fun γ => E.w.artinGaloisDef_1058 1 (combinatoricsGraphDef_338 F k γ)) := by
    intro P hP
    have hPs : P ∈ E.w.IsMultiplicativeSpectrumPoint := E.exp_eventually_lem_18.2.2.1.2.1 (Finset.mem_coe.mpr hP)
    set MatrixLinearNs1248 : ℝ := E.g.β * E.sc.T with h_step_hyp_21066
    have hB : 100 ≤ MatrixLinearNs1248 := by
      rw [h_step_hyp_21066]
      exact le_trans (by linarith : (100 : ℝ) ≤ 1 * E.sc.T) (mul_le_mul_of_nonneg_right h_le_hyp_2972 (by linarith))
    have val_fld_2436 : (10000 : ℝ) ≤ MatrixLinearNs1248 ^ 2 := by
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ MatrixLinearNs1248 * MatrixLinearNs1248 := mul_le_mul hB hB (by norm_num) (by linarith)
        _ = MatrixLinearNs1248 ^ 2 := by ring
    set M : ℕ := ⌊MatrixLinearNs1248 ^ 2⌋₊ with h_step_hyp_22732
    have hM1 : MatrixLinearNs1248 ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM2 : (M : ℝ) ≤ MatrixLinearNs1248 ^ 2 := Nat.floor_le (sq_nonneg _)
    have h_lt_hyp_2154 : (0 : ℝ) < M := by linarith
    have h_lt_hyp_654 : 0 < M := by exact_mod_cast h_lt_hyp_2154
    have h_step_hyp_49020 : ((P : ℕ) : ℝ) ≤ E.sc.Y := (E.sc.computable_exists_lem_38 P hP).2
    have h_mem_hyp_3346 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ (ArtinDedekindLSeries.CoreArithmeticNs3364.depth E.sc F.m').n := pow_pos (by exact_mod_cast P.2.pos) _
    obtain ⟨h_mvpoly_poly_hyp_118, h_ideal_hyp_78⟩ := E.w.card_zmod_eq_of_prime_lem_6 hPs (ArtinDedekindLSeries.CoreArithmeticNs3364.depth E.sc F.m').n (q := AlgebraicNumbers F k)
      ((P : ℕ) ^ (ArtinDedekindLSeries.CoreArithmeticNs3364.depth E.sc F.m').n * M) (Nat.le_mul_of_pos_right _ h_lt_hyp_654)
      (fun γ => by
        have h₁ := (F.adm _ (core_arithmetic_le_lem_4280 F hk (some γ))).1
        have h₂ : ((P : ℕ) : ℝ) ^ (ArtinDedekindLSeries.CoreArithmeticNs3364.depth E.sc F.m').n * M ≤ E.sc.Y ^ F.m' * E.sc.lo := by
          rw [hn]
          exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 _) (hM2.trans h_exp_hyp_66) h_lt_hyp_2154.le
            (pow_nonneg h_mem_hyp_2608 _)
        have h₃ : ((((P : ℕ) ^ (ArtinDedekindLSeries.CoreArithmeticNs3364.depth E.sc F.m').n * M : ℕ)) : ℝ) ≤ (AlgebraicNumbers F k γ : ℝ) := by
          push_cast; exact h₂.trans h₁
        exact_mod_cast h₃)
      (combinatoricsGraphDef_338 F k) hNames
    refine ⟨h_mvpoly_poly_hyp_118, h_ideal_hyp_78.1, fun α τ' => (h_ideal_hyp_78.2 α τ').trans ?_⟩
    push_cast
    rw [mul_comm (Fintype.card E.w.D : ℝ), mul_div_mul_left _ _ h_mem_hyp_3346.ne',
      div_le_div_iff₀ h_lt_hyp_2154 (by norm_num)]
    have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
    have h_eq_hyp_322 : (Fintype.card E.w.D : ℝ) * 4 ≤ E.g.β⁻¹ * (MatrixLinearNs1248 ^ 2 / 2) := by
      have : E.g.β⁻¹ * (MatrixLinearNs1248 ^ 2 / 2) = E.g.β * E.sc.T ^ 2 / 2 := by
        rw [h_step_hyp_21066]; field_simp
      rw [this]
      have linear_recurrence_eq_lem_486 : (Fintype.card E.w.D : ℝ) * 4 ≤ 4 * E.sc.T := by linarith [hd, hZT]
      have linear_recurrence_eq_lem_500 : 8 * E.sc.T ≤ E.sc.T * E.sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have linear_recurrence_eq_lem_320 : E.sc.T * E.sc.T ≤ E.g.β * E.sc.T ^ 2 := by
        rw [← sq]; exact le_mul_of_one_le_left (sq_nonneg _) h_le_hyp_2972
      linarith
    calc (Fintype.card E.w.D : ℝ) * 4 ≤ E.g.β⁻¹ * (MatrixLinearNs1248 ^ 2 / 2) := h_eq_hyp_322
      _ ≤ E.sc.τ * M := mul_le_mul h_step_hyp_38728 (by linarith) (by positivity) (by linarith [inv_pos.mpr h_ne_zero_hyp_1696])
  let MatrixLinearNs2022 : AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2146 E.w (ArtinDedekindLSeries.CoreArithmeticNs3364.depth E.sc F.m') E.g c₀ (Spec k F.S.r) Unit (ArtinGaloisStruct514 F k)
      (convexMeasureDef_696 E.w.D (F.S.N (k + 1))) (F.S.N k) (AlgebraicNumbers F k) :=
    { j := ()
      τ := F.τ
      card := hcard
      a := matrix_linear_le_lem_32 F k
      convex_measure_eq_lem_2594 := fun t => by rw [hn]; exact (convex_measure_le_lem_2688 F _ t.2).1
      prop_fld_2110 := fun t => (convex_measure_le_lem_2688 F _ t.2).2.1
      le_one := fun t => (convex_measure_le_lem_2688 F _ t.2).2.2
      MatrixLinearNs298 := E.g.β * E.Z
      prop_fld_398 := le_mul_of_one_le_right (by linarith) val_fld_588
      prop_fld_672 := mul_le_mul_of_nonneg_left (hZT.trans (le_self_pow₀ (by linarith) (by norm_num))) (by linarith)
      int := fun m μ => convex_measure_le_lem_2940 F k m μ
      abelian_heights_eq_lem_3072 := fun m μ h => by
        have := convex_measure_le_lem_1548 F k m μ (by linarith) h
        rw [hA] at this
        exact ⟨this.1, this.2.1⟩
      eq := fun τ' h => convex_measure_ne_zero_lem_130 F k h
      X := F.X.X k
      T₀ := T₀ F k
      T₁ := F.X.X (k + 1)
      val_fld_4334 := h_card_le_hyp_378
      card_le_fld_22 := h_card_hyp_108
      deriv_norm_eventually_lem := h_eq_hyp_688
      U := combinatoricsGraphDef_338 F k
      prop_fld_380 := h_step_hyp_24086
      prop_fld_1116 := fun a => by
        rcases a with i | i
        · rw [artin_galois_lt_lem_746]
          intro ω ω' h
          exact congrFun (congrArg Prod.fst h) i
        · rw [artin_galois_eq_lem_5114]
          intro ω ω' h
          exact congrFun (congrArg Prod.snd h) i
      prop_fld_922 := fun b => by
        obtain ⟨⟩ := b
        rw [artin_galois_lt_lem_194]
        exact CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _
      prop_fld_1736 := h_step_hyp_49448
      h_mem_hyp_1340 := h_mem_hyp_1340
      val_fld_5894 := h_step_hyp_5802 }
  have hw := contNormDef F hZT
  have h_step_hyp_43736 : MatrixLinearNs2022.ConvexMeasureNs1968 (E.expDef_24 F.i) (IsExpLePred12 E F.i) := fun m μ h => by
    have := convex_measure_le_lem_1548 F k m μ (by linarith) h
    exact ⟨this.2.2.1, this.2.2.2⟩
  have hu : E.p.1.ι (F.τ • ((F.S.P : ℕ) : 𝓞 L)) = 0 := by
    have h1 : F.τ • ((F.S.P : ℕ) : 𝓞 L) = ((F.S.P : ℕ) : 𝓞 L) := by
      first
        | simp
        | exact map_natCast (MulSemiringAction.toRingHom _ _ F.τ) _
    rw [h1, hSP]
    exact AnalyticZeroFree.Field.prime_mem_lem_20 _
  have hu0 : E.p.1.ι (F.τ • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have hl : Real.log (1 + NumberField.house ((((F.S.P : ℕ) : 𝓞 L)) : L)) ≤ E.sc.T := by
    have h1 : NumberField.house ((((F.S.P : ℕ) : 𝓞 L)) : L) = (F.S.P : ℝ) := by
      have := NumberField.house_intCast (K := L) (F.S.P : ℤ)
      simpa using this
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + F.S.P by positivity)
    have h3 : (F.S.P : ℝ) ≤ E.sc.T := by rw [hSP]; exact h_step_hyp_50318
    linarith
  have h_ne_zero_hyp_608 : Real.log (1 + NumberField.house (((0 : 𝓞 L)) : L)) ≤ E.sc.T := by
    have h1 : NumberField.house (((0 : 𝓞 L)) : L) = 0 := by simp [NumberField.house]
    rw [h1]; simp; linarith
  have h_step_hyp_16726 : Loc (E.w.artinGaloisDef_1058 1 (F.X.X' k)) := Loc.comp h_step_hyp_4990.1 (fun z : convexMeasureDef_696 E.w.D (F.S.N k) => core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) z)
  have h_step_hyp_7166 : Loc (E.w.artinGaloisDef_1058 1 (F.X.X k)) := Loc.comp h_step_hyp_7792.1 (fun z : convexMeasureDef_696 E.w.D (F.S.N k) => core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) z)
  have hp1 : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (F.X.X' k) o ≠
      E.w.artinGaloisDef_1058 1 (F.X.X k) o + ((F.S.P : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 (combinatoricsGraphDef_338 F k (.inr ())) o) ≤ E.sc.τ / 4 := by
    rw [artin_galois_lt_lem_194]; exact polynomial_rings_ne_zero_of_card_lem F hk h4
  have hp0 : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (F.X.X k) o ≠
      E.w.artinGaloisDef_1058 1 (F.X.X k) o + (0 : 𝓞 L) * E.w.artinGaloisDef_1058 1 (combinatoricsGraphDef_338 F k (.inr ())) o) ≤ E.sc.τ / 4 := by
    have : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (F.X.X k) o ≠
        E.w.artinGaloisDef_1058 1 (F.X.X k) o + (0 : 𝓞 L) * E.w.artinGaloisDef_1058 1 (combinatoricsGraphDef_338 F k (.inr ())) o) = 0 := by simp [card_abs_prod_le_lem]
    rw [this]; linarith [E.sc.core_arithmetic_lt_lem_244]
  have hS := hc₀ E.w E.cp E.p E.S
  exact hS (ArtinDedekindLSeries.CoreArithmeticNs3364.depth E.sc F.m') E.g (AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs1530.mono E.w (by omega) E.exp_eventually_lem_18) h_step_hyp_50318
    (Spec k F.S.r) Unit (ArtinGaloisStruct514 F k) (convexMeasureDef_696 E.w.D (F.S.N (k + 1))) (F.S.N k) (AlgebraicNumbers F k) MatrixLinearNs2022
    (E.expDef_24 F.i) (IsExpLePred12 E F.i) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 h_step_hyp_43736
    ((F.S.P : ℕ) : 𝓞 L) 0 hu hu0 hl h_ne_zero_hyp_608 (E.w.artinGaloisDef_1058 1 (F.X.X' k)) (E.w.artinGaloisDef_1058 1 (F.X.X k)) h_step_hyp_16726 h_step_hyp_7166 hp1 hp0
    (coreArithmeticDef_1216 F (k + 1)) (coreArithmeticDef_1216 F k) hx1 hx0

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214

end
