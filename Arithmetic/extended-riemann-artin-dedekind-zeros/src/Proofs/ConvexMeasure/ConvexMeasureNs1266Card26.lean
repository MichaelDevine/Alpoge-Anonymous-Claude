module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.CoreArithmetic.FilterZmod308
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogLe308
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.ConvexMeasure.ConvexMeasureNs1308SumsConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.CoreArithmetic.MatrixLinearNs370AbsSumMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1266

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

private theorem card_prop_lem_26 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (h_le_hyp_6056 : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : ConvexMeasureNs10)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, ConvexMeasureNs1988 w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (h_mem_hyp_3828 : D ≤ S) (h : ∀ α, PolynomialRingsNs52.WittSubspaceNs42 (F α) R D o) :
    PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.coreArithmeticDef_34 F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have h_step_hyp_38152 : ∀ α, MatrixLinearNs1134 fun o => X o α := fun α =>
    ((convex_measure_iff_lem_316 (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (h_step_hyp_38152 α)
  choose u hu hdu using h'
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_42908, -⟩ := log_card_sum_exists_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS h_le_hyp_6056 hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => h_mem_hyp_3828) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at core_arithmetic_eq_lem_15176 h_step_hyp_42908
  refine ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
  have hsum : dist (core_arithmetic_prop_lem_1546 Finset.univ u) (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (sum_le_lem_206 _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have h_eq_hyp_6180 := dist_triangle v (core_arithmetic_prop_lem_1546 Finset.univ u) (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

private theorem convex_measure_prop_of_card_zmod_lem_62 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α))
    (wt : σ → ℝ≥0) (K : ℝ) (hK : 1 ≤ K) (hN : (Fintype.card σ : ℝ) ≤ K) (hwt : ∀ α, (wt α : ℝ) ≤ K)
    (c : ℝ≥0) (hc : (c : ℝ) ≤ 4) (g : Γ → ∀ α, ZMod (Q α)) (hg : CoreArithmeticNs118 g)
    (hG : 10 ^ 12 ≤ sc.G) (hKG : 100 * K ^ 3 ≤ sc.G) (hΛ : sc.G ^ 2240 ≤ sc.ω.Λ) :
    PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.smul c (PolynomialRingsNs52.tensorLiouvilleDef_10 g hg (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul (wt α) (J α).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (sc.G ^ 2) (sc.G ^ 20) (9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹)) := by
  set G := sc.G with h_step_hyp_17858
  set δ : ℝ := (G ^ 2)⁻¹ with h_step_hyp_59250
  have val_fld_2938 : 1 ≤ G := by linarith
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have val_fld_4070 : 0 ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have prop_fld_1244 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_2938)
  have h_le_hyp_4022 : 0 ≤ Real.log (G ^ 16) := Real.log_nonneg (one_le_pow₀ val_fld_2938)
  have hL : Real.log (G ^ 16) ≤ 16 * G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506]
  have h_subset_hyp_216 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have hK2 : 100 * K ^ 2 ≤ G := by linarith
  have h_le_hyp_2558 : K ≤ G := by nlinarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h => pow_le_pow_right₀ val_fld_2938 h
  have core_arithmetic_exists_lem_630 : ∀ a b : ℕ, a < b → 10 ^ 12 * G ^ a ≤ G ^ b := fun a b h =>
    calc 10 ^ 12 * G ^ a ≤ G * G ^ a := mul_le_mul_of_nonneg_right hG (by positivity)
      _ = G ^ (a + 1) := by ring
      _ ≤ G ^ b := deriv_coeff_nat_deg_le_lem_6 _ _ h
  have val_fld_4718 : G ≤ G ^ 2 := by simpa using deriv_coeff_nat_deg_le_lem_6 1 2 (by norm_num)
  have h_le_hyp_2826 : 1 ≤ G ^ 2 := one_le_pow₀ val_fld_2938
  have h_le_hyp_10546 : G ≤ G ^ 16 := by simpa using deriv_coeff_nat_deg_le_lem_6 1 16 (by norm_num)
  have hr : PolynomialRingsNs52.ConvexMeasureStruct30 (G ^ 16) (G ^ 2) δ :=
    { prop_fld_1016 := by linarith
      prop_fld_2148 := (by linarith : (10 : ℝ) ^ 9 ≤ G).trans val_fld_4718
      prop_fld_396 := deriv_coeff_nat_deg_le_lem_6 2 16 (by norm_num)
      prop_fld_560 := by  rw [← pow_mul]
      prop_fld_1112 := le_of_eq (one_div _)
      prop_fld_2226 := hδ1
      coeff_nat_deg_sum_iff_lem := ⟨sc.ω, by rw [← pow_mul]; exact (deriv_coeff_nat_deg_le_lem_6 _ _ (by norm_num)).trans hΛ⟩ }
  have h_le_hyp_5934 : G ≤ G ^ 16 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have := core_arithmetic_exists_lem_630 1 16 (by norm_num)
    simp only [pow_one] at this
    linarith
  have h1 : ∀ α, PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.smul (wt α) (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (K * G + 1)
      (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) (K * sc.e + δ) := by
    intro α
    have hw := hwt α
    refine PolynomialRingsNs52.witt_subspace_prop_lem_1006 (PolynomialRingsNs52.convex_measure_prop_of_zmod_lem_308 hr (wt α) (by linarith) val_fld_4718 h_le_hyp_5934
      (fun X hX => (J α).toArtinGaloisNs814.approx X hX)) ?_ ?_ ?_
    · have := mul_le_mul_of_nonneg_right hw h_ne_zero_hyp_1506.le; linarith
    · have := mul_le_mul_of_nonneg_right hw h_ne_zero_hyp_1506.le; linarith
    · have := mul_le_mul_of_nonneg_right hw he0.le; linarith
  have h_eq_hyp_9156 : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ 16 * G ^ 13 :=
    calc (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = 16 * G ^ 13 := by ring
  have h_le_hyp_3756 : K * G ≤ G ^ 2 := by nlinarith
  have hR1 : K * G + 1 ≤ G ^ 16 := by linarith [core_arithmetic_exists_lem_630 2 16 (by norm_num)]
  have hD1 : K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ G ^ 16 := by
    linarith [core_arithmetic_exists_lem_630 2 16 (by norm_num), core_arithmetic_exists_lem_630 13 16 (by norm_num)]
  have h2 := card_prop_lem_26 (S := G ^ 16) (δ := δ) hr.prop_fld_1016
    (by rw [one_div]; exact inv_anti₀ (by positivity) (deriv_coeff_nat_deg_le_lem_6 2 16 (by norm_num))) hδ1 sc.ω
    (by rw [← pow_mul]; exact (deriv_coeff_nat_deg_le_lem_6 _ _ (by norm_num)).trans hΛ) (by linarith) hR1 hD1 h1
  have h3 := PolynomialRingsNs52.convex_measure_prop_lem_496 hg h2

  have hK0 : 0 ≤ K := by linarith
  have h_le_hyp_3458 : 0 ≤ K * G := mul_nonneg hK0 h_ne_zero_hyp_1506.le
  have h_le_hyp_1966 : 10 ^ 12 * G ≤ G ^ 2 := by simpa using core_arithmetic_exists_lem_630 1 2 (by norm_num)
  have h_le_hyp_542 : (10 : ℝ) ^ 12 ≤ G ^ 2 := by simpa using core_arithmetic_exists_lem_630 0 2 (by norm_num)
  have h_step_hyp_4662 : 100 * (K ^ 2 * G) ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hK2 h_ne_zero_hyp_1506.le]
  have h_le_hyp_11796 : (Fintype.card σ : ℝ) * (K * G + 1) ≤ K * (K * G + 1) := mul_le_mul_of_nonneg_right hN (by linarith)
  have h_le_hyp_668 : (Fintype.card σ : ℝ) * (K * G + 1) + δ ≤ G ^ 2 / 100 + G + 1 := by linarith
  have h_card_le_hyp_6 : (Fintype.card σ : ℝ) * (K * G + 1) + δ ≤ G ^ 2 := by linarith
  have h_le_hyp_8476 : 0 ≤ (G ^ 2) ^ 6 * Real.log (G ^ 16) := mul_nonneg (by positivity) h_le_hyp_4022
  have hA : (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) ≤ K * (K * G + 16 * G ^ 13) :=
    mul_le_mul hN (by linarith) (by linarith) hK0
  have h_le_hyp_7440 : 0 ≤ (Fintype.card σ : ℝ) * (K * G + 1) + 1 := by
    have := mul_nonneg val_fld_4070 (by linarith : (0 : ℝ) ≤ K * G + 1); linarith
  have hB0 : (Fintype.card σ : ℝ) * (K * G + 1) + 1 ≤ G ^ 2 := by linarith
  have hB : 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) ≤ 2 * 10 ^ 5 * K * G ^ 2 * (16 * G) :=
    mul_le_mul (mul_le_mul (by linarith) hB0 h_le_hyp_7440 (mul_nonneg (by norm_num) hK0)) hL h_le_hyp_4022
      (mul_nonneg (mul_nonneg (by norm_num) hK0) (by positivity))
  have h_le_hyp_4562 : K * G ^ 13 ≤ G ^ 14 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_2558 (by positivity : (0 : ℝ) ≤ G ^ 13); linarith
  have h_le_hyp_14882 : K * G ^ 3 ≤ G ^ 4 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_2558 (by positivity : (0 : ℝ) ≤ G ^ 3); linarith
  have val_fld_5152 : (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) + 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) ≤
      G ^ 16 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith [core_arithmetic_exists_lem_630 14 16 (by norm_num), core_arithmetic_exists_lem_630 4 14 (by norm_num), core_arithmetic_exists_lem_630 2 14 (by norm_num)]
  have h_le_hyp_8604 : 0 ≤ (Fintype.card σ : ℝ) * (K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16)) + 2 * 10 ^ 5 * (Fintype.card σ : ℝ) * ((Fintype.card σ : ℝ) * (K * G + 1) + 1) * Real.log (G ^ 16) := by
    have := mul_nonneg val_fld_4070 (by linarith : (0 : ℝ) ≤ K * G + (G ^ 2) ^ 6 * Real.log (G ^ 16))
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 5) val_fld_4070) h_le_hyp_7440) h_le_hyp_4022
    linarith
  have h4 := PolynomialRingsNs52.convex_measure_prop_of_zmod_lem_308 hr c (by linarith) h_card_le_hyp_6 val_fld_5152 h3
  refine PolynomialRingsNs52.witt_subspace_prop_lem_1006 h4 ?_ ?_ ?_
  · have := mul_nonneg val_fld_4070 (by linarith : (0 : ℝ) ≤ K * G + 1)
    have := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * (K * G + 1) + δ)
    linarith
  · have := mul_le_mul_of_nonneg_right hc h_le_hyp_8604
    linarith [core_arithmetic_exists_lem_630 16 20 (by norm_num), core_arithmetic_exists_lem_630 13 20 (by norm_num)]
  · have h_mem_hyp_552 : 0 ≤ K * sc.e + δ := by have := mul_nonneg hK0 he0.le; linarith
    have hO : (Fintype.card σ : ℝ) * (K    * sc.e + δ) ≤ K * (K * sc.e + δ) := mul_le_mul_of_nonneg_right hN h_mem_hyp_552
    have h_step_hyp_37896 : 0 ≤ (Fintype.card σ : ℝ) * (K * sc.e + δ) + δ := by have := mul_nonneg val_fld_4070 h_mem_hyp_552; linarith
    have := mul_le_mul_of_nonneg_right     hc h_step_hyp_37896
    have h_eq_hyp_8496 : K ≤ K ^ 2 := by nlinarith
    have h1K : 1 ≤ K ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right     h_eq_hyp_8496 prop_fld_1244.le
    have := mul_le_mul_of_nonneg_right     h1K prop_fld_1244.le
    have := mul_nonneg (by positivity :    (0 : ℝ) ≤ K ^ 2) he0.le
    linarith

theorem log_le_lem_1564 : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) a) (v : Node2),
      PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_134 (κ := κ) J v)) (R / ϖ) (sc.G ^ 20) (ConvexMeasureNs1482.tendstoDef sc 2) := by
  refine ⟨3000, ?_⟩
  intro w sc g hE Θ hΘ prop_fld_1586 κ m hm h_le_hyp_6188 h_le_hyp_4042 ϖ R h_le_hyp_6734 _ hR _ Q _ _ _ a J v
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have h_lt_hyp_556 : ∀ k : ℕ, k ≤ 3000 → Θ ^ k ≤ sc.G := fun k hk =>
    ((pow_le_pow_right₀ h_le_hyp_10286 hk).trans prop_fld_1586).trans h_step_hyp_47444
  set K : ℝ := 2 * Θ ^ 2 with h_step_hyp_26958
  have hK1 : 1 ≤ K := by nlinarith
  have hG : 10 ^ 12 ≤ sc.G := by
    have core_arithmetic_eq_lem_23628 : (100 : ℝ) ^ 6 ≤ Θ ^ 6 := pow_le_pow_left₀ (by norm_num) hΘ 6
    have := h_lt_hyp_556 6 (by norm_num)
    norm_num at core_arithmetic_eq_lem_23628 ⊢
    linarith
  have hKG : 100 * K ^ 3 ≤ sc.G := by
    have h_le_hyp_2356 : 800 ≤ Θ ^ 2 := by nlinarith
    calc 100 * K ^ 3 = 800 * Θ ^ 6 := by rw [h_step_hyp_26958]; ring
      _ ≤ Θ ^ 2 * Θ ^ 6 := mul_le_mul_of_nonneg_right h_le_hyp_2356 (by positivity)
      _ = Θ ^ 8 := by ring
      _ ≤ sc.G := h_lt_hyp_556 8 (by norm_num)
  have val_fld_2938 : 1 ≤ sc.G := by linarith
  have hΛ : sc.G ^ 2240 ≤ sc.ω.Λ := (pow_le_pow_right₀ val_fld_2938 (by norm_num)).trans hE.prop_fld_1558
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ K := by
    have e : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by
      simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
    rw [e, h_step_hyp_26958]
    have := mul_le_mul h_le_hyp_4042 (by linarith : (m : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    nlinarith
  have hwt : ∀ α : MatrixLinearNs1586 κ m, ((((m : ℝ≥0) - (α.2 : ℕ)) : ℝ≥0) : ℝ) ≤ K := by
    intro α
    have h1 : ((m : ℝ≥0) - (α.2 : ℕ)) ≤ (m : ℝ≥0) := tsub_le_self
    have h2 : ((((m : ℝ≥0) - (α.2 : ℕ)) : ℝ≥0) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    nlinarith
  have h_step_hyp_22396 : (mvpolyPolyDef_574 v : ℝ) ≤ 4 := by cases v <;> norm_num [mvpolyPolyDef_574]
  have key : PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_134 (κ := κ) J v)) (sc.G ^ 2) (sc.G ^ 20)
      (9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹)) := by
    cases v with
    | none =>
      exact convex_measure_prop_of_card_zmod_lem_62 (Γ := MatrixLinearNs796 (κ := κ) Q) (fun α : MatrixLinearNs1586 κ m => J (Fin.rev α.2)) _ K hK1 hcard hwt _
        h_step_hyp_22396 bijZmodDef (matrix_linear_eq_of_bij_lem bij_zmod_eq_lem_4) hG hKG hΛ
    | some b =>
      exact convex_measure_prop_of_card_zmod_lem_62 (Γ := MatrixLinearNs796 (κ := κ) Q) (fun α : MatrixLinearNs1586 κ m => J α.2) _ K hK1 hcard hwt _
        h_step_hyp_22396 (combinatorics_graph_eq_lem_26 b) (matrix_linear_eq_of_bij_lem (bij_prop_lem_62 b)) hG hKG hΛ
  have h_ne_zero_hyp_1776 : (0 : ℝ) < ϖ := by linarith
  have h_step_hyp_61504 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ h_ne_zero_hyp_1776]; linarith
  have he : sc.e ≤ 1 / sc.T := sc.tot_deg_le_lem_36
  have h_mem_hyp_3950 : (sc.G ^ 2)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ val_fld_2864 (by nlinarith)
  have hsum : 9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹) ≤ 72 * Θ ^ 4 / sc.T := by
    have h1 : sc.e + (sc.G ^ 2)⁻¹ ≤ 2 / sc.T := by
      rw [show (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T by ring]; linarith
    calc 9 * K ^ 2 * (sc.e + (sc.G ^ 2)⁻¹) ≤ 9 * K ^ 2 * (2 / sc.T) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 72 * Θ ^ 4 / sc.T := by rw [h_step_hyp_26958]; ring
  have h_sum_hyp_8 : 72 * Θ ^ 4 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by
    unfold ConvexMeasureNs1482.tendstoDef
    set y : ℝ := sc.T ^ ((1 / 3 : ℝ) ^ 2) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos val_fld_2864 _
    have h_le_hyp_13756 : y ^ 9 = sc.T := by
      rw [hy, ← Real.rpow_mul_natCast val_fld_2864.le]; norm_num
    have h_step_hyp_50390 : Θ ≤ y := by
      have h_eq_hyp_32 : Θ ^ 9 ≤ y ^ 9 := by rw [h_le_hyp_13756]; exact (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)).trans prop_fld_1586
      exact (pow_le_pow_iff_left₀ (by linarith) hy0.le (by norm_num)).1 h_eq_hyp_32
    rw [Real.rpow_neg val_fld_2864.le, ← hy, div_le_iff₀ val_fld_2864, ← h_le_hyp_13756]
    have h_dvd_hyp_98 : Θ ^ 8 ≤ y ^ 8 := pow_le_pow_left₀ (by linarith) h_step_hyp_50390 8
    have h4 : 72 * Θ ^ 4 ≤ Θ ^ 8 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]
    calc 72 * Θ ^ 4 ≤ y ^ 8 := h4.trans h_dvd_hyp_98
      _ = y⁻¹ * y ^ 9 := by rw [show y ^ 9 = y * y ^ 8 by ring, ← mul_assoc, inv_mul_cancel₀ hy0.ne', one_mul]
  exact PolynomialRingsNs52.witt_subspace_prop_lem_1006 key h_step_hyp_61504 le_rfl (hsum.trans h_sum_hyp_8)

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1266
