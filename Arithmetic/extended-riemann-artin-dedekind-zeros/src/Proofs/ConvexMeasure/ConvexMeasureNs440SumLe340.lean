module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs440CombinatoricsGraph970
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure578
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogLe308

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs440

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52
open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

private theorem sum_le_lem_340 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem log_card_prop_lem_8 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (h_le_hyp_6056 : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : ConvexMeasureNs10)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, ConvexMeasureNs1988 w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (h_mem_hyp_3828 : D ≤ S) (h : ∀ α, WittSubspaceNs42 (F α) R D o) :
    WittSubspaceNs42 (ConvexMeasureNs1988.coreArithmeticDef_34 F) (Fintype.card σ * R + δ)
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
    refine (sum_le_lem_340 _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have h_eq_hyp_6180 := dist_triangle v (core_arithmetic_prop_lem_1546 Finset.univ u) (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (core_arithmetic_prop_lem_1546 Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

theorem convex_measure_prop_of_log_lem : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ}
    {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 → Real.log Q ≤ US →
    Real.log Q' ≤ US → ∀ J : ∀ α, w.ConvexMeasureNs1206 sc Q (st α), ∀ i : Fin 3,
    WittSubspaceNs982 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) Q' (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (sc.G ^ 2) (ConvexMeasureNs1482.tendstoDef sc 6) := by
  obtain ⟨C, val_fld_5594, hC⟩ := log_sqrt_card_le_lem_12
  refine ⟨3000 + ⌈C⌉₊, ?_⟩
  intro w sc Φ _ _ h η β r k₀ Θ z lo U h_step_hyp_43606 US zc Q Q' _ _ st h_step_hyp_52294 h_le_hyp_14146 hQ hQ' J i
  have env := h_le_hyp_14146.env
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have h_ne_zero_hyp_1696 := h_step_hyp_52294.val_fld_5168
  have h_step_hyp_3454 := h_step_hyp_52294.prop_fld_1198
  have h_le_hyp_11928 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ h_ne_zero_hyp_1696]; linarith
    linarith [h_le_hyp_14146.prop_fld_358]
  have prop_fld_1586 : Θ ≤ sc.T := by
    have h1 : Θ ≤ Θ ^ (3000 + ⌈C⌉₊) := le_self_pow₀ (by linarith) (by omega)
    linarith [env.prop_fld_1010]
  have hPc : (10 : ℝ) ^ 18 * (C + 1) * sc.T ^ 5 ≤ sc.T ^ (3000 + ⌈C⌉₊) := by
    have hN1 : C + 1 ≤ (100 : ℝ) ^ ⌈C⌉₊ := by
      have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) ⌈C⌉₊
      norm_num at h2
      linarith
    have h_le_hyp_11280 : (100 : ℝ) ^ (9 + ⌈C⌉₊) ≤ sc.T ^ (2995 + ⌈C⌉₊) :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans (pow_le_pow_left₀ (by norm_num) h_le_hyp_13692 _)
    have h_eq_hyp_32 : (100 : ℝ) ^ (9 + ⌈C⌉₊) = 10 ^ 18 * 100 ^ ⌈C⌉₊ := by rw [pow_add]; norm_num
    have hsplit : sc.T ^ (3000 + ⌈C⌉₊) = sc.T ^ 5 * sc.T ^ (2995 + ⌈C⌉₊) := by
      rw [← pow_add]; congr 1; omega
    have val_fld_5458 : (0 : ℝ) ≤ sc.T ^ 5 := by positivity
    rw [hsplit]
    have : (10 : ℝ) ^ 18 * (C + 1) ≤ sc.T ^ (2995 + ⌈C⌉₊) := by linarith only [h_le_hyp_11280, h_eq_hyp_32, hN1]
    have h' := mul_le_mul_of_nonneg_left this val_fld_5458
    linarith only [h']
  have hP1 : (1 : ℝ) ≤ sc.T ^ (3000 + ⌈C⌉₊) := one_le_pow₀ val_fld_5822
  have h_step_hyp_26740 : 1 ≤ h := le_trans hP1 env.polynomial_rings_le_lem_1844
  have h_eq_hyp_2758 : sc.T ^ (3000 + ⌈C⌉₊) ≤ sc.G :=
    (pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740) _).trans env.prop_fld_2206
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) < sc.G := by linarith
  have val_fld_5610 : (0 : ℝ) ≤ C := val_fld_5594.le
  have val_fld_5458 : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ val_fld_5822
  have h_le_hyp_7464 : (10 : ℝ) ^ 18 ≤ sc.G := by
    have : 1 ≤ (C + 1) * sc.T ^ 5 := one_le_mul_of_one_le_of_one_le (by linarith) val_fld_5458
    linarith only [this, hPc, h_eq_hyp_2758]
  have h_step_hyp_58010 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_hyp_7224 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T := by
    have h1 : Fintype.card (Φ × Fin (r + 1)) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) := by
      simp only [ArtinGaloisNs1314, Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : ((Fintype.card (Φ × Fin (r + 1)) : ℕ) : ℝ) ≤ (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := by
      exact_mod_cast h1
    linarith [env.prop_fld_500]
  have hm0 : (0 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := Nat.cast_nonneg _
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h_step_hyp_52294.prop_fld_2116
  have h_le_hyp_7764 : 2 * (r : ℝ) ≤ convexMeasureDef_68 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (convexMeasureDef_68 β r : ℝ) := by unfold convexMeasureDef_68; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ h_ne_zero_hyp_1696]; nlinarith
    linarith
  have hρ : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by simp [convexMeasureDef_276]
  have h_le_hyp_10326 : (1 : ℝ) ≤ convexMeasureDef_276 β r := by rw [hρ]; linarith
  have h_le_hyp_4874 : (convexMeasureDef_276 β r : ℝ) ≤ 2 * sc.T := by rw [hρ]; linarith [h_le_hyp_14146.val_fld_5334]
  have h_le_hyp_14456 : (convexMeasureDef_68 β r : ℝ) + 1 ≤ 2 * sc.T := by linarith [h_le_hyp_14146.val_fld_5334]
  have h_lt_hyp_86 : (1 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ _)]
  have matrix_linear_eq_lem_13028 : (1 : ℝ) ≤ max US 1 := le_max_right _ _
  have hQz : Real.log Q ≤ max US 1 := hQ.trans (le_max_left _ _)
  have h_eq_hyp_6356 : max US 1 ≤ sc.T := max_le (h_le_hyp_14146.prop_fld_1702.trans h_step_hyp_58010) val_fld_5822
  have val_fld_4718 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_le_hyp_10546 : sc.G ≤ sc.G ^ 16 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_cont_hyp_170 : sc.G ^ (3000 + ⌈C⌉₊) ≤ sc.ω.Λ := env.prop_fld_1654
  have h_eq_hyp_1778 : ConvexMeasureStruct30 (sc.G ^ 16) (sc.G ^ 2) (sc.G ^ 2)⁻¹ :=
    { prop_fld_1016 := by linarith
      prop_fld_2148 := by  linarith only [h_le_hyp_7464, val_fld_4718]
      prop_fld_396 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
      prop_fld_560 := le_of_eq (by rw [← pow_mul])
      prop_fld_1112 := by rw [one_div]
      prop_fld_2226 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_2938)
      coeff_nat_deg_sum_iff_lem := ⟨sc.ω, by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ val_fld_2938 (by omega)).trans h_cont_hyp_170⟩ }
  have matrix_eq_zero_lem_168 : ∀ α, WittSubspaceNs42 ((J α).toArtinGaloisNs814.toConvexMeasureNs1988) sc.G sc.G sc.e := fun α X hX => (J α).approx X hX
  have hpi := log_card_prop_lem_8 (S := sc.G ^ 16) (δ := (sc.G ^ 2)⁻¹) (by linarith)
    (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_2938 (by norm_num)))
    h_eq_hyp_1778.prop_fld_2226 sc.ω (by rw [← pow_mul]; exact (pow_le_pow_right₀ val_fld_2938 (by omega)).trans h_cont_hyp_170)
    (by linarith) h_le_hyp_10546 h_le_hyp_10546 matrix_eq_zero_lem_168
  have val_fld_5668 : Real.log (sc.G ^ 2) ≤ 2 * sc.G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506]
  have h_mem_hyp_3158 : 0 ≤ Real.log (sc.G ^ 2) := Real.log_nonneg (one_le_pow₀ val_fld_2938)
  have h_step_hyp_48648 : Real.log (sc.G ^ 16) ≤ 16 * sc.G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506]
  have h_log_le_hyp_430 : 0 ≤ Real.log (sc.G ^ 16) := Real.log_nonneg (one_le_pow₀ val_fld_2938)
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) ≤ 2 * sc.T := by
    have h1 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * max US 1 ≤ sc.T ^ 2 := by
      rw [pow_two]; exact mul_le_mul h_le_hyp_7224 h_eq_hyp_6356 (by linarith) val_fld_2864.le
    have h2 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * max US 1 + 1 ≤ (2 * sc.T) ^ 2 := by
      nlinarith only [h1, val_fld_5822]
    calc Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) ≤ Real.sqrt ((2 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt h2
      _ = 2 * sc.T := Real.sqrt_sq (by linarith)
  have h_sqrt_le_hyp_24 : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) := Real.sqrt_nonneg _
  have hsr : Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by
    have h1 : (convexMeasureDef_68 β r : ℝ) + 1 ≤ ((convexMeasureDef_68 β r : ℝ) + 1) ^ 2 := by nlinarith only [h_lt_hyp_86]
    calc Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) ≤ Real.sqrt (((convexMeasureDef_68 β r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (convexMeasureDef_68 β r : ℝ) + 1 := Real.sqrt_sq (by linarith)
  have h_step_hyp_61770 : 0 ≤ Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) := Real.sqrt_nonneg _
  have prop_fld_1244 : (0 : ℝ) ≤ (sc.G ^ 2)⁻¹ := by positivity
  have hδ1 : (sc.G ^ 2)⁻¹ ≤ 1 := h_eq_hyp_1778.prop_fld_2226
  set m : ℝ := (Fintype.card (Φ × Fin (r + 1)) : ℝ) with hm
  set δ : ℝ := (sc.G ^ 2)⁻¹ with hδ
  have h_le_hyp_8352 : 2 ≤ sc.T * sc.G := by nlinarith only [h_le_hyp_13692, val_fld_2938]
  have h_le_hyp_10442 : sc.T * sc.G ≤ sc.T ^ 2 * sc.G ^ 2 := by nlinarith only [h_le_hyp_8352]
  have h_le_hyp_704 : 0 ≤ C * sc.T ^ 5 := mul_nonneg val_fld_5610 (by positivity)
  have core_arithmetic_prop_lem_2620 : m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) ≤ 6 * sc.T * sc.G := by
    have h1 : m * sc.G ≤ sc.T * sc.G := mul_le_mul_of_nonneg_right h_le_hyp_7224 h_ne_zero_hyp_1506.le
    have h2 : Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) ≤ (2 * sc.T) * (2 * sc.G) :=
      mul_le_mul hsq val_fld_5668 h_mem_hyp_3158 (by linarith)
    linarith only [h1, h2, hδ1, h_le_hyp_8352]
  have h_eq_zero_hyp_18 : 0 ≤ m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) := by positivity
  have h_norm_lt_hyp_22 : 24 * C * sc.T ^ 3 ≤ sc.G := by
    have : sc.T ^ 3 ≤ sc.T ^ 5 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    linarith only [hPc, h_eq_hyp_2758, mul_le_mul_of_nonneg_left this val_fld_5610, h_le_hyp_704, val_fld_5458]
  have h_step_hyp_48066 : C * convexMeasureDef_276 β r * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) *
      (convexMeasureDef_68 β r + 1) ≤ sc.G ^ 2 := by
    calc C * convexMeasureDef_276 β r * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (convexMeasureDef_68 β r + 1)
        ≤ C * (2 * sc.T) * (6 * sc.T * sc.G) * (2 * sc.T) := by gcongr
      _ = (24 * C * sc.T ^ 3) * sc.G := by ring
      _ ≤ sc.G * sc.G := by gcongr
      _ = sc.G ^ 2 := by ring
  have h_step_hyp_50236 : (convexMeasureDef_276 β r : ℝ) * (convexMeasureDef_68 β r + 1) ^ 2 *
      (m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16)) ≤ sc.G ^ 16 / 10 ^ 10 := by
    have hD : m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) ≤
        65 * 10 ^ 5 * sc.T ^ 2 * sc.G ^ 2 := by
      have h1 : m * sc.G ≤ sc.T * sc.G := mul_le_mul_of_nonneg_right h_le_hyp_7224 h_ne_zero_hyp_1506.le
      have h2 : m * sc.G + 1 ≤ 2 * sc.T * sc.G := by linarith only [h1, h_le_hyp_8352]
      have h3 : 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) ≤
          2 * 10 ^ 5 * sc.T * (2 * sc.T * sc.G) * (16 * sc.G) := by gcongr
      have h4 : 0 ≤ sc.T ^ 2 * sc.G ^ 2 := by positivity
      linarith only [h1, h3, h_le_hyp_10442, h4]
    have hD0 : 0 ≤ m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) := by positivity
    have h_le_hyp_8830 : sc.G ≤ sc.G ^ 14 := le_self_pow₀ val_fld_2938 (by norm_num)
    calc (convexMeasureDef_276 β r : ℝ) * (convexMeasureDef_68 β r + 1) ^ 2 * (m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16))
        ≤ (2 * sc.T) * (2 * sc.T) ^ 2 * (65 * 10 ^ 5 * sc.T ^ 2 * sc.G ^ 2) := by gcongr
      _ = (52 * 10 ^ 6 * sc.T ^ 5) * sc.G ^ 2 := by ring
      _ ≤ (sc.G ^ 14 / 10 ^ 10) * sc.G ^ 2 := by
          gcongr
          rw [le_div_iff₀ (by norm_num)]
          linarith only [hPc, h_eq_hyp_2758, h_le_hyp_8830, h_le_hyp_704, val_fld_5458]
      _ = sc.G ^ 16 / 10 ^ 10 := by ring
  have h_step_hyp_4362 := hC (q := Q) (q' := Q') (y := ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (S₁ := sc.G ^ 2)
    (z := max US 1) h_step_hyp_52294 h_eq_hyp_1778 hpi hQz matrix_linear_eq_lem_13028 h_step_hyp_48066 h_step_hyp_50236 i
  have h_step_hyp_43784 : C * (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * (m * sc.e + δ) + δ) ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
    set P : ℝ := sc.T ^ (3000 + ⌈C⌉₊) with hP
    have hP0 : 0 < P := by linarith
    have he : sc.e ≤ P⁻¹ := env.tot_deg_le_lem_36
    have he0 : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
    have h_ne_zero_hyp_1254 : 0 ≤ P⁻¹ := by positivity
    have h_eq_hyp_7050 : P * P⁻¹ = 1 := mul_inv_cancel₀ hP0.ne'
    have h_le_hyp_7578 : δ ≤ P⁻¹ := inv_anti₀ hP0 (h_eq_hyp_2758.trans val_fld_4718)
    have h1 : m * sc.e ≤ sc.T * P⁻¹ := mul_le_mul h_le_hyp_7224 he he0 val_fld_2864.le
    have h2 : Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * (m * sc.e + δ) ≤ (2 * sc.T) * (2 * sc.T * P⁻¹) := by
      apply mul_le_mul (hsr.trans h_le_hyp_14456)
        (by linarith only [h1, h_le_hyp_7578, le_mul_of_one_le_left h_ne_zero_hyp_1254 val_fld_5822]) (by positivity) (by linarith)
    have h3 : C * (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * (m * sc.e + δ) + δ) ≤ 5 * C * sc.T ^ 2 * P⁻¹ := by
      have val_fld_6406 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ val_fld_5822
      have : Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * (m * sc.e + δ) + δ ≤ 5 * sc.T ^ 2 * P⁻¹ := by
        linarith only [h2, h_le_hyp_7578, le_mul_of_one_le_left h_ne_zero_hyp_1254 val_fld_6406]
      have h' := mul_le_mul_of_nonneg_left this val_fld_5610
      linarith only [h']
    have h4 : 5 * C * sc.T ^ 2 * P⁻¹ ≤ 1 / sc.T := by
      rw [le_div_iff₀ val_fld_2864]
      have h5 : 5 * C * sc.T ^ 3 ≤ P := by
        have : sc.T ^ 3 ≤ sc.T ^ 5 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
        linarith only [hPc, mul_le_mul_of_nonneg_left this val_fld_5610, h_le_hyp_704, val_fld_5458]
      linarith only [mul_le_mul_of_nonneg_right h5 h_ne_zero_hyp_1254, h_eq_hyp_7050]
    have core_arithmetic_eq_lem_23628 : 1 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
      unfold ConvexMeasureNs1482.tendstoDef
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    linarith
  have hR' : C * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (convexMeasureDef_68 β r + 1) ≤
      sc.G ^ 2 := by
    refine le_trans ?_ h_step_hyp_48066
    have : 0 ≤ C * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (convexMeasureDef_68 β r + 1) := by
      positivity
    linarith only [mul_le_mul_of_nonneg_left h_le_hyp_10326 this]
  exact ArtinDedekindLSeries.CoreArithmeticNs2200.convex_measure_prop_lem_578 (witt_subspace_prop_lem_1006 h_step_hyp_4362 hR' le_rfl h_step_hyp_43784)

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs440
