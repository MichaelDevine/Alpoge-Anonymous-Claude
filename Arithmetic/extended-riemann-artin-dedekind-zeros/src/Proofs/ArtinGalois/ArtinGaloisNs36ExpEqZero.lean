module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ConvexMeasure.ConvexMeasureNs1898DetExists6
public import Proofs.CoreArithmetic.CoreArithmeticNs3930CardLeMatrix
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem exp_eq_zero_lem_18 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) : absDef_564 (0 : w.W.M.F) = 0 := by
  refine (convex_measure_iff_lem_368 (0 : w.W.M.F)).1 fun p _ => ?_
  simp [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, dist_comm]

theorem exp_lt_lem_22 : Real.exp 9 < 10 ^ 4 := by
  have h := Real.exp_one_lt_d9
  have h_eq_hyp_32 : Real.exp 9 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h_eq_hyp_32]
  calc Real.exp 1 ^ 9 < 2.7182818286 ^ 9 := by gcongr
    _ < 10 ^ 4 := by norm_num

theorem artin_galois_le_of_card_lem_16 (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c) {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} {X : towerBound → convexMeasureDef_696 w.D q}
    (ta : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q) (hX : MatrixLinearNs1134 X) (hd : 9 * (Fintype.card w.D : ℝ) ≤ sc.T)
    (y : w.W.M.F) (hy : dist y (R.matrix_linear_exists_lem_470 a q X) ≤ sc.e / sc.T ^ 2) :
    norm_integral_eq_of_measurable_lem y ≤ sc.T / 2 ∧ norm_integral_eq_of_measurable_lem (absDef_564 y) ≤ 10 * (sc.e * sc.T ^ 2) := by
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have he0 := sc.polynomial_rings_lt_lem_40
  have val_fld_6406 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ (by linarith)
  have hx2 := R.card_le_lem_448 hc norm_le_lem_26 ta hq hX
  have hxn : 0 ≤ norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) := dist_nonneg
  have hx : norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) ≤ 0.48 * sc.T := by
    by_contra hh
    push_neg at hh
    nlinarith
  have h_eq_hyp_6180 : norm_integral_eq_of_measurable_lem y ≤ dist y (R.matrix_linear_exists_lem_470 a q X) + norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) := dist_triangle _ _ _
  have hp0 : absDef_564 (R.matrix_linear_exists_lem_470 a q X) = 0 := (convex_measure_iff_lem_368 _).1 (R.coreArithmeticDef_824 X ta hq hX)
  have hp := ConvexMeasureNs1908.convex_measure_le_lem_900 y (R.matrix_linear_exists_lem_470 a q X)
  rw [hp0] at hp
  have hz : norm_integral_eq_of_measurable_lem (0 : w.W.M.F) = 0 := dist_self _
  have he1 : sc.e ≤ 0.01 := sc.tot_deg_le_lem_36.trans (by rw [div_le_iff₀ val_fld_2864]; linarith)
  have h_le_hyp_5808 : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he0.le val_fld_6406
  have h_le_hyp_13964 : sc.e ≤ sc.e * sc.T ^ 2 := le_mul_of_one_le_right he0.le val_fld_6406
  constructor
  · linarith
  · linarith

theorem artin_galois_eq_zero_lem_844 {m q : ℕ} [NeZero q] {b : ConvexMeasureNs884 L} {X : towerBound → convexMeasureDef_696 w.D q} (tb : ArtinGaloisNs2378 w sc c B m b)
    (hq : ConvexMeasureNs1540 w sc m q) (hX : MatrixLinearNs1134 X) : (R.matrix_linear_exists_lem_470 b q X).integrable_integral_eq_of_tendsto_lem = 0 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have ht := (R.prop_fld_2346 m (fun _ : Unit => b) (fun _ => q) (fun _ => X) (fun _ => 1) (by simpa using hT)
    (fun _ => tb) (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)).1
  rwa [ConvexMeasureNs878.convex_measure_eq_lem_1656 (Finset.mem_univ ()) (fun j _ hj => absurd (Subsingleton.elim j ()) hj), one_smul] at ht

theorem artin_galois_le_of_card_lem_18 (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c) {g : CoreArithmeticNs2422} {m q : ℕ} [NeZero q] {b : ConvexMeasureNs884 L}
    {X : towerBound → convexMeasureDef_696 w.D q} (hb : ConvexMeasureNs884.ArtinGaloisNs2186 g m b) (tb : ArtinGaloisNs2378 w sc c B m b)
    (artin_galois_eq_lem_8102 : ArtinGaloisNs2378 w sc c B m (ConvexMeasureNs1898.convexMeasureDef_608 ⟨sc.e, sc.polynomial_rings_lt_lem_40.le⟩ b)) (hq : ConvexMeasureNs1540 w sc m q) (hX : MatrixLinearNs1134 X)
    (hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T ^ 4) :
    dist (R.matrix_linear_exists_lem_470 b q X) (R.matrix_linear_exists_lem_470 (ConvexMeasureNs1898.convexMeasureDef_608 ⟨sc.e, sc.polynomial_rings_lt_lem_40.le⟩ b) q X) ≤ 2 * (sc.e * sc.T ^ 2) := by
  have h1 := R.artin_galois_le_lem_3030 hc norm_le_lem_26 tb artin_galois_eq_lem_8102 hq hX
  have h2 := ConvexMeasureNs1898.card_le_lem_834 hb (ε := ⟨sc.e, sc.polynomial_rings_lt_lem_40.le⟩) sc.polynomial_rings_lt_lem_40
  have h3 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (((⟨sc.e, sc.polynomial_rings_lt_lem_40.le⟩ : ℝ≥0) : ℝ)) ^ 2 * (g.K * g.η) ≤
      (sc.e * sc.T ^ 2) ^ 2 := by
    show (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * sc.e ^ 2 * (g.K * g.η) ≤ (sc.e * sc.T ^ 2) ^ 2
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * sc.e ^ 2 * (g.K * g.η)
        = sc.e ^ 2 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η)) := by ring
      _ ≤ sc.e ^ 2 * sc.T ^ 4 := mul_le_mul_of_nonneg_left hA (sq_nonneg _)
      _ = (sc.e * sc.T ^ 2) ^ 2 := by ring
  have he0 := sc.polynomial_rings_lt_lem_40
  have h4 : √(artinGaloisDef_168 m b (ConvexMeasureNs1898.convexMeasureDef_608 ⟨sc.e, sc.polynomial_rings_lt_lem_40.le⟩ b)) ≤ sc.e * sc.T ^ 2 := by
    calc √(artinGaloisDef_168 m b (ConvexMeasureNs1898.convexMeasureDef_608 ⟨sc.e, sc.polynomial_rings_lt_lem_40.le⟩ b)) ≤ √((sc.e * sc.T ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (h2.trans h3)
      _ = sc.e * sc.T ^ 2 := Real.sqrt_sq (by positivity)
  linarith

theorem log_card_le_lem_206 (g : CoreArithmeticNs2422) (hc : 1 ≤ c) (hY : sc.lo ≤ sc.Y) (hg : w.ArtinGaloisNs1530 c sc g) {m₀ q₀ : ℕ}
    (hA₀ : ConvexMeasureNs1540 w sc m₀ q₀) :
    (g.K : ℝ) ≤ sc.T ∧ (g.K : ℝ) * g.η ≤ sc.T ∧ (sc.n : ℝ) * (c * (c + 1) * Real.log sc.T) ≤ sc.T ∧
      (sc.n : ℝ) ≤ sc.T ∧ 9 * (Fintype.card w.D : ℝ) ≤ sc.T := by
  obtain ⟨⟨⟨-, -⟩, hK, h_le_hyp_7728, h_step_hyp_55652, h_le_hyp_10894, -, -, -, -⟩, -⟩ := hg
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hlo : sc.T ^ (c * (c + 1)) ≤ sc.lo := by
    have h1 : (sc.T ^ c * sc.T) ^ c ≤ (g.β * sc.T) ^ c :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h_step_hyp_55652 val_fld_2864.le) c
    have h2 : (sc.T ^ c * sc.T) ^ c = sc.T ^ (c * (c + 1)) := by
      rw [← pow_succ, ← pow_mul, mul_comm]
    linarith
  have h_le_hyp_3136 : 1 ≤ sc.lo := le_trans (one_le_pow₀ (by linarith)) hlo
  have h_le_hyp_15048 : 0 < sc.lo := by linarith
  have h_log_height_hyp_12 : 9 ≤ 2 * Real.log sc.T := by
    have h1 : Real.exp 9 ≤ sc.T ^ 2 := by nlinarith [exp_lt_lem_22]
    have h2 := Real.log_le_log (Real.exp_pos 9) h1
    rw [Real.log_exp, Real.log_pow] at h2
    push_cast at h2
    linarith
  have hcc : (2 : ℝ) ≤ c * (c + 1) := by nlinarith
  have h_step_hyp_39776 : c * (c + 1) * Real.log sc.T ≤ Real.log sc.lo := by
    have h := Real.log_le_log (by positivity) hlo
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := by linarith
  have h_log_le_hyp_360 : 9 ≤ c * (c + 1) * Real.log sc.T := by nlinarith
  have h_log_hyp_74 : c * (c + 1) * Real.log sc.T ≤ Real.log sc.Y := h_step_hyp_39776.trans (Real.log_le_log h_le_hyp_15048 hY)
  have hn : (sc.n : ℝ) * (c * (c + 1) * Real.log sc.T) ≤ sc.T :=
    (mul_le_mul_of_nonneg_left h_log_hyp_74 (Nat.cast_nonneg _)).trans sc.log_le_fld_60
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_le_hyp_8126 : (sc.n : ℝ) ≤ sc.T := by nlinarith
  have h_le_hyp_5728 : (g.K : ℝ) * g.η ≤ sc.T := by
    have := Real.log_le_log (Real.exp_pos _) h_le_hyp_7728
    rw [Real.log_exp] at this
    linarith [Real.log_le_sub_one_of_pos val_fld_2864]
  have hd : 9 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := hA₀
    have h_le_hyp_11368 : 1 ≤ sc.Y ^ m₀ := one_le_pow₀ (by linarith)
    have hq : sc.lo ≤ (q₀ : ℝ) := by nlinarith
    have hlq : 9 ≤ Real.log q₀ := by
      have := Real.log_le_log h_le_hyp_15048 hq
      linarith
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  exact ⟨hK, h_le_hyp_5728, hn, h_le_hyp_8126, hd⟩

theorem computable_dvd_lem_4 (g : CoreArithmeticNs2422) (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c) (he : (sc.T ^ c)⁻¹ ≤ sc.e) (hY : sc.lo ≤ sc.Y) (hg : w.ArtinGaloisNs1530 c sc g) (hB : g.β * sc.T ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (ℓ : ι → w.W.M.F × w.W.M.F), (Fintype.card ι : ℝ) ≤ Real.exp (sc.T ^ 4) ∧
      (∀ i, w.IsRat (ℓ i).1 sc.G sc.G ∧ w.IsRat (ℓ i).2 sc.G sc.G ∧ norm_integral_eq_of_measurable_lem (ℓ i).1 ≤ sc.T / 2 ∧ norm_integral_eq_of_measurable_lem (ℓ i).2 ≤ sc.T / 2 ∧
        norm_integral_eq_of_measurable_lem (absDef_564 (ℓ i).1) ≤ 10 * (sc.e * sc.T ^ 2) ∧ norm_integral_eq_of_measurable_lem (absDef_564 (ℓ i).2) ≤ 10 * (sc.e * sc.T ^ 2)) ∧
      ∀ (m q : ℕ) [NeZero q] (a a' : ConvexMeasureNs884 L) (X : towerBound → convexMeasureDef_696 w.D q), 1 ≤ m → m ≤ sc.n → ConvexMeasureNs884.ArtinGaloisNs2186 g m a →
        ConvexMeasureNs884.ArtinGaloisNs2186 g m a' → ConvexMeasureNs1540 w sc m q → MatrixLinearNs1134 X →
        (R.matrix_linear_exists_lem_470 a q X, R.matrix_linear_exists_lem_470 a' q X) ∈ AbsVariant w.toExt ℓ (10 * (sc.e * sc.T ^ 2)) := by
  classical
  by_cases hex : ∃ m q : ℕ, q ≠ 0 ∧ ConvexMeasureNs1540 w sc m q
  swap
  · refine ⟨Empty, inferInstance, Empty.elim, by simp; positivity, fun i => i.elim, ?_⟩
    intro m q _ a a' X _ _ _ _ hq _
    exact absurd ⟨m, q, NeZero.ne q, hq⟩ hex
  obtain ⟨m₀, q₀, -, hA₀⟩ := hex
  obtain ⟨hK, h_le_hyp_5728, hn, h_le_hyp_8126, hd⟩ := log_card_le_lem_206 g hc hY hg hA₀
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have he0 := sc.polynomial_rings_lt_lem_40
  have h_step_hyp_49662 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.matrix_linear_eq_of_mvpoly_poly_lem 1)]
  set ε : ℝ≥0 := ⟨sc.e, sc.polynomial_rings_lt_lem_40.le⟩ with hε
  set N : ℕ := ⌊ε⁻¹⌋₊ with h_step_hyp_57466
  have hN : (N : ℝ) ≤ sc.T ^ c := by
    have h1 : (N : ℝ) ≤ ((ε⁻¹ : ℝ≥0) : ℝ) := by exact_mod_cast Nat.floor_le bot_le
    have h2 : ((ε⁻¹ : ℝ≥0) : ℝ) = sc.e⁻¹ := by rw [NNReal.coe_inv]; rfl
    have h3 : sc.e⁻¹ ≤ sc.T ^ c := by
      have := inv_anti₀ (by positivity) he
      rwa [inv_inv] at this
    linarith
  set Q : ℕ := ⌊Real.exp sc.T⌋₊ with hQ
  let C := (L ≃ₐ[ℚ] L) → Fin sc.n → Fin g.K → Fin (N + 1)
  let Spec : C × C × Fin (Q + 1) → w.W.M.F × w.W.M.F → Prop := fun i p =>
    w.IsRat p.1 sc.G sc.G ∧ w.IsRat p.2 sc.G sc.G ∧ norm_integral_eq_of_measurable_lem p.1 ≤ sc.T / 2 ∧ norm_integral_eq_of_measurable_lem p.2 ≤ sc.T / 2 ∧
      norm_integral_eq_of_measurable_lem (absDef_564 p.1) ≤ 10 * (sc.e * sc.T ^ 2) ∧ norm_integral_eq_of_measurable_lem (absDef_564 p.2) ≤ 10 * (sc.e * sc.T ^ 2) ∧
      ∃ (m : ℕ) (a a' : ConvexMeasureNs884 L) (X : towerBound → convexMeasureDef_696 w.D ((i.2.2 : ℕ) + 1)), 1 ≤ m ∧ m ≤ sc.n ∧ ConvexMeasureNs884.ArtinGaloisNs2186 g m a ∧
        ConvexMeasureNs884.ArtinGaloisNs2186 g m a' ∧ ConvexMeasureNs1540 w sc m ((i.2.2 : ℕ) + 1) ∧ MatrixLinearNs1134 X ∧ ConvexMeasureNs1898.tensorLiouvilleDef_16 g sc.n N ε a = i.1 ∧
        ConvexMeasureNs1898.tensorLiouvilleDef_16 g sc.n N ε a' = i.2.1 ∧
        dist p.1 (R.matrix_linear_exists_lem_470 (ConvexMeasureNs1898.convexMeasureDef_608 ε a) ((i.2.2 : ℕ) + 1) X) ≤ sc.e / sc.T ^ 2 ∧
        dist p.2 (R.matrix_linear_exists_lem_470 (ConvexMeasureNs1898.convexMeasureDef_608 ε a') ((i.2.2 : ℕ) + 1) X) ≤ sc.e / sc.T ^ 2
  let ℓ : C × C × Fin (Q + 1) → w.W.M.F × w.W.M.F := fun i =>
    if h : ∃ p, Spec i p then h.choose else (0, 0)
  have hℓ : ∀ i, (∃ p, Spec i p) → Spec i (ℓ i) := fun i h => by
    simp only [ℓ, dif_pos h]
    exact h.choose_spec
  have val_fld_6406 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ (by linarith)
  have h_step_hyp_47216 : sc.e / sc.T ^ 2 ≤ sc.e * sc.T ^ 2 :=
    (div_le_self he0.le val_fld_6406).trans (le_mul_of_one_le_right he0.le val_fld_6406)
  refine ⟨C × C × Fin (Q + 1), inferInstance, ℓ, ?_, ?_, ?_⟩
  ·
    have hcard : Fintype.card (C × C × Fin (Q + 1)) =
        (((N + 1) ^ g.K) ^ sc.n) ^ Fintype.card (L ≃ₐ[ℚ] L) * (((N + 1) ^ g.K) ^ sc.n) ^ Fintype.card (L ≃ₐ[ℚ] L) *
          (Q + 1) := by
      simp only [C, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_assoc]
    rw [hcard]
    exact CoreArithmeticNs3930.card_le_of_matrix_lem_2 hT hc hK (by rw [h_step_hyp_49662]; exact hd) hn hN
  · intro i
    by_cases h : ∃ p, Spec i p
    · obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, -⟩ := hℓ i h
      exact ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩
    · have h0 : ℓ i = (0, 0) := by simp only [ℓ, dif_neg h]
      have hz : norm_integral_eq_of_measurable_lem (0 : w.W.M.F) = 0 := dist_self _
      have hr : w.IsRat (0 : w.W.M.F) sc.G sc.G :=
        (Ext.IsRat.mvpoly_poly_eq_lem_20 (h := w.toExt)).mono (by linarith [sc.polynomial_rings_le_lem_1844]) (by linarith [sc.polynomial_rings_le_lem_1844])
      rw [h0]
      simp only [exp_eq_zero_lem_18 w, hz]
      exact ⟨hr, hr, by linarith, by linarith, by positivity, by positivity⟩
  · intro m q _ a a' X hm hmn ha ha' hq hX
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne q)
    have hk : k < Q + 1 := by
      have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by
        rw [← h_step_hyp_49662]
        exact_mod_cast Fintype.card_pos
      have h0 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have hl : Real.log ((k + 1 : ℕ) : ℝ) ≤ sc.T := by
        have := hq.2
        nlinarith
      have hle : ((k + 1 : ℕ) : ℝ) ≤ Real.exp sc.T := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        exact Real.exp_le_exp.2 hl
      have : k + 1 ≤ Q := Nat.le_floor hle
      omega
    have ta : ArtinGaloisNs2378 w sc c B m a := ⟨hm, hmn, g, hg, hB, ha⟩
    have h_step_hyp_12992 : ArtinGaloisNs2378 w sc c B m a' := ⟨hm, hmn, g, hg, hB, ha'⟩
    have t0 : ArtinGaloisNs2378 w sc c B m (ConvexMeasureNs1898.convexMeasureDef_608 ε a) := ⟨hm, hmn, g, hg, hB, ConvexMeasureNs1898.convex_measure_eq_lem_6052 ε ha⟩
    have h_eq_hyp_5686 : ArtinGaloisNs2378 w sc c B m (ConvexMeasureNs1898.convexMeasureDef_608 ε a') := ⟨hm, hmn, g, hg, hB, ConvexMeasureNs1898.convex_measure_eq_lem_6052 ε ha'⟩
    let i : C × C × Fin (Q + 1) := (ConvexMeasureNs1898.tensorLiouvilleDef_16 g sc.n N ε a, ConvexMeasureNs1898.tensorLiouvilleDef_16 g sc.n N ε a', ⟨k, hk⟩)
    have hi : ∃ p, Spec i p := by
      obtain ⟨y, hyr, h_step_hyp_37684⟩ := R.approx X t0 hq hX
      obtain ⟨y', h_step_hyp_12628, h_step_hyp_46560⟩ := R.approx X h_eq_hyp_5686 hq hX
      obtain ⟨n1, p1⟩ := R.artin_galois_le_of_card_lem_16 hc norm_le_lem_26 t0 hq hX hd y h_step_hyp_37684
      obtain ⟨polynomial_rings_not_lem_24, p2⟩ := R.artin_galois_le_of_card_lem_16 hc norm_le_lem_26 h_eq_hyp_5686 hq hX hd y' h_step_hyp_46560
      exact ⟨(y, y'), hyr, h_step_hyp_12628, n1, polynomial_rings_not_lem_24, p1, p2, m, a, a', X, hm, hmn, ha, ha', hq, hX, rfl, rfl, h_step_hyp_37684, h_step_hyp_46560⟩
    obtain ⟨-, -, -, -, -, -, m₁, a₁, a₁', X₁, -, hm₁, ha₁, h_step_hyp_4448, -, hX₁, hc₁, h_lt_hyp_970, hd₁, h_step_hyp_5718⟩ := hℓ i hi
    have he₁ : ConvexMeasureNs1898.convexMeasureDef_608 ε a₁ = ConvexMeasureNs1898.convexMeasureDef_608 ε a := ConvexMeasureNs1898.convex_measure_eq_lem_5166 le_rfl ha₁ ha hm₁ hmn hc₁
    have h_step_hyp_43504 : ConvexMeasureNs1898.convexMeasureDef_608 ε a₁' = ConvexMeasureNs1898.convexMeasureDef_608 ε a' :=
      ConvexMeasureNs1898.convex_measure_eq_lem_5166 le_rfl h_step_hyp_4448 ha' hm₁ hmn h_lt_hyp_970
    rw [he₁] at hd₁
    rw [h_step_hyp_43504] at h_step_hyp_5718
    obtain ⟨γ, hγ⟩ := conj' hX₁.1 hX.1 (fun x => (hX₁.2 x).trans (hX.2 x).symm)
    have h_cont_hyp_126 : γ • R.matrix_linear_exists_lem_470 (ConvexMeasureNs1898.convexMeasureDef_608 ε a) (k + 1) X₁ = R.matrix_linear_exists_lem_470 (ConvexMeasureNs1898.convexMeasureDef_608 ε a) (k + 1) X := by
      rw [R.eqv t0 hq γ X₁ hX₁, hγ]
    have h_eq_hyp_5114 : γ • R.matrix_linear_exists_lem_470 (ConvexMeasureNs1898.convexMeasureDef_608 ε a') (k + 1) X₁ = R.matrix_linear_exists_lem_470 (ConvexMeasureNs1898.convexMeasureDef_608 ε a') (k + 1) X := by
      rw [R.eqv h_eq_hyp_5686 hq γ X₁ hX₁, hγ]
    have hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T ^ 4 := by
      have h_le_hyp_12638 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le
      have h_le_hyp_7224 : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hmn) h_le_hyp_8126
      have h_step_hyp_60940 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
        rw [h_step_hyp_49662]
        linarith
      have h1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T * sc.T * sc.T :=
        mul_le_mul (mul_le_mul h_step_hyp_60940 h_le_hyp_7224 (Nat.cast_nonneg _) val_fld_2864.le) h_le_hyp_5728 h_le_hyp_12638 (by positivity)
      have h2 : sc.T * sc.T * sc.T ≤ sc.T ^ 4 := by
        have : sc.T ^ 3 ≤ sc.T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc sc.T * sc.T * sc.T = sc.T ^ 3 := by ring
          _ ≤ sc.T ^ 4 := this
      linarith
    have hpos : 0 ≤ sc.e * sc.T ^ 2 := by positivity
    refine ⟨R.artin_galois_eq_zero_lem_844 ta hq hX, R.artin_galois_eq_zero_lem_844 h_step_hyp_12992 hq hX, i, γ, ?_, ?_⟩
    · calc dist (R.matrix_linear_exists_lem_470 a (k + 1) X) (γ • (ℓ i).1)
          ≤ dist (R.matrix_linear_exists_lem_470 a (k + 1) X) (R.matrix_linear_exists_lem_470 (ConvexMeasureNs1898.convexMeasureDef_608 ε a) (k + 1) X) +
              dist (R.matrix_linear_exists_lem_470 (ConvexMeasureNs1898.convexMeasureDef_608 ε a) (k + 1) X) (γ • (ℓ i).1) := dist_triangle _ _ _
        _ ≤ 2 * (sc.e * sc.T ^ 2) + sc.e / sc.T ^ 2 := by
          gcongr
          · exact R.artin_galois_le_of_card_lem_18 hc norm_le_lem_26 ha ta t0 hq hX hA
          · rw [← h_cont_hyp_126, _root_.dist_smul, dist_comm]
            exact hd₁
        _ ≤ 10 * (sc.e * sc.T ^ 2) := by linarith
    · calc dist (R.matrix_linear_exists_lem_470 a' (k + 1) X) (γ • (ℓ i).2)
          ≤ dist (R.matrix_linear_exists_lem_470 a' (k + 1) X) (R.matrix_linear_exists_lem_470 (ConvexMeasureNs1898.convexMeasureDef_608 ε a') (k + 1) X) +
              dist (R.matrix_linear_exists_lem_470 (ConvexMeasureNs1898.convexMeasureDef_608 ε a') (k + 1) X) (γ • (ℓ i).2) := dist_triangle _ _ _
        _ ≤ 2 * (sc.e * sc.T ^ 2) + sc.e / sc.T ^ 2 := by
          gcongr
          · exact R.artin_galois_le_of_card_lem_18 hc norm_le_lem_26 ha' h_step_hyp_12992 h_eq_hyp_5686 hq hX hA
          · rw [← h_eq_hyp_5114, _root_.dist_smul, dist_comm]
            exact h_step_hyp_5718
        _ ≤ 10 * (sc.e * sc.T ^ 2) := by linarith

end ArtinDedekindLSeries.ArtinGaloisNs36
