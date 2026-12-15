module

public import Proofs.ArtinGalois.ArtinGaloisNs38CoreArithmeticLe
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.ArtinGalois.ArtinGaloisNs38MvpolyPolyNat
public import Proofs.ConvexMeasure.ConvexMeasureNs1354ArtinGaloisEq
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmetic2724
public import Proofs.CoreArithmetic.ArtinGaloisNs1396CoreArithmeticNs2644
public import Proofs.CoreArithmetic.ArtinGaloisNs1396CoreArithmeticLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def combinatoricsGraphDef_260 (A x : ℝ) : ℕ := ⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10

def sum_iff_lem (w₀ : CombinatoricsGraphNs232 L) (ϖ : 𝓞 L) : ℝ := 100 * Real.log (max (IsArtinGaloisNePred12 w₀ ϖ) 4) + 1

theorem ArtinGaloisNs1396.artin_galois_prop_lem_1476 {c c' : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h : ℝ} (hs : ConvexMeasureNs30 c B x sc h) (hx : 1 ≤ x)
    (hc : c' ≤ c) : ConvexMeasureNs30 c' B x sc h := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans hs.prop_fld_1688
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
  have h_mem_hyp_1064 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 hc
  have h_le_hyp_9384 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_2814 hc
  have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) h_mem_hyp_1064
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.artin_galois_le_lem_1846, hs.n_eq, hs.tot_deg_le_lem_36.trans hinv, hs.prop_fld_1580, hs.prop_fld_1028,
    h_mem_hyp_1064.trans hs.prop_fld_1688, h_le_hyp_9384.trans hs.convex_measure_le_lem_1784, h_le_hyp_9384.trans hs.prop_fld_1558, hs.prop_fld_1294, fun P hP => ?_, hs.artin_galois_le_lem_1012,
    hs.log_le_fld_68, h_le_hyp_9384.trans hs.prop_fld_2206, (pow_le_pow_right₀ val_fld_2938 hc).trans hs.prop_fld_1084⟩
  exact ⟨(hs.thin P hP).1, (hs.thin P hP).2.trans
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem ArtinGaloisNs1396.artin_galois_eq_lem_5798 {c IsZmodLePred10 : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h : ℝ} (hs : ConvexMeasureNs30 c B x sc h) (hx : 1 ≤ x)
    (hc : 20 * (IsZmodLePred10 + 2) ≤ c) : ∃ sc' : CoreArithmeticNs3364, sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.T = sc.T ∧
      sc'.e = (sc.T ^ (IsZmodLePred10 + 1))⁻¹ ∧ sc'.τ = sc.τ ∧ sc'.G = sc.G ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧
      ConvexMeasureNs30 IsZmodLePred10 B x sc' h := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
  have h0 : 0 < (sc.T ^ (IsZmodLePred10 + 1))⁻¹ := by positivity
  have h1 : (sc.T ^ (IsZmodLePred10 + 1))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ val_fld_2864 (le_self_pow₀ val_fld_5822 (Nat.succ_ne_zero _))
  have hee : sc.e ≤ (sc.T ^ (IsZmodLePred10 + 1))⁻¹ :=
    hs.tot_deg_le_lem_36.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  have h2 : sc.τ ≤ ((sc.T ^ (IsZmodLePred10 + 1))⁻¹ / sc.T) ^ 4 :=
    sc.prop_fld_2020.trans (pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) (div_le_div_of_nonneg_right hee val_fld_2864.le) 4)
  have h3 : (sc.G / (sc.T ^ (IsZmodLePred10 + 1))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc (sc.G * sc.T ^ (IsZmodLePred10 + 1)) ^ 20 ≤ (sc.G * sc.G ^ (IsZmodLePred10 + 1)) ^ 20 := by
          gcongr; exact sc.polynomial_rings_le_lem_1844
      _ = sc.G ^ (20 * (IsZmodLePred10 + 2)) := by rw [← pow_succ', ← pow_mul]; ring_nf
      _ ≤ sc.G ^ c := pow_le_pow_right₀ val_fld_2938 hc
      _ ≤ sc.ω.Λ := hs.prop_fld_1084
  refine ⟨sc.coreArithmeticDef_412 _ h0 h1 h2 h3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (ArtinGaloisNs1396.artin_galois_prop_lem_1476 hs hx (by omega)).coreArithmeticDef_412 _ h0 h1 h2 h3 ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (Nat.le_succ _))

theorem ArtinGaloisNs1396.artin_galois_ne_lem_154 (w₀ : CombinatoricsGraphNs232 L) (ϖ : 𝓞 L) : 0 ≤ IsArtinGaloisNePred12 w₀ ϖ := by
  unfold IsArtinGaloisNePred12
  split_ifs with hϖ
  · exact (Classical.choose_spec (log_exp_le_lem_94 w₀ hϖ.1 hϖ.2)).1.le
  · exact le_rfl

open Classical in
set_option maxHeartbeats 800000 in
theorem artin_galois_le_lem_1272 (w₀ : CombinatoricsGraphNs232 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (coreArithmeticDef_2740 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (h_step_hyp_11720 : β₀ ≤ 1 / 100) :
    ∀ A a aQ h_exists_hyp_218 : ℝ, 0 ≤ A → ∃ c₀ : ℝ, h_exists_hyp_218 ≤ c₀ ∧ 0 < c₀ ∧ ∀ IsZmodLePred10 : ℕ, ∃ c : ℕ, IsZmodLePred10 ≤ c ∧ ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(2 * A + 8)) → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    (∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (f t)) →
    ∀ w : CombinatoricsGraphNs232 L, w.toConvexMeasureReductionNs = w₀.toConvexMeasureReductionNs → ∀ (sc : CoreArithmeticNs3364) (h : ℝ), GaloisStruct6 w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∃ (G m ν : ℝ) (sc' : CoreArithmeticNs3364) (_ : NeZero (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m)),
      SchemesCurvesNs180 w sc h n N M f β₀ η q (combinatoricsGraphDef_260 A x) (x ^ c₀) G w₀ ϖ m ∧ h ^ 2 * x ^ (100 * c₀) ≤ G ∧
      (x ^ c₀) ^ 50 ≤ h ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ x ^ c₀ ≤ sc'.T ∧ sc'.e ≤ (x ^ c₀)⁻¹ ^ 14 ∧ sc'.τ ≤ tau_2 (x ^ c₀) ∧
      ConvexMeasureNs30 IsZmodLePred10 B x sc' h ∧
      x ^ 2 ≤ Real.log (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m) ∧ Real.log (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m) ≤ x ^ 3 ∧
      Real.log (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m) ≤ Real.log q + sum_iff_lem w₀ ϖ * n + Real.log x ^ 3 ∧
      Nonempty (∀ α : Fin N × Fin n × Fin M, w.combinatoricsGraphDef_32.ConvexMeasureNs1206 sc' (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m)
        (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f α.1 k - α.2.1) h η)) ∧
      x ^ aQ ≤ (x ^ c₀) ^ 7 ∧ 0 ≤ ν ∧ ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 ∧ sc.n = ⌈x⌉₊ ∧
      ∀ P ∈ sc.ω.S, ∀ (s : ZMod ((P : ℕ) ^ sc.n))
        (E : ((Fin N × Fin n × Fin M) × Fin (core_arithmetic_le_lem_14 n + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n)),
        MatrixLinearNs1134 (fun o i => E i o) →
          norm_integral_eq_of_measurable_lem (primeZmodDef_52 w P sc.n (fun β i => card_le_lem_296 N n M • CoreArithmeticNs1442 (n := n) f h η (core_arithmetic_le_lem_14 n) β i) (fun _ => s) E) ≤ ν := by
  intro A a aQ h_exists_hyp_218 hA
  have h_step_hyp_9172 : 0 ≤ IsArtinGaloisNePred12 w₀ ϖ := ArtinGaloisNs1396.artin_galois_ne_lem_154 w₀ ϖ
  obtain ⟨c₀, h_step_hyp_6548, hc₀, hc⟩ := ArtinGaloisNs1396.matrix_linear_le_lem_2140 A a aQ h_exists_hyp_218 (max (IsArtinGaloisNePred22 w₀ ϖ) (IsArtinGaloisNePred12 w₀ ϖ))
    (IsArtinGaloisNePred12 w₀ ϖ) (Fintype.card (L ≃ₐ[ℚ] L)) (Fintype.card w₀.D) hA h_step_hyp_9172
  refine ⟨c₀, h_step_hyp_6548, hc₀, fun IsZmodLePred10 => ?_⟩
  obtain ⟨linearRecurrenceDef_38, matrix_eq_zero_lem_168⟩ := ArtinGaloisNs1396.core_arithmetic_le_lem_594
  obtain ⟨c, h_eq_hyp_6320, h_step_hyp_17692, h_step_hyp_37598, h_step_hyp_25092, h_le_hyp_8238, hx⟩ := hc IsZmodLePred10 linearRecurrenceDef_38
  refine ⟨c, h_eq_hyp_6320, fun B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hx B
  refine ⟨x₁, fun x hxx η h_le_hyp_6070 h_step_hyp_33804 n hn1 hnx N M f hN hM h_le_hyp_9308 h_le_hyp_860 w hw sc h hs q _ polynomial_rings_eq_lem_774 norm_le_lem_540 => ?_⟩
  have K : ArtinGaloisNs1396.CoreArithmeticNs2644 A a aQ c₀ c IsZmodLePred10 linearRecurrenceDef_38 B (max (IsArtinGaloisNePred22 w₀ ϖ) (IsArtinGaloisNePred12 w₀ ϖ)) (IsArtinGaloisNePred12 w₀ ϖ)
      (Fintype.card (L ≃ₐ[ℚ] L)) (Fintype.card w₀.D) (combinatoricsGraphDef_260 A x) x := hx₁ x hxx
  have hx2 : (2 : ℝ) ≤ x := K.two
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h_step_hyp_15620 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hc1 : 1 ≤ c := by omega
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
  have h_le_hyp_9390 : x ^ c ≤ sc.T := hs.artin_galois_le_lem_1846
  have h_step_hyp_16180 : x ≤ sc.T := (le_self_pow₀ hx1 (by omega)).trans h_le_hyp_9390
  have h_mem_hyp_2814 : sc.T ^ c ≤ h := hs.prop_fld_1688
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans h_mem_hyp_2814
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < h := by linarith
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_le_hyp_9384 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ h_le_hyp_4734 (by omega)
  have hlo : (h * sc.T) ^ c ≤ sc.lo := hs.convex_measure_le_lem_1784
  have h_le_hyp_6890 : sc.T ≤ h * sc.T := le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; exact one_ne_zero)
  have hY : (h * sc.T) ^ c ≤ sc.Y := hlo.trans ((sc.computable_exists_lem_38 P₀ hP₀).1.trans (sc.computable_exists_lem_38 P₀ hP₀).2)
  have h_mem_hyp_2608 : 0 < sc.Y := by linarith
  have h_eq_hyp_1020 : Real.log sc.Y ≤ B * Real.log x := hs.log_le_fld_68
  have h_log_hyp_176 : Real.log (h * sc.T) ≤ B * Real.log x :=
    calc Real.log (h * sc.T) ≤ Real.log ((h * sc.T) ^ c) := Real.log_le_log (by positivity) h_le_hyp_9384
      _ ≤ Real.log sc.Y := Real.log_le_log (by positivity) hY
      _ ≤ _ := h_eq_hyp_1020
  have h_step_hyp_48330 := Real.log_mul infPlaceFinPlaceDiscrDef.ne' val_fld_2864.ne'
  have h_ne_zero_hyp_1346 := Real.log_nonneg val_fld_5822
  have h_step_hyp_2940 := Real.log_nonneg h_step_hyp_26740
  have hlh : Real.log h ≤ B * Real.log x := by linarith
  have h_norm_hyp_30 : Real.log sc.T ≤ B * Real.log x := by linarith
  have h_lt_hyp_416 : ∀ P ∈ sc.ω.S, sc.lo < ((P : ℕ) : ℝ) := fun P hP => by
    rw [hs.prop_fld_1294]; exact_mod_cast (hs.thin P hP).1
  have h_step_hyp_49020 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ≤ sc.Y := fun P hP => (sc.computable_exists_lem_38 P hP).2
  have hPx : ∀ P ∈ sc.ω.S, x < ((P : ℕ) : ℝ) := fun P hP => by
    linarith [h_lt_hyp_416 P hP, h_le_hyp_9384, hlo, h_le_hyp_6890]
  have h_le_hyp_1594 : (sc.n : ℝ) ≤ x + 1 := by rw [hs.n_eq]; exact (Nat.ceil_lt_add_one hx0.le).le
  have h_step_hyp_52048 : x ^ (0.9 : ℝ) ≤ x := by linarith [K.prop_fld_760, Real.rpow_nonneg hx0.le (0.9 : ℝ)]
  have h_le_hyp_6420 : n ≤ sc.n := by
    rw [hs.n_eq]; exact_mod_cast (hnx.trans h_step_hyp_52048).trans (Nat.le_ceil x)
  have h_lt_hyp_1032 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_le_hyp_6070
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hS1 : (1 : ℝ) ≤ x ^ c₀ := Real.one_le_rpow hx1 hc₀.le
  have h_step_hyp_26090 : ∀ k : ℕ, (k : ℝ) * c₀ ≤ c → (x ^ c₀) ^ k ≤ sc.T := fun k hk => by
    rw [← Real.rpow_mul_natCast hx0.le]
    calc x ^ (c₀ * k) ≤ x ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x ^ c := Real.rpow_natCast x c
      _ ≤ sc.T := h_le_hyp_9390
  have hST : x ^ c₀ ≤ sc.T := by
    simpa using h_step_hyp_26090 1 (by push_cast; linarith)
  have h_le_hyp_8798 : (x ^ c₀) ^ 14 ≤ sc.T := h_step_hyp_26090 14 (by push_cast; linarith)
  have h_le_hyp_4048 : (x ^ c₀) ^ 20 ≤ sc.T := h_step_hyp_26090 20 (by push_cast; linarith)
  have h_lt_hyp_1508 : (x ^ c₀) ^ 50 ≤ h := (h_step_hyp_26090 50 (by push_cast; linarith)).trans (h_mem_hyp_1064.trans h_mem_hyp_2814)
  have he1 : sc.e ≤ sc.T⁻¹ := hs.tot_deg_le_lem_36.trans (inv_anti₀ val_fld_2864 h_mem_hyp_1064)
  have h_lt_hyp_240 : sc.e ≤ (x ^ c₀)⁻¹ ^ 14 := by
    rw [inv_pow]; exact he1.trans (inv_anti₀ (by positivity) h_le_hyp_8798)
  have h_le_hyp_8974 : sc.τ ≤ tau_2 (x ^ c₀) := by
    show sc.τ ≤ (x ^ c₀)⁻¹ ^ 20
    have h_le_hyp_14606 : 0 ≤ sc.e / sc.T := div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le
    have h_le_hyp_7270 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one val_fld_2864]; linarith [sc.tot_deg_le_lem_36, div_le_one_of_le₀ val_fld_5822 val_fld_2864.le, one_div sc.T]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
      _ ≤ sc.e / sc.T := pow_le_of_le_one h_le_hyp_14606 h_le_hyp_7270 (by norm_num)
      _ ≤ sc.e := div_le_self sc.polynomial_rings_lt_lem_40.le val_fld_5822
      _ ≤ (x ^ c₀)⁻¹ ^ 20 := by rw [inv_pow]; exact he1.trans (inv_anti₀ (by positivity) h_le_hyp_4048)
  have h_le_hyp_11874 : (1 : ℝ) ≤ x ^ (100 * c₀) := Real.one_le_rpow hx1 (by linarith)
  have h_step_hyp_32114 : h ≤ h ^ 2 := by nlinarith
  have h_step_hyp_45194 : (x ^ c₀) ^ 50 ≤ h ^ 2 * x ^ (100 * c₀) :=
    h_lt_hyp_1508.trans (h_step_hyp_32114.trans (le_mul_of_one_le_right (by positivity) h_le_hyp_11874))
  have h_log_le_hyp_990 : Real.log (h ^ 2 * x ^ (100 * c₀)) ≤ x ^ c₀ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hx0]
    have := K.log_le_fld_76 _ hlh; push_cast; linarith
  have h_le_hyp_8320 : (h ^ 2 * x ^ (100 * c₀)) ^ 1000 ≤ sc.ω.Λ := by
    set k := ⌈100 * c₀⌉₊ with hk
    have hxk : x ^ (100 * c₀) ≤ sc.T ^ k :=
      calc x ^ (100 * c₀) ≤ x ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil _)
        _ = x ^ k := Real.rpow_natCast x k
        _ ≤ sc.T ^ k := pow_le_pow_left₀ hx0.le h_step_hyp_16180 k
    have h_le_hyp_10348 : h ^ 2 * x ^ (100 * c₀) ≤ (h * sc.T) ^ (k + 2) := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ h_step_hyp_26740 (by omega))
        (hxk.trans (pow_le_pow_right₀ val_fld_5822 (by omega))) (by positivity) (by positivity)
    calc (h ^ 2 * x ^ (100 * c₀)) ^ 1000 ≤ ((h * sc.T) ^ (k + 2)) ^ 1000 :=
          pow_le_pow_left₀ (by positivity) h_le_hyp_10348 1000
      _ = (h * sc.T) ^ (1000 * (k + 2)) := by rw [← pow_mul, Nat.mul_comm (k + 2) 1000]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_le_hyp_4734 h_le_hyp_8238
      _ ≤ sc.ω.Λ := hs.prop_fld_1558
  have h_lt_hyp_1864 : w.artinGaloisDef_1328 ≤ sc.T := by
    by_cases prop_fld_2202 : w.artinGaloisDef_1328 ≤ 1
    · linarith
    · push_neg at prop_fld_2202
      have := Real.log_le_sub_one_of_pos hx0
      linarith [le_self_pow₀ prop_fld_2202.le (by norm_num : (10 : ℕ) ≠ 0), hs.artin_galois_le_lem_1856]
  have h_eq_hyp_4822 : h / (card_le_lem_296 N n M : ℝ) ≤ h ^ 2 * x ^ (100 * c₀) := by
    have hK0 : (0 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha : (card_le_lem_296 N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.coe_toNNReal _ (Real.rpow_nonneg hK0 _)
    rw [ha, Real.rpow_neg hK0, div_inv_eq_mul, ← Real.sqrt_eq_rpow]
    calc h * Real.sqrt ((N * n * M : ℕ) : ℝ) ≤ h * x ^ (100 * c₀) :=
          mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt h_le_hyp_9308).trans K.sqrt_le_fld) infPlaceFinPlaceDiscrDef.le
      _ ≤ h ^ 2 * x ^ (100 * c₀) := mul_le_mul_of_nonneg_right h_step_hyp_32114 (by positivity)
  set m : ℝ := max (IsArtinGaloisNePred12 w₀ ϖ) 4 ^ (50 * n) * (x ^ c₀) ^ 30 with hm
  have h4 : (0 : ℝ) < max (IsArtinGaloisNePred12 w₀ ϖ) 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hm0 : 0 < m := mul_pos (pow_pos h4 _) (by positivity)
  have h_lt_hyp_364 : 0 < ⌈(x ^ c₀) ^ 20⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h_lt_hyp_1302 : 0 < ⌈m⌉₊ := Nat.ceil_pos.mpr hm0
  haveI h_step_hyp_28710 : NeZero (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m) :=
    ⟨by unfold artinGaloisDef_1146 artinGaloisDef_1004; exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne q)
      (pow_ne_zero _ h_lt_hyp_364.ne')) h_lt_hyp_1302.ne') h_lt_hyp_1302.ne'⟩
  have h_lt_hyp_2182 : (0 : ℝ) < (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) := by exact_mod_cast h_lt_hyp_364
  have h_lt_hyp_732 : (0 : ℝ) < (⌈m⌉₊ : ℝ) := by exact_mod_cast h_lt_hyp_1302
  have hq3 : Real.log (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m : ℝ) = Real.log q +
      (2 * (combinatoricsGraphDef_260 A x : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) + 2 * Real.log (⌈m⌉₊ : ℝ)) := by
    unfold artinGaloisDef_1146 artinGaloisDef_1004
    push_cast
    rw [Real.log_mul (by positivity) h_lt_hyp_732.ne', Real.log_mul (by positivity) h_lt_hyp_732.ne',
      Real.log_mul polynomial_rings_eq_lem_1442.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have h_le_hyp_11646 : 0 ≤ 2 * (combinatoricsGraphDef_260 A x : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) + 2 * Real.log (⌈m⌉₊ : ℝ) := by
    have := Real.log_natCast_nonneg ⌈(x ^ c₀) ^ 20⌉₊
    have := Real.log_natCast_nonneg ⌈m⌉₊
    positivity
  have absDef_164 := K.mod n hn1 hnx (Real.log q) norm_le_lem_540
  have h_log_hyp_374 : Real.log (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m : ℝ) ≤ x ^ 3 := by rw [hq3]; exact absDef_164.1
  have h_lt_hyp_2106 : (0 : ℝ) < (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_log_le_hyp_1008 : Real.log q ≤ Real.log (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m : ℝ) := by rw [hq3]; linarith
  obtain ⟨sc', h_step_hyp_25444, hn', hT', matrix_linear_eq_zero_lem_1192, hτ', hG', h_step_hyp_56588, hY', h_le_hyp_532⟩ :=
    ArtinGaloisNs1396.artin_galois_eq_lem_5798 hs.toConvexMeasureNs30 hx1 h_step_hyp_37598
  have h_eq_hyp_7156 : ((artinGaloisDef_898 β₀ η : ℤ) : ℝ) ≤ sc.T := by
    unfold artinGaloisDef_898
    have h_step_hyp_5524 : 1 / η ≤ x ^ a := by
      have := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx0 _) h_le_hyp_6070
      rw [Real.rpow_neg hx0.le, one_div (x ^ a)⁻¹, inv_inv] at this; exact this
    have h_le_hyp_2386 : β₀ / η ≤ 1 / η := div_le_div_of_nonneg_right (by linarith) h_lt_hyp_1032.le
    have := Int.ceil_lt_add_one (β₀ / η)
    have := K.absDef_114
    linarith
  have h_step_hyp_10548 : sc.Y ^ sc.n * (h * sc.T ^ (IsZmodLePred10 + 1)) ^ linearRecurrenceDef_38 ≤ (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) h_lt_hyp_2106, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul infPlaceFinPlaceDiscrDef.ne' (by positivity), Real.log_pow]
    have := K.IsAbsExistsPred204 _ _ _ h_eq_hyp_1020 hlh h_norm_hyp_30 sc.n h_le_hyp_1594
    push_cast
    linarith
  have h_step_hyp_14030 : (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m : ℝ) ≤ Real.exp sc.T := by
    calc (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m : ℝ) = Real.exp (Real.log (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m : ℝ)) :=
          (Real.exp_log h_lt_hyp_2106).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.mpr (by linarith [K.core_arithmetic_le_lem_5916])
  have h_step_hyp_23306 := matrix_eq_zero_lem_168 (M := M) IsZmodLePred10 c h_step_hyp_17692 h_step_hyp_37598 w.combinatoricsGraphDef_32 hs.toConvexMeasureNs30 h_step_hyp_25444 hn' hT' matrix_linear_eq_zero_lem_1192 hτ' hG' h_step_hyp_56588 hY' f hβ₀ h_step_hyp_11720 h_lt_hyp_1032
    (h_step_hyp_33804.trans K.prop_fld_2068) h_eq_hyp_7156 h_le_hyp_860 h_le_hyp_6420 (artinGaloisDef_1146 q (combinatoricsGraphDef_260 A x) (x ^ c₀) m) h_step_hyp_10548 h_step_hyp_14030
  have h_step_hyp_43736 : ConvexMeasureNs1968 sc.ω sc.n n f β₀ h η :=
    ⟨infPlaceFinPlaceDiscrDef, h_lt_hyp_1032, sc.core_arithmetic_le_lem_838, h_le_hyp_6420, h_le_hyp_860, h_step_hyp_11720, h_step_hyp_26740, fun P hP => by
      linarith [h_lt_hyp_416 P hP, h_le_hyp_9384, hlo, h_le_hyp_6890, h_le_hyp_13692, mul_le_mul_of_nonneg_left h_le_hyp_13692 infPlaceFinPlaceDiscrDef.le]⟩
  have hD : Fintype.card w.toConvexMeasureReductionNs.D = Fintype.card w₀.toConvexMeasureReductionNs.D := by rw [hw]
  refine ⟨h ^ 2 * x ^ (100 * c₀), m, Real.sqrt (2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4), sc', h_step_hyp_28710,
    ?_, le_rfl, h_lt_hyp_1508, h_step_hyp_25444, hn', hT' ▸ hST, ?_, hτ' ▸ h_le_hyp_8974, h_le_hyp_532,
    polynomial_rings_eq_lem_774.trans h_log_le_hyp_1008, h_log_hyp_374, ?_, h_step_hyp_23306, K.prop_fld_142, Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).le,
    hs.n_eq, fun P hP s E hE => (le_abs_self _).trans
      (Real.abs_le_sqrt (convex_measure_eq_of_prime_zmod_lem_26 w sc f β₀ h η h_step_hyp_43736 hN hM P hP s E hE))⟩
  · exact
      { host := hw
        reg := ⟨⟨K.artin_galois_le_lem_1160, h_step_hyp_45194, h_log_le_hyp_990, h_le_hyp_8320⟩, hs.val_fld_2066.2.1, hs.artin_galois_le_lem_1856.trans K.log_le_fld_54⟩
        ST := hST
        mvpoly_poly_eq_lem_1530 := h_lt_hyp_240
        prop_fld_2244 := h_le_hyp_8974
        prop_fld_2230 := h_lt_hyp_1864
        coreArithmeticDef_804 := h_step_hyp_43736
        hS := (pow_le_pow_right₀ hS1 (by norm_num)).trans h_lt_hyp_1508
        hG := h_eq_hyp_4822
        card := K.card n (N * n * M) hn1 hnx (Nat.mul_pos (Nat.mul_pos hN hn1) hM) h_le_hyp_9308
        matrix_linear_mem_lem_962 := K.matrix_linear_mem_lem_962
        prop_fld_1818 := Nat.le_add_left _ _
        prop_fld_2322 := h_step_hyp_33804.trans K.prop_fld_2322
        matrix_linear_mem_of_mvpoly_poly_lem_134 := fun P hP => by
          have h_step_hyp_8564 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
          have h_le_hyp_7330 : Real.log ((P : ℕ) : ℝ) ≤ B * Real.log x :=
            (Real.log_le_log (by linarith) (h_step_hyp_49020 P hP)).trans h_eq_hyp_1020
          have := K.matrix_linear_mem_of_mvpoly_poly_lem_134 _ h_le_hyp_7330 sc.n h_le_hyp_1594
          rw [← Real.log_le_log_iff (by positivity) polynomial_rings_eq_lem_1442, Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_rpow hx0]
          push_cast
          linarith
        prop_fld_1194 := fun P hP => by
          show (Fintype.card w.toConvexMeasureReductionNs.D : ℝ) * _ ≤ _
          rw [hD]
          exact (mul_le_mul_of_nonneg_left h_log_hyp_374 (Nat.cast_nonneg _)).trans K.submoduleDef_50
        prop_fld_1036 := fun P hP => by
          refine ⟨K.CoreArithmeticNs2664.trans (hPx P hP).le, ?_⟩
          have h_le_hyp_7904 : ((50 * n : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by
            push_cast; linarith [hPx P hP, K.prop_fld_760, hnx]
          exact_mod_cast h_le_hyp_7904
        prop_fld_986 := ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_step_hyp_9172 (le_max_left _ _) _) (by positivity),
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _) (by positivity)⟩
        gen := hgen
        conj := hconj
        node := coreArithmeticDef_2740 }
  · rw [matrix_linear_eq_zero_lem_1192, inv_pow]
    exact inv_anti₀ (by positivity) (h_le_hyp_8798.trans (le_self_pow₀ val_fld_5822 (Nat.succ_ne_zero _)))
  · rw [hq3]; unfold sum_iff_lem; linarith [absDef_164.2]

end ArtinDedekindLSeries.ArtinGaloisNs38
