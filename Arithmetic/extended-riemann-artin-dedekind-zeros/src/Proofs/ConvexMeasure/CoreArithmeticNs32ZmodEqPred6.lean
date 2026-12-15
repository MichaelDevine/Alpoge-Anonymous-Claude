module

public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.ConvexMeasureNs1200LogExists18
public import Proofs.ConvexMeasure.ConvexMeasureNs1218ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs138ConvexMeasurePrime
public import Proofs.ConvexMeasure.ConvexMeasureNs1582ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1642ArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1718ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1940ConvexMeasureLe
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure578
public import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1914ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52
open ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1914

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

def IsZmodEqPred6 (ρ₀ : ℝ≥0) (g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (φ : Φ) : AbsAbsStruct r :=
  fun i => (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)

def IsZmodPropPred18 {sc : CoreArithmeticNs3364} (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (g α)) :
    ConvexMeasureNs1988 w (∀ α, ZMod (Q α)) :=
  ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) (J α).toArtinGaloisNs814.toConvexMeasureNs1988

def primeZmodDef_48 (P : Nat.Primes) (n : ℕ) (a : Φ → AbsAbsStruct r) (E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (v : Node2) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then core_arithmetic_prop_lem_1546 Finset.univ fun φ => IsAbsZmodPropPred8 (w.sys P h) n (a φ) (fun o l => E o (φ, l)) v
  else 0

theorem convex_measure_prop_of_log_card_lem_58 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (core_arithmetic_eq_lem_15176 : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (g α))
    (hst : ∀ α, ConvexMeasureNs1910 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1) (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (diff_on_diff_exists_lem_8 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Full.IsLinearRecurrenceExistsPred2 sc (sc.τ / sc.T) (wittSubspaceDef_20 Q' v ρ₀ (IsZmodPropPred18 ρ₀ J))
      (fun P E => primeZmodDef_48 P sc.n (IsZmodEqPred6 ρ₀ g) E v) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  show Full.IsLinearRecurrenceExistsPred2 sc (sc.τ / sc.T) (wittSubspaceDef_20 Q' v ρ₀ (IsZmodPropPred ρ₀ J))
    (fun P E => primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E v) (ConvexMeasureNs1482.tendstoDef sc 5)
  obtain ⟨val_fld_2330, h_eq_hyp_1590, h_le_hyp_5278, hB, h_matrix_eq_hyp_6⟩ := log_exp_le_lem_158 mvpoly_poly_supp_mem_lem_114
  have h_le_hyp_10024 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by rw [h_le_hyp_5278]; exact (Real.exp_pos _).le
  have hε0 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by rw [h_eq_hyp_1590]; exact (Real.exp_pos _).le
  have h_step_hyp_34028 : ConvexMeasureNs1482.tendstoDef sc 5 / 2 + ConvexMeasureNs1482.tendstoDef sc 5 / 8 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by linarith only [h_le_hyp_10024]
  intro X hX
  obtain ⟨IsMonoMemPred, hIX⟩ := hX.1
  obtain ⟨A₁, hA₁, h_eq_hyp_5842⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (Q α)) hX.1
  obtain ⟨coreArithmeticDef_2786, h_step_hyp_10612⟩ := hA₁.1
  have h₁ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A₁) := convex_measure_iff_lem_102.2 ⟨hX, hA₁, h_eq_hyp_5842.symm⟩
  have hI : DependsOn (mvpoly_poly_eq_lem_28 X A₁) ((IsMonoMemPred ∪ coreArithmeticDef_2786 : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    CombinatoricsGraphNs104.convex_measure_prop_lem_56 hIX h_step_hyp_10612
  obtain ⟨A₂, I₁, hd, hA₂, h_step_hyp_20362⟩ := disjoint_exists_lem_62 (∀ α, ZMod (Q α)) (IsMonoMemPred ∪ coreArithmeticDef_2786)
  have hI₁ : DependsOn A₂ (I₁ : Set CombinatoricsGraphNs16) := CombinatoricsGraphNs104.card_eq_lem_652 h_step_hyp_20362
  have h₂ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A₂) :=
    convex_measure_iff_lem_102.2 ⟨hX, hA₂, convex_measure_prop_of_disjoint_lem_2 hIX hI₁ (Finset.disjoint_union_left.1 hd).1⟩
  have hG := ConvexMeasureNs1642.artin_galois_eq_lem_5124 mvpoly_poly_supp_mem_lem_114 v core_arithmetic_eq_lem_15176 ρ₀ hρ J hst hg hQ hQ' diff_on_diff_exists_lem_8 hnm X A₁ A₂ h₁ h₂ hd hI hI₁
  have hPa := ConvexMeasureNs1218.convex_measure_prop_of_log_card_lem_28 mvpoly_poly_supp_mem_lem_114 v core_arithmetic_eq_lem_15176 ρ₀ hρ J hst hg hQ hQ' diff_on_diff_exists_lem_8 hnm X A₁ h₁
  have h_step_hyp_31246 := ConvexMeasureNs1582.convex_measure_le_of_disjoint_zmod_lem v ρ₀ (IsZmodPropPred ρ₀ J) X A₁ A₂ h₁ h₂ hd hI hI₁
  have h_step_hyp_45738 := (wittSubspaceDef_20 Q' v ρ₀ (IsZmodPropPred ρ₀ J)).fix X hX
  generalize (wittSubspaceDef_20 Q' v ρ₀ (IsZmodPropPred ρ₀ J)).Y X = z at h_step_hyp_31246 h_step_hyp_45738 ⊢
  generalize zmodDef_268 v ρ₀ (IsZmodPropPred ρ₀ J) (mvpoly_poly_eq_lem_28 X A₁) = y₁ at h_step_hyp_31246 hG hPa
  generalize zmodDef_268 v ρ₀ (IsZmodPropPred ρ₀ J) (mvpoly_poly_eq_lem_28 X A₂) = y₂ at h_step_hyp_31246 hG
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hG hPa) h_step_hyp_34028 ?_
  rintro P h_step_hyp_36616 ⟨h_eq_hyp_2758, h_step_hyp_38892⟩ E hE h_step_hyp_42726
  beta_reduce
  have val_fld_2332 := h_eq_hyp_2758 E hE h_step_hyp_42726
  have hpa := h_step_hyp_38892 E hE h_step_hyp_42726
  have hpr := ConvexMeasureNs138.convex_measure_prop_of_prime_card_lem_4 (w := w) mvpoly_poly_supp_mem_lem_114 v core_arithmetic_eq_lem_15176 ρ₀ hρ hst hg hQ' hnm X A₁ h₁ P h_step_hyp_36616 E hE h_step_hyp_42726
  obtain ⟨core_arithmetic_eq_lem_4152, h_mem_hyp_3346, hip⟩ :=
    ConvexMeasureNs1940.convex_measure_prop_of_log_card_lem_32 (w := w) mvpoly_poly_supp_mem_lem_114 v core_arithmetic_eq_lem_15176 ρ₀ hρ hst hg hQ' diff_on_diff_exists_lem_8 hnm X A₁ h₁ P h_step_hyp_36616 E hE h_step_hyp_42726
  clear h_eq_hyp_2758 h_step_hyp_38892 hG hPa
  generalize primeZmodDef_22 (w := w) P sc.n (IsZmodEqPred18 ρ₀ g) E v = t at hpa hpr core_arithmetic_eq_lem_4152 hip ⊢
  generalize primeZmodDef_56 (w := w) P ρ₀ A₁ = ArtinGaloisNs1868 at val_fld_2332 hpa hpr h_mem_hyp_3346 hip
  have h_step_hyp_16176 : ∀ u, norm_integral_eq_of_measurable_lem ((w.core P).convexMeasureDef_4 u) = norm_integral_eq_of_measurable_lem u := fun u => by
    show dist _ 0 = dist _ 0
    rw [← (w.core P).convex_measure_eq_zero_lem_332, (w.core P).convex_measure_eq_lem_1636.dist_eq]
  have hm0 : 0 ≤ norm_integral_eq_of_measurable_lem ArtinGaloisNs1868 := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  have h_le_hyp_9706 : 0 ≤ norm_integral_eq_of_measurable_lem ((w.core P).convexMeasureDef_4 t) := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  have h_step_hyp_44272 : ConvexMeasureConeNs2 X (w.A.primeDef_126 P z) := fun g hg => by rw [← convex_measure_eq_lem_3732, h_step_hyp_45738 g hg]
  have hp : dist (absDef_484 X ((w.core P).convexMeasureDef_4 (t ⊞₂ ArtinGaloisNs1868))) ((w.core P).convexMeasureDef_4 t) ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
    rw [← convex_measure_eq_lem_6622 (w.core P) hX.1]
    exact hpr
  have hyz : dist y₁ z ≤ norm_integral_eq_of_measurable_lem ArtinGaloisNs1868 + 3 * ConvexMeasureNs1482.tendstoDef sc 3 :=
    convex_measure_le_of_sqrt_lem dist_nonneg dist_nonneg hm0 hε0 val_fld_2332 h_step_hyp_31246
  have hx : dist ((w.core P).convexMeasureDef_4 (t ⊞₂ ArtinGaloisNs1868)) (w.A.primeDef_126 P z) ≤ norm_integral_eq_of_measurable_lem ArtinGaloisNs1868 + 4 * ConvexMeasureNs1482.tendstoDef sc 3 := by
    have h1 := dist_triangle ((w.core P).convexMeasureDef_4 (t ⊞₂ ArtinGaloisNs1868)) (w.A.primeDef_126 P y₁) (w.A.primeDef_126 P z)
    have h2 : dist ((w.core P).convexMeasureDef_4 (t ⊞₂ ArtinGaloisNs1868)) (w.A.primeDef_126 P y₁) ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
      rw [dist_comm]
      exact hpa
    have h3 := (convex_measure_le_lem_2554 P y₁ z).trans hyz
    linarith only [h1, h2, h3]
  have hxn : norm_integral_eq_of_measurable_lem ((w.core P).convexMeasureDef_4 t) ^ 2 + norm_integral_eq_of_measurable_lem ArtinGaloisNs1868 ^ 2 - 2 * ConvexMeasureNs1482.tendstoDef sc 3 * norm_integral_eq_of_measurable_lem ArtinGaloisNs1868 ≤
      norm_integral_eq_of_measurable_lem ((w.core P).convexMeasureDef_4 (t ⊞₂ ArtinGaloisNs1868)) ^ 2 := by
    rw [h_step_hyp_16176, h_step_hyp_16176, convex_measure_le_lem_3988]
    linarith only [hip]
  have polynomial_rings_eq_lem_148 := ConvexMeasureNs1718.convex_measure_le_of_prime_lem_12 h_step_hyp_44272 hε0 h_matrix_eq_hyp_6 hm0 hp hx hxn
  have h_eq_hyp_322 := convex_measure_le_of_exp_lem_20 val_fld_2330 h_eq_hyp_1590 h_le_hyp_5278 hm0 h_le_hyp_9706 (hB ▸ h_mem_hyp_3346) (by rw [h_step_hyp_16176, ← hB]; exact core_arithmetic_eq_lem_4152)
  exact norm_le_lem_1052 dist_nonneg h_le_hyp_10024 (polynomial_rings_eq_lem_148.trans h_eq_hyp_322)

theorem convex_measure_prop_of_log_card_lem_26 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (core_arithmetic_eq_lem_15176 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ c : ℝ≥0) (hρ : (c : ℝ) + r + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (g α))
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (diff_on_diff_exists_lem_8 : ∀ α, Real.log (Q α) + Real.log (Q' α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    WittSubspaceNs982 (ConvexMeasureNs1988.smul c (wittSubspaceDef_20 Q' v ρ₀ (IsZmodPropPred18 ρ₀ J))) (sc.G ^ 2) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  have val_fld_5458 : (10 : ℝ) ^ 5000 ≤ sc.T := mvpoly_poly_supp_mem_lem_114.1
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by norm_num) val_fld_5458
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_step_hyp_7092
  have ha0 : 0 < a := Real.rpow_pos_of_pos val_fld_2864 _
  have h_step_hyp_25766 : a ^ 1000 = sc.T := by
    rw [h_step_hyp_7092, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have hb : sc.T ^ (1 / 100 : ℝ) = a ^ 10 := by
    rw [h_step_hyp_7092, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_le_hyp_13106 : 10 ^ 5 ≤ a := by
    by_contra hlt
    push_neg at hlt
    have h : a ^ 1000 < (10 ^ 5) ^ 1000 := pow_lt_pow_left₀ hlt ha0.le (by norm_num)
    rw [h_step_hyp_25766, ← pow_mul] at h
    exact absurd val_fld_5458 (not_le.2 h)
  have polynomial_rings_lt_lem_106 : 1 ≤ a := le_trans (by norm_num) h_le_hyp_13106
  have h_step_hyp_47444 : a ^ 1000 ≤ sc.G := by rw [h_step_hyp_25766]; exact sc.polynomial_rings_le_lem_1844
  have hc0 : (0 : ℝ) ≤ c := c.2
  have h_lt_hyp_894 : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_le_hyp_10960 : (r : ℝ) + ρ₀ ≤ a := by linarith
  obtain ⟨h_le_hyp_3060, h_exists_hyp_264⟩ := log_le_lem_788 (K := (r : ℝ) + ρ₀) h_le_hyp_13106 h_step_hyp_47444 (by positivity) hr0 (by linarith) h_le_hyp_10960
  set S₁ : ℝ := 2 * a ^ 10 * sc.G with hS₁
  have val_fld_2938 : 1 ≤ sc.G := le_trans (one_le_pow₀ polynomial_rings_lt_lem_106) h_step_hyp_47444
  have h_step_hyp_48100 : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
    calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
      _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) h_le_hyp_13106 10
  have h_le_hyp_14544 : a ^ 10 ≤ S₁ := by
    have h := mul_le_mul_of_nonneg_left val_fld_2938 (pow_nonneg ha0.le 10)
    rw [hS₁]
    nlinarith [pow_nonneg ha0.le 10]
  have hS1 : 10 ^ 9 ≤ S₁ := le_trans (by norm_num) (le_trans h_step_hyp_48100 h_le_hyp_14544)
  have val_fld_6544 : 1 ≤ S₁ := le_trans (by norm_num) hS1
  obtain ⟨ω, hω⟩ := convex_measure_le_lem_3788 ((S₁ ^ 9) ^ 140)
  have h_card_lt_hyp : ConvexMeasureStruct30 (S₁ ^ 9) S₁ (a ^ 10)⁻¹ :=
    { prop_fld_1016 := le_trans (by norm_num) (le_trans hS1 (le_self_pow₀ val_fld_6544 (by norm_num)))
      prop_fld_2148 := hS1
      prop_fld_396 := le_self_pow₀ val_fld_6544 (by norm_num)
      prop_fld_560 := pow_le_pow_right₀ val_fld_6544 (by norm_num)
      prop_fld_1112 := by
        rw [one_div]
        exact inv_anti₀ (by positivity) h_le_hyp_14544
      prop_fld_2226 := inv_le_one_of_one_le₀ (one_le_pow₀ polynomial_rings_lt_lem_106)
      coeff_nat_deg_sum_iff_lem := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ a ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    have hle : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), Real.log (Q α) ≤ a := by
      intro α _
      have h1 := diff_on_diff_exists_lem_8 α
      have h2 : 0 ≤ Real.log (Q' α : ℝ) := Real.log_natCast_nonneg _
      linarith
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), a := Finset.sum_le_sum hle
      _ = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a * a := mul_le_mul_of_nonneg_right hnm ha0.le
      _ = a ^ 2 := by ring
  have h_lt_hyp_1316 := ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1200.convex_measure_prop_of_card_lem_30 mvpoly_poly_supp_mem_lem_114 ρ₀ h_le_hyp_10960 J hnm
  rw [hb] at h_lt_hyp_1316
  have h_le_hyp_12472 : PolynomialRingsNs52.WittSubspaceNs42 (IsZmodPropPred18 ρ₀ J) (a ^ 10 * sc.G) (a ^ 10 * sc.G ^ 2) (1 / sc.T) := h_lt_hyp_1316
  have haS : a ≤ S₁ := le_trans (le_self_pow₀ polynomial_rings_lt_lem_106 (by norm_num)) h_le_hyp_14544
  have log_height_finrank_le_lem_62 := log_card_le_lem_26 (q' := Q') h_card_lt_hyp v ρ₀ (by linarith) polynomial_rings_lt_lem_106 haS hH h_le_hyp_3060 h_exists_hyp_264 h_le_hyp_12472
  have hca : (c : ℝ) ≤ a := by linarith
  have hS0 : 0 ≤ S₁ := le_trans zero_le_one val_fld_6544
  have hε0 : 0 < (a ^ 10)⁻¹ := inv_pos.2 (by positivity)
  have h_step_hyp_53286 : 1 / sc.T ≤ (a ^ 10)⁻¹ := by
    rw [← h_step_hyp_25766, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ polynomial_rings_lt_lem_106 (by norm_num))
  have h_step_hyp_40776 : 2 * ((r : ℝ) + (ρ₀ : ℝ)) + r + 3 ≤ 4 * a := by linarith
  have ho' : 1 / sc.T + (2 * ((r : ℝ) + (ρ₀ : ℝ)) + r + 3) * (a ^ 10)⁻¹ ≤ 5 * a * (a ^ 10)⁻¹ := by
    have h1 : (a ^ 10)⁻¹ ≤ a * (a ^ 10)⁻¹ := le_mul_of_one_le_left hε0.le polynomial_rings_lt_lem_106
    have h2 := mul_le_mul_of_nonneg_right h_step_hyp_40776 hε0.le
    linarith
  have h_sum_hyp_8 : (a ^ 5)⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← h_step_hyp_25766, ← Real.rpow_natCast a 1000, ← Real.rpow_mul ha0.le, ← Real.rpow_natCast a 5,
      ← Real.rpow_neg ha0.le]
    apply Real.rpow_le_rpow_of_exponent_le polynomial_rings_lt_lem_106
    norm_num
  have h5 : 5 * a ^ 2 * (a ^ 10)⁻¹ ≤ (a ^ 5)⁻¹ := by
    have e : 5 * a ^ 2 * (a ^ 10)⁻¹ = (5 / a ^ 3) * (a ^ 5)⁻¹ := by
      field_simp
    rw [e]
    have polynomial_rings_eq_lem_5864 : 5 ≤ a ^ 3 := le_trans (by linarith) (le_self_pow₀ polynomial_rings_lt_lem_106 (by norm_num))
    have hq : 5 / a ^ 3 ≤ 1 := (div_le_one (by positivity)).2 polynomial_rings_eq_lem_5864
    exact mul_le_of_le_one_left (inv_nonneg.2 (by positivity)) hq
  have h_step_hyp_13094 : 2 * a ^ 11 ≤ sc.G := by
    have e : a ^ 1000 = a ^ 11 * a ^ 989 := by ring
    have h2 : 2 ≤ a ^ 989 := le_trans (by linarith) (le_self_pow₀ polynomial_rings_lt_lem_106 (by norm_num))
    have h3 : 0 ≤ a ^ 11 := by positivity
    nlinarith
  intro X hX
  obtain ⟨y, hy, h_step_hyp_37684⟩ := log_height_finrank_le_lem_62 X hX
  refine ⟨c • y, (hy.range.smul c).mono ?_, ?_⟩
  · calc (c : ℝ) * _ ≤ (c : ℝ) * S₁ := mul_le_mul_of_nonneg_left h_le_hyp_3060 hc0
      _ ≤ a * S₁ := mul_le_mul_of_nonneg_right hca hS0
      _ = (2 * a ^ 11) * sc.G := by rw [hS₁]; ring
      _ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_right h_step_hyp_13094 (le_trans zero_le_one val_fld_2938)
      _ = sc.G ^ 2 := by ring
  · show dist (c • y) (c • (wittSubspaceDef_20 Q' v ρ₀ (IsZmodPropPred18 ρ₀ J)).Y X) ≤ ConvexMeasureNs1482.tendstoDef sc 5
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    calc (c : ℝ) * dist y _ ≤ a * (5 * a * (a ^ 10)⁻¹) :=
          mul_le_mul hca (h_step_hyp_37684.trans ho') dist_nonneg ha0.le
      _ = 5 * a ^ 2 * (a ^ 10)⁻¹ := by ring
      _ ≤ (a ^ 5)⁻¹ := h5
      _ ≤ ConvexMeasureNs1482.tendstoDef sc 5 := h_sum_hyp_8

end ArtinDedekindLSeries.CoreArithmeticNs32
