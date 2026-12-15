module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeLogCardNe
public import Proofs.ConvexMeasure.ConeSubmoduleLe94
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1346

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

theorem log_card_ne_lem {Γ Δ : Type} [Fintype Γ] {D : towerBound → Γ} {β : towerBound → Δ} (hD : Loc D) (hβ : Loc β)
    (f : Δ → Γ) :
    H D ≤ H β + Real.binEntropy (card_abs_prod_le_lem fun o => D o ≠ f (β o)) +
      (card_abs_prod_le_lem fun o => D o ≠ f (β o)) * Real.log (Fintype.card Γ) := by
  have h1 := log_card_ne_lem_8 hD hβ f Finset.univ fun _ => Finset.mem_univ _
  have h2 : H D ≤ H (mvpoly_poly_eq_lem_28 D β) := log_card_sum_le_lem_82 (hD.mvpoly_poly_eq_lem_28 hβ) fun o o' h => congrArg Prod.fst h
  rw [Finset.card_univ] at h1
  linarith

theorem convex_measure_le_of_prime_zmod_lem_16 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1) {E E' : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E') :
    dist (w.cone_2 P n a E) (w.cone_2 P n a E') ≤ 4 * √(H fun o => E o - E' o) := by
  unfold CombinatoricsGraphNs232.cone_2
  split_ifs with h7
  · rw [(w.core P).convex_measure_eq_lem_1636.dist_eq]
    have hm := AnalyticZeroFree.Cone.convex_measure_le_of_zmod_lem_106 (w.sys P h7) ha (ϱ := 1) (fun μ _ => polynomial_rings_lt_lem_106 0 μ) hE h_exp_le_hyp_114
    simpa using hm
  · rw [dist_self]; positivity

theorem convex_measure_le_of_prime_zmod_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ConvexMeasureNs1910 n (a α)) (polynomial_rings_lt_lem_106 : ∀ α m μ, a α m μ ≤ 1)
    {E E' : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o) (h_exp_le_hyp_114 : MatrixLinearNs1134 fun o α => E' α o) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P n (a α) (E α))
        (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P n (a α) (E' α)) ≤
      4 * √(H fun o => (fun α => E α o) - fun α => E' α o) := by
  have h_ncard_lt_hyp : ∀ F : σ → towerBound → ZMod ((P : ℕ) ^ n), (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P n (a α) (F α)) =
      (w.core P).convexMeasureDef_4 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P hP) n a fun o α => F α o) := fun F => by
    unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
    simp only [CombinatoricsGraphNs232.cone_2, dif_pos hP]
    exact (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046.convex_measure_eq_lem_2378 _ _ _ _).symm
  rw [h_ncard_lt_hyp E, h_ncard_lt_hyp E', (w.core P).convex_measure_eq_lem_1636.dist_eq]
  have hm := AnalyticZeroFree.Cone.convex_measure_le_of_zmod_lem_174 (w.sys P hP) ha (ϱ := 1) (fun α μ _ => polynomial_rings_lt_lem_106 α 0 μ) hE h_exp_le_hyp_114
  simpa using hm

theorem convex_measure_le_of_log_sum_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    {X X' : towerBound → ∀ α, ZMod (Q α)} (hX : Loc X) (hX' : Loc X') {τ S : ℝ} (h_le_hyp_8702 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hpr : card_abs_prod_le_lem (fun o => X o ≠ X' o) ≤ τ) (hS : ∑ α, Real.log (Q α) ≤ S) :
    √(H fun o => if X o = X' o then none else some (X o, X' o)) ≤ 2 * artinGaloisDef_72 τ S := by
  classical
  have hβ : Loc fun o => if X o = X' o then none else some (X o, X' o) :=
    (hX.mvpoly_poly_eq_lem_28 hX').comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have h_prime_eq_hyp_6 : (card_abs_prod_le_lem fun o => (if X o = X' o then none else some (X o, X' o)) ≠ none) = card_abs_prod_le_lem fun o => X o ≠ X' o :=
    CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => by split_ifs with h <;> simp [h]
  have h_ne_zero_hyp_604 : ∀ α, (Q α : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (Q α)
  have h_card_lt_hyp_8 : ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) = ∏ α, (Q α : ℝ) := by
    simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod]
  have h_log_le_hyp_1004 : Real.log ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) = ∑ α, Real.log (Q α) := by
    rw [h_card_lt_hyp_8, Real.log_prod fun α _ => h_ne_zero_hyp_604 α]
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _) hS
  have hc1 : (1 : ℝ) ≤ ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_log_hyp_498 : Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))))) ≤ 1 + 2 * S := by
    rw [Fintype.card_option, Fintype.card_prod]
    push_cast
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hc] at h_log_le_hyp_1004 hc1 ⊢
    have hc0 : 0 < c := by linarith
    have h1 : Real.log (c * c + 1) ≤ Real.log (2 * (c * c)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by norm_num) (mul_pos hc0 hc0).ne', Real.log_mul hc0.ne' hc0.ne', h_log_le_hyp_1004] at h1
    have h2 := Real.log_two_lt_d9
    linarith
  have hF := log_card_ne_lem_2 hβ none
  rw [h_prime_eq_hyp_6] at hF
  have hp0 := CombinatoricsGraphNs104.convex_measure_le_lem_3616 fun o => X o ≠ X' o
  have hb := abs_le_lem_1040 hp0 (CombinatoricsGraphNs104.convex_measure_le_lem_142 _)
  have hr : (card_abs_prod_le_lem fun o => X o ≠ X' o) ^ ((3 : ℝ) / 4) ≤ τ ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hp0 hpr (by norm_num)
  have h_le_hyp_4022 : 0 ≤ Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))))) :=
    Real.log_natCast_nonneg _
  have hpL : (card_abs_prod_le_lem fun o => X o ≠ X' o) * Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)))))
      ≤ τ + 2 * (τ * S) :=
    calc _ ≤ τ * (1 + 2 * S) := mul_le_mul hpr h_log_hyp_498 h_le_hyp_4022 h_le_hyp_8702
      _ = τ + 2 * (τ * S) := by ring
  have h_le_hyp_12890 : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    rcases h_le_hyp_8702.eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.rpow_le_rpow_of_exponent_ge h hτ1 (by norm_num : (3 : ℝ) / 4 ≤ 1)
      rwa [Real.rpow_one] at this
  have core_arithmetic_eq_lem_1694 : artinGaloisDef_72 τ S ^ 2 = 3 * τ ^ ((3 : ℝ) / 4) + τ * S := by
    unfold artinGaloisDef_72; rw [Real.sq_sqrt (by positivity)]
  have h4 : (2 * artinGaloisDef_72 τ S) ^ 2 = 4 * artinGaloisDef_72 τ S ^ 2 := by ring
  have hle : H (fun o => if X o = X' o then none else some (X o, X' o)) ≤ (2 * artinGaloisDef_72 τ S) ^ 2 := by
    have complex_analytic_lt_lem_12 : 0 ≤ τ ^ ((3 : ℝ) / 4) := Real.rpow_nonneg h_le_hyp_8702 _
    have h_mem_hyp_1942 : 0 ≤ τ * S := mul_nonneg h_le_hyp_8702 hS0
    rw [h4, core_arithmetic_eq_lem_1694]; linarith
  calc _ ≤ √((2 * artinGaloisDef_72 τ S) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 2 * artinGaloisDef_72 τ S := Real.sqrt_sq (by unfold artinGaloisDef_72; positivity)

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1346
