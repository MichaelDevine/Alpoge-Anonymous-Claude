module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodExpPrime
import Proofs.CoreArithmetic.CoreArithmeticNs1700CoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace ConvexMeasureNs1154

theorem log_prime_sum_iff_lem {x : ℝ} (hx : 10 ^ 6 ≤ x) : x ≤ ∑ P ∈ IsPrimeLePred18 x (4 * x), Real.log P := by
  classical
  have hmem : ∀ P : Nat.Primes, P ∈ IsPrimeLePred18 x (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 ∧ x ≤ (P : ℝ) := by
    intro P
    have h1 : P ∈ primeDef_222 (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 :=
      (Finset.mem_subtype (p := Nat.Prime) (a := P)).trans Finset.mem_range
    exact (Finset.mem_filter (s := primeDef_222 (4 * x)) (p := fun P : Nat.Primes => x ≤ (P : ℝ))).trans
      (and_congr_left' h1)
  have heq : ∑ P ∈ IsPrimeLePred18 x (4 * x), Real.log P =
      ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log p := by
    refine Finset.sum_bij' (fun P _ => (P : ℕ)) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [hmem] at hP
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hP.1, P.2, hP.2⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact (hmem _).2 ⟨hp.1, hp.2.2⟩
    · intro P _
      rfl
    · intro p _
      rfl
    · intro P _
      rfl
  rw [heq]
  exact AnalyticZeroFree.CoreArithmeticNs1700.log_prime_sum_le_lem_36 hx

theorem core_arithmetic_le_lem_64 {x y : ℝ} (hy : 0 ≤ y) {P : Nat.Primes} (hP : P ∈ IsPrimeLePred18 x y) : (P : ℝ) ≤ y := by
  have h1 : P ∈ primeDef_222 y := (Finset.mem_filter.mp hP).1
  have h2 : (P : ℕ) < ⌊y⌋₊ + 1 :=
    Finset.mem_range.mp ((Finset.mem_subtype (p := Nat.Prime) (a := P)).mp h1)
  have h3 : (P : ℕ) ≤ ⌊y⌋₊ := by omega
  have h4 : ((P : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h3
  exact h4.trans (Nat.floor_le hy)

theorem log_sum_exists_of_prime_lem {Ps : Finset Nat.Primes} (f : Nat.Primes → ℝ) (X Y : ℝ)
    (hL : 0 < ∑ P ∈ Ps, Real.log P)
    (h : -X - (∑ P ∈ Ps, Real.log P) * Y ≤ ∑ P ∈ Ps, Real.log P * f P) :
    ∃ P ∈ Ps, -X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y ≤ f P := by
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  have hne' : Ps.Nonempty := by
    rcases Finset.eq_empty_or_nonempty Ps with h0 | h0
    · rw [h0, Finset.sum_empty] at hL
      exact absurd hL (lt_irrefl 0)
    · exact h0
  have hlt : ∑ P ∈ Ps, Real.log P * f P <
      ∑ P ∈ Ps, Real.log P * (-X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y) :=
    Finset.sum_lt_sum_of_nonempty hne' fun P hP =>
      mul_lt_mul_of_pos_left (coeff_ne_zero_of_val_lem P hP) (Real.log_pos (by exact_mod_cast P.2.one_lt))
  rw [← Finset.sum_mul] at hlt
  have hinv := mul_inv_cancel₀ hL.ne'
  have e : (∑ P ∈ Ps, Real.log P) * (-X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y) =
      -X - (∑ P ∈ Ps, Real.log P) * Y := by
    linear_combination (-X) * hinv
  linarith

theorem convex_measure_eq_of_prime_zmod_lem_32 (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (N : ℕ) (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (t : ℝ)
    (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ) (X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1))
    (hX : MatrixLinearNs1134 fun ω k => X k ω) (g : convexMeasureDef_312) :
    w.IsZmodPrimeEqPred P (w.zmodDef_132 N J fun k => convex_measure_eq_lem_1760 g (X k)) (w.core_arithmetic_eq_lem_2 N t Ω P A fun k => convex_measure_eq_lem_1760 g (X k)) =
      w.IsZmodPrimeEqPred P (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N t Ω P A X) := by
  have hU : ∀ k, MatrixLinearNs1134 (X k) := ((convex_measure_iff_lem_316 (E := X)).mp hX).1
  have h_eq_hyp_3608 : w.zmodDef_132 N J (fun k => convex_measure_eq_lem_1760 g (X k)) = g • w.zmodDef_132 N J X := by
    unfold CombinatoricsGraphNs232.zmodDef_132 CombinatoricsGraphNs232.IsZmodEqPred2
    rw [abs_eq_lem_178]
    refine congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext fun k => ?_)
    exact ((J k.1).eqv g (X k) (hU k)).symm
  have h_eq_hyp_1274 : w.core_arithmetic_eq_lem_2 N t Ω P A (fun k => convex_measure_eq_lem_1760 g (X k)) = g • w.core_arithmetic_eq_lem_2 N t Ω P A X := by
    unfold CombinatoricsGraphNs232.core_arithmetic_eq_lem_2
    rw [abs_eq_lem_178]
    refine congrArg (core_arithmetic_prop_lem_1546 _) (funext fun k => ?_)
    have hl : Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) :=
      Loc.comp (hU k).1 (fun v : ZMod (q k.1) => ((v.val : ZMod (P : ℕ)), v.val / Ω k.1))
    rw [smul_comm g t.toNNReal, convex_measure_eq_lem_5350 g hl]
    rfl
  have e1 := w.A.convex_measure_eq_lem_3856 P g (w.core_arithmetic_eq_lem_2 N t Ω P A X) (w.zmodDef_132 N J X) ((w.A.pl P).nu_2 (w.core_arithmetic_eq_lem_2 N t Ω P A X))
  unfold CombinatoricsGraphNs232.IsZmodPrimeEqPred
  rw [h_eq_hyp_3608, h_eq_hyp_1274, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14, e1.1, e1.2]

end ConvexMeasureNs1154

theorem log_sum_le_of_prime_lem_60 {T : ℝ} (hT : 4 * 10 ^ 6 ≤ T) (E : Finset Nat.Primes)
    (hE : (E.card : ℝ) * Real.log T ≤ T / 8) :
    T / 8 ≤ ∑ P ∈ IsPrimeLePred18 (T / 4) T \ E, Real.log P := by
  classical
  have hx : (10 : ℝ) ^ 6 ≤ T / 4 := by linarith
  have h_sum_hyp_258 := ConvexMeasureNs1154.log_prime_sum_iff_lem hx
  rw [show 4 * (T / 4) = T by ring] at h_sum_hyp_258
  have val_fld_2864 : 0 ≤ T := by linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (IsPrimeLePred18 (T / 4) T) (fun P => P ∈ E)
    fun P : Nat.Primes => Real.log P
  have core_arithmetic_prop_lem_2620 : ∑ P ∈ (IsPrimeLePred18 (T / 4) T).filter (fun P => P ∈ E), Real.log P ≤ (E.card : ℝ) * Real.log T := by
    calc ∑ P ∈ (IsPrimeLePred18 (T / 4) T).filter (fun P => P ∈ E), Real.log P
        ≤ ∑ P ∈ (IsPrimeLePred18 (T / 4) T).filter (fun P => P ∈ E), Real.log T :=
          Finset.sum_le_sum fun P hP => Real.log_le_log (by exact_mod_cast P.2.pos)
            (ConvexMeasureNs1154.core_arithmetic_le_lem_64 val_fld_2864 (Finset.mem_filter.mp hP).1)
      _ = (((IsPrimeLePred18 (T / 4) T).filter (fun P => P ∈ E)).card : ℝ) * Real.log T := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (E.card : ℝ) * Real.log T := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
          exact_mod_cast Finset.card_le_card fun P hP => (Finset.mem_filter.mp hP).2
  rw [Finset.sdiff_eq_filter]
  linarith

theorem zmod_prop_of_log_prime_lem (hH : IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (A : Finset σ) (Ps : Finset Nat.Primes),
      Ps ⊆ IsPrimeLePred18 (sc.T / 4) sc.T → sc.T / 8 ≤ ∑ P ∈ Ps, Real.log P →
    ∃ P ∈ Ps, ∀ X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1), MatrixLinearNs1134 (fun ω k => X k ω) →
      N * ∑ α ∈ A, sumIntegralDef_12 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
        w.IsZmodPrimeEqPred P (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω P A X) := by
  obtain ⟨c₂, c₀, h_step_hyp_24042⟩ := zmod_prop_of_exp_prime_lem hH
  refine ⟨max c₀ (c₂ + 3), ?_⟩
  intro c' hc' w hI sc g S z hM σ hσ h_step_hyp_17474 N a q Ω hq hF J A Ps hPs h_sum_hyp_258
  have hc0 : c₀ ≤ c' := le_trans (le_max_left _ _) hc'
  have norm_le_lem_26 : c₂ + 3 ≤ c' := le_trans (le_max_right _ _) hc'
  have hz : (100 : ℝ) ≤ z := hM.prop_fld_696
  have hS : (100 : ℝ) ≤ S := hz.trans hM.core_arithmetic_le_lem_4808
  have hS0 : 0 < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hβ : 0 < g.β := g.val_fld_5168
  have h_le_hyp_2538 : S ^ c₂ * S ^ 3 ≤ sc.T := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ hS1 norm_le_lem_26).trans hM.prop_fld_548
  have val_fld_1694 : (10 : ℝ) ^ 6 ≤ sc.T := by
    have h3 : S ^ 3 ≤ S ^ c' := pow_le_pow_right₀ hS1 (by omega)
    have h_le_hyp_11280 : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) hS 3
    have e : (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
    linarith [hM.prop_fld_548]
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have h_le_hyp_4022 : 0 < ∑ P ∈ Ps, Real.log P := by linarith
  by_cases hex : ∃ X₀ : ∀ k : σ × Fin N, towerBound → ZMod (q k.1), MatrixLinearNs1134 fun ω k => X₀ k ω
  swap
  · push_neg at hex
    obtain ⟨P, hP⟩ : Ps.Nonempty := by
      rcases Finset.eq_empty_or_nonempty Ps with h0 | h0
      · rw [h0, Finset.sum_empty] at h_le_hyp_4022
        exact absurd h_le_hyp_4022 (lt_irrefl 0)
      · exact h0
    exact ⟨P, hP, fun X hX => absurd hX (hex X)⟩
  obtain ⟨X₀, h_step_hyp_40824⟩ := hex
  have hrange : ∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T := by
    intro P hP
    have hmem := hPs hP
    have h1 : sc.T / 4 ≤ (P : ℝ) := (Finset.mem_filter.mp hmem).2
    have h2 := ConvexMeasureNs1154.core_arithmetic_le_lem_64 h_lt_hyp_1728.le hmem
    have h3 := hM.exp_le_of_log_lem_10
    constructor <;> linarith
  have hl := h_step_hyp_24042 c' hc0 w hI sc g S z hM σ N a q Ω hF J A Ps hrange X₀ h_step_hyp_40824
  obtain ⟨matrixDef_346, hMr⟩ : ∃ matrixDef_346 : ℝ, matrixDef_346 = ((Fintype.card σ * N : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hMr] at hl ⊢
  obtain ⟨P, hP, h_step_hyp_1450⟩ := ConvexMeasureNs1154.log_sum_exists_of_prime_lem (Ps := Ps)
    (fun P => w.IsZmodPrimeEqPred P (w.zmodDef_132 N J X₀) (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω P A X₀) -
      N * ∑ α ∈ A, (sumIntegralDef_12 sc.n (a α) - g.β / z ^ 2))
    (2 * matrixDef_346 * g.β * S ^ c₂) (matrixDef_346 * g.β / S ^ 3) h_le_hyp_4022 (by refine le_trans (le_of_eq ?_) hl; ring)
  refine ⟨P, hP, fun X hX => ?_⟩
  obtain ⟨gg, hgg⟩ := MatrixLinearNs1134.conj h_step_hyp_40824 hX
  have h_step_hyp_33446 : X = fun k => convex_measure_eq_lem_1760 gg (X₀ k) := by
    funext k ω
    exact (congrFun (congrFun hgg ω) k).symm
  subst h_step_hyp_33446
  rw [ConvexMeasureNs1154.convex_measure_eq_of_prime_zmod_lem_32 w N J (expDef_66 sc g) Ω P A X₀ h_step_hyp_40824 gg]
  have hu : 0 ≤ matrixDef_346 * g.β := mul_nonneg (by rw [hMr]; positivity) hβ.le
  have hA : S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ ≤ 8 / S ^ 3 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ h_le_hyp_4022 (by positivity)]
    linarith
  have h_le_hyp_4630 : 17 / S ^ 3 ≤ 1 / z ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h_step_hyp_3496 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith) hM.core_arithmetic_le_lem_4808 2
    have hS2 : 100 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg S)
    have e : S * S ^ 2 = S ^ 3 := by ring
    nlinarith [sq_nonneg z]
  have e1 := mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu)
  have e2 := mul_le_mul_of_nonneg_left h_le_hyp_4630 hu
  have hneg : 2 * matrixDef_346 * g.β * S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ + matrixDef_346 * g.β / S ^ 3 ≤ matrixDef_346 * g.β / z ^ 2 := by
    have r1 : 2 * matrixDef_346 * g.β * S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ =
        2 * (matrixDef_346 * g.β) * (S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹) := by ring
    have r2 : 2 * (matrixDef_346 * g.β) * (8 / S ^ 3) + matrixDef_346 * g.β / S ^ 3 = matrixDef_346 * g.β * (17 / S ^ 3) := by ring
    have matrix_linear_le_lem_238 : matrixDef_346 * g.β / z ^ 2 = matrixDef_346 * g.β * (1 / z ^ 2) := by ring
    rw [r1, matrix_linear_le_lem_238]
    linarith
  have hsum : (N : ℝ) * ∑ α ∈ A, (sumIntegralDef_12 sc.n (a α) - g.β / z ^ 2) =
      N * ∑ α ∈ A, sumIntegralDef_12 sc.n (a α) - N * ((A.card : ℝ) * (g.β / z ^ 2)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard : (N : ℝ) * ((A.card : ℝ) * (g.β / z ^ 2)) ≤ matrixDef_346 * g.β / z ^ 2 := by
    have hc : (A.card : ℝ) ≤ Fintype.card σ := by exact_mod_cast Finset.card_le_univ A
    have hqz : 0 ≤ g.β / z ^ 2 := div_nonneg hβ.le (sq_nonneg z)
    calc (N : ℝ) * ((A.card : ℝ) * (g.β / z ^ 2)) ≤ N * ((Fintype.card σ : ℝ) * (g.β / z ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hqz) (Nat.cast_nonneg N)
      _ = matrixDef_346 * g.β / z ^ 2 := by
          rw [hMr]
          push_cast
          ring
  have matrix_linear_eq_lem_9940 : 2 * matrixDef_346 * g.β / z ^ 2 = 2 * (matrixDef_346 * g.β / z ^ 2) := by ring
  rw [matrix_linear_eq_lem_9940]
  linarith

end ArtinDedekindLSeries
