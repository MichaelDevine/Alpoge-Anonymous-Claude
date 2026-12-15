module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CutOutInWeightLogExpLe
public import Proofs.ConvexMeasure.ConvexMeasureNs576LogExpLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.ConvexMeasureNs1488

theorem convex_measure_eq_zero_lem_522 {r : ℕ} {η : ℝ} {k₀ : ℤ} (hr : 1 ≤ r) {ω : AbelianHeightsNs136} {i : ℕ}
    (hle : ∀ j k, ω j k ≤ CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k) : (∀ j k, ω j k ≤ 1) ∧ ∀ j k, r ≤ j → ω j k = 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun j k => ?_, fun j k hj => ?_⟩
  · refine (hle j k).trans ?_
    unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  · refine le_antisymm ((hle j k).trans (le_of_eq ?_)) (by positivity)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr0]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have h_le_hyp_10940 : ¬ j < r := by omega
    unfold CoreArithmeticNs130.primePrimeDef_36 CoreArithmeticNs130.artinGaloisDef_26
    split_ifs <;> simp_all

theorem convex_measure_eq_zero_lem_1110 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {T : AbelianHeightsNs136}
    (hT : ∀ j k, ¬ CoreArithmeticNs130.IsExpLePred24 η k → T j k = 0) {μ : ℝ} (hμ : μ < 6 / 5 * h) (j : ℕ) :
    T.convex_measure_eq_lem_2594 h η j μ = 0 := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs with h0
  · apply hT
    intro hB
    have hk : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) < Real.log (μ / h) / η := by
      push_cast
      linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η < Real.log (μ / h) := (lt_div_iff₀ hη).mp hk
    have h2 : Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η) < μ / h := by
      calc Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η) < Real.exp (Real.log (μ / h)) :=
            Real.exp_lt_exp.mpr h1
        _ = μ / h := Real.exp_log (div_pos h0 hh)
    have h3 : μ / h < 6 / 5 := by
      rw [div_lt_iff₀ hh]
      linarith
    linarith [hB.1]
  · rfl

theorem convex_measure_prop_lem_1520 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    (∀ α j k, (h_step_hyp_58240 α j k : ℝ) ≤ r * ((h_step_hyp_58240 α j k : ℝ) - h_step_hyp_58240 α (j + 1) k)) →
    (∀ α j k, h_step_hyp_58240 α j k ≤ CoreArithmeticNs130.primePrimeDef_36 r η k₀ α.2 j k) → (∀ α j k, ¬ CoreArithmeticNs130.IsExpLePred24 η k → h_step_hyp_58240 α j k = 0) →
    ∀ P ∈ sc.ω.S, ∀ α : Φ × Fin (r + 1), ∃ L : ConvexMeasureStruct52 (P : ℕ) sc.n, (L.a : ℝ) = convexMeasureDef_756 h ∧
      L.b = (h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η ∧ L.c = AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => (r : ℝ≥0) * h_step_hyp_58240 α j k) h η ∧
      ∀ j μ, μ ∉ IsAbsLePred30 (L.a : ℝ) → L.b j μ = 0 ∧ L.c j μ = 0 := by
  obtain ⟨c, hc⟩ := log_exp_le_lem_18
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc h_step_hyp_58240 hN hR hst hle hb P hP α
  obtain ⟨h_eq_hyp_6882, h_le_hyp_8598⟩ := convex_measure_eq_zero_lem_522 hN.prop_fld_2116 (hle α)
  obtain ⟨_, hp2, h2, h_step_hyp_47430, -⟩ := hc hN hR P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hh := hN.h_pos
  have hη := hN.val_fld_6058
  have core_arithmetic_exists_lem_758 : (k₀ : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hN.prop_fld_1722) hη.le
  have matrix_linear_eq_lem_5150 : h * Real.exp (k₀ * η) ≤ h := mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr core_arithmetic_exists_lem_758)
  obtain ⟨L, ha, -, -, hbL, prop_fld_2202⟩ := convex_measure_eq_of_prime_lem_64 hN (p := (P : ℕ)) (n := sc.n) (lo := 2) le_rfl hp2 hR.r_le
    (by linarith) (fun μ h1 h3 => h_step_hyp_47430 μ (by linarith) (by linarith)) (hst α) h_eq_hyp_6882 h_le_hyp_8598 (hb α)
  refine ⟨L, ha, hbL, prop_fld_2202, fun j μ hμ => ?_⟩
  have hμ' : μ < 6 / 5 * h := by
    simp only [IsAbsLePred30, Set.mem_setOf_eq, not_le] at hμ
    rw [ha] at hμ
    unfold convexMeasureDef_756 at hμ
    norm_num at hμ
    linarith
  refine ⟨?_, ?_⟩
  · rw [hbL]
    exact convex_measure_eq_zero_lem_1110 hh hη (hb α) hμ' j
  · rw [prop_fld_2202]
    exact convex_measure_eq_zero_lem_1110 hh hη (fun j k hk => by simp [hb α j k hk]) hμ' j

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576
