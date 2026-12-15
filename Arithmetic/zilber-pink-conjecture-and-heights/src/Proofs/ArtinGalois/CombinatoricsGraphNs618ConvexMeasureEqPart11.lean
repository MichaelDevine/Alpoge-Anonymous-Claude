module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem CombinatoricsGraphNs232.convex_measure_eq_zero_lem_772 {ι : Type} (s : Finset ι) (u : ι → w.W.M.F)
    (h : ∀ i ∈ s, (u i).integrable_integral_eq_of_tendsto_lem = 0) : (core_arithmetic_prop_lem_1546 s u).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold core_arithmetic_prop_lem_1546
  have h' : ∀ i ∈ s.toList, (u i).integrable_integral_eq_of_tendsto_lem = 0 := fun i hi => h i (Finset.mem_toList.mp hi)
  generalize s.toList = l at h'
  induction l with
  | nil => exact FilteredRingGrading.convex_measure_eq_zero_lem_854
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, h' i (by simp), ih fun j hj => h' j (by simp [hj]), add_zero]

theorem CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_46 {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [DecidableEq ι]
    (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, ConvexMeasureNs1910 n (a α))
    (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun ω α => E α ω) (s : Finset ι) (e : ι → σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) :
    core_arithmetic_prop_lem_1546 s (fun i => w.combinatoricsGraphDef_32.cone_2 P n (a (e i)) (E (e i))) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => w.combinatoricsGraphDef_32.cone_2 P n (a α) (E α) := by
  exact w.combinatoricsGraphDef_32.convex_measure_eq_of_prime_zmod_lem_46 P n a ha E hE s e he ha0

theorem convex_measure_lt_lem_108 (sc : CoreArithmeticNs3364) (hc : w.artinGaloisDef_1328 ≤ sc.T) :
    (Fintype.card w.D : ℝ) *
        (sc.G + sc.G + w.artinGaloisDef_1328 * (sc.G + sc.e / 2) * (2 * (sc.G + sc.e / 2) / (sc.e / 4))) /
        (18 * sc.e ^ 2 / (sc.G + sc.e / 2) * sc.ω.Λ) < 4 / 5 := by
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have he := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / 100 := sc.tot_deg_le_lem_36.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hΛ := sc.prop_fld_1558
  have hd : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  set G := sc.G
  set e := sc.e
  set Λ := sc.ω.Λ
  set d : ℝ := (Fintype.card w.D : ℝ)
  set c := w.artinGaloisDef_1328
  have hG : 100 ≤ G := hT.trans h_step_hyp_47444
  have polyCoeffSumDef_2 : c ≤ G := hc.trans h_step_hyp_47444
  have h_le_hyp_6002 : d ≤ G := hd.trans polyCoeffSumDef_2
  have hc0 : 0 ≤ c := core_arithmetic_exists_lem_828.trans hd
  have hS : 0 < G + e / 2 := by linarith
  have hS2 : G + e / 2 ≤ 2 * G := by linarith
  have h_le_hyp_12298 : G ^ 20 ≤ e ^ 3 * Λ := by
    have h1 : G ^ 20 = e ^ 20 * (G / e) ^ 20 := by field_simp
    have h2 : e ^ 20 ≤ e ^ 3 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    have h_le_hyp_6862 : 0 ≤ Λ := le_trans (by positivity) hΛ
    calc G ^ 20 = e ^ 20 * (G / e) ^ 20 := h1
      _ ≤ e ^ 3 * Λ := mul_le_mul h2 hΛ (by positivity) (by positivity)
  have hden : 0 < 18 * e ^ 2 / (G + e / 2) * Λ := by
    have : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    positivity
  rw [div_lt_iff₀ hden]
  have h_dvd_hyp_98 : 2 * (G + e / 2) / (e / 4) = 8 * (G + e / 2) / e := by field_simp; ring
  rw [h_dvd_hyp_98]
  have hX2 : (G + e / 2) ^ 2 ≤ 4 * G ^ 2 := by nlinarith
  have hinner : G + G + c * (G + e / 2) * (8 * (G + e / 2) / e) ≤ 34 * G ^ 3 / e := by
    rw [show c * (G + e / 2) * (8 * (G + e / 2) / e) = 8 * c * (G + e / 2) ^ 2 / e by ring]
    have h1 : 8 * c * (G + e / 2) ^ 2 ≤ 32 * G ^ 3 := by
      have : 8 * c * (G + e / 2) ^ 2 ≤ 8 * G * (4 * G ^ 2) :=
        mul_le_mul (by linarith) hX2 (by positivity) (by positivity)
      nlinarith
    have h2 : (G + G) * e ≤ 2 * G ^ 3 := by nlinarith
    rw [le_div_iff₀ he, add_mul, div_mul_cancel₀ _ he.ne']
    linarith
  have hnum : d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2) ≤ 68 * G ^ 5 / e := by
    have h_eq_zero_hyp_18 : 0 ≤ G + G + c * (G + e / 2) * (8 * (G + e / 2) / e) := by positivity
    calc d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2)
        ≤ G * (34 * G ^ 3 / e) * (2 * G) :=
          mul_le_mul (mul_le_mul h_le_hyp_6002 hinner h_eq_zero_hyp_18 (by linarith)) hS2 hS.le (by positivity)
      _ = 68 * G ^ 5 / e := by ring
  have hrhs : 68 * G ^ 5 / e < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) := by
    rw [show 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) = 72 / 5 * e ^ 2 * Λ by field_simp; ring]
    rw [div_lt_iff₀ he]
    have h5 : 0 < G ^ 5 := by positivity
    have h_le_hyp_5254 : (100 : ℝ) ≤ G ^ 15 := by
      calc (100 : ℝ) ≤ G := hG
        _ ≤ G ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    have : 68 * G ^ 5 < 72 / 5 * G ^ 20 := by
      have : G ^ 20 = G ^ 5 * G ^ 15 := by ring
      rw [this]; nlinarith
    nlinarith
  calc d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e))
      = d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2) / (G + e / 2) := by
        field_simp
    _ < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) := by
        rw [div_lt_iff₀ hS]; linarith

end AnalyticZeroFree.Field.Quantitative
