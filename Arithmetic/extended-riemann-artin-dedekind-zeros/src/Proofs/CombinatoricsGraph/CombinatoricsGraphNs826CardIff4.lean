module

public import Proofs.ConvexMeasure.CoreArithmeticNs872MatrixLinearNs1402
public import Proofs.CoreArithmetic.CoreArithmeticNs3244CardLePred124
public import Proofs.CoreArithmetic.ConvexMeasureNs80CoreArithmetic1222
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure686
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3244CombinatoricsGraphLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CombinatoricsGraphNs826

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open Classical

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {q q₁ : ℕ} [NeZero q] [NeZero q₁] {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ}
  {D R o ν lo U δ δ₁ S Λ e : ℝ}

theorem card_iff_lem_4 {p : ℕ → Prop} [DecidablePred p] {r : ℕ} (hp : ∀ a b, a ≤ b → p b → p a)
    (hr : ∀ ν, r ≤ ν → ¬ p ν) (ν : ℕ) : p ν ↔ ν < ((Finset.range r).filter p).card := by
  have hex : ∃ m, ¬ p m := ⟨r, hr r le_rfl⟩
  obtain ⟨m, key, h_le_hyp_10594⟩ : ∃ m, (∀ n, p n ↔ n < m) ∧ m ≤ r := by
    refine ⟨Nat.find hex, fun n => ⟨fun hn => ?_, fun hn => not_not.mp (Nat.find_min hex hn)⟩,
      Nat.find_min' hex (hr r le_rfl)⟩
    by_contra hlt
    push_neg at hlt
    exact Nat.find_spec hex (hp _ _ hlt hn)
  have hS : (Finset.range r).filter p = Finset.range m := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, key]
    omega
  rw [hS, Finset.card_range, key]

theorem combinatorics_graph_prop_lem_318 {h₀ : ℕ} (hN : CombinatoricsGraphNs h η β r k₀) (φ : Φ) (i : Fin (r + 1)) (l : Fin (convexMeasureDef_68 β r + 1))
    (lv : Fin (2 ^ h₀)) :
    IsCoreArithmeticLePred38 h₀ (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), l), lv) =
      AbelianHeightsNs136.IsCoreArithmeticLtPred22 (fun k => IsCardLePred124 η β r h₀ (l, lv) k - i) := by
  have hl : (l : ℕ) ≤ convexMeasureDef_68 β r := Nat.lt_succ_iff.mp l.isLt
  have h_step_hyp_7150 := convex_measure_eq_lem_3762 hN hl
  rw [combinatorics_graph_le_lem_1506 hN.h_pos] at h_step_hyp_7150
  funext j k
  have key := card_iff_lem_4
    (p := fun ν => ((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * CoreArithmeticNs3006 1 η β r (l : ℕ) ν k) (r := r)
    (fun a b hab hb => le_trans hb (mul_le_mul_of_nonneg_left (h_step_hyp_7150.1 k hab) zero_le))
    (fun ν hν hp => by
      have h0 := h_step_hyp_7150.2.2.1 ν k hν
      simp only [h0, mul_zero, nonpos_iff_eq_zero] at hp
      exact (by positivity : ((lv : ℕ) : ℝ≥0) + 1 ≠ 0) hp)
    ((i : ℕ) + j)
  have hd : IsCardLePred124 η β r h₀ (l, lv) k =
      ((Finset.range r).filter fun ν => ((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * CoreArithmeticNs3006 1 η β r (l : ℕ) ν k).card := by
    unfold IsCardLePred124
    congr 1
  have e : (((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * CoreArithmeticNs3006 1 η β r (l : ℕ) ((i : ℕ) + j) k) ↔
      j < IsCardLePred124 η β r h₀ (l, lv) k - i := by
    rw [hd]
    exact key.trans (by omega)
  rw [← combinatorics_graph_le_lem_1506 hN.h_pos] at e
  simp only [IsCoreArithmeticLePred38, convexMeasureDef_854, AbelianHeightsNs136.IsCoreArithmeticLtPred22]
  exact if_congr e rfl rfl

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CombinatoricsGraphNs826
