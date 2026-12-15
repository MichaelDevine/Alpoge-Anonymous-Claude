module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart77
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1462
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

theorem convex_measure_le_lem_802 {τ τ' h h' : ℝ} (hτ : 0 ≤ τ) (h_mem_hyp_2746 : τ ≤ τ') (hh : 0 ≤ h) (h_step_hyp_32114 : h ≤ h') :
    artinGaloisDef_72 τ h ≤ artinGaloisDef_72 τ' h' := by
  unfold artinGaloisDef_72
  apply Real.sqrt_le_sqrt
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hτ h_mem_hyp_2746 (by norm_num)
  have h2 : τ * h ≤ τ' * h' := mul_le_mul h_mem_hyp_2746 h_step_hyp_32114 hh (le_trans hτ h_mem_hyp_2746)
  linarith

theorem card_eq_of_galois_lem {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) {Y N' : ℕ} (hY : 2 ≤ Y)
    (hN : 2 ≤ N') :
    Fintype.card ((m : w.artinGaloisDef_768 Y N') → Fin (ConvexMeasureTypeclass.size (m : CombinatoricsGraphNs16))) = Y * (w.cardDef_12 Y N' * w.cardDef_12 Y N') := by
  have hd : Fintype.card w.D ≠ 0 := by
    haveI := w.ω.index_nonempty
    exact Fintype.card_ne_zero
  have hM : 2 ≤ w.cardDef_12 Y N' := by
    unfold CombinatoricsGraphNs232.cardDef_12
    have h1 : Y * N' ≤ (Y * N') ^ Fintype.card w.D := Nat.le_self_pow hd _
    have h2 : Y * N' / Y = N' := Nat.mul_div_cancel_left _ (by omega)
    calc 2 ≤ N' := hN
      _ = Y * N' / Y := h2.symm
      _ ≤ (Y * N') ^ Fintype.card w.D / Y := Nat.div_le_div_right h1
  unfold CombinatoricsGraphNs232.artinGaloisDef_768
  exact AnalyticZeroFree.card_eq_lem_316 hY hM

theorem artin_galois_le_lem_2628 {Y N' P n c₁ d r : ℕ} (hd : 1 ≤ d) (hY : 1 ≤ Y) (h_step_hyp_31808 : Y < P)
    (hr : r * P ^ (n + 1) = (c₁ * P ^ (n + 1)) ^ d) (hc : c₁ * P ^ (n + 1) ≤ Y * N') :
    P ^ (n + 1) * (P ^ n * (r * r)) ≤ Y * ((Y * N') ^ d / Y * ((Y * N') ^ d / Y)) := by
  obtain ⟨A', hA'⟩ : Y ∣ (Y * N') ^ d := Dvd.dvd.pow (dvd_mul_right Y N') (by omega)
  have log_height_le_lem_26 : (Y * N') ^ d / Y = A' := by rw [hA', Nat.mul_div_cancel_left _ (by omega)]
  rw [log_height_le_lem_26]
  have hP : 0 < P := by omega
  have key : (r * P ^ (n + 1)) ^ 2 ≤ ((Y * N') ^ d) ^ 2 := by
    rw [hr]; exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hc d) 2
  rw [hA'] at key
  apply Nat.le_of_mul_le_mul_left _ hP
  calc P * (P ^ (n + 1) * (P ^ n * (r * r))) = (r * P ^ (n + 1)) ^ 2 := by ring
    _ ≤ (Y * A') ^ 2 := key
    _ = Y * (Y * (A' * A')) := by ring
    _ ≤ P * (Y * (A' * A')) := Nat.mul_le_mul_right _ h_step_hyp_31808.le

theorem log_card_le_lem_154 {Y M : ℕ} (hY : 1 ≤ Y) (hM : 1 ≤ M) :
    Real.log ((Y * (M * M) : ℕ) : ℝ) ≤ 2 * Real.log ((Y : ℝ) * M) := by
  have hY' : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have e : (2 : ℝ) * Real.log ((Y : ℝ) * M) = Real.log (((Y : ℝ) * M) ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  rw [e]
  push_cast
  apply Real.log_le_log (by positivity)
  have h : (Y : ℝ) * (M * M) * 1 ≤ (Y : ℝ) * (M * M) * Y :=
    mul_le_mul_of_nonneg_left hY' (by positivity)
  nlinarith [h]

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1462
