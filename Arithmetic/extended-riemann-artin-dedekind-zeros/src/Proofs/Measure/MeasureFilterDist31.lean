module

public import Proofs.Measure.MeasureIntegrableIntegralEqZero9
import Proofs.Measure.MeasureTendstoEventually20
import Proofs.Measure.MeasureIntegrableIntegralEq56

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxNs423
variable {L : Type*} [Lattice L] [AuxNs3889 L]
theorem aux_lem_152 : AuxNs355 (AuxNs423 L) := by
  refine { toCompleteSpace := AuxNs5654.aux_lem_25329, fld_1023 := fun F G => ?_ }
  obtain ⟨M, -, hM⟩ := AuxNs5654.dist_le_lem_226 F G (τ := 1 / 2) (by norm_num)
  exact ⟨M, fun H => by have := hM H; linarith⟩
instance : AuxNs355 (AuxNs423 L) := aux_lem_152

private theorem eq_of_dist_lem_6 {F G M : AuxNs423 L} {τ : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hM : ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2
      - τ * (1 - τ) * dist F G ^ 2) : M = AuxNs355.aux_sym_3431 F G τ := by
  have h1 := hM F
  have h2 := hM G
  simp only [dist_self] at h1 h2
  rw [dist_comm G F] at h2
  have d0 := dist_nonneg (x := F) (y := G)
  apply AuxNs355.eq_of_dist_lem_12 hτ
  · refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg hτ.1 d0) two_ne_zero).1 ?_
    linarith
  · rw [dist_comm]
    refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (by linarith [hτ.2]) d0)
      two_ne_zero).1 ?_
    linarith

theorem aux_lem_23712 (F G : AuxNs423 L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => AuxNs3889.shift (τ * s) F.pt ⊓ AuxNs3889.shift (-(1 - τ) * s) G.pt)
    (AuxNs355.aux_sym_3431 F G τ).pt := by
  obtain ⟨M, hl, hM⟩ := AuxNs5654.dist_le_lem_226 F G h
  rwa [← eq_of_dist_lem_6 h hM]
theorem aux_eq_lem_7448 (F G : AuxNs423 L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (AuxNs355.aux_sym_3431 F G τ).aux_sym_10069 = (1 - τ) * F.aux_sym_10069 + τ * G.aux_sym_10069 := by
  set M := AuxNs355.aux_sym_3431 F G τ
  have hF : dist M F = τ * dist F G := by rw [dist_comm]; exact AuxNs355.dist_eq_lem_81 F G h
  have hG : dist M G = (1 - τ) * dist F G := AuxNs355.dist_eq_lem_7 F G h
  have key : ∀ s : ℝ, 0 ≤ 2 * s * (M.aux_sym_10069 - ((1 - τ) * F.aux_sym_10069 + τ * G.aux_sym_10069)) := fun s => by
    have c := AuxNs355.dist_le_lem_306 F G (M.shift s) h
    rw [dist_eq_lem_37, dist_eq_lem_37, dist_eq_lem_37, dist_self, hF, hG] at c
    nlinarith
  have a := key 1
  have b := key (-1)
  linarith
theorem aux_lem_15692 {c : ℝ} (ne : ∃ F : AuxNs423 L, F.aux_sym_10069 = c) :
    AuxNs355.AuxNs2133 {F : AuxNs423 L | F.aux_sym_10069 = c} := by
  refine ⟨isClosed_eq continuous_lem_89 continuous_const, ?_, ne⟩
  intro F hF G hG t ht
  simp only [Set.mem_ofPred_eq] at hF hG ⊢
  rw [aux_eq_lem_7448 F G ht, hF, hG]
  ring
end AuxNs423

end aux_sym_4249
