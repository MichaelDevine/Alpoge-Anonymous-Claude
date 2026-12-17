module

public import Proofs.Measure.MeasureIntegrableIntegralEqZero5
import Proofs.Measure.MeasureTendstoEventually13
import Proofs.Measure.MeasureIntegrableIntegralEq9

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxNs423
variable {L : Type*} [Lattice L] [AuxNs3889 L]
theorem aux_lem_152 : AuxNs355 (AuxNs423 L) where
  toCompleteSpace := AuxNs5654.aux_lem_25329
  fld_1023 F G := by
    obtain ⟨M, -, cn⟩ := AuxNs5654.dist_le_lem_226 F G (τ := 1 / 2) ⟨by norm_num, by norm_num⟩
    exact ⟨M, fun H => by linarith [cn H]⟩
instance : AuxNs355 (AuxNs423 L) := aux_lem_152
theorem aux_lem_23712 (F G : AuxNs423 L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => AuxNs3889.shift (τ * s) F.pt ⊓ AuxNs3889.shift (-(1 - τ) * s) G.pt)
    (AuxNs355.aux_sym_3431 F G τ).pt := by
  obtain ⟨M, lub, cn⟩ := AuxNs5654.dist_le_lem_226 F G h
  have h₁ := cn F
  have h₂ := cn G
  rw [dist_self] at h₁ h₂
  rw [dist_comm G M, dist_comm G F] at h₂
  rwa [← AuxNs355.eq_of_dist_lem_12 h (p := M) (le_of_sq_le_sq (by linarith) (mul_nonneg h.1 dist_nonneg))
    (le_of_sq_le_sq (by linarith) (mul_nonneg (sub_nonneg.2 h.2) dist_nonneg))]
theorem aux_eq_lem_7448 (F G : AuxNs423 L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (AuxNs355.aux_sym_3431 F G τ).aux_sym_10069 = (1 - τ) * F.aux_sym_10069 + τ * G.aux_sym_10069 := by
  by_contra ne
  set M := AuxNs355.aux_sym_3431 F G τ
  set e := (1 - τ) * F.aux_sym_10069 + τ * G.aux_sym_10069 - M.aux_sym_10069 with he
  have e₀ : e ≠ 0 := sub_ne_zero.2 (Ne.symm ne)
  have bound : ∀ s, 2 * (s * e) ≤ τ ^ 2 * dist F G ^ 2 := fun s => by
    have cn := AuxNs355.dist_le_lem_306 F G (F.shift s) h
    rw [dist_eq_lem_37, dist_eq_lem_37, dist_eq_lem_37, dist_self] at cn
    rw [he]
    linarith [sq_nonneg (dist F M)]
  have := bound ((τ ^ 2 * dist F G ^ 2 + 1) / e)
  rw [div_mul_cancel₀ _ e₀] at this
  linarith [mul_nonneg (sq_nonneg τ) (sq_nonneg (dist F G))]
theorem aux_lem_15692 {c : ℝ} (ne : ∃ F : AuxNs423 L, F.aux_sym_10069 = c) : AuxNs355.AuxNs2133 {F : AuxNs423 L | F.aux_sym_10069 = c} where
  closed := isClosed_eq continuous_lem_89 continuous_const
  convex F hF G hG τ h := by
    rw [Set.mem_ofPred_eq] at hF hG ⊢
    rw [aux_eq_lem_7448 F G h, hF, hG]; ring
  ne := ne
end AuxNs423

end aux_sym_4249
