module

public import Proofs.Measure.MeasurePolyZmodLt
public import Proofs.Measure.MeasurePolyRingHom
import Proofs.Polynomial.PolyZmodPrime

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256

section R
variable {p : ℕ} [Fact p.Prime]
theorem zmod_eq_lem_30 (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < aux_sym_2569 (fun _ => a) (aux_sym_1150 p) f g) :
    polyCoeffEvalDef_11 f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨ polyCoeffEvalDef_11 f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) :=
  AuxNs1091.zmod_eq_lem_202 hp ha h hpos
variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)
theorem card_lt_lem_24 (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) :
    (aux_sym_10664 N ω : ℝ) = N.card * ω - 2 ∧ (0 < aux_sym_10664 N ω → aux_decl_26 N ω = id) := by
  have hd := AuxNs1091.card_eq_lem_71 N ω h₁ h₂
  refine ⟨hd, fun h => (AuxNs1091.card_eq_lem_127 N ω ?_).2⟩
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  rw [min_eq_left (by linarith), ← hd]
  exact h
theorem lt_of_card_lem_3 (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) :
    (aux_sym_10664 N ω : ℝ) = 4 - 3 * ω ∧ (0 < aux_sym_10664 N ω → aux_decl_26 N ω = id) := by
  have hd := AuxNs1091.eq_of_card_lem_17 N ω h3 h₁ h₂
  refine ⟨hd, fun h => (AuxNs1091.card_eq_lem_127 N ω ?_).2⟩
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h' : (0 : ℝ) < aux_sym_10664 N ω := h
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith
theorem le_of_card_lem_6 (h3 : N.card = 3) (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) :
    5 * aux_sym_10664 N ω ≤ 3 * ω := by
  have := AuxNs1091.le_of_card_lem_28 N ω h3 h
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith
theorem aux_sym_3507 (hp : 7 ≤ p) (h : 0 < aux_sym_10664 (aux_sym_1150 p) ω) :
    aux_decl_26 (aux_sym_1150 p) ω ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      aux_decl_26 (aux_sym_1150 p) ω ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  obtain ⟨a, f, g, ha, hfg, hpos, aux_sym_1515⟩ := AuxNs1091.zmod_lt_lem_10 (aux_sym_1150 p) ω h
  exact aux_sym_1515 ▸ zmod_eq_lem_30 hp ha hfg hpos
end R

end aux_sym_4249.aux_sym_1256
