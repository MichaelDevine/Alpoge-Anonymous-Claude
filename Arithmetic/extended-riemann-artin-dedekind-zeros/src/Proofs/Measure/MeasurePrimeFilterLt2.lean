module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasurableMeasureSubmodule5
public import Proofs.Measure.MeasurePrimeFilter18
public import Proofs.Measure.MeasurePrimeFilterLt
public import Proofs.Measure.MeasurePrimeFilter19

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {N : AuxNs5727 M}

theorem nnreal_lt_lem_4 (aux_sym_6054 : ∀ a, N.up.aux_decl_3 {a} = 0) {y : M.F} {A : ℝ}
    (htop : ∀ a, a < -A → y.step a = ⊤) (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ}
    (hfp : ∀ D, D₀ ≤ D → N.aux_sym_122 p D c y) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : ℕ) (t : (aux_sym_7932 p)ˣ), (t : aux_sym_7932 p) ^ p ^ D ≠ 1 →
      aux_sym_4249.AuxNs4096.aux_sym_7087 (auxDef_13127 N (C⁻¹ • y) ((t : aux_sym_7932 p) ^ p ^ D : aux_sym_7932 p)) (auxDef_4375 (N.tor p D t)⁻¹ • C⁻¹ • y)
        (3 / (p : ℝ) ^ D) := by
  obtain ⟨C, hC, hs⟩ := MeasurePrimeNs8.nnreal_lt_lem_6 htop hbot hfp
  exact ⟨C, hC, fun D t ht => MeasurePrimeNs5.aux_lem_7669 aux_sym_6054 hs D t ht⟩

end aux_sym_10207.AuxNs829
