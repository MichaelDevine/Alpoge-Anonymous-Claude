module

public import Proofs.Measure.MeasurePolyZmodDefs2
public import Proofs.Measure.MeasurePolyMatrixDefs8
import Proofs.Metric.ZmodPrimeDistEq10
import Proofs.Finset.FinsetSum34

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 Matrix
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem AuxNs1729.aux_sym_2126 {L : OnePoint K → aux_sym_6424 M} (hL : AuxNs1729 p L) (ha : auxDef_6940 p L) (j : ℕ)
    (G : AuxStruct56 M)
    (hG : ∀ i : ℤ, G.aux_decl_218 i = (L (0 : K)).step (i / p ^ j) ∧
      G.aux_sym_117 i = (L OnePoint.infty).step (-(i / p ^ j)))
    (n : ℕ) (β : ℝ) :
    ((L (1 : K)).step β).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 K (-1) (-1) n)) ≤
      (L (1 : K)).step (β - n / p ^ j) := by
  have h0 := AuxNs1007.aux_sym_3539 (K := K) p
  have a0 : ∀ a, (L (0 : K)).aux_decl_3 {a} = 0 := fun a => by rw [← h0]; exact ha _ a
  have o := hL.aux_sym_2786 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  rw [h0, AuxNs1007.aux_sym_2753] at o
  let S : AuxNs1007.AuxNs2746 M := ⟨L (0 : K), L OnePoint.infty, L (1 : K), G, 1 / p ^ j,
    fun a => o.aux_lem_330 (a0 a), fun i => by rw [(hG i).1, mul_one_div],
    fun i => by rw [(hG i).2, mul_one_div]⟩
  rw [← mul_one_div]
  exact S.aux_sym_2126 p rfl a0 (v := (1, 1)) (by simp) (AuxNs1007.dist_le_lem_139 p hL) n β
omit [IsAlgClosed K] [Algebra (ZMod p) K] [CharP K p] in
theorem aux_le_lem_6345 (G : AuxStruct56 M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 K 1 1 n)) ≤ P (j - n) :=
  ⟨AuxNs1007.aux_lem_18412 G anti h, AuxNs1007.aux_lem_3028 G h⟩
end aux_sym_4249.aux_sym_1256
