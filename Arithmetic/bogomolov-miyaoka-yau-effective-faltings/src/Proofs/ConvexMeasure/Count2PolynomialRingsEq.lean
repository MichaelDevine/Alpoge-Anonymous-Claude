import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs1938

theorem polynomial_rings_eq_lem_830 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X (n + 1)) (a : Space2 (n + 1))
    (z : Space2 n) :
    (U.slice a).abs_le_lem_6 z = U.abs_le_lem_6 (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) := by
  ext x
  simp only [MatrixLinearNs626.abs_le_lem_6, MatrixLinearNs626.slice, mem_inter_iff, mem_ofPred_eq, mem_preimage,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, h0⟩, rfl⟩
    refine ⟨hx, ?_⟩
    simp only [Fin.tail]
    rw [← h0]
    exact (Fin.cons_self_tail (U.p x)).symm
  · rintro ⟨hx, hp⟩
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · rw [hp]; simp
    · rw [hp]; exact Fin.tail_cons _ _

theorem sum_eq_lem_1708 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X (n + 1)) (a : Space2 (n + 1))
    (g : X → ℝ≥0∞) (z : Space2 n) :
    ∑' x : (U.slice a).abs_le_lem_6 z, g x * ENNReal.ofReal (1 + matrixNormSumDef ((U.slice a).p x)) =
      (∑' x : U.abs_le_lem_6 (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z), g x) *
        ENNReal.ofReal (1 + matrixNormSumDef z) := by
  have h1 : ∑' x : (U.slice a).abs_le_lem_6 z, g x * ENNReal.ofReal (1 + matrixNormSumDef ((U.slice a).p x)) =
      ∑' x : (U.slice a).abs_le_lem_6 z, g x * ENNReal.ofReal (1 + matrixNormSumDef z) := by
    refine tsum_congr fun x => ?_
    have hx : (U.slice a).p x = z := x.2.2
    rw [hx]
  rw [h1, polynomial_rings_eq_lem_830, ENNReal.tsum_mul_right]

end ConvexMeasureNs1938

theorem ConvexMeasureNs1938 : IsMatrixLinearEqPred1030 := by
  intro hL hC n X _ U g hU hg hm
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hmeas⟩ := (hL.mass (n + 1) X U hU).1.2.2.2
  have hgm : Measurable (U.Ω.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.1 hg).measurable
  have hG : Measurable fun ξ => ∑' x : U.abs_le_lem_6 ξ, g x := (hmeas g hgm).1
  filter_upwards [hC n (fun ξ => ∑' x : U.abs_le_lem_6 ξ, g x) hG hm] with a ha
  show ∫⁻ z, ∑' x : (U.slice a).abs_le_lem_6 z,
    g x * ENNReal.ofReal (1 + matrixNormSumDef ((U.slice a).p x)) < ⊤
  exact lt_of_eq_of_lt (lintegral_congr fun z => ConvexMeasureNs1938.sum_eq_lem_1708 U a g z) ha

end Arithmetic2.MilnorWood.Count2
