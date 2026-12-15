module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleSubset
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphStruct42
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiLogCardSum
import Proofs.TensorLiouville.TensorLiouvilleNs164TensorLiouville8
import Proofs.CombinatoricsGraph.CoreArithmeticNs692CombinatoricsGraphEq
import Proofs.CoreArithmetic.CoreArithmeticNs692CoreArithmetic192

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

private theorem combinatorics_graph_eventually_lem_34 {ι : Type} [Finite ι] {x : ι → ConvexMeasureNs406 matrixDef_658} (hx : ∀ i, (x i).Chain2) :
    ∀ᶠ I in atTop, ∀ i, CombinatoricsGraphNs406 I (x i) :=
  eventually_all.2 fun i => let ⟨J, matrix_eq_zero_lem_168⟩ := (hx i).1
    (eventually_ge_atTop J).mono fun _ hI => CombinatoricsGraphNs406.mono ⟨hx i, matrix_eq_zero_lem_168⟩ hI

variable {F : Flat} {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} (h : CombinatoricsGraphNs448 F r)
include h

theorem CombinatoricsGraphNs448.move {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (ConvexMeasureNs406 matrixDef_658)) (a : ι → Tag (ConvexMeasureNs406 matrixDef_658))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)) (hb : ∀ k, (b k).c.Chain2) (ha : ∀ i, (a i).c.Chain2)
    (hg : ConvexMeasureNs1526 g) :
    r.N (Tag.map (ConvexMeasureNs406.move g) ∘ b) (Tag.map (ConvexMeasureNs406.move g) ∘ a) m = r.N b a m := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hg
  obtain ⟨I, hI, hb, ha⟩ := ((eventually_ge_atTop J).and ((combinatorics_graph_eventually_lem_34 hb).and (combinatorics_graph_eventually_lem_34 ha))).exists
  have hg := combinatorics_graph_iff_lem_450 matrix_eq_zero_lem_168 hI
  refine NNReal.coe_injective (tendsto_nhds_unique (h I _ _ m (fun k => (hb k).move hg) fun i => (ha i).move hg)
    ((h I b a m hb ha).congr fun j => ?_))
  obtain ⟨e, he⟩ := combinatorics_graph_iff_lem_18 hg j
  refine Eq.trans ?_ (tensor_liouville_eq_of_matrix_lem_24 F e ..)
  exact le_antisymm
    ((tensor_liouville_prop_of_matrix_lem_8 (fun _ => (CoreArithmeticNs692.combinatorics_graph_eq_lem_4052 he _).2.up le_rfl) (fun _ => (CoreArithmeticNs692.combinatorics_graph_eq_lem_4052 he _).2.up le_rfl) m).combinatorics_graph_le_lem_722 F
      one_pos)
    ((tensor_liouville_prop_of_matrix_lem_8 (fun _ => (CoreArithmeticNs692.combinatorics_graph_eq_lem_4052 he _).1.up le_rfl) (fun _ => (CoreArithmeticNs692.combinatorics_graph_eq_lem_4052 he _).1.up le_rfl) m).combinatorics_graph_le_lem_722 F
      one_pos)

private theorem CombinatoricsGraphNs448.combinatorics_graph_lt_lem_6 {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) (y : ℝ≥0) (β : ℝ) :
    0 < r.mvpoly_poly_eq_lem ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ ⟨IsCombinatoricsGraphLePred62 x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.log_card_sum_le_lem I (fun _ => x) (fun _ => hx.1) hx.combinatorics_graph_le_lem_182
  have h₁ := hN (fun _ : Unit => (true, 0, 0)) (fun _ : Unit => (true, y, β)) 1
  have h₂ := hr'.matrixDef_46.col (fun _ : Unit => ⟨((0 : ℝ≥0) : ℝ) • ξ true, 0⟩) (fun _ : Unit => ⟨(y : ℝ) • ξ true, 0⟩) 1 β
  have h₃ := hr'.pair ((y : ℝ) • ξ true) (((0 : ℝ≥0) : ℝ) • ξ true)
  have h₀ : IsCombinatoricsGraphLePred62 x ((0 : ℝ≥0) : ℝ) = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := ite_eq_left le_rfl
  simp only [Function.comp_def, Tag.up, zero_add] at h₂
  rw [CoreArithmeticNs760.mvpoly_poly_eq_lem, ← h₀, h₁, h₂]
  exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_eq h₃.symm)

private theorem CombinatoricsGraphNs448.combinatorics_graph_lt_lem_756 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {I : Finset matrixDef_658} (hs : s.CoreArithmeticModelNs (CombinatoricsGraphNs406 I)) {a : ℝ} (ha : 0 ≤ a) : 0 < combinatoricsGraphDef_104 r s a := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 k
  let p : Matrix Unit ρ ℚ := .of fun _ k' => if k' = k then 1 else 0
  let q : Matrix κ Unit ℚ := .of fun i' _ => if i' = i then 1 else 0
  let v : Matrix ρ κ ℚ := s.v.map (↑)
  have e : (1 : Matrix Unit Unit ℚ) = (p * v : Matrix Unit κ ℚ) * q := by
    ext
    simp [p, q, v, Matrix.mul_apply, hi]
  refine (h.combinatorics_graph_lt_lem_6 (hs.1 i) ⟨a, ha⟩ (a * s.β i)).trans_le ?_
  rw [CoreArithmeticNs760.mvpoly_poly_eq_lem, e]
  refine NNReal.coe_le_coe.2 ((r.col _ (fun i => ⟨IsCombinatoricsGraphLePred62 (s.x i) a, a * s.β i⟩) _ _ q fun i' _ hq => ?_).trans
    (r.row _ _ _ _ p fun _ _ _ => le_rfl))
  obtain rfl : i' = i := (ite_ne_right_iff.1 hq).1
  exact le_rfl

theorem CombinatoricsGraphNs448.absDef_114 (hF : F.WittSubspaceNs908) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (I : Finset matrixDef_658) (E : Finset ℝ) (hs : s.CoreArithmeticModelNs (Local2 I E)) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun j => (coreArithmeticDef_2422 F.toLogPlacedTensorCost (absDef_260 E j L)).IsAbsExistsPred88 (absDef_114 s I E j) (absDef_148 s I E j) - L * MatrixLinearNs596 I j) polynomial_rings_prop_lem_16
      (𝓝 (L * Real.log (combinatoricsGraphDef_104 r s (1 / L)))) := by
  have hon (i) : CombinatoricsGraphNs406 I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos := h.combinatorics_graph_lt_lem_756 ⟨hon, hs.2⟩ (one_div_pos.2 hL).le
  have hE : ∀ e ∈ E, 0 < e := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP : Tendsto (fun j => (CoreArithmeticNs692.coreArithmeticDef_2124 s I j L fun i => matrix_linear_exists_lem_284 (s.x i)).ex F L) polynomial_rings_prop_lem_16 (𝓝 (combinatoricsGraphDef_104 r s (1 / L))) :=
    (h I (fun _ : ρ => ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun i => ⟨IsCombinatoricsGraphLePred62 (s.x i) (1 / L), 1 / L * s.β i⟩) _ (fun _ => combinatorics_graph_lt_lem_304 I)
      fun i => (hon i).IsCombinatoricsGraphLePred62 _).congr fun j => (CoreArithmeticNs692.core_arithmetic_eq_lem_6404 I j F hL hF fun i => (hon i).1.1).symm
  have hR : Tendsto (fun j => (∑ e ∈ E, e) * absDef_16 j) polynomial_rings_prop_lem_16 (𝓝 0) := by
    simpa using (TensorLiouvilleNs164.tendsto_eq_lem_606.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have mvpoly_poly_ideal_exists_lem_42 := hP.mul ((hR.mul_const (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
    Real.pi * Real.log (Fintype.card κ))).div_const L).rexp
  rw [zero_mul, zero_div, Real.exp_zero, mul_one] at mvpoly_poly_ideal_exists_lem_42
  have hW : Tendsto (fun j => (CoreArithmeticNs692.coreArithmeticDef_192 s I E j L).ex F L) polynomial_rings_prop_lem_16 (𝓝 (combinatoricsGraphDef_104 r s (1 / L))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP mvpoly_poly_ideal_exists_lem_42 (fun j => CoreArithmeticNs692.core_arithmetic_le_lem_4380 I j F hL fun i => (hs.1 i).2.2)
      fun j => CoreArithmeticNs692.log_exp_card_le_lem_14 I j F hL (fun i => (hon i).1.1) hE
        (mul_nonneg (sum_nonneg fun e he => (hE e he).le) (TensorLiouvilleNs164.sqrt_lt_lem_10 j).le) fun e he =>
        mul_le_mul_of_nonneg_right (single_le_sum (fun e he => (hE e he).le) he) (TensorLiouvilleNs164.sqrt_lt_lem_10 j).le
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [CoreArithmeticNs3752.exp_eq_zero_lem_12 F L fun h0 => hj.ne' (CoreArithmeticNs3752.exp_ne_zero_lem_16 F L h0), Real.log_exp, mul_div_cancel₀ _ hL.ne']
  rfl

end PlacedTensorLiouville.LiouvilleMeasureExtraction
