module

public import Proofs.ConvexMeasure.ConvexMeasureNs140ConvexMeasureLe
import Proofs.CoreArithmetic.PlacedTensorLiouvilleModelCoreArithmetic804

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs140
open ConvexMeasureNs406

variable {ρ κ ρ' κ' : Type}

def combinatoricsGraphDef_666 (k : ℕ) (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) : WittSubspaceNs1120 matrixDef_658 ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩

theorem combinatorics_graph_prop_lem_994 [DecidableEq ρ] {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} (h : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2) (k : ℕ) :
    (combinatoricsGraphDef_666 k s).CoreArithmeticModelNs ConvexMeasureNs406.Chain2 :=
  ⟨fun i => convex_measure_eq_lem_2280 (h.1 i) k, h.2⟩

theorem combinatorics_graph_eq_of_matrix_lem_118 (k : ℕ) (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) (u : Matrix ρ κ' ℤ) (s' : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ' κ') :
    combinatoricsGraphDef_666 k (s.core_arithmetic_prop_of_matrix_lem u s') = (combinatoricsGraphDef_666 k s).core_arithmetic_prop_of_matrix_lem u (combinatoricsGraphDef_666 k s') := by
  simp only [WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, combinatoricsGraphDef_666, WittSubspaceNs1120.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : ConvexMeasureNs2058 matrixDef_658}
  {f : MatrixStruct66 matrixDef_658} {f' : MatrixStruct66 CombinatoricsGraphNs16}

theorem sum_le_of_matrix_lem_40 (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) f) {v : Matrix ρ κ ℤ} (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v)
    {x x' : κ → ConvexMeasureNs406 matrixDef_658} (hx : ∀ i, (x i).Chain2) (hx' : ∀ i, (x' i).Chain2) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have det_eq_lem_278 : ∀ {x x' : κ → ConvexMeasureNs406 matrixDef_658}, (∀ i, (x i).Chain2) → (∀ i, (x' i).Chain2) →
      f ⟨v, x, β⟩ - f ⟨v, x', β⟩ ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := fun hx hx' =>
    (hf.combinatorics_graph_le_lem_32 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 ⟨v, _, β⟩ _ ⟨hx, core_arithmetic_eq_lem_15176⟩ hx').trans (Finset.sum_le_sum fun i _ =>
      m.rep.core_arithmetic_le_lem_5320 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 (hx i) (hx' i))
  exact abs_sub_le_iff.2 ⟨det_eq_lem_278 hx hx', by simpa only [dist_comm] using det_eq_lem_278 hx' hx⟩

structure CombinatoricsGraphNs146 (f : MatrixStruct66 matrixDef_658) (f' : MatrixStruct66 CombinatoricsGraphNs16) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ), s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2 →
    Tendsto (fun k => f (combinatoricsGraphDef_666 k s)) atTop (𝓝 (f' s))

def combinatoricsGraphDef_52 (f : MatrixStruct66 matrixDef_658) : MatrixStruct66 CombinatoricsGraphNs16 := fun s => limUnder atTop fun k => f (combinatoricsGraphDef_666 k s)

theorem combinatorics_graph_prop_lem_694 (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) f) : CombinatoricsGraphNs146 f (combinatoricsGraphDef_52 f) where
  tendsto s hs := by
    refine CauchySeq.tendsto_limUnder (cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun p => sum_le_of_matrix_lem_40 hf hs.2 (combinatorics_graph_prop_lem_994 hs p.1).1 (combinatorics_graph_prop_lem_994 hs p.2).1 s.β) ?_))
    simpa [combinatoricsGraphDef_666] using tendsto_finsetSum Finset.univ fun i _ =>
      cauchySeq_iff_tendsto_dist_atTop_0.1 (m.convex_measure_eq_lem_3622 (hs.1 i))

theorem combinatorics_graph_prop_lem_696 (m : ConvexMeasureNs2058 matrixDef_658) : CombinatoricsGraphNs146 (convexMeasureDef_412 m.F) (convexMeasureDef_412 (tendstoDef_16 m)) where
  tendsto s hs := by
    simp only [convex_measure_eq_lem_5310]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => abs_sum_le_lem_64 m.mass hs.2 _ _ s.β) ?_)
    simpa [combinatoricsGraphDef_666] using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_iff_dist_tendsto_zero.1 (tendsto_eq_lem_184 m (hs.1 i))

namespace CombinatoricsGraphNs146
variable (lim : CombinatoricsGraphNs146 f f')
include lim

theorem eq {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} {s' : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ' κ'} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2) (hs' : s'.CoreArithmeticModelNs ConvexMeasureNs406.Chain2)
    (h : ∀ k, f (combinatoricsGraphDef_666 k s) = f (combinatoricsGraphDef_666 k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} {s' : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ' κ'} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2) (hs' : s'.CoreArithmeticModelNs ConvexMeasureNs406.Chain2)
    (h : ∀ k, f (combinatoricsGraphDef_666 k s) ≤ f (combinatoricsGraphDef_666 k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem move (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) f) (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16))
    (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2) (hg : ConvexMeasureNs1526 g) : f' (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)) = f' s := by
  obtain ⟨h, core_arithmetic_eq_lem_22754, approx⟩ := convex_measure_eq_lem_452 m hs.1 hg
  have valid : (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)).CoreArithmeticModelNs ConvexMeasureNs406.Chain2 := ⟨fun i => (approx i).chain, hs.2⟩
  refine tendsto_nhds_unique (((lim.tendsto _ valid).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun k => sum_le_of_matrix_lem_40 hf hs.2 (combinatorics_graph_prop_lem_994 valid k).1
      (fun i => convex_measure_eq_lem_2768.move (convex_measure_eq_lem_2280 (hs.1 i) k) (core_arithmetic_eq_lem_22754 k)) s.β) ?_)).congr
    fun k => hf.witt_subspace_eq_of_mvpoly_poly_lem_350.move _ (h k) (combinatorics_graph_prop_lem_994 hs k) (core_arithmetic_eq_lem_22754 k)) (lim.tendsto s hs)
  simpa [combinatoricsGraphDef_666, WittSubspaceNs1120.convexMeasureDef_724] using tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_eq_lem_184 m (approx i).chain).dist (approx i).tendsto

theorem witt_subspace_eq_of_mvpoly_poly_lem_350 (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) f) : CoreArithmeticNs134 ConvexMeasureNs406.Chain2 f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (hs.core_arithmetic_prop_lem_8 hs')).congr fun k => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [WittSubspaceNs1120.core_arithmetic_prop_lem_8, combinatorics_graph_eq_of_matrix_lem_118]
    exact hf.witt_subspace_eq_of_mvpoly_poly_lem_350.add _ _ (combinatorics_graph_prop_lem_994 hs k) (combinatorics_graph_prop_lem_994 hs' k)
  diag x β hx := tendsto_nhds_unique ((lim.tendsto _ (WittSubspaceNs1120.core_arithmetic_eq_lem_3492 hx β)).congr fun k =>
    hf.witt_subspace_eq_of_mvpoly_poly_lem_350.diag _ β fun j => convex_measure_eq_lem_2280 (hx j) k) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' core_arithmetic_eq_lem_15176 hq := lim.le hs' hs fun k =>
    hf.witt_subspace_eq_of_mvpoly_poly_lem_350.mono _ _ p p' q (combinatorics_graph_prop_lem_994 hs k) (combinatorics_graph_prop_lem_994 hs' k) e e' core_arithmetic_eq_lem_15176 fun i i' hi =>
      ⟨congrArg (pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  det_eq_lem_342 s u s' hs hs' hb := lim.le (hs.core_arithmetic_prop_lem_8 hs') hb fun k => by
    have valid := combinatorics_graph_prop_lem_994 hb k
    rw [combinatorics_graph_eq_of_matrix_lem_118] at valid
    rw [WittSubspaceNs1120.core_arithmetic_prop_lem_8, combinatorics_graph_eq_of_matrix_lem_118, combinatorics_graph_eq_of_matrix_lem_118]
    exact hf.witt_subspace_eq_of_mvpoly_poly_lem_350.det_eq_lem_342 _ u _ (combinatorics_graph_prop_lem_994 hs k) (combinatorics_graph_prop_lem_994 hs' k) valid
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' val_fld_6358 hd :=
    lim.eq ⟨fun i => convex_measure_eq_lem_2768.add (hs.1 i) hx' (on i) val_fld_6358 hd, hs.2⟩ hs fun k => by
      simpa only [combinatoricsGraphDef_666, WittSubspaceNs1120.convexMeasureDef_724, polynomial_rings_eq_lem_2016] using hf.witt_subspace_eq_of_mvpoly_poly_lem_350.context _ _ _ _ (combinatorics_graph_prop_lem_994 hs k)
        (fun i => (disjoint_eq_lem_54 k (hs.1 i) (on i)).2) (convex_measure_eq_lem_2280 hx' k) (disjoint_eq_lem_54 k hx' val_fld_6358).2 (disjoint_eq_lem_18 k hd k)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.convexMeasureDef_232 fun i => s.β i + c) hs).congr fun k => hf.witt_subspace_eq_of_mvpoly_poly_lem_350.raise _ c (combinatorics_graph_prop_lem_994 hs k))
    ((lim.tendsto s hs).add_const _)
end CombinatoricsGraphNs146

theorem combinatorics_graph_eq_lem_4564 (m : ConvexMeasureNs2058 matrixDef_658) : PolynomialRingsNs2322 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 (tendstoDef_16 m)) fun ℓ => combinatoricsGraphDef_52 (m.Δ ℓ) :=
  have lim := combinatorics_graph_prop_lem_696 m
  have h_step_hyp_6320 : ∀ ℓ : ℕ, ℓ.Prime → CombinatoricsGraphNs146 (m.Δ ℓ) (combinatoricsGraphDef_52 (m.Δ ℓ)) :=
    fun _ hℓ => combinatorics_graph_prop_lem_694 (m.convex_measure_eq_lem_1852.convex_measure_eq_of_prime_lem_4 hℓ)
  { witt_subspace_eq_of_mvpoly_poly_lem_350 := fun ℓ hℓ => (h_step_hyp_6320 ℓ hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 (m.convex_measure_eq_lem_1852.convex_measure_eq_of_prime_lem_4 hℓ)
    prime := fun ℓ hℓ _ _ _ _ _ _ _ i hs hs' => (h_step_hyp_6320 ℓ hℓ).eq hs' hs fun k =>
      m.convex_measure_prop_of_prime_lem.prime ℓ hℓ _ i (combinatorics_graph_prop_lem_994 hs k) (combinatorics_graph_prop_lem_994 hs' k)
    le := fun ℓ hℓ _ _ _ _ _ s hs => le_of_tendsto_of_tendsto' ((h_step_hyp_6320 ℓ hℓ).tendsto s hs) (lim.tendsto s hs)
      fun k => m.convex_measure_prop_of_prime_lem.le ℓ hℓ _ (combinatorics_graph_prop_lem_994 hs k)
    star := fun s hs P hP ε hε => by
      obtain ⟨sh, w, share, sum_exists_of_abs_lem, sumDef_256⟩ := sum_exists_of_matrix_tendsto_lem atTop s.v s.β
        (fun k β => convexMeasureDef_412 m.F (combinatoricsGraphDef_666 k (s.convexMeasureDef_232 β))) (fun β => convexMeasureDef_412 (tendstoDef_16 m) (s.convexMeasureDef_232 β))
        (fun k => ∑ ℓ ∈ P, Real.log ℓ * (convexMeasureDef_412 m.F (combinatoricsGraphDef_666 k s) - m.Δ ℓ (combinatoricsGraphDef_666 k s)))
        (∑ ℓ ∈ P, Real.log ℓ * (convexMeasureDef_412 (tendstoDef_16 m) s - combinatoricsGraphDef_52 (m.Δ ℓ) s)) (fun β => lim.tendsto (s.convexMeasureDef_232 β) hs)
        (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((h_step_hyp_6320 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
        (.of_forall fun k => m.convex_measure_prop_of_prime_lem.star _ (combinatorics_graph_prop_lem_994 hs k) P hP)
      exact ⟨sh, w, share, sum_exists_of_abs_lem, sumDef_256.trans (le_add_of_nonneg_right hε.le)⟩ }

end PlacedTensorLiouville.ConvexMeasureNs140
