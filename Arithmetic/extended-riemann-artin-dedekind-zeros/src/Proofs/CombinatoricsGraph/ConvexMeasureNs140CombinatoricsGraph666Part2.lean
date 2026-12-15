module
public import Proofs.ConvexMeasure.ConvexMeasureNs140ConvexMeasureLePart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleModelCoreArithmetic804Part2

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs140
open ConvexMeasureNs406

variable {ρ κ ρ' κ' : Type}

def combinatoricsGraphDef_666 (k : ℕ) (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) : WittSubspaceNs1120 matrixDef_658 ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩

theorem combinatorics_graph_prop_lem_994 [DecidableEq ρ] {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} (h : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2) (k : ℕ) :
    (combinatoricsGraphDef_666 k s).CoreArithmeticModelNs ConvexMeasureNs406.Chain2 := And.intro (fun i => convex_measure_eq_lem_2280 (h.1 i) k) h.2

theorem combinatorics_graph_eq_of_matrix_lem_118 (k : ℕ) (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) (u : Matrix ρ κ' ℤ) (s' : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ' κ') :
    combinatoricsGraphDef_666 k (s.core_arithmetic_prop_of_matrix_lem u s') = (combinatoricsGraphDef_666 k s).core_arithmetic_prop_of_matrix_lem u (combinatoricsGraphDef_666 k s') := by
  simp only [combinatoricsGraphDef_666, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, WittSubspaceNs1120.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

private theorem combinatorics_graph_eq_lem_3444 (k : ℕ) (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) (s' : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ' κ') :
    combinatoricsGraphDef_666 k (s.core_arithmetic_prop_lem_8 s') = (combinatoricsGraphDef_666 k s).core_arithmetic_prop_lem_8 (combinatoricsGraphDef_666 k s') := combinatorics_graph_eq_of_matrix_lem_118 k s 0 s'

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : ConvexMeasureNs2058 matrixDef_658}
  {f : MatrixStruct66 matrixDef_658} {f' : MatrixStruct66 CombinatoricsGraphNs16}

theorem sum_le_of_matrix_lem_40 (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) f) {v : Matrix ρ κ ℤ} (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v)
    {x x' : κ → ConvexMeasureNs406 matrixDef_658} (hx : ∀ i, (x i).Chain2) (hx' : ∀ i, (x' i).Chain2) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have key : ∀ y y' : κ → ConvexMeasureNs406 matrixDef_658, (∀ i, (y i).Chain2) → (∀ i, (y' i).Chain2) →
      f ⟨v, y, β⟩ - f ⟨v, y', β⟩ ≤ ∑ i, dist (m.F (y i)) (m.F (y' i)) := fun y y' hy hy' =>
    (CoreArithmeticModelNs2.combinatorics_graph_le_lem_32 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 hf ⟨v, y, β⟩ y' (And.intro hy core_arithmetic_eq_lem_15176) hy').trans
      (Finset.sum_le_sum fun i _ => m.rep.core_arithmetic_le_lem_5320 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 (hy i) (hy' i))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨key x x' hx hx', by simpa only [dist_comm] using key x' x hx' hx⟩

structure CombinatoricsGraphNs146 (f : MatrixStruct66 matrixDef_658) (f' : MatrixStruct66 CombinatoricsGraphNs16) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ), s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2 →
    Tendsto (fun k => f (combinatoricsGraphDef_666 k s)) atTop (𝓝 (f' s))

def combinatoricsGraphDef_52 (f : MatrixStruct66 matrixDef_658) : MatrixStruct66 CombinatoricsGraphNs16 := fun s => limUnder atTop fun k => f (combinatoricsGraphDef_666 k s)

theorem combinatorics_graph_prop_lem_694 (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) f) : CombinatoricsGraphNs146 f (combinatoricsGraphDef_52 f) := by
  refine ⟨fun s hs => ?_⟩
  have hC : CauchySeq fun k => f (combinatoricsGraphDef_666 k s) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    refine squeeze_zero (fun _ => dist_nonneg)
      (g := fun p : ℕ × ℕ => ∑ i, dist (m.F ((s.x i).pull p.1)) (m.F ((s.x i).pull p.2))) (fun p => ?_) ?_
    · exact sum_le_of_matrix_lem_40 hf hs.2 (fun i => convex_measure_eq_lem_2280 (hs.1 i) p.1) (fun i => convex_measure_eq_lem_2280 (hs.1 i) p.2) s.β
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        ((tendsto_eq_lem_184 m (hs.1 i)).comp tendsto_fst).dist ((tendsto_eq_lem_184 m (hs.1 i)).comp tendsto_snd)
  exact hC.tendsto_limUnder

theorem combinatorics_graph_prop_lem_696 (m : ConvexMeasureNs2058 matrixDef_658) : CombinatoricsGraphNs146 (convexMeasureDef_412 m.F) (convexMeasureDef_412 (tendstoDef_16 m)) := by
  refine ⟨fun s hs => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (g := fun k => ∑ i, dist (m.F ((s.x i).pull k)) (tendstoDef_16 m (s.x i))) (fun k => ?_) ?_⟩
  · rw [Real.dist_eq, convex_measure_eq_lem_5310, convex_measure_eq_lem_5310]
    exact abs_sum_le_lem_64 m.mass hs.2 _ _ _
  · simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_eq_lem_184 m (hs.1 i)).dist (tendsto_const_nhds (x := tendstoDef_16 m (s.x i)))

namespace CombinatoricsGraphNs146
variable (lim : CombinatoricsGraphNs146 f f')
include lim

theorem eq {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} {s' : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ' κ'} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2) (hs' : s'.CoreArithmeticModelNs ConvexMeasureNs406.Chain2)
    (h : ∀ k, f (combinatoricsGraphDef_666 k s) = f (combinatoricsGraphDef_666 k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} {s' : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ' κ'} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2) (hs' : s'.CoreArithmeticModelNs ConvexMeasureNs406.Chain2)
    (h : ∀ k, f (combinatoricsGraphDef_666 k s) ≤ f (combinatoricsGraphDef_666 k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

private theorem prime_spectrum_fin_place_log_height_ne_zero_lem {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2) {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (h : ∀ k, f (combinatoricsGraphDef_666 k s) = u k) : f' s = a :=
  tendsto_nhds_unique (lim.tendsto s hs) (hu.congr fun k => (h k).symm)

theorem move (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) f) (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16))
    (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2) (hg : ConvexMeasureNs1526 g) : f' (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)) = f' s := by
  obtain ⟨h, hh, happ⟩ := convex_measure_eq_lem_452 m hs.1 hg
  have hs' : (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)).CoreArithmeticModelNs ConvexMeasureNs406.Chain2 := And.intro (fun i => (happ i).chain) hs.2
  refine tendsto_nhds_unique (lim.tendsto _ hs') ((lim.tendsto s hs).congr_dist ?_)
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun k => ∑ i, dist (m.F (((s.x i).pull k).move (h k))) (m.F (((s.x i).move g).pull k))) (fun k => ?_) ?_
  · rw [← hf.witt_subspace_eq_of_mvpoly_poly_lem_350.move (combinatoricsGraphDef_666 k s) (h k) (combinatorics_graph_prop_lem_994 hs k) (hh k)]
    exact sum_le_of_matrix_lem_40 hf hs.2 (fun i => convex_measure_eq_lem_2768.move (convex_measure_eq_lem_2280 (hs.1 i) k) (hh k))
      (fun i => convex_measure_eq_lem_2280 (happ i).chain k) s.β
  · simpa using tendsto_finsetSum Finset.univ fun i _ => (happ i).tendsto.dist (tendsto_eq_lem_184 m (happ i).chain)

theorem witt_subspace_eq_of_mvpoly_poly_lem_350 (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) f) : CoreArithmeticNs134 ConvexMeasureNs406.Chain2 f' where
  add s s' hs hs' := lim.prime_spectrum_fin_place_log_height_ne_zero_lem (WittSubspaceNs1120.CoreArithmeticModelNs.core_arithmetic_prop_lem_8 hs hs') ((lim.tendsto s hs).add (lim.tendsto s' hs')) fun k => by
    rw [combinatorics_graph_eq_lem_3444]
    exact hf.witt_subspace_eq_of_mvpoly_poly_lem_350.add _ _ (combinatorics_graph_prop_lem_994 hs k) (combinatorics_graph_prop_lem_994 hs' k)
  diag x β hx := lim.prime_spectrum_fin_place_log_height_ne_zero_lem (WittSubspaceNs1120.core_arithmetic_eq_lem_3492 hx β) tendsto_const_nhds fun k =>
    hf.witt_subspace_eq_of_mvpoly_poly_lem_350.diag (fun j => (x j).pull k) β fun j => convex_measure_eq_lem_2280 (hx j) k
  mono s s' p p' q hs hs' e e' core_arithmetic_eq_lem_15176 hq := lim.le hs' hs fun k =>
    hf.witt_subspace_eq_of_mvpoly_poly_lem_350.mono (combinatoricsGraphDef_666 k s) (combinatoricsGraphDef_666 k s') p p' q (combinatorics_graph_prop_lem_994 hs k) (combinatorics_graph_prop_lem_994 hs' k) e e' core_arithmetic_eq_lem_15176
      fun i i' hi => ⟨congrArg (ConvexMeasureNs406.pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  det_eq_lem_342 s u s' hs hs' hb := lim.le (WittSubspaceNs1120.CoreArithmeticModelNs.core_arithmetic_prop_lem_8 hs hs') hb fun k => by
    rw [combinatorics_graph_eq_lem_3444, combinatorics_graph_eq_of_matrix_lem_118]
    exact hf.witt_subspace_eq_of_mvpoly_poly_lem_350.det_eq_lem_342 _ u _ (combinatorics_graph_prop_lem_994 hs k) (combinatorics_graph_prop_lem_994 hs' k) (by rw [← combinatorics_graph_eq_of_matrix_lem_118]; exact combinatorics_graph_prop_lem_994 hb k)
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' val_fld_6358 hd := by
    have hs' : (s.convexMeasureDef_724 fun x => x.add x').CoreArithmeticModelNs ConvexMeasureNs406.Chain2 :=
      And.intro (fun i => convex_measure_eq_lem_2768.add (hs.1 i) hx' (on i) val_fld_6358 hd) hs.2
    refine lim.eq hs' hs fun k => ?_
    have e : combinatoricsGraphDef_666 k (s.convexMeasureDef_724 fun x => x.add x') = (combinatoricsGraphDef_666 k s).convexMeasureDef_724 fun y => y.add (x'.pull k) := by
      simp only [combinatoricsGraphDef_666, WittSubspaceNs1120.convexMeasureDef_724, ConvexMeasureNs406.polynomial_rings_eq_lem_2016]
    rw [e]
    exact hf.witt_subspace_eq_of_mvpoly_poly_lem_350.context (combinatoricsGraphDef_666 k s) (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I') (x'.pull k) (combinatorics_graph_prop_lem_994 hs k)
      (fun i => (ConvexMeasureNs406.disjoint_eq_lem_54 k (hs.1 i) (on i)).2) (convex_measure_eq_lem_2280 hx' k) (ConvexMeasureNs406.disjoint_eq_lem_54 k hx' val_fld_6358).2
      (ConvexMeasureNs406.disjoint_eq_lem_18 k hd k)
  raise s c hs := lim.prime_spectrum_fin_place_log_height_ne_zero_lem (s := s.convexMeasureDef_232 fun i => s.β i + c) hs ((lim.tendsto s hs).add_const _) fun k =>
    hf.witt_subspace_eq_of_mvpoly_poly_lem_350.raise (combinatoricsGraphDef_666 k s) c (combinatorics_graph_prop_lem_994 hs k)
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
