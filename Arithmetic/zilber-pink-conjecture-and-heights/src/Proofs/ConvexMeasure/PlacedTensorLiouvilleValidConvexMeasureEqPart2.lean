module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleMatrixEqPred24

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

namespace ConvexMeasureNs1854
variable (W : ConvexMeasureNs1854) {ρ κ ρ' κ' : Type}

theorem convex_measure_eq_lem_5908 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : (W.MatrixLinearNs98 x).CombinatoricsGraphNs34 :=
  Exists.elim h fun _ hI => ⟨_, W.disjoint_eq_lem_48 hI⟩

theorem convex_measure_prop_lem_224 [DecidableEq ρ] {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} (h : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) :
    (s.convexMeasureDef_724 W.MatrixLinearNs98).CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 :=
  ⟨fun i => W.convex_measure_eq_lem_5908 (h.1 i), h.2⟩

theorem convex_measure_eq_of_matrix_lem_156 (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) (u : Matrix ρ κ' ℤ) (s' : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ' κ') :
    (s.core_arithmetic_prop_of_matrix_lem u s').convexMeasureDef_724 W.MatrixLinearNs98 = (s.convexMeasureDef_724 W.MatrixLinearNs98).core_arithmetic_prop_of_matrix_lem u (s'.convexMeasureDef_724 W.MatrixLinearNs98) := by
  unfold WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem WittSubspaceNs1120.convexMeasureDef_724
  congr 1
  funext i
  cases i <;> rfl

private theorem combinatorics_graph_eq_of_disjoint_lem_8 (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) (s' : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ' κ') :
    (s.core_arithmetic_prop_lem_8 s').convexMeasureDef_724 W.MatrixLinearNs98 = (s.convexMeasureDef_724 W.MatrixLinearNs98).core_arithmetic_prop_lem_8 (s'.convexMeasureDef_724 W.MatrixLinearNs98) :=
  W.convex_measure_eq_of_matrix_lem_156 s 0 s'

theorem convex_measure_eq_lem_4898 (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (ϑ : ℝ) :
    (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ).convexMeasureDef_724 W.MatrixLinearNs98 = WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (W.MatrixLinearNs98 x) (W.MatrixLinearNs98 x') ϑ := by
  unfold WittSubspaceNs1120.mvpoly_poly_eq_lem_28 WittSubspaceNs1120.convexMeasureDef_724
  congr 1
  funext b
  cases b <;> rfl

theorem convex_measure_eq_lem_3504 (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.tensorLiouvilleDef_6 ξ).convexMeasureDef_724 W.MatrixLinearNs98 = (s.convexMeasureDef_724 W.MatrixLinearNs98).tensorLiouvilleDef_6 ξ := by
  unfold WittSubspaceNs1120.tensorLiouvilleDef_6 WittSubspaceNs1120.convexMeasureDef_724
  congr 1
  funext i
  exact W.disjoint_eq_lem_32 hξ _

theorem convex_measure_exists_lem_184 [DecidableEq ρ] [Fintype κ] {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34)
    {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} (hg : ConvexMeasureNs1526 g) : ∃ g', ConvexMeasureNs1526 g' ∧
      (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)).convexMeasureDef_724 W.MatrixLinearNs98 = (s.convexMeasureDef_724 W.MatrixLinearNs98).convexMeasureDef_724 (ConvexMeasureNs406.move g') := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I₁, hI₁⟩ := ConvexMeasureNs406.CoreArithmeticStruct82 s.x hs.1
  obtain ⟨g', hg', e⟩ := W.artin_galois_eq_lem_5160 (hI₀.mono (Finset.subset_union_left : I₀ ⊆ I₀ ∪ I₁))
  refine ⟨g', hg', ?_⟩
  unfold WittSubspaceNs1120.convexMeasureDef_724
  congr 1
  funext i
  exact e _ ((hI₁ i).convex_measure_eq_lem_60 Finset.subset_union_right)

theorem convex_measure_eq_of_disjoint_lem_52 {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} {I I' : Finset CombinatoricsGraphNs16} {x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hs : s.ArtinGaloisNs2186 I) (hx' : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') :
    (s.convexMeasureDef_724 fun x => x.add x').convexMeasureDef_724 W.MatrixLinearNs98 = (s.convexMeasureDef_724 W.MatrixLinearNs98).convexMeasureDef_724 fun x => x.add (W.MatrixLinearNs98 x') := by
  unfold WittSubspaceNs1120.convexMeasureDef_724
  congr 1
  funext i
  exact W.convex_measure_eq_of_disjoint_lem_70 (hs i) hx' hd
end ConvexMeasureNs1854

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : ConvexMeasureNs406 CombinatoricsGraphNs16 → Prop}

private theorem convex_measure_prop_lem_1378 {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} {s' : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ' κ'} (h : s.CoreArithmeticModelNs Q) (h' : s'.CoreArithmeticModelNs Q) :
    (s.core_arithmetic_prop_lem_8 s').CoreArithmeticModelNs Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases i
    · exact h.1 _
    · exact h'.1 _
  · cases j with
    | inl j =>
      obtain ⟨i, hi⟩ := h.2 j
      exact ⟨Sum.inl i, fun j' => by cases j' <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩
    | inr j =>
      obtain ⟨i, hi⟩ := h'.2 j
      exact ⟨Sum.inr i, fun j' => by cases j' <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩

private theorem core_arithmetic_eq_lem_3492 {x : ρ → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (WittSubspaceNs1120.prod_eq_lem_8 x β).CoreArithmeticModelNs Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

end Valid

private theorem convex_measure_eq_lem_1716 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) {ξ : ℝ} (hξ : 0 < ξ) : (x.tensorLiouvilleDef_6 ξ).CombinatoricsGraphNs34 :=
  Exists.elim h fun _ hI => ⟨_, hI.tensorLiouvilleDef_6 hξ⟩

structure ConvexMeasureValidNs {I : Type*} (l : Filter I) (W : I → ConvexMeasureNs1854) (f f' : MatrixStruct66 CombinatoricsGraphNs16) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ), s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 →
    Tendsto (fun i => f (s.convexMeasureDef_724 (W i).MatrixLinearNs98)) l (𝓝 (f' s))

namespace ConvexMeasureValidNs
variable {I : Type*} {l : Filter I} [l.NeBot] {W : I → ConvexMeasureNs1854} {f f' : MatrixStruct66 CombinatoricsGraphNs16} (lim : ConvexMeasureValidNs l W f f')
  {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim

theorem eq {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} {s' : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ' κ'} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) (hs' : s'.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34)
    (h : ∀ i, f (s.convexMeasureDef_724 (W i).MatrixLinearNs98) = f (s'.convexMeasureDef_724 (W i).MatrixLinearNs98)) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} {s' : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ' κ'} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) (hs' : s'.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34)
    (h : ∀ i, f (s.convexMeasureDef_724 (W i).MatrixLinearNs98) ≤ f (s'.convexMeasureDef_724 (W i).MatrixLinearNs98)) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem witt_subspace_eq_of_mvpoly_poly_lem_350 (h : CoreArithmeticNs134 ConvexMeasureNs406.CombinatoricsGraphNs34 f) : CoreArithmeticNs134 ConvexMeasureNs406.CombinatoricsGraphNs34 f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique (lim.tendsto _ (convex_measure_prop_lem_1378 hs hs')) ?_
    refine ((lim.tendsto s hs).add (lim.tendsto s' hs')).congr fun i => ?_
    rw [ConvexMeasureNs1854.combinatorics_graph_eq_of_disjoint_lem_8, h.add _ _ ((W i).convex_measure_prop_lem_224 hs) ((W i).convex_measure_prop_lem_224 hs')]
  diag x β hx := by
    refine tendsto_nhds_unique (lim.tendsto _ (core_arithmetic_eq_lem_3492 hx β)) ?_
    exact tendsto_const_nhds.congr fun i =>
      (h.diag (fun j => (W i).MatrixLinearNs98 (x j)) β fun j => (W i).convex_measure_eq_lem_5908 (hx j)).symm
  mono s s' p p' q hs hs' hpp hp'p core_arithmetic_eq_lem_15176 hx :=
    lim.le hs' hs fun i => h.mono _ _ p p' q ((W i).convex_measure_prop_lem_224 hs) ((W i).convex_measure_prop_lem_224 hs') hpp hp'p core_arithmetic_eq_lem_15176
      fun a b hq => ⟨congrArg (W i).MatrixLinearNs98 (hx a b hq).1, (hx a b hq).2⟩
  det_eq_lem_342 s u s' hs hs' hb := by
    refine lim.le (convex_measure_prop_lem_1378 hs hs') hb fun i => ?_
    have hb' := (W i).convex_measure_prop_lem_224 hb
    rw [ConvexMeasureNs1854.convex_measure_eq_of_matrix_lem_156] at hb'
    rw [ConvexMeasureNs1854.combinatorics_graph_eq_of_disjoint_lem_8, ConvexMeasureNs1854.convex_measure_eq_of_matrix_lem_156]
    exact h.det_eq_lem_342 _ u _ ((W i).convex_measure_prop_lem_224 hs) ((W i).convex_measure_prop_lem_224 hs') hb'
  move s g hs hg := by
    have core_arithmetic_eq_lem_15176 : (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)).CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 := ⟨fun i => (hs.1 i).move hg, hs.2⟩
    refine lim.eq core_arithmetic_eq_lem_15176 hs fun i => ?_
    obtain ⟨g', hg', e⟩ := (W i).convex_measure_exists_lem_184 hs hg
    rw [e]
    exact h.move _ g' ((W i).convex_measure_prop_lem_224 hs) hg'
  context s I I' x' hs h_step_hyp_59778 hx' h_mem_hyp_3220 hd := by
    have core_arithmetic_eq_lem_15176 : (s.convexMeasureDef_724 fun x => x.add x').CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 :=
      ⟨fun i => ⟨_, (h_step_hyp_59778 i).add h_mem_hyp_3220 hd⟩, hs.2⟩
    refine lim.eq core_arithmetic_eq_lem_15176 hs fun i => ?_
    rw [(W i).convex_measure_eq_of_disjoint_lem_52 h_step_hyp_59778 h_mem_hyp_3220 hd]
    exact h.context _ _ _ _ ((W i).convex_measure_prop_lem_224 hs) (fun j => (W i).disjoint_eq_lem_48 (h_step_hyp_59778 j)) ((W i).convex_measure_eq_lem_5908 hx')
      ((W i).disjoint_eq_lem_48 h_mem_hyp_3220) ((W i).disjoint_zmod_eq_lem_2 hd)
  raise s c hs :=
    tendsto_nhds_unique (lim.tendsto (s.convexMeasureDef_232 fun i => s.β i + c) hs)
      (((lim.tendsto s hs).add_const _).congr fun i => (h.raise _ c ((W i).convex_measure_prop_lem_224 hs)).symm)

theorem tensorLiouvilleDef_6 {Δ : ℕ → MatrixStruct66 CombinatoricsGraphNs16} (h : IsModel ConvexMeasureNs406.CombinatoricsGraphNs34 f Δ) (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) : f' (s.tensorLiouvilleDef_6 ξ) = ξ * f' s := by
  have core_arithmetic_eq_lem_15176 : (s.tensorLiouvilleDef_6 ξ).CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 := ⟨fun i => convex_measure_eq_lem_1716 (hs.1 i) hξ, hs.2⟩
  refine tendsto_nhds_unique (lim.tendsto _ core_arithmetic_eq_lem_15176) (((lim.tendsto s hs).const_mul ξ).congr fun i => ?_)
  rw [(W i).convex_measure_eq_lem_3504 s hξ]
  exact (h.scale _ ξ hξ ((W i).convex_measure_prop_lem_224 hs)).symm

theorem convex_eq_lem {Δ : ℕ → MatrixStruct66 CombinatoricsGraphNs16} (h : IsModel ConvexMeasureNs406.CombinatoricsGraphNs34 f Δ) (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) :
    ConvexOn ℝ Set.univ fun β => f' (s.convexMeasureDef_232 β) := by
  refine ⟨convex_univ, ?_⟩
  intro β _ β' _ a b ha hb hab
  have t : ∀ γ, Tendsto (fun i => f ((s.convexMeasureDef_232 γ).convexMeasureDef_724 (W i).MatrixLinearNs98)) l (𝓝 (f' (s.convexMeasureDef_232 γ))) :=
    fun γ => lim.tendsto (s.convexMeasureDef_232 γ) hs
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto' (t _) (((t β).const_mul a).add ((t β').const_mul b)) fun i => ?_
  have hi := (h.convex _ ((W i).convex_measure_prop_lem_224 hs)).2 (Set.mem_univ β) (Set.mem_univ β') ha hb hab
  simp only [smul_eq_mul] at hi
  exact hi

theorem convex_measure_prop_of_prime_lem {Δ Δ' : ℕ → MatrixStruct66 CombinatoricsGraphNs16} (h : PolynomialRingsNs2322 ConvexMeasureNs406.CombinatoricsGraphNs34 f Δ)
    (h_step_hyp_6320 : ∀ ℓ : ℕ, ℓ.Prime → ConvexMeasureValidNs l W (Δ ℓ) (Δ' ℓ)) : PolynomialRingsNs2322 ConvexMeasureNs406.CombinatoricsGraphNs34 f' Δ' where
  witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ := (h_step_hyp_6320 ℓ hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 (h.witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (h_step_hyp_6320 ℓ hℓ).eq hs' hs fun i =>
    h.prime ℓ hℓ _ k ((W i).convex_measure_prop_lem_224 hs) ((W i).convex_measure_prop_lem_224 hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((h_step_hyp_6320 ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i => h.le ℓ hℓ _ ((W i).convex_measure_prop_lem_224 hs)
  star s hs P hP ε hε := by
    obtain ⟨sh, w, share, sum_exists_of_abs_lem, sumDef_256⟩ := sum_exists_of_matrix_tendsto_lem l s.v s.β
      (fun i β => f ((s.convexMeasureDef_232 β).convexMeasureDef_724 (W i).MatrixLinearNs98)) (fun β => f' (s.convexMeasureDef_232 β))
      (fun i => ∑ ℓ ∈ P, Real.log ℓ * (f (s.convexMeasureDef_724 (W i).MatrixLinearNs98) - Δ ℓ (s.convexMeasureDef_724 (W i).MatrixLinearNs98)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s.convexMeasureDef_232 β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((h_step_hyp_6320 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i => h.star _ ((W i).convex_measure_prop_lem_224 hs) P hP)
    exact ⟨sh, w, share, sum_exists_of_abs_lem, sumDef_256.trans (le_add_of_nonneg_right hε.le)⟩
end ConvexMeasureValidNs

namespace ConvexMeasureNs1644
variable (P : ConvexMeasureNs1644) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem convex_measure_le_lem_1894 {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) :
    ∃ C, ∀ W : ConvexMeasureNs1854, P.J (s.convexMeasureDef_724 W.MatrixLinearNs98) ≤ C := by
  have z : (ConvexMeasureNs406.mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 CombinatoricsGraphNs16).CombinatoricsGraphNs34 := ⟨∅, ConvexMeasureNs406.combinatorics_graph_prop_lem_654⟩
  refine ⟨diff_matrix_det_eq_lem s.v (fun _ => P.F ConvexMeasureNs406.mvpoly_poly_eq_lem_20) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have hx : ∀ i, (W.MatrixLinearNs98 (s.x i)).CombinatoricsGraphNs34 := fun i => W.convex_measure_eq_lem_5908 (hs.1 i)
  have hd : ∀ i, dist (P.F (W.MatrixLinearNs98 (s.x i))) (P.F ConvexMeasureNs406.mvpoly_poly_eq_lem_20) = (s.x i).norm := fun i => by
    obtain ⟨I, hI⟩ := hx i
    rw [P.rep.convex_measure_eq_lem_724 convex_measure_eq_lem_7592 P.model (hx i) z hI.combinatorics_graph_eq_lem_4736, hI.sqrt_disjoint_sum_le_lem, W.combinatorics_graph_eq_lem_434 (hs.1 i)]
  rw [← P.rep.deg _ (W.convex_measure_prop_lem_224 hs), convex_measure_eq_lem_5310]
  show diff_matrix_det_eq_lem s.v (fun i => P.F (W.MatrixLinearNs98 (s.x i))) s.β ≤ _
  have e := abs_sum_le_lem_64 P.rep.mass hs.2 (fun i => P.F (W.MatrixLinearNs98 (s.x i))) (fun _ => P.F ConvexMeasureNs406.mvpoly_poly_eq_lem_20) s.β
  simp only [hd] at e
  linarith [le_abs_self (diff_matrix_det_eq_lem s.v (fun i => P.F (W.MatrixLinearNs98 (s.x i))) s.β - diff_matrix_det_eq_lem s.v (fun _ => P.F ConvexMeasureNs406.mvpoly_poly_eq_lem_20) s.β)]

theorem abs_le_lem_1990 {f : MatrixStruct66 CombinatoricsGraphNs16} (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.CombinatoricsGraphNs34 P.J f) {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ}
    (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) : ∃ C, ∀ W : ConvexMeasureNs1854, |f (s.convexMeasureDef_724 W.MatrixLinearNs98)| ≤ C := by
  obtain ⟨C, hC⟩ := P.convex_measure_le_lem_1894 hs
  choose c hc using hs.2
  have low : ∀ W : ConvexMeasureNs1854, ∑ j, s.β (c j) ≤ f (s.convexMeasureDef_724 W.MatrixLinearNs98) := fun W => by
    classical
    have hx : ∀ j, (W.MatrixLinearNs98 (s.x (c j))).CombinatoricsGraphNs34 := fun j => W.convex_measure_eq_lem_5908 (hs.1 (c j))
    refine (hf.witt_subspace_eq_of_mvpoly_poly_lem_350.diag (fun j => W.MatrixLinearNs98 (s.x (c j))) (fun j => s.β (c j)) hx).symm.le.trans ?_
    refine hf.witt_subspace_eq_of_mvpoly_poly_lem_350.mono _ _ 1 1 (Matrix.of fun i j => if i = c j then 1 else 0) (W.convex_measure_prop_lem_224 hs)
      (core_arithmetic_eq_lem_3492 hx _) (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ fun i j hq => ?_
    · ext j' j
      simp [WittSubspaceNs1120.prod_eq_lem_8, WittSubspaceNs1120.convexMeasureDef_724, Matrix.mul_apply, Matrix.one_apply, hc]
    · have e : i = c j := by
        by_contra coeff_ne_zero_of_val_lem
        exact hq (by simp [coeff_ne_zero_of_val_lem])
      subst e
      exact ⟨rfl, le_rfl⟩
  refine ⟨max C (-∑ j, s.β (c j)), fun W => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [low W, le_max_right C (-∑ j, s.β (c j))]
  · exact (hf.le _ (W.convex_measure_prop_lem_224 hs)).trans ((hC W).trans (le_max_left _ _))

theorem convex_measure_eq_lem_2364 {f : MatrixStruct66 CombinatoricsGraphNs16} (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.CombinatoricsGraphNs34 P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → ConvexMeasureNs1854) : ConvexMeasureValidNs 𝒰 W f fun s => tendstoDef_26 𝒰 fun i => f (s.convexMeasureDef_724 (W i).MatrixLinearNs98) where
  tendsto s hs := by
    obtain ⟨C, hC⟩ := P.abs_le_lem_1990 hf hs
    exact tendsto_eq_lem_214 𝒰 (Filter.Eventually.of_forall fun i => hC (W i))
end ConvexMeasureNs1644

end PlacedTensorLiouville
