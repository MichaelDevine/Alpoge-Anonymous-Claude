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

theorem convex_measure_eq_lem_5908 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : (W.MatrixLinearNs98 x).CombinatoricsGraphNs34 := let ⟨_, h⟩ := h; ⟨_, W.disjoint_eq_lem_48 h⟩

theorem convex_measure_prop_lem_224 [DecidableEq ρ] {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} (h : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) :
    (s.convexMeasureDef_724 W.MatrixLinearNs98).CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 := ⟨fun i => W.convex_measure_eq_lem_5908 (h.1 i), h.2⟩

theorem convex_measure_eq_of_matrix_lem_156 (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) (u : Matrix ρ κ' ℤ) (s' : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ' κ') :
    (s.core_arithmetic_prop_of_matrix_lem u s').convexMeasureDef_724 W.MatrixLinearNs98 = (s.convexMeasureDef_724 W.MatrixLinearNs98).core_arithmetic_prop_of_matrix_lem u (s'.convexMeasureDef_724 W.MatrixLinearNs98) := by
  simp only [WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, WittSubspaceNs1120.convexMeasureDef_724, WittSubspaceNs1120.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem convex_measure_eq_lem_4898 (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (ϑ : ℝ) :
    (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ).convexMeasureDef_724 W.MatrixLinearNs98 = WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (W.MatrixLinearNs98 x) (W.MatrixLinearNs98 x') ϑ := by
  simp only [WittSubspaceNs1120.mvpoly_poly_eq_lem_28, WittSubspaceNs1120.convexMeasureDef_724, apply_ite W.MatrixLinearNs98]

theorem convex_measure_eq_lem_3504 (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.tensorLiouvilleDef_6 ξ).convexMeasureDef_724 W.MatrixLinearNs98 = (s.convexMeasureDef_724 W.MatrixLinearNs98).tensorLiouvilleDef_6 ξ := by
  simp only [WittSubspaceNs1120.tensorLiouvilleDef_6, WittSubspaceNs1120.convexMeasureDef_724, W.disjoint_eq_lem_32 hξ]

theorem convex_measure_exists_lem_184 [DecidableEq ρ] [Fintype κ] {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34)
    {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} (hg : ConvexMeasureNs1526 g) : ∃ g', ConvexMeasureNs1526 g' ∧
      (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)).convexMeasureDef_724 W.MatrixLinearNs98 = (s.convexMeasureDef_724 W.MatrixLinearNs98).convexMeasureDef_724 (ConvexMeasureNs406.move g') := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', hI'⟩ := ConvexMeasureNs406.CoreArithmeticStruct82 s.x hs.1
  obtain ⟨g', hg', e⟩ := W.artin_galois_eq_lem_5160 (hI.mono (Finset.subset_union_left (s₂ := I')))
  refine ⟨g', hg', ?_⟩
  simp only [WittSubspaceNs1120.convexMeasureDef_724, fun i => e _ ((hI' i).convex_measure_eq_lem_60 Finset.subset_union_right)]

theorem convex_measure_eq_of_disjoint_lem_52 {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} {I I' : Finset CombinatoricsGraphNs16} {x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hs : s.ArtinGaloisNs2186 I) (hx' : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') :
    (s.convexMeasureDef_724 fun x => x.add x').convexMeasureDef_724 W.MatrixLinearNs98 = (s.convexMeasureDef_724 W.MatrixLinearNs98).convexMeasureDef_724 fun x => x.add (W.MatrixLinearNs98 x') := by
  simp only [WittSubspaceNs1120.convexMeasureDef_724, fun i => W.convex_measure_eq_of_disjoint_lem_70 (hs i) hx' hd]
end ConvexMeasureNs1854

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : ConvexMeasureNs406 CombinatoricsGraphNs16 → Prop}

private theorem convex_measure_prop_lem_1378 {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ} {s' : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ' κ'} (h : s.CoreArithmeticModelNs Q) (h' : s'.CoreArithmeticModelNs Q) :
    (s.core_arithmetic_prop_lem_8 s').CoreArithmeticModelNs Q := by
  refine ⟨fun i => by cases i; exacts [h.1 _, h'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩

private theorem core_arithmetic_eq_lem_3492 {x : ρ → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (WittSubspaceNs1120.prod_eq_lem_8 x β).CoreArithmeticModelNs Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
end Valid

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
    refine tendsto_nhds_unique ((lim.tendsto _ (convex_measure_prop_lem_1378 hs hs')).congr fun i => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [WittSubspaceNs1120.core_arithmetic_prop_lem_8, ConvexMeasureNs1854.convex_measure_eq_of_matrix_lem_156]
    exact h.add _ _ ((W i).convex_measure_prop_lem_224 hs) ((W i).convex_measure_prop_lem_224 hs')
  diag x β hx := tendsto_nhds_unique
    ((lim.tendsto _ (core_arithmetic_eq_lem_3492 hx β)).congr fun i => h.diag _ β fun j => (W i).convex_measure_eq_lem_5908 (hx j)) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' core_arithmetic_eq_lem_15176 hq := lim.le hs' hs fun i =>
    h.mono _ _ p p' q ((W i).convex_measure_prop_lem_224 hs) ((W i).convex_measure_prop_lem_224 hs') e e' core_arithmetic_eq_lem_15176 fun k k' hk =>
      ⟨congrArg (W i).MatrixLinearNs98 (hq k k' hk).1, (hq k k' hk).2⟩
  det_eq_lem_342 s u s' hs hs' hb := lim.le (convex_measure_prop_lem_1378 hs hs') hb fun i => by
    have valid := (W i).convex_measure_prop_lem_224 hb
    rw [ConvexMeasureNs1854.convex_measure_eq_of_matrix_lem_156] at valid
    rw [WittSubspaceNs1120.core_arithmetic_prop_lem_8, ConvexMeasureNs1854.convex_measure_eq_of_matrix_lem_156, ConvexMeasureNs1854.convex_measure_eq_of_matrix_lem_156]
    exact h.det_eq_lem_342 _ u _ ((W i).convex_measure_prop_lem_224 hs) ((W i).convex_measure_prop_lem_224 hs') valid
  move s g hs hg := lim.eq ⟨fun k => (hs.1 k).move hg, hs.2⟩ hs fun i => by
    obtain ⟨g', hg', e⟩ := (W i).convex_measure_exists_lem_184 hs hg
    rw [e, h.move _ g' ((W i).convex_measure_prop_lem_224 hs) hg']
  context s A A' x' hs on hx' val_fld_6358 hd := lim.eq ⟨fun k => ⟨_, (on k).add val_fld_6358 hd⟩, hs.2⟩ hs fun i => by
    rw [(W i).convex_measure_eq_of_disjoint_lem_52 on val_fld_6358 hd]
    exact h.context _ _ _ _ ((W i).convex_measure_prop_lem_224 hs) (fun k => (W i).disjoint_eq_lem_48 (on k)) ((W i).convex_measure_eq_lem_5908 hx')
      ((W i).disjoint_eq_lem_48 val_fld_6358) ((W i).disjoint_zmod_eq_lem_2 hd)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.convexMeasureDef_232 fun k => s.β k + c) hs).congr fun i => h.raise _ c ((W i).convex_measure_prop_lem_224 hs))
    ((lim.tendsto s hs).add_const _)

theorem tensorLiouvilleDef_6 {Δ : ℕ → MatrixStruct66 CombinatoricsGraphNs16} (h : IsModel ConvexMeasureNs406.CombinatoricsGraphNs34 f Δ) (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) : f' (s.tensorLiouvilleDef_6 ξ) = ξ * f' s := by
  have valid : (s.tensorLiouvilleDef_6 ξ).CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 := ⟨fun k => convex_measure_eq_lem_7592.scale (hs.1 k) hξ, hs.2⟩
  refine tendsto_nhds_unique ((lim.tendsto _ valid).congr fun i => ?_) ((lim.tendsto s hs).const_mul ξ)
  rw [(W i).convex_measure_eq_lem_3504 s hξ]
  exact h.scale _ ξ hξ ((W i).convex_measure_prop_lem_224 hs)

theorem convex_eq_lem {Δ : ℕ → MatrixStruct66 CombinatoricsGraphNs16} (h : IsModel ConvexMeasureNs406.CombinatoricsGraphNs34 f Δ) (s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ) (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) :
    ConvexOn ℝ Set.univ fun β => f' (s.convexMeasureDef_232 β) := by
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto' (lim.tendsto (s.convexMeasureDef_232 _) hs)
    (((lim.tendsto (s.convexMeasureDef_232 β) hs).const_smul a).add ((lim.tendsto (s.convexMeasureDef_232 β') hs).const_smul b))
    fun i => (h.convex _ ((W i).convex_measure_prop_lem_224 hs)).2 trivial trivial ha hb hab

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
  refine ⟨diff_matrix_det_eq_lem s.v (fun _ => (0 : P.M.F)) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have IsSumZmodLePred8 := abs_sum_le_lem_64 P.rep.mass hs.2 (fun i => P.F (W.MatrixLinearNs98 (s.x i))) (fun _ => 0) s.β
  have norm : ∀ i, dist (P.F (W.MatrixLinearNs98 (s.x i))) 0 = (s.x i).norm := fun i =>
    (P.rep.integral_eq_lem_234 convex_measure_eq_lem_7592 P.model (W.convex_measure_eq_lem_5908 (hs.1 i))).2.trans (W.combinatorics_graph_eq_lem_434 (hs.1 i))
  rw [← P.rep.deg _ (W.convex_measure_prop_lem_224 hs), convex_measure_eq_lem_5310]
  simp only [norm] at IsSumZmodLePred8
  exact sub_le_iff_le_add'.1 (le_of_abs_le IsSumZmodLePred8)

theorem abs_le_lem_1990 {f : MatrixStruct66 CombinatoricsGraphNs16} (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.CombinatoricsGraphNs34 P.J f) {s : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ κ}
    (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34) : ∃ C, ∀ W : ConvexMeasureNs1854, |f (s.convexMeasureDef_724 W.MatrixLinearNs98)| ≤ C := by
  obtain ⟨C, hC⟩ := P.convex_measure_le_lem_1894 hs
  choose c hc using hs.2
  exact ⟨max |∑ j, s.β (c j)| |C|, fun W => abs_le_max_abs_abs (hf.witt_subspace_eq_of_mvpoly_poly_lem_350.sum_le_lem_1090 _ c (W.convex_measure_prop_lem_224 hs) hc)
    ((hf.le _ (W.convex_measure_prop_lem_224 hs)).trans (hC W))⟩

theorem convex_measure_eq_lem_2364 {f : MatrixStruct66 CombinatoricsGraphNs16} (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.CombinatoricsGraphNs34 P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → ConvexMeasureNs1854) : ConvexMeasureValidNs 𝒰 W f fun s => tendstoDef_26 𝒰 fun i => f (s.convexMeasureDef_724 (W i).MatrixLinearNs98) where
  tendsto _ hs :=
    let ⟨_, hC⟩ := P.abs_le_lem_1990 hf hs
    tendsto_eq_lem_214 𝒰 (.of_forall fun i => hC (W i))
end ConvexMeasureNs1644

end PlacedTensorLiouville
