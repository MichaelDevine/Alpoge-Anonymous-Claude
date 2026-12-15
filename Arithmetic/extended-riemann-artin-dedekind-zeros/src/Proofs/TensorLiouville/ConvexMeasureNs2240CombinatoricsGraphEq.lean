module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1644
import Proofs.CoreArithmetic.PlacedTensorLiouvilleModelCoreArithmetic804Part2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2240
open ConvexMeasureNs406
set_option linter.unusedSectionVars false

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {ρ κ ρ' κ' : Type} {I I' : Finset N}

abbrev up (ϱ : ℝ) (I : Finset N) (s : WittSubspaceNs1120 N ρ κ) : WittSubspaceNs1120 N ρ κ := s.convexMeasureDef_724 (lift ϱ I)

theorem combinatorics_graph_eq_of_matrix_lem_38 (ϱ : ℝ) (s : WittSubspaceNs1120 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : WittSubspaceNs1120 N ρ' κ') :
    up ϱ I (s.core_arithmetic_prop_of_matrix_lem u s') = (up ϱ I s).core_arithmetic_prop_of_matrix_lem u (up ϱ I s') := by
  exact congrArg (WittSubspaceNs1120.mk _ · _) (funext fun i => by cases i <;> rfl)
theorem combinatorics_graph_eq_lem_2188 (ϱ : ℝ) (x x' : ConvexMeasureNs406 N) (ϑ : ℝ) :
    up ϱ I (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = WittSubspaceNs1120.mvpoly_poly_eq_lem_28 (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  exact congrArg (WittSubspaceNs1120.mk _ · _) (funext fun b => by cases b <;> rfl)
theorem combinatorics_graph_eq_lem_1574 {s : WittSubspaceNs1120 N ρ κ} (h : s.ArtinGaloisNs2186 I) (le : I ⊆ I') : s.ArtinGaloisNs2186 I' :=
  fun i => (h i).convex_measure_eq_lem_60 le
theorem combinatorics_graph_prop_of_matrix_lem_14 {s : WittSubspaceNs1120 N ρ κ} {s' : WittSubspaceNs1120 N ρ' κ'} (h : s.ArtinGaloisNs2186 I) (h' : s'.ArtinGaloisNs2186 I)
    (u : Matrix ρ κ' ℤ) :
    (s.core_arithmetic_prop_of_matrix_lem u s').ArtinGaloisNs2186 I := by
  rintro (i | i)
  exacts [h i, h' i]
theorem abs_eq_lem_1536 {x x' : ConvexMeasureNs406 N} (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) (ϑ : ℝ) :
    (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ).ArtinGaloisNs2186 I := by
  rintro (_ | _)
  exacts [h, h']
theorem convex_measure_eq_lem_7456 {Q : ConvexMeasureNs406 N → Prop} {x x' : ConvexMeasureNs406 N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ).CoreArithmeticModelNs Q :=
  ⟨by rintro (_ | _); exacts [h, h'], fun _ => ⟨false, fun _ => rfl⟩⟩
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : WittSubspaceNs1120 N ρ κ} {s' : WittSubspaceNs1120 N ρ' κ'}

theorem convex_measure_exists_lem_58 (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34) : ∃ I, s.ArtinGaloisNs2186 I :=
  ConvexMeasureNs406.CoreArithmeticStruct82 s.x hs.1
theorem combinatorics_graph_exists_lem_72 (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34) (hs' : s'.CoreArithmeticModelNs CombinatoricsGraphNs34) : ∃ I, s.ArtinGaloisNs2186 I ∧ s'.ArtinGaloisNs2186 I := by
  obtain ⟨I, h⟩ := convex_measure_exists_lem_58 hs
  obtain ⟨J, h'⟩ := convex_measure_exists_lem_58 hs'
  exact ⟨I ∪ J, combinatorics_graph_eq_lem_1574 h Finset.subset_union_left, combinatorics_graph_eq_lem_1574 h' Finset.subset_union_right⟩
theorem disjoint_eventually_lem (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34) (on : s.ArtinGaloisNs2186 I) :
    ∀ᶠ ϱ : ℝ in atTop, (up ϱ I s).CoreArithmeticModelNs ConvexMeasureNs406.Chain2 :=
  (Filter.eventually_all.2 fun i => (on i).convex_measure_eq_lem_2282).mono fun _ h => ⟨h, hs.2⟩
variable {f f' : MatrixStruct66 N}

theorem combinatorics_graph_eq_of_disjoint_lem_42 (hf : CoreArithmeticNs134 ConvexMeasureNs406.Chain2 f) (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34) (on : s.ArtinGaloisNs2186 I)
    {x' : ConvexMeasureNs406 N} (val_fld_6358 : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.convexMeasureDef_724 fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [disjoint_eventually_lem hs on, val_fld_6358.convex_measure_eq_lem_2282, eventually_ge_atTop 0]
    with ϱ core_arithmetic_eq_lem_15176 hc h_lt_hyp_82
  exact (congrArg (fun x => f (WittSubspaceNs1120.mk s.v x s.β)) (funext fun i => convex_measure_eq_of_disjoint_lem_26 (on i) val_fld_6358 hd h_lt_hyp_82)).trans
    (hf.context (up ϱ I s) I I' (x'.lift ϱ I') core_arithmetic_eq_lem_15176 (fun i => (on i).lift h_lt_hyp_82) hc (val_fld_6358.lift h_lt_hyp_82) hd)

private theorem tensor_liouville_eq_lem_606 (hf : CoreArithmeticNs134 ConvexMeasureNs406.Chain2 f) (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34) (on : s.ArtinGaloisNs2186 I)
    (J : Finset N) : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ J) s) = f (up ϱ I s) := by
  have h := combinatorics_graph_eq_of_disjoint_lem_42 hf hs on (combinatorics_graph_prop_lem_654 (I := J \ I)) Finset.disjoint_sdiff
  cases s
  simpa [WittSubspaceNs1120.convexMeasureDef_724, convex_measure_eq_lem_310] using h
theorem combinatorics_graph_eq_lem_2148 (hf : CoreArithmeticNs134 ConvexMeasureNs406.Chain2 f) (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34) (on : s.ArtinGaloisNs2186 I)
    (val_fld_6358 : s.ArtinGaloisNs2186 I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  filter_upwards [tensor_liouville_eq_lem_606 hf hs on I', tensor_liouville_eq_lem_606 hf hs val_fld_6358 I] with ϱ h h'
  rw [Finset.union_comm] at h'
  exact h.symm.trans h'
structure ConvexMeasureNs1900 (l : Filter ℝ) (f f' : MatrixStruct66 N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : WittSubspaceNs1120 N ρ κ} {I : Finset N},
    s.CoreArithmeticModelNs CombinatoricsGraphNs34 → s.ArtinGaloisNs2186 I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def IsTendstoExistsPred12 (l : Filter ℝ) (f : MatrixStruct66 N) : MatrixStruct66 N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.ArtinGaloisNs2186) s)

variable {l : Filter ℝ}

theorem combinatorics_graph_prop_of_tendsto_lem (hl : l ≤ atTop) (hf : CoreArithmeticNs134 ConvexMeasureNs406.Chain2 f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : WittSubspaceNs1120 N ρ κ} {I : Finset N},
      s.CoreArithmeticModelNs CombinatoricsGraphNs34 → s.ArtinGaloisNs2186 I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) :
    ConvexMeasureNs1900 l f (IsTendstoExistsPred12 l f) := by
  refine ⟨fun hs on => ?_⟩
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hε := Classical.epsilon_spec ⟨_, on⟩
  obtain ⟨a, ha⟩ := conv hs hε
  unfold IsTendstoExistsPred12
  rw [ha.limUnder_eq]
  exact ha.congr' ((combinatorics_graph_eq_lem_2148 hf hs hε on).filter_mono hl)
namespace ConvexMeasureNs1900
variable [l.NeBot] (lim : ConvexMeasureNs1900 l f f') (hl : l ≤ atTop)
include lim hl

private theorem tensor_liouville_eq_of_tendsto_lem (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34) (on : s.ArtinGaloisNs2186 I) {g : ℝ → ℝ} {a : ℝ}
    (hg : Tendsto g l (𝓝 a)) (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = g ϱ) : f' s = a :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (h.filter_mono hl)) hg

theorem eq (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34) (hs' : s'.CoreArithmeticModelNs CombinatoricsGraphNs34) (on : s.ArtinGaloisNs2186 I) (val_fld_6358 : s'.ArtinGaloisNs2186 I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  lim.tensor_liouville_eq_of_tendsto_lem hl hs on (lim.tendsto hs' val_fld_6358) h
theorem le (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34) (hs' : s'.CoreArithmeticModelNs CombinatoricsGraphNs34) (on : s.ArtinGaloisNs2186 I) (val_fld_6358 : s'.ArtinGaloisNs2186 I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' val_fld_6358) (h.filter_mono hl)
theorem move (hf : CoreArithmeticNs134 ConvexMeasureNs406.Chain2 f) (s : WittSubspaceNs1120 N ρ κ) (g : Equiv.Perm (ConvexMeasureStruct2 N))
    (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34)
    (hg : ConvexMeasureNs1526 g) : f' (s.convexMeasureDef_724 (ConvexMeasureNs406.move g)) = f' s := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hg
  obtain ⟨I, hI⟩ := convex_measure_exists_lem_58 hs
  have hK : Renaming g (I ∪ J) := matrix_eq_zero_lem_168.mono Finset.subset_union_right
  have on : s.ArtinGaloisNs2186 (I ∪ J) := combinatorics_graph_eq_lem_1574 hI Finset.subset_union_left
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨J, matrix_eq_zero_lem_168⟩, hs.2⟩ hs
    (fun i => (on i).move hK.convex_measure_eq_lem_6970.1 hK.convex_measure_eq_lem_6970.2) on ?_
  filter_upwards [disjoint_eventually_lem hs on] with ϱ core_arithmetic_eq_lem_15176
  exact (congrArg (fun x => f (WittSubspaceNs1120.mk s.v x s.β))
    (funext fun i => (convex_measure_eq_lem_5066 hK ϱ (s.x i)).symm)).trans
    (hf.move _ g core_arithmetic_eq_lem_15176 ⟨_, hK⟩)
theorem witt_subspace_eq_of_mvpoly_poly_lem_350 (hf : CoreArithmeticNs134 ConvexMeasureNs406.Chain2 f) : CoreArithmeticNs134 CombinatoricsGraphNs34 f' := by
  refine ⟨fun s s' hs hs' => ?_, fun x β hx => ?_, fun s s' p p' q hs hs' hpp hpp' core_arithmetic_eq_lem_15176 hq => ?_,
    fun s u s' hs hs' hb => ?_, fun s g hs hg => lim.move hl hf s g hs hg,
    fun s I I' x' hs on _ val_fld_6358 hd => ?_, fun s c hs => ?_⟩
  · obtain ⟨I, on, val_fld_6358⟩ := combinatorics_graph_exists_lem_72 hs hs'
    refine lim.tensor_liouville_eq_of_tendsto_lem hl (hs.core_arithmetic_prop_lem_8 hs') (combinatorics_graph_prop_of_matrix_lem_14 on val_fld_6358 0)
      ((lim.tendsto hs on).add (lim.tendsto hs' val_fld_6358)) ?_
    filter_upwards [disjoint_eventually_lem hs on, disjoint_eventually_lem hs' val_fld_6358] with ϱ core_arithmetic_eq_lem_15176 hv'
    rw [WittSubspaceNs1120.core_arithmetic_prop_lem_8, combinatorics_graph_eq_of_matrix_lem_38]
    exact hf.add _ _ core_arithmetic_eq_lem_15176 hv'
  · have hs := WittSubspaceNs1120.core_arithmetic_eq_lem_3492 hx β
    obtain ⟨I, on⟩ := convex_measure_exists_lem_58 hs
    refine lim.tensor_liouville_eq_of_tendsto_lem hl hs on tendsto_const_nhds ?_
    filter_upwards [disjoint_eventually_lem hs on] with ϱ core_arithmetic_eq_lem_15176
    exact hf.diag (fun j => (x j).lift ϱ I) β core_arithmetic_eq_lem_15176.1
  · obtain ⟨I, on, val_fld_6358⟩ := combinatorics_graph_exists_lem_72 hs hs'
    refine lim.le hl hs' hs val_fld_6358 on ?_
    filter_upwards [disjoint_eventually_lem hs on, disjoint_eventually_lem hs' val_fld_6358] with ϱ h₁ h₂
    exact hf.mono _ _ p p' q h₁ h₂ hpp hpp' core_arithmetic_eq_lem_15176 fun i i' hi =>
      ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  · obtain ⟨I, on, val_fld_6358⟩ := combinatorics_graph_exists_lem_72 hs hs'
    refine lim.le hl (hs.core_arithmetic_prop_lem_8 hs') hb (combinatorics_graph_prop_of_matrix_lem_14 on val_fld_6358 0) (combinatorics_graph_prop_of_matrix_lem_14 on val_fld_6358 u) ?_
    filter_upwards [disjoint_eventually_lem hs on, disjoint_eventually_lem hs' val_fld_6358,
      disjoint_eventually_lem hb (combinatorics_graph_prop_of_matrix_lem_14 on val_fld_6358 u)] with ϱ h₁ h₂ h₃
    simp only [WittSubspaceNs1120.core_arithmetic_prop_lem_8, combinatorics_graph_eq_of_matrix_lem_38] at *
    exact hf.det_eq_lem_342 _ u _ h₁ h₂ h₃
  · exact lim.eq hl ⟨fun i => ⟨_, (on i).add val_fld_6358 hd⟩, hs.2⟩ hs (fun i => (on i).add val_fld_6358 hd) on
      (combinatorics_graph_eq_of_disjoint_lem_42 hf hs on val_fld_6358 hd)
  · obtain ⟨I, on⟩ := convex_measure_exists_lem_58 hs
    refine lim.tensor_liouville_eq_of_tendsto_lem hl (s := s.convexMeasureDef_232 fun i => s.β i + c) hs on
      ((lim.tendsto hs on).add_const _) ?_
    filter_upwards [disjoint_eventually_lem hs on] with ϱ core_arithmetic_eq_lem_15176
    exact hf.raise _ c core_arithmetic_eq_lem_15176
theorem combinatorics_graph_eq_lem_4342 [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : WittSubspaceNs1120 N ρ κ, s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2 → (s.combinatorics_graph_eq_lem_4342 i q c).CoreArithmeticModelNs ConvexMeasureNs406.Chain2 →
      f (s.combinatorics_graph_eq_lem_4342 i q c) = f s)
    (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34) (hs' : (s.combinatorics_graph_eq_lem_4342 i q c).CoreArithmeticModelNs CombinatoricsGraphNs34) : f' (s.combinatorics_graph_eq_lem_4342 i q c) = f' s := by
  obtain ⟨I, on⟩ := convex_measure_exists_lem_58 hs
  refine lim.eq hl hs' hs on on ?_
  filter_upwards [disjoint_eventually_lem hs on, disjoint_eventually_lem hs' on] with ϱ core_arithmetic_eq_lem_15176 hv'
  exact hf _ core_arithmetic_eq_lem_15176 hv'
theorem convex_measure_prop_of_prime_lem {Δ Δ' : ℕ → MatrixStruct66 N} (h : PolynomialRingsNs2322 ConvexMeasureNs406.Chain2 f Δ)
    (h_step_hyp_6320 : ∀ ℓ : ℕ, ℓ.Prime → ConvexMeasureNs1900 l (Δ ℓ) (Δ' ℓ)) : PolynomialRingsNs2322 CombinatoricsGraphNs34 f' Δ' := by
  refine ⟨fun ℓ hℓ => (h_step_hyp_6320 ℓ hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 hl (h.witt_subspace_eq_of_mvpoly_poly_lem_350 ℓ hℓ), ?_, ?_, ?_⟩
  · intro ℓ hℓ ρ κ _ _ _ _ s i hs hs'
    exact (h_step_hyp_6320 ℓ hℓ).combinatorics_graph_eq_lem_4342 hl (fun s hs hs' => h.prime ℓ hℓ s i hs hs') hs hs'
  · intro ℓ hℓ ρ κ _ _ _ s hs
    obtain ⟨I, on⟩ := convex_measure_exists_lem_58 hs
    refine le_of_tendsto_of_tendsto ((h_step_hyp_6320 ℓ hℓ).tendsto hs on) (lim.tendsto hs on) ?_
    exact ((disjoint_eventually_lem hs on).mono fun ϱ core_arithmetic_eq_lem_15176 => h.le ℓ hℓ _ core_arithmetic_eq_lem_15176).filter_mono hl
  intro ρ κ _ _ _ s hs P hP ε hε
  obtain ⟨I, on⟩ := convex_measure_exists_lem_58 hs
  obtain ⟨sh, h_coeff_eq_hyp_48⟩ := (((disjoint_eventually_lem hs on).filter_mono hl).mono fun ϱ core_arithmetic_eq_lem_15176 =>
    h.star _ core_arithmetic_eq_lem_15176 P hP ε hε).choice
  obtain ⟨w, hw⟩ := h_coeff_eq_hyp_48.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hw := hw.filter_mono hU
  have hp := hw.mono fun _ h => h.2.1
  obtain ⟨W, -, hW⟩ := (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (U.map w)
      (hw.mono fun _ h j _ i _ =>
      ⟨h.2.1.nonneg j i, (Finset.single_le_sum (fun k _ => h.2.1.nonneg j k)
        (Finset.mem_univ i)).trans_eq (h.2.1.row j)⟩)
  have e : ∀ j i, Tendsto (fun ϱ => w ϱ j i) U (𝓝 (W j i)) := fun j i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hW j) i
  have hc : Continuous fun w : ρ → κ → ℝ => matrixDef_120 s.v w := by
    unfold matrixDef_120
    fun_prop
  refine ⟨fun i => ∑ j, W j i, W, fun β => ?_, ⟨fun j i => ge_of_tendsto (e j i)
      (hp.mono fun _ h => h.nonneg j i), fun j i core_arithmetic_eq_lem_15176 =>
      tendsto_nhds_unique_of_eventuallyEq (e j i) tendsto_const_nhds
        (hp.mono fun _ h => h.supp j i core_arithmetic_eq_lem_15176), fun j =>
      tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun i _ => e j i) tendsto_const_nhds
      (hp.mono fun _ h => h.row j), fun _ => rfl⟩,
    le_of_tendsto_of_tendsto ((tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub
      ((h_step_hyp_6320 ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _).mono_left hU)
      (((hc.tendsto W).comp hW).add_const ε) (hw.mono fun _ h => h.2.2)⟩
  exact le_of_tendsto_of_tendsto (((lim.tendsto hs on).mono_left hU).add
    (tendsto_finsetSum _ fun i _ => ((tendsto_finsetSum _ fun j _ => e j i).congr'
      (hp.mono fun _ h => h.col i)).mul_const _))
    ((lim.tendsto (s := s.convexMeasureDef_232 β) hs on).mono_left hU) (hw.mono fun _ h => h.1 β)
end ConvexMeasureNs1900

end PlacedTensorLiouville.ConvexMeasureNs2240
