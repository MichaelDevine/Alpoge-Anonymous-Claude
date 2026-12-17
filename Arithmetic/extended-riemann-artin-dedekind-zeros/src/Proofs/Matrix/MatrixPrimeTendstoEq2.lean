module

public import Proofs.Measure.MeasureTendstoNhdsDefs2
import Proofs.Integration.IntegralMatrixTendsto

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs6875
open aux_sym_1917
set_option linter.unusedSectionVars false

variable {N : Type} [AuxClass N] [DecidableEq N] {ρ κ ρ' κ' : Type} {I I' : Finset N}

abbrev up (ϱ : ℝ) (I : Finset N) (s : aux_sym_10109 N ρ κ) : aux_sym_10109 N ρ κ := s.auxDef_11642 (lift ϱ I)

theorem eq_of_matrix_lem_250 (ϱ : ℝ) (s : aux_sym_10109 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : aux_sym_10109 N ρ' κ') :
    up ϱ I (s.aux_sym_55 u s') = (up ϱ I s).aux_sym_55 u (up ϱ I s') := by
  exact congrArg (aux_sym_10109.mk _ · _) (funext fun i => by cases i <;> rfl)
theorem aux_eq_lem_5988 (ϱ : ℝ) (x x' : aux_sym_1917 N) (ϑ : ℝ) :
    up ϱ I (aux_sym_10109.aux_sym_352 x x' ϑ) = aux_sym_10109.aux_sym_352 (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  exact congrArg (aux_sym_10109.mk _ · _) (funext fun b => by cases b <;> rfl)
theorem aux_lem_8854 {s : aux_sym_10109 N ρ κ} (h : s.aux_sym_7508 I) (le : I ⊆ I') : s.aux_sym_7508 I' :=
  fun i => (h i).aux_lem_256 le
theorem of_matrix_lem_176 {s : aux_sym_10109 N ρ κ} {s' : aux_sym_10109 N ρ' κ'} (h : s.aux_sym_7508 I) (h' : s'.aux_sym_7508 I)
    (u : Matrix ρ κ' ℤ) :
    (s.aux_sym_55 u s').aux_sym_7508 I := by
  rintro (i | i)
  exacts [h i, h' i]
theorem aux_lem_32893 {x x' : aux_sym_1917 N} (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) (ϑ : ℝ) :
    (aux_sym_10109.aux_sym_352 x x' ϑ).aux_sym_7508 I := by
  rintro (_ | _)
  exacts [h, h']
theorem aux_sym_10654 {Q : aux_sym_1917 N → Prop} {x x' : aux_sym_1917 N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (aux_sym_10109.aux_sym_352 x x' ϑ).AuxNs91 Q :=
  ⟨by rintro (_ | _); exacts [h, h'], fun _ => ⟨false, fun _ => rfl⟩⟩
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : aux_sym_10109 N ρ κ} {s' : aux_sym_10109 N ρ' κ'}

theorem aux_lem_3492 (hs : s.AuxNs91 AuxNs392) : ∃ I, s.aux_sym_7508 I :=
  aux_sym_1917.aux_lem_6477 s.x hs.1
theorem aux_exists_lem_108 (hs : s.AuxNs91 AuxNs392) (hs' : s'.AuxNs91 AuxNs392) : ∃ I, s.aux_sym_7508 I ∧ s'.aux_sym_7508 I := by
  obtain ⟨I, h⟩ := aux_lem_3492 hs
  obtain ⟨J, h'⟩ := aux_lem_3492 hs'
  exact ⟨I ∪ J, aux_lem_8854 h Finset.subset_union_left, aux_lem_8854 h' Finset.subset_union_right⟩
theorem eventually_lem_5 (hs : s.AuxNs91 AuxNs392) (on : s.aux_sym_7508 I) :
    ∀ᶠ ϱ : ℝ in atTop, (up ϱ I s).AuxNs91 aux_sym_1917.AuxNs423 :=
  (Filter.eventually_all.2 fun i => (on i).eventually_filter_lem_13).mono fun _ h => ⟨h, hs.2⟩
variable {f f' : auxDef_6965 N}

theorem eventually_filter_eq_lem_30 (hf : AuxNs263 aux_sym_1917.AuxNs423 f) (hs : s.AuxNs91 AuxNs392) (on : s.aux_sym_7508 I)
    {x' : aux_sym_1917 N} (aux_sym_10396 : x'.AuxNs6217 I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.auxDef_11642 fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [eventually_lem_5 hs on, aux_sym_10396.eventually_filter_lem_13, eventually_ge_atTop 0]
    with ϱ aux_sym_6589 hc h_step_2350
  exact (congrArg (fun x => f (aux_sym_10109.mk s.v x s.β)) (funext fun i => aux_lem_11425 (on i) aux_sym_10396 hd h_step_2350)).trans
    (hf.context (up ϱ I s) I I' (x'.lift ϱ I') aux_sym_6589 (fun i => (on i).lift h_step_2350) hc (aux_sym_10396.lift h_step_2350) hd)

private theorem eventually_filter_eq_of_finset_lem_2 (hf : AuxNs263 aux_sym_1917.AuxNs423 f) (hs : s.AuxNs91 AuxNs392) (on : s.aux_sym_7508 I)
    (J : Finset N) : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ J) s) = f (up ϱ I s) := by
  have h := eventually_filter_eq_lem_30 hf hs on (aux_lem_14245 (I := J \ I)) Finset.disjoint_sdiff
  cases s
  simpa [aux_sym_10109.auxDef_11642, aux_sym_627] using h
theorem eventually_filter_eq_lem_17 (hf : AuxNs263 aux_sym_1917.AuxNs423 f) (hs : s.AuxNs91 AuxNs392) (on : s.aux_sym_7508 I)
    (aux_sym_10396 : s.aux_sym_7508 I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  filter_upwards [eventually_filter_eq_of_finset_lem_2 hf hs on I', eventually_filter_eq_of_finset_lem_2 hf hs aux_sym_10396 I] with ϱ h h'
  rw [Finset.union_comm] at h'
  exact h.symm.trans h'
structure AuxNs5919 (l : Filter ℝ) (f f' : auxDef_6965 N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : aux_sym_10109 N ρ κ} {I : Finset N},
    s.AuxNs91 AuxNs392 → s.aux_sym_7508 I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def filterDef_9 (l : Filter ℝ) (f : auxDef_6965 N) : auxDef_6965 N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.aux_sym_7508) s)

variable {l : Filter ℝ}

theorem of_tendsto_nhds_lem_9 (hl : l ≤ atTop) (hf : AuxNs263 aux_sym_1917.AuxNs423 f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : aux_sym_10109 N ρ κ} {I : Finset N},
      s.AuxNs91 AuxNs392 → s.aux_sym_7508 I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) :
    AuxNs5919 l f (filterDef_9 l f) := by
  refine ⟨fun hs on => ?_⟩
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hε := Classical.epsilon_spec ⟨_, on⟩
  obtain ⟨a, ha⟩ := conv hs hε
  unfold filterDef_9
  rw [ha.limUnder_eq]
  exact ha.congr' ((eventually_filter_eq_lem_17 hf hs hε on).filter_mono hl)
namespace AuxNs5919
variable [l.NeBot] (lim : AuxNs5919 l f f') (hl : l ≤ atTop)
include lim hl

private theorem aux_eq_lem_2262 (hs : s.AuxNs91 AuxNs392) (on : s.aux_sym_7508 I) {g : ℝ → ℝ} {a : ℝ}
    (hg : Tendsto g l (𝓝 a)) (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = g ϱ) : f' s = a :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (h.filter_mono hl)) hg

theorem eq (hs : s.AuxNs91 AuxNs392) (hs' : s'.AuxNs91 AuxNs392) (on : s.aux_sym_7508 I) (aux_sym_10396 : s'.aux_sym_7508 I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  lim.aux_eq_lem_2262 hl hs on (lim.tendsto hs' aux_sym_10396) h
theorem le (hs : s.AuxNs91 AuxNs392) (hs' : s'.AuxNs91 AuxNs392) (on : s.aux_sym_7508 I) (aux_sym_10396 : s'.aux_sym_7508 I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' aux_sym_10396) (h.filter_mono hl)
theorem move (hf : AuxNs263 aux_sym_1917.AuxNs423 f) (s : aux_sym_10109 N ρ κ) (g : Equiv.Perm (auxDef_77 N))
    (hs : s.AuxNs91 AuxNs392)
    (hg : AuxNs4763 g) : f' (s.auxDef_11642 (aux_sym_1917.move g)) = f' s := by
  obtain ⟨J, aux_sym_5952⟩ := hg
  obtain ⟨I, hI⟩ := aux_lem_3492 hs
  have hK : Renaming g (I ∪ J) := aux_sym_5952.mono Finset.subset_union_right
  have on : s.aux_sym_7508 (I ∪ J) := aux_lem_8854 hI Finset.subset_union_left
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨J, aux_sym_5952⟩, hs.2⟩ hs
    (fun i => (on i).move hK.eq_of_finset_lem_403.1 hK.eq_of_finset_lem_403.2) on ?_
  filter_upwards [eventually_lem_5 hs on] with ϱ aux_sym_6589
  exact (congrArg (fun x => f (aux_sym_10109.mk s.v x s.β))
    (funext fun i => (aux_eq_lem_11179 hK ϱ (s.x i)).symm)).trans
    (hf.move _ g aux_sym_6589 ⟨_, hK⟩)
theorem aux_sym_8186 (hf : AuxNs263 aux_sym_1917.AuxNs423 f) : AuxNs263 AuxNs392 f' := by
  refine ⟨fun s s' hs hs' => ?_, fun x β hx => ?_, fun s s' p p' q hs hs' hpp hpp' aux_sym_6589 hq => ?_,
    fun s u s' hs hs' hb => ?_, fun s g hs hg => lim.move hl hf s g hs hg,
    fun s I I' x' hs on _ aux_sym_10396 hd => ?_, fun s c hs => ?_⟩
  · obtain ⟨I, on, aux_sym_10396⟩ := aux_exists_lem_108 hs hs'
    refine lim.aux_eq_lem_2262 hl (hs.aux_sym_39 hs') (of_matrix_lem_176 on aux_sym_10396 0)
      ((lim.tendsto hs on).add (lim.tendsto hs' aux_sym_10396)) ?_
    filter_upwards [eventually_lem_5 hs on, eventually_lem_5 hs' aux_sym_10396] with ϱ aux_sym_6589 hv'
    rw [aux_sym_10109.aux_sym_39, eq_of_matrix_lem_250]
    exact hf.add _ _ aux_sym_6589 hv'
  · have hs := aux_sym_10109.aux_lem_4578 hx β
    obtain ⟨I, on⟩ := aux_lem_3492 hs
    refine lim.aux_eq_lem_2262 hl hs on tendsto_const_nhds ?_
    filter_upwards [eventually_lem_5 hs on] with ϱ aux_sym_6589
    exact hf.diag (fun j => (x j).lift ϱ I) β aux_sym_6589.1
  · obtain ⟨I, on, aux_sym_10396⟩ := aux_exists_lem_108 hs hs'
    refine lim.le hl hs' hs aux_sym_10396 on ?_
    filter_upwards [eventually_lem_5 hs on, eventually_lem_5 hs' aux_sym_10396] with ϱ h₁ h₂
    exact hf.mono _ _ p p' q h₁ h₂ hpp hpp' aux_sym_6589 fun i i' hi =>
      ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  · obtain ⟨I, on, aux_sym_10396⟩ := aux_exists_lem_108 hs hs'
    refine lim.le hl (hs.aux_sym_39 hs') hb (of_matrix_lem_176 on aux_sym_10396 0) (of_matrix_lem_176 on aux_sym_10396 u) ?_
    filter_upwards [eventually_lem_5 hs on, eventually_lem_5 hs' aux_sym_10396,
      eventually_lem_5 hb (of_matrix_lem_176 on aux_sym_10396 u)] with ϱ h₁ h₂ h₃
    simp only [aux_sym_10109.aux_sym_39, eq_of_matrix_lem_250] at *
    exact hf.aux_sym_9805 _ u _ h₁ h₂ h₃
  · exact lim.eq hl ⟨fun i => ⟨_, (on i).add aux_sym_10396 hd⟩, hs.2⟩ hs (fun i => (on i).add aux_sym_10396 hd) on
      (eventually_filter_eq_lem_30 hf hs on aux_sym_10396 hd)
  · obtain ⟨I, on⟩ := aux_lem_3492 hs
    refine lim.aux_eq_lem_2262 hl (s := s.aux_sym_2890 fun i => s.β i + c) hs on
      ((lim.tendsto hs on).add_const _) ?_
    filter_upwards [eventually_lem_5 hs on] with ϱ aux_sym_6589
    exact hf.raise _ c aux_sym_6589
theorem aux_decl_835 [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : aux_sym_10109 N ρ κ, s.AuxNs91 aux_sym_1917.AuxNs423 → (s.aux_decl_835 i q c).AuxNs91 aux_sym_1917.AuxNs423 →
      f (s.aux_decl_835 i q c) = f s)
    (hs : s.AuxNs91 AuxNs392) (hs' : (s.aux_decl_835 i q c).AuxNs91 AuxNs392) : f' (s.aux_decl_835 i q c) = f' s := by
  obtain ⟨I, on⟩ := aux_lem_3492 hs
  refine lim.eq hl hs' hs on on ?_
  filter_upwards [eventually_lem_5 hs on, eventually_lem_5 hs' on] with ϱ aux_sym_6589 hv'
  exact hf _ aux_sym_6589 hv'
theorem aux_sym_1155 {Δ Δ' : ℕ → auxDef_6965 N} (h : AuxNs6835 aux_sym_1917.AuxNs423 f Δ)
    (h_step_5520 : ∀ ℓ : ℕ, ℓ.Prime → AuxNs5919 l (Δ ℓ) (Δ' ℓ)) : AuxNs6835 AuxNs392 f' Δ' := by
  refine ⟨fun ℓ hℓ => (h_step_5520 ℓ hℓ).aux_sym_8186 hl (h.aux_sym_8186 ℓ hℓ), ?_, ?_, ?_⟩
  · intro ℓ hℓ ρ κ _ _ _ _ s i hs hs'
    exact (h_step_5520 ℓ hℓ).aux_decl_835 hl (fun s hs hs' => h.prime ℓ hℓ s i hs hs') hs hs'
  · intro ℓ hℓ ρ κ _ _ _ s hs
    obtain ⟨I, on⟩ := aux_lem_3492 hs
    refine le_of_tendsto_of_tendsto ((h_step_5520 ℓ hℓ).tendsto hs on) (lim.tendsto hs on) ?_
    exact ((eventually_lem_5 hs on).mono fun ϱ aux_sym_6589 => h.le ℓ hℓ _ aux_sym_6589).filter_mono hl
  intro ρ κ _ _ _ s hs P hP ε hε
  obtain ⟨I, on⟩ := aux_lem_3492 hs
  obtain ⟨sh, h_step_45126⟩ := (((eventually_lem_5 hs on).filter_mono hl).mono fun ϱ aux_sym_6589 =>
    h.star _ aux_sym_6589 P hP ε hε).choice
  obtain ⟨w, hw⟩ := h_step_45126.choice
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
  have hc : Continuous fun w : ρ → κ → ℝ => matrixLogSumDef s.v w := by
    unfold matrixLogSumDef
    fun_prop
  refine ⟨fun i => ∑ j, W j i, W, fun β => ?_, ⟨fun j i => ge_of_tendsto (e j i)
      (hp.mono fun _ h => h.nonneg j i), fun j i aux_sym_6589 =>
      tendsto_nhds_unique_of_eventuallyEq (e j i) tendsto_const_nhds
        (hp.mono fun _ h => h.supp j i aux_sym_6589), fun j =>
      tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun i _ => e j i) tendsto_const_nhds
      (hp.mono fun _ h => h.row j), fun _ => rfl⟩,
    le_of_tendsto_of_tendsto ((tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub
      ((h_step_5520 ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _).mono_left hU)
      (((hc.tendsto W).comp hW).add_const ε) (hw.mono fun _ h => h.2.2)⟩
  exact le_of_tendsto_of_tendsto (((lim.tendsto hs on).mono_left hU).add
    (tendsto_finsetSum _ fun i _ => ((tendsto_finsetSum _ fun j _ => e j i).congr'
      (hp.mono fun _ h => h.col i)).mul_const _))
    ((lim.tendsto (s := s.aux_sym_2890 β) hs on).mono_left hU) (hw.mono fun _ h => h.1 β)
end AuxNs5919

end aux_sym_4249.AuxNs6875
