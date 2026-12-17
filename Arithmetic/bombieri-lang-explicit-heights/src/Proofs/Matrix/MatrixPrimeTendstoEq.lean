module

public import Proofs.Measure.MeasureTendstoNhdsDefs2
import Proofs.Matrix.MatrixTendstoNhds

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
  simp only [aux_sym_10109.aux_sym_55, aux_sym_10109.auxDef_11642, aux_sym_10109.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem aux_eq_lem_5988 (ϱ : ℝ) (x x' : aux_sym_1917 N) (ϑ : ℝ) :
    up ϱ I (aux_sym_10109.aux_sym_352 x x' ϑ) = aux_sym_10109.aux_sym_352 (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  simp only [aux_sym_10109.aux_sym_352, aux_sym_10109.auxDef_11642, apply_ite (lift ϱ I)]

theorem aux_lem_8854 {s : aux_sym_10109 N ρ κ} (h : s.aux_sym_7508 I) (le : I ⊆ I') : s.aux_sym_7508 I' := fun i => (h i).aux_lem_256 le

theorem of_matrix_lem_176 {s : aux_sym_10109 N ρ κ} {s' : aux_sym_10109 N ρ' κ'} (h : s.aux_sym_7508 I) (h' : s'.aux_sym_7508 I) (u : Matrix ρ κ' ℤ) :
    (s.aux_sym_55 u s').aux_sym_7508 I := by
  rintro (i | i)
  exacts [h i, h' i]

theorem aux_lem_32893 {x x' : aux_sym_1917 N} (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) (ϑ : ℝ) : (aux_sym_10109.aux_sym_352 x x' ϑ).aux_sym_7508 I := by
  rintro (_ | _)
  exacts [h, h']

theorem aux_sym_10654 {Q : aux_sym_1917 N → Prop} {x x' : aux_sym_1917 N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (aux_sym_10109.aux_sym_352 x x' ϑ).AuxNs91 Q := aux_sym_10109.aux_lem_12895 h h' 0 ϑ

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : aux_sym_10109 N ρ κ} {s' : aux_sym_10109 N ρ' κ'}

theorem aux_lem_3492 (hs : s.AuxNs91 AuxNs392) : ∃ I, s.aux_sym_7508 I := aux_lem_6477 s.x hs.1

theorem aux_exists_lem_108 (hs : s.AuxNs91 AuxNs392) (hs' : s'.AuxNs91 AuxNs392) : ∃ I, s.aux_sym_7508 I ∧ s'.aux_sym_7508 I :=
  let ⟨I, h⟩ := aux_lem_3492 hs
  let ⟨I', h'⟩ := aux_lem_3492 hs'
  ⟨I ∪ I', aux_lem_8854 h Finset.subset_union_left, aux_lem_8854 h' Finset.subset_union_right⟩

theorem eventually_lem_5 (hs : s.AuxNs91 AuxNs392) (on : s.aux_sym_7508 I) : ∀ᶠ ϱ : ℝ in atTop, (up ϱ I s).AuxNs91 aux_sym_1917.AuxNs423 :=
  (eventually_all.2 fun i => (on i).eventually_filter_lem_13).mono fun _ h => ⟨h, hs.2⟩

variable {f f' : auxDef_6965 N}

theorem eventually_filter_eq_lem_30 (hf : AuxNs263 aux_sym_1917.AuxNs423 f) (hs : s.AuxNs91 AuxNs392) (on : s.aux_sym_7508 I) {x' : aux_sym_1917 N} (aux_sym_10396 : x'.AuxNs6217 I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.auxDef_11642 fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [eventually_lem_5 hs on, aux_sym_10396.eventually_filter_lem_13, eventually_ge_atTop 0] with ϱ valid chain h_step_2350
  rw [← hf.context _ I I' _ valid (fun i => (on i).lift h_step_2350) chain (aux_sym_10396.lift h_step_2350) hd]
  simp only [aux_sym_10109.auxDef_11642, fun i => aux_lem_11425 (on i) aux_sym_10396 hd h_step_2350]

theorem eventually_filter_eq_lem_17 (hf : AuxNs263 aux_sym_1917.AuxNs423 f) (hs : s.AuxNs91 AuxNs392) (on : s.aux_sym_7508 I) (aux_sym_10396 : s.aux_sym_7508 I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  have aux_sym_6938 : ∀ {A B : Finset N}, s.aux_sym_7508 A → ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (A ∪ B) s) = f (up ϱ A s) := fun {A B} h => by
    simpa only [aux_sym_627, Finset.union_sdiff_self_eq_union] using!
      eventually_filter_eq_lem_30 hf hs h (aux_lem_14245 (I := B \ A)) Finset.disjoint_sdiff
  filter_upwards [aux_sym_6938 (B := I') on, aux_sym_6938 (B := I) aux_sym_10396] with ϱ e e'
  rw [← e, ← e', Finset.union_comm]

structure AuxNs5919 (l : Filter ℝ) (f f' : auxDef_6965 N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : aux_sym_10109 N ρ κ} {I : Finset N},
    s.AuxNs91 AuxNs392 → s.aux_sym_7508 I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def filterDef_9 (l : Filter ℝ) (f : auxDef_6965 N) : auxDef_6965 N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.aux_sym_7508) s)

variable {l : Filter ℝ}

theorem of_tendsto_nhds_lem_9 (hl : l ≤ atTop) (hf : AuxNs263 aux_sym_1917.AuxNs423 f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : aux_sym_10109 N ρ κ} {I : Finset N},
      s.AuxNs91 AuxNs392 → s.aux_sym_7508 I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) : AuxNs5919 l f (filterDef_9 l f) where
  tendsto hs on :=
    have h_step_34475 := Classical.epsilon_spec (aux_lem_3492 hs)
    (tendsto_nhds_limUnder (conv hs h_step_34475)).congr' (hl (eventually_filter_eq_lem_17 hf hs h_step_34475 on))

namespace AuxNs5919
variable [l.NeBot] (lim : AuxNs5919 l f f') (hl : l ≤ atTop)
include lim hl

theorem eq (hs : s.AuxNs91 AuxNs392) (hs' : s'.AuxNs91 AuxNs392) (on : s.aux_sym_7508 I) (aux_sym_10396 : s'.aux_sym_7508 I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (hl h)) (lim.tendsto hs' aux_sym_10396)

theorem le (hs : s.AuxNs91 AuxNs392) (hs' : s'.AuxNs91 AuxNs392) (on : s.aux_sym_7508 I) (aux_sym_10396 : s'.aux_sym_7508 I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' aux_sym_10396) (hl h)

theorem move (hf : AuxNs263 aux_sym_1917.AuxNs423 f) (s : aux_sym_10109 N ρ κ) (g : Equiv.Perm (auxDef_77 N)) (hs : s.AuxNs91 AuxNs392)
    (hg : AuxNs4763 g) : f' (s.auxDef_11642 (aux_sym_1917.move g)) = f' s := by
  obtain ⟨A, aux_sym_9758⟩ := hg
  obtain ⟨B, on⟩ := aux_lem_3492 hs
  replace aux_sym_9758 := aux_sym_9758.mono (Finset.subset_union_left (s₂ := B))
  replace on := aux_lem_8854 on (Finset.subset_union_right (s₁ := A))
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨_, aux_sym_9758⟩, hs.2⟩ hs
    (fun i => (on i).move aux_sym_9758.eq_of_finset_lem_403.1 aux_sym_9758.eq_of_finset_lem_403.2) on ((eventually_lem_5 hs on).mono fun ϱ valid => ?_)
  rw [← hf.move _ g valid ⟨_, aux_sym_9758⟩]
  simp only [aux_sym_10109.auxDef_11642, aux_eq_lem_11179 aux_sym_9758]

theorem aux_sym_8186 (hf : AuxNs263 aux_sym_1917.AuxNs423 f) : AuxNs263 AuxNs392 f' where
  add s s' hs hs' := by
    obtain ⟨I, on, aux_sym_10396⟩ := aux_exists_lem_108 hs hs'
    refine tendsto_nhds_unique ((lim.tendsto (hs.aux_sym_39 hs') (of_matrix_lem_176 on aux_sym_10396 0)).congr' (hl ?_))
      ((lim.tendsto hs on).add (lim.tendsto hs' aux_sym_10396))
    filter_upwards [eventually_lem_5 hs on, eventually_lem_5 hs' aux_sym_10396] with ϱ valid valid'
    rw [aux_sym_10109.aux_sym_39, eq_of_matrix_lem_250]
    exact hf.add _ _ valid valid'
  diag x β hx := by
    have hs := aux_sym_10109.aux_lem_4578 hx β
    obtain ⟨I, on⟩ := aux_lem_3492 hs
    exact tendsto_nhds_unique ((lim.tendsto hs on).congr'
      (hl ((eventually_lem_5 hs on).mono fun ϱ valid => hf.diag _ β valid.1))) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' aux_sym_6589 hq := by
    obtain ⟨I, on, aux_sym_10396⟩ := aux_exists_lem_108 hs hs'
    refine lim.le hl hs' hs aux_sym_10396 on ?_
    filter_upwards [eventually_lem_5 hs on, eventually_lem_5 hs' aux_sym_10396] with ϱ valid valid'
    exact hf.mono _ _ p p' q valid valid' e e' aux_sym_6589 fun i i' hi => ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  aux_sym_9805 s u s' hs hs' hb := by
    obtain ⟨I, on, aux_sym_10396⟩ := aux_exists_lem_108 hs hs'
    refine lim.le hl (hs.aux_sym_39 hs') hb (of_matrix_lem_176 on aux_sym_10396 0) (of_matrix_lem_176 on aux_sym_10396 u) ?_
    filter_upwards [eventually_lem_5 hs on, eventually_lem_5 hs' aux_sym_10396, eventually_lem_5 hb (of_matrix_lem_176 on aux_sym_10396 u)]
      with ϱ valid valid' block
    rw [eq_of_matrix_lem_250] at block
    rw [aux_sym_10109.aux_sym_39, eq_of_matrix_lem_250, eq_of_matrix_lem_250]
    exact hf.aux_sym_9805 _ u _ valid valid' block
  move s g hs hg := lim.move hl hf s g hs hg
  context s I I' x' hs on _ aux_sym_10396 hd :=
    lim.eq hl ⟨fun i => ⟨_, (on i).add aux_sym_10396 hd⟩, hs.2⟩ hs (fun i => (on i).add aux_sym_10396 hd) on
      (eventually_filter_eq_lem_30 hf hs on aux_sym_10396 hd)
  raise s c hs := by
    obtain ⟨I, on⟩ := aux_lem_3492 hs
    exact tendsto_nhds_unique ((lim.tendsto (s := s.aux_sym_2890 fun i => s.β i + c) hs on).congr'
      (hl ((eventually_lem_5 hs on).mono fun ϱ valid => hf.raise _ c valid))) ((lim.tendsto hs on).add_const _)

theorem aux_decl_835 [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : aux_sym_10109 N ρ κ, s.AuxNs91 aux_sym_1917.AuxNs423 → (s.aux_decl_835 i q c).AuxNs91 aux_sym_1917.AuxNs423 → f (s.aux_decl_835 i q c) = f s)
    (hs : s.AuxNs91 AuxNs392) (hs' : (s.aux_decl_835 i q c).AuxNs91 AuxNs392) : f' (s.aux_decl_835 i q c) = f' s :=
  let ⟨_, on⟩ := aux_lem_3492 hs
  lim.eq hl hs' hs on on ((eventually_lem_5 hs on).mono fun _ valid => hf _ valid ⟨valid.1, hs'.2⟩)

theorem aux_sym_1155 {Δ Δ' : ℕ → auxDef_6965 N} (h : AuxNs6835 aux_sym_1917.AuxNs423 f Δ)
    (h_step_5520 : ∀ ℓ : ℕ, ℓ.Prime → AuxNs5919 l (Δ ℓ) (Δ' ℓ)) : AuxNs6835 AuxNs392 f' Δ' where
  aux_sym_8186 ℓ hℓ := (h_step_5520 ℓ hℓ).aux_sym_8186 hl (h.aux_sym_8186 ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ _ i := (h_step_5520 ℓ hℓ).aux_decl_835 hl fun s => h.prime ℓ hℓ s i
  le ℓ hℓ _ _ _ _ _ _ hs :=
    let ⟨_, on⟩ := aux_lem_3492 hs
    le_of_tendsto_of_tendsto ((h_step_5520 ℓ hℓ).tendsto hs on) (lim.tendsto hs on)
      (hl ((eventually_lem_5 hs on).mono fun _ valid => h.le ℓ hℓ _ valid))
  star s hs P hP ε hε := by
    obtain ⟨I, on⟩ := aux_lem_3492 hs
    obtain ⟨sh, w, share, aux_sym_8509, aux_sym_4185⟩ := sum_le_of_matrix_tendsto_lem l s.v s.β
      (fun ϱ β => f (up ϱ I (s.aux_sym_2890 β))) (fun β => f' (s.aux_sym_2890 β))
      (fun ϱ => ∑ ℓ ∈ P, Real.log ℓ * (f (up ϱ I s) - Δ ℓ (up ϱ I s)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s := s.aux_sym_2890 β) hs on)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub ((h_step_5520 ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _)
      (hl ((eventually_lem_5 hs on).mono fun _ valid => h.star _ valid P hP))
    exact ⟨sh, w, share, aux_sym_8509, aux_sym_4185.trans (le_add_of_nonneg_right hε.le)⟩
end AuxNs5919

end aux_sym_4249.AuxNs6875
