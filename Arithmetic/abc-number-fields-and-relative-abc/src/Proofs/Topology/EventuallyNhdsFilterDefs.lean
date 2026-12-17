module

public import Proofs.Finset.FinsetComap

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs2160
open AuxNs2836 aux_sym_1917

structure AuxNs1718 {α : Type*} (f : ℝ → α) : Prop where
  finite : (Set.range f).Finite
  left : ∀ t, ∀ᶠ s in 𝓝[≤] t, f s = f t

namespace AuxNs1718
variable {α β γ : Type*} {f : ℝ → α} {g : ℝ → β}

theorem const (a : α) : AuxNs1718 fun _ : ℝ => a :=
  ⟨(Set.finite_singleton a).subset (by rintro _ ⟨_, rfl⟩; rfl), fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : AuxNs1718 f) (hg : AuxNs1718 g) (φ : α → β → γ) : AuxNs1718 fun t => φ (f t) (g t) where
  finite := (hf.finite.image2 φ hg.finite).subset (by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, rfl⟩)
  left t := by
    filter_upwards [hf.left t, hg.left t] with s h₁ h₂
    rw [h₁, h₂]

theorem map (hf : AuxNs1718 f) (φ : α → γ) : AuxNs1718 fun t => φ (f t) := hf.map₂ hf fun a _ => φ a

theorem aux_sym_23 (c : ℝ) : AuxNs1718 fun t : ℝ => t ≤ c where
  finite := Set.toFinite _
  left t := by
    rcases le_or_gt t c with h | h
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      exact propext (iff_of_true (hs.trans h) h)
    · filter_upwards [Ioc_mem_nhdsLE h] with s hs
      exact propext (iff_of_false hs.1.not_ge h.not_ge)

theorem aux_lem_591 {f' : ℝ → α} (hf : AuxNs1718 f) (hf' : AuxNs1718 f') (c : ℝ) : AuxNs1718 fun t => if t ≤ c then f t else f' t := by
  classical
  convert (aux_sym_23 c).map₂ (hf.map₂ hf' Prod.mk) fun p z => if p then z.1 else z.2

theorem comp (hf : AuxNs1718 f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : AuxNs1718 fun t => f (φ t) where
  finite := hf.finite.subset (Set.range_comp_subset_range φ f)
  left t :=
    have maps : Set.MapsTo φ (Set.Iic t) (Set.Iic (φ t)) := fun _ hs => hm hs
    (hc.continuousWithinAt.tendsto_nhdsWithin maps).eventually (hf.left (φ t))

theorem aux_eq_lem_5133 (hf : AuxNs1718 f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by simpa using hs)⟩

end AuxNs1718

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [AuxClass N] [DecidableEq N] {I I' : Finset N} {x x' : aux_sym_1917 N} {Y Y' : ℝ → aux_sym_384 N}

theorem aux_lem_7905 (h : x.AuxNs6217 I) : AuxNs1718 x where
  finite := h.finite
  left t := by
    obtain ⟨ε, hε, h⟩ := h.left t
    filter_upwards [Ioc_mem_nhdsLE (sub_lt_self t hε)] with s hs using h s hs

structure AuxNs2574 (I : Finset N) (Y : ℝ → aux_sym_384 N) : Prop where
  aux_sym_3831 : AuxNs1718 Y
  mono : Monotone Y
  on : ∀ t, (Y t).aux_sym_7508 I
  low : ∃ t, Y t ≤ aux_sym_3124 I
  high : ∃ t, Y t = ⊤

def finsetDef_48 (I : Finset N) (Y : ℝ → aux_sym_384 N) : aux_sym_1917 N := fun t => if t ≤ 0 then Y t ⊓ aux_sym_90 I else Y t

theorem of_finset_lem_96 (x : aux_sym_1917 N) (I : Finset N) (t : ℝ) : (x.aux_decl_158 I t).aux_sym_7508 I := le_sup_right

theorem aux_eq_lem_11108 (h : ∀ t, (Y t).aux_sym_7508 I) : (finsetDef_48 I Y).aux_decl_158 I = Y := by
  funext t
  rw [aux_sym_1917.aux_decl_158, finsetDef_48]
  split_ifs
  exacts [aux_eq_lem_6426 (h t), sup_eq_left.2 (h t)]

theorem aux_eq_lem_650 (h : x.AuxNs6217 I) : finsetDef_48 I (x.aux_decl_158 I) = x := by
  funext t
  rw [finsetDef_48]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem aux_lem_1359 (h : x.AuxNs6217 I) : AuxNs2574 I (x.aux_decl_158 I) where
  aux_sym_3831 := (aux_lem_7905 h).map (· ⊔ aux_sym_3124 I)
  mono _ _ st := sup_le_sup_right (h.mono st) _
  on := of_finset_lem_96 x I
  low := h.low.imp fun t ht => by rw [aux_sym_1917.aux_decl_158, ht, bot_sup_eq]
  high := h.high.imp fun t ht => by rw [aux_sym_1917.aux_decl_158, ht, top_sup_eq]

theorem AuxNs2574.aux_lem_12663 (h : AuxNs2574 I Y) : (finsetDef_48 I Y).AuxNs6217 I := by
  have aux_sym_3831 : AuxNs1718 (finsetDef_48 I Y) := (h.aux_sym_3831.map (· ⊓ aux_sym_90 I)).aux_lem_591 h.aux_sym_3831 0
  refine ⟨fun s t st => ?_, aux_sym_3831.finite, aux_sym_3831.aux_eq_lem_5133, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [finsetDef_48, finsetDef_48]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono st), inf_le_left.trans (h.mono st), absurd (st.trans ht) hs, h.mono st]
  · obtain ⟨t, ht⟩ := h.low
    exact ⟨min t 0, (ite_eq_left (min_le_right _ _)).trans (aux_eq_lem_12733 ((h.mono (min_le_left _ _)).trans ht))⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨max t 1, (ite_eq_right (zero_lt_one.trans_le (le_max_right _ _)).not_ge).trans
      (top_le_iff.1 (ht.ge.trans (h.mono (le_max_left _ _))))⟩
  · rw [finsetDef_48, ite_eq_right ht.not_ge]
    exact h.on t
  · rw [aux_eq_lem_11108 h.on, finsetDef_48, ite_eq_left ht]

theorem AuxNs2574.comp (h : AuxNs2574 I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    AuxNs2574 I fun t => Y (φ t) :=
  ⟨h.aux_sym_3831.comp hc hm, h.mono.comp hm, fun _ => h.on _, hs.exists.1 h.low, hs.exists.1 h.high⟩

theorem AuxNs2574.aux_decl_208 (h : AuxNs2574 I Y) (h' : AuxNs2574 I' Y') : AuxNs2574 (I ∪ I') fun t => Y t ⊓ Y' t where
  aux_sym_3831 := h.aux_sym_3831.map₂ h'.aux_sym_3831 (· ⊓ ·)
  mono := h.mono.inf h'.mono
  on t := aux_lem_26568 (h.on t) (h'.on t)
  low := by
    obtain ⟨t, ht⟩ := h.low
    obtain ⟨t', ht'⟩ := h'.low
    refine ⟨min t t', fun a b e => aux_iff_lem_2007.2 fun n hn => ?_⟩
    rcases Finset.mem_union.1 hn with hn | hn
    exacts [aux_iff_lem_2007.1 (ht (h.mono (min_le_left _ _) e.1)) n hn,
      aux_iff_lem_2007.1 (ht' (h'.mono (min_le_right _ _) e.2)) n hn]
  high := by
    obtain ⟨t, ht⟩ := h.high
    obtain ⟨t', ht'⟩ := h'.high
    exact ⟨max t t', top_le_iff.1 (le_inf (ht.ge.trans (h.mono (le_max_left _ _)))
      (ht'.ge.trans (h'.mono (le_max_right _ _))))⟩

theorem aux_le_lem_6504 {Z : aux_sym_384 N} (h : Z.aux_sym_7508 I) (a b : ℝ) (hab : a ≤ b) :
    AuxNs2574 I fun t => if t ≤ a then aux_sym_3124 I else if t ≤ b then Z else ⊤ where
  aux_sym_3831 := (AuxNs1718.const _).aux_lem_591 ((AuxNs1718.const _).aux_lem_591 (AuxNs1718.const _) b) a
  mono s t st := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact h | (exfalso; linarith)
  on t := by
    split_ifs
    exacts [le_rfl, h, le_top]
  low := ⟨a, (ite_eq_left le_rfl).le⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem aux_lem_25490 (Z : aux_sym_384 N) (I : Finset N) :
    F Z = finsetDef_48 I fun t => if t ≤ 0 then aux_sym_3124 I else if t ≤ 1 then Z else ⊤ := by
  funext t
  rw [F, finsetDef_48]
  split_ifs
  exacts [aux_eq_lem_15359.symm, rfl, rfl]

theorem le_of_finset_lem_133 (Z : aux_sym_384 N) (I : Finset N) :
    aux_sym_8411 Z I = finsetDef_48 I fun t => if t ≤ -1 then aux_sym_3124 I else if t ≤ 0 then Z else ⊤ := by
  funext t
  rw [aux_sym_8411, finsetDef_48]
  split_ifs
  exacts [aux_eq_lem_15359.symm, by exfalso; linarith, rfl, rfl]

theorem aux_lem_280 (ϱ : ℝ) (I : Finset N) (x : aux_sym_1917 N) : x.lift ϱ I = finsetDef_48 I fun t => x.aux_decl_158 I (t - ϱ) := rfl

theorem aux_iff_lem_926 {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by rw [div_le_iff₀ hξ, zero_mul]

theorem aux_eq_lem_11150 {ξ : ℝ} (hξ : 0 < ξ) : (finsetDef_48 I Y).aux_sym_226 ξ = finsetDef_48 I fun t => Y (t / ξ) := by
  funext t
  simp only [aux_sym_226, finsetDef_48, aux_iff_lem_926 hξ]

theorem aux_eq_lem_14977 (h : ∀ t, (Y t).aux_sym_7508 I) (h' : ∀ t, (Y' t).aux_sym_7508 I') (hd : Disjoint I I') :
    (finsetDef_48 I Y).add (finsetDef_48 I' Y') = finsetDef_48 (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [add, finsetDef_48]
  split_ifs
  exacts [aux_eq_lem_7346 (h t) (h' t) hd, rfl]

theorem aux_eq_lem_3052 {g : Equiv.Perm (auxDef_77 N)} (h : (aux_sym_90 I).move g = aux_sym_90 I') :
    (finsetDef_48 I Y).move g = finsetDef_48 I' fun t => (Y t).move g := by
  funext t
  simp only [aux_sym_1917.move, finsetDef_48]
  split_ifs
  exacts [by rw [aux_sym_384.aux_eq_lem_387, h], rfl]

theorem AuxNs2574.move (h : AuxNs2574 I Y) {g : Equiv.Perm (auxDef_77 N)} (hg : (aux_sym_3124 I).move g = aux_sym_3124 I') :
    AuxNs2574 I' fun t => (Y t).move g where
  aux_sym_3831 := h.aux_sym_3831.map _
  mono := (aux_mono_lem_44 g).comp h.mono
  on t := hg.ge.trans (aux_mono_lem_44 g (h.on t))
  low := h.low.imp fun _ ht => (aux_mono_lem_44 g ht).trans hg.le
  high := h.high.imp fun _ ht => by rw [ht, aux_eq_lem_16312]

theorem aux_eq_lem_278 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') :
    x.add x' = finsetDef_48 (I ∪ I') fun t => x.aux_decl_158 I t ⊓ x'.aux_decl_158 I' t := by
  rw [← aux_eq_lem_14977 (of_finset_lem_96 x I) (of_finset_lem_96 x' I') hd, aux_eq_lem_650 h, aux_eq_lem_650 h']

theorem aux_lem_29409 (h : x.AuxNs6217 I) (h' : x.AuxNs6217 I') : x.AuxNs6217 (I ∩ I') := by
  refine ⟨h.mono, h.finite, h.left, h.low, h.high, fun t ht => aux_lem_4957 (h.pos t ht) (h'.pos t ht), fun t ht => ?_⟩
  have h_step_9600 : ∀ {J}, x.AuxNs6217 J → AuxNs5469 J (x t) := fun aux_sym_5952 => aux_sym_5952.neg t ht ▸ aux_lem_6793 (of_finset_lem_96 x _ t)
  exact ((h_step_9600 h).aux_lem_4 (h_step_9600 h')).aux_eq_lem_8196
    (aux_le_lem_2438 ((h.neg t ht).le.trans inf_le_right) ((h'.neg t ht).le.trans inf_le_right))

end aux_sym_4249.AuxNs2160
