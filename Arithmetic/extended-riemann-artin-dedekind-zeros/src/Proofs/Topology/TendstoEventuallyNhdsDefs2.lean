module
public import Proofs.Finset.FinsetComap2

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
  ⟨(Set.finite_singleton a).subset Set.range_const_subset, fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : AuxNs1718 f) (hg : AuxNs1718 g) (φ : α → β → γ) : AuxNs1718 fun t => φ (f t) (g t) :=
  ⟨(hf.finite.image2 φ hg.finite).subset
      (Set.range_subset_iff.2 fun t => Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩),
    fun t => ((hf.left t).and (hg.left t)).mono fun s h => by rw [h.1, h.2]⟩

theorem map (hf : AuxNs1718 f) (φ : α → γ) : AuxNs1718 fun t => φ (f t) :=
  hf.map₂ (const ()) fun a _ => φ a

theorem aux_sym_23 (c : ℝ) : AuxNs1718 fun t : ℝ => t ≤ c := by
  refine ⟨Set.toFinite _, fun t => ?_⟩
  rcases le_or_gt t c with h | h
  · exact eventually_nhdsWithin_of_forall fun s hs => propext (iff_of_true (le_trans hs h) h)
  · exact eventually_nhdsWithin_of_eventually_nhds ((lt_mem_nhds h).mono fun s hs =>
      propext (iff_of_false (not_le.2 hs) (not_le.2 h)))

theorem aux_lem_591 {f' : ℝ → α} (hf : AuxNs1718 f) (hf' : AuxNs1718 f') (c : ℝ) : AuxNs1718 fun t => if t ≤ c then f t else f' t := by
  classical
  convert (aux_sym_23 c).map₂ (hf.map₂ hf' Prod.mk) fun b p => if b then p.1 else p.2

theorem comp (hf : AuxNs1718 f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : AuxNs1718 fun t => f (φ t) :=
  ⟨hf.finite.subset (Set.range_comp_subset_range φ f), fun t =>
    ((hc.continuousWithinAt.tendsto_nhdsWithin fun _ hs => hm hs :
      Tendsto φ (𝓝[≤] t) (𝓝[≤] (φ t))).eventually (hf.left (φ t)))⟩

theorem aux_eq_lem_5133 (hf : AuxNs1718 f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by rwa [sub_sub_cancel] at hs)⟩

end AuxNs1718

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [AuxClass N] [DecidableEq N] {I I' : Finset N} {x x' : aux_sym_1917 N} {Y Y' : ℝ → aux_sym_384 N}

theorem aux_lem_7905 (h : x.AuxNs6217 I) : AuxNs1718 x :=
  ⟨h.finite, fun t => by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact mem_nhdsLE_iff_exists_Ioc_subset.2 ⟨t - ε, sub_lt_self t hε, hs⟩⟩

structure AuxNs2574 (I : Finset N) (Y : ℝ → aux_sym_384 N) : Prop where
  aux_sym_3831 : AuxNs1718 Y
  mono : Monotone Y
  on : ∀ t, (Y t).aux_sym_7508 I
  low : ∃ t, Y t ≤ aux_sym_3124 I
  high : ∃ t, Y t = ⊤

def finsetDef_48 (I : Finset N) (Y : ℝ → aux_sym_384 N) : aux_sym_1917 N := fun t => if t ≤ 0 then Y t ⊓ aux_sym_90 I else Y t

private theorem aux_lem_17021 (h : AuxNs1718 Y) : AuxNs1718 (finsetDef_48 I Y) :=
  AuxNs1718.aux_lem_591 (h.map (· ⊓ aux_sym_90 I)) h 0

theorem of_finset_lem_96 (x : aux_sym_1917 N) (I : Finset N) (t : ℝ) : (x.aux_decl_158 I t).aux_sym_7508 I := le_sup_right

theorem aux_eq_lem_11108 (h : ∀ t, (Y t).aux_sym_7508 I) : (finsetDef_48 I Y).aux_decl_158 I = Y := by
  funext t
  simp only [aux_sym_1917.aux_decl_158, finsetDef_48]
  split_ifs
  exacts [aux_eq_lem_6426 (h t), sup_eq_left.2 (h t)]

theorem aux_eq_lem_650 (h : x.AuxNs6217 I) : finsetDef_48 I (x.aux_decl_158 I) = x := by
  funext t
  simp only [finsetDef_48]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem aux_lem_1359 (h : x.AuxNs6217 I) : AuxNs2574 I (x.aux_decl_158 I) where
  aux_sym_3831 := (aux_lem_7905 h).map (· ⊔ aux_sym_3124 I)
  mono _ _ hst := sup_le_sup_right (h.mono hst) _
  on := of_finset_lem_96 x I
  low := h.low.imp fun t ht => show x t ⊔ aux_sym_3124 I ≤ aux_sym_3124 I by rw [ht, bot_sup_eq]
  high := h.high.imp fun t ht => show x t ⊔ aux_sym_3124 I = ⊤ by rw [ht, top_sup_eq]

theorem AuxNs2574.aux_lem_12663 (h : AuxNs2574 I Y) : (finsetDef_48 I Y).AuxNs6217 I where
  mono s t hst := by
    simp only [finsetDef_48]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono hst), inf_le_left.trans (h.mono hst),
      absurd (hst.trans ht) hs, h.mono hst]
  finite := (aux_lem_17021 h.aux_sym_3831).finite
  left := (aux_lem_17021 h.aux_sym_3831).aux_eq_lem_5133
  low := h.low.elim fun t ht => ⟨min t 0, by
    simpa only [finsetDef_48, ite_eq_left (min_le_right t 0)] using
      aux_eq_lem_12733 ((h.mono (min_le_left t 0)).trans ht)⟩
  high := h.high.elim fun t ht => ⟨max t 1, by
    simpa only [finsetDef_48, ite_eq_right (not_le.2 (one_pos.trans_le (le_max_right t 1)))] using
      top_unique (ht.ge.trans (h.mono (le_max_left t 1)))⟩
  pos t ht := by simpa only [finsetDef_48, ite_eq_right (not_le.2 ht)] using h.on t
  neg t ht := by simp only [aux_eq_lem_11108 h.on, finsetDef_48, ite_eq_left ht]

theorem AuxNs2574.comp (h : AuxNs2574 I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    AuxNs2574 I fun t => Y (φ t) where
  aux_sym_3831 := h.aux_sym_3831.comp hc hm
  mono := h.mono.comp hm
  on t := h.on (φ t)
  low := hs.exists.1 h.low
  high := hs.exists.1 h.high

theorem AuxNs2574.aux_decl_208 (h : AuxNs2574 I Y) (h' : AuxNs2574 I' Y') : AuxNs2574 (I ∪ I') fun t => Y t ⊓ Y' t where
  aux_sym_3831 := h.aux_sym_3831.map₂ h'.aux_sym_3831 (· ⊓ ·)
  mono _ _ hst := inf_le_inf (h.mono hst) (h'.mono hst)
  on t := aux_lem_26568 (h.on t) (h'.on t)
  low := h.low.elim fun t ht => h'.low.elim fun t' ht' =>
    ⟨min t t', (inf_le_inf ((h.mono (min_le_left t t')).trans ht)
      ((h'.mono (min_le_right t t')).trans ht')).trans fun _ _ e =>
      aux_iff_lem_2007.2 fun n hn => (Finset.mem_union.1 hn).elim (aux_iff_lem_2007.1 e.1 n) (aux_iff_lem_2007.1 e.2 n)⟩
  high := h.high.elim fun t ht => h'.high.elim fun t' ht' => ⟨max t t', by
    rw [top_unique (ht.ge.trans (h.mono (le_max_left t t'))),
      top_unique (ht'.ge.trans (h'.mono (le_max_right t t'))), inf_top_eq]⟩

theorem aux_le_lem_6504 {Z : aux_sym_384 N} (h : Z.aux_sym_7508 I) (a b : ℝ) (hab : a ≤ b) :
    AuxNs2574 I fun t => if t ≤ a then aux_sym_3124 I else if t ≤ b then Z else ⊤ where
  aux_sym_3831 := (AuxNs1718.const _).aux_lem_591 ((AuxNs1718.const _).aux_lem_591 (AuxNs1718.const _) b) a
  mono s t hst := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact h | exact le_top | linarith
  on t := show aux_sym_3124 I ≤ _ by split_ifs; exacts [le_rfl, h, le_top]
  low := ⟨a, by rw [ite_eq_left le_rfl]⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem aux_lem_25490 (Z : aux_sym_384 N) (I : Finset N) :
    F Z = finsetDef_48 I fun t => if t ≤ 0 then aux_sym_3124 I else if t ≤ 1 then Z else ⊤ := by
  funext t
  simp only [aux_sym_1917.F, finsetDef_48]
  split_ifs <;> first | rfl | exact aux_eq_lem_15359.symm

theorem le_of_finset_lem_133 (Z : aux_sym_384 N) (I : Finset N) :
    aux_sym_8411 Z I = finsetDef_48 I fun t => if t ≤ -1 then aux_sym_3124 I else if t ≤ 0 then Z else ⊤ := by
  funext t
  simp only [aux_sym_1917.aux_sym_8411, finsetDef_48]
  split_ifs <;> first | rfl | exact aux_eq_lem_15359.symm | linarith

theorem aux_lem_280 (ϱ : ℝ) (I : Finset N) (x : aux_sym_1917 N) : x.lift ϱ I = finsetDef_48 I fun t => x.aux_decl_158 I (t - ϱ) :=
  rfl

theorem aux_iff_lem_926 {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by
  rw [div_le_iff₀ hξ, zero_mul]

theorem aux_eq_lem_11150 {ξ : ℝ} (hξ : 0 < ξ) : (finsetDef_48 I Y).aux_sym_226 ξ = finsetDef_48 I fun t => Y (t / ξ) := by
  funext t
  simp only [aux_sym_1917.aux_sym_226, finsetDef_48, aux_iff_lem_926 hξ]

theorem aux_eq_lem_14977 (h : ∀ t, (Y t).aux_sym_7508 I) (h' : ∀ t, (Y' t).aux_sym_7508 I') (hd : Disjoint I I') :
    (finsetDef_48 I Y).add (finsetDef_48 I' Y') = finsetDef_48 (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [aux_sym_1917.add, finsetDef_48]
  split_ifs
  exacts [aux_eq_lem_7346 (h t) (h' t) hd, rfl]

theorem aux_eq_lem_3052 {g : Equiv.Perm (auxDef_77 N)} (h : (aux_sym_90 I).move g = aux_sym_90 I') :
    (finsetDef_48 I Y).move g = finsetDef_48 I' fun t => (Y t).move g := by
  funext t
  simp only [aux_sym_1917.move, finsetDef_48]
  split_ifs
  exacts [by rw [← h]; exact (auxDef_9082 g).map_inf _ _, rfl]

theorem AuxNs2574.move (h : AuxNs2574 I Y) {g : Equiv.Perm (auxDef_77 N)} (hg : (aux_sym_3124 I).move g = aux_sym_3124 I') :
    AuxNs2574 I' fun t => (Y t).move g where
  aux_sym_3831 := h.aux_sym_3831.map (aux_sym_384.move g)
  mono := (aux_mono_lem_44 g).comp h.mono
  on t := show aux_sym_3124 I' ≤ _ by rw [← hg]; exact aux_mono_lem_44 g (h.on t)
  low := h.low.imp fun t ht => by rw [← hg]; exact aux_mono_lem_44 g ht
  high := h.high.imp fun t ht => by rw [ht, aux_eq_lem_16312]

theorem aux_eq_lem_278 (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I') (hd : Disjoint I I') :
    x.add x' = finsetDef_48 (I ∪ I') fun t => x.aux_decl_158 I t ⊓ x'.aux_decl_158 I' t :=
  by rw [← aux_eq_lem_14977 (of_finset_lem_96 x I) (of_finset_lem_96 x' I') hd, aux_eq_lem_650 h, aux_eq_lem_650 h']

theorem aux_lem_29409 (h : x.AuxNs6217 I) (h' : x.AuxNs6217 I') : x.AuxNs6217 (I ∩ I') :=
  { h with
    pos := fun t ht => aux_lem_4957 (h.pos t ht) (h'.pos t ht)
    neg := fun t ht => by
      have b {J} (aux_sym_5952 : x.AuxNs6217 J) : AuxNs5469 J (x t) ∧ x t ≤ aux_sym_90 J := by
        rw [aux_sym_5952.neg t ht]; exact ⟨aux_lem_6793 (of_finset_lem_96 x J t), inf_le_right⟩
      exact ((b h).1.aux_lem_4 (b h').1).aux_eq_lem_8196 (aux_le_lem_2438 (b h).2 (b h').2) }

end aux_sym_4249.AuxNs2160
