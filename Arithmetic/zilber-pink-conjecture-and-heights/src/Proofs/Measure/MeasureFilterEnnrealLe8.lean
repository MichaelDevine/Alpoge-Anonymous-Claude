module

public import Proofs.Measure.MeasureFilterEnnrealLe7

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs4192
variable {L : Type*} [aux_sym_7861 L]

theorem i_inf_le_lem {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L}
    (hu : Antitone u) (aux_sym_6589 : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  have h1 : ⨅ c, u c ⊔ v c ≤ ⨅ c, ⨅ d, u c ⊔ v d :=
    le_iInf₂ fun c d => (iInf_le _ (max c d)).trans
      (sup_le_sup (hu (le_max_left c d)) (aux_sym_6589 (le_max_right c d)))
  refine h1.trans (le_of_eq ?_)
  simp_rw [← aux_sym_7861.i_inf_eq_lem_11 aux_sym_6589.directed_ge, sup_comm _ (⨅ d, v d)]
  exact (aux_sym_7861.i_inf_eq_lem_11 hu.directed_ge _).symm

theorem i_inf_le_of_finset_lem {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) :
    ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp only [Finset.sup_insert]
    have hs : Antitone fun c => s.sup (u · c) := fun a b h =>
      Finset.sup_mono_fun fun j _ => hu j h
    exact (i_inf_le_lem (hu k) hs).trans (sup_le_sup_left ih _)

structure AuxNs896 (x : aux_sym_6440 L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem aux_lem_16527 {x : aux_sym_6440 L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), AuxNs896 x β := by
  classical
  obtain ⟨n, β, hβ, h0, hx⟩ := i_sup_le_lem_24 hx
  refine ⟨n, β, hβ, h0, fun a => ?_, fun a ha => ?_⟩
  · by_cases h : ∃ i, a ≤ β i
    · right
      set t := Finset.univ.filter fun i => a ≤ β i
      have ht : t.Nonempty := let ⟨i, hi⟩ := h; ⟨i, by simp [t, hi]⟩
      have hm := (Finset.mem_filter.1 (t.min'_mem ht)).2
      refine ⟨t.min' ht, hm, le_antisymm ?_ (x.anti hm)⟩
      rw [hx a]
      refine iSup₂_le fun j hj => x.anti (hβ.monotone (t.min'_le j ?_))
      simp [t, hj]
    · left
      push Not at h
      rw [hx a]
      exact le_bot_iff.1 (iSup₂_le fun j hj => absurd hj (not_le.2 (h j)))
  · rw [hx a]
    refine le_bot_iff.1 (iSup₂_le fun j hj => absurd hj (not_le.2 ?_))
    exact lt_of_le_of_lt (hβ.monotone (Fin.le_last j)) ha

theorem AuxNs896.aux_decl_417 {x : aux_sym_6440 L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : AuxNs896 x β) :
    ∃ a, x.step a = ⊥ :=
  ⟨β (Fin.last n) + 1, h.high _ (lt_add_one _)⟩

theorem AuxNs896.finset_i_sup_lem {x : aux_sym_6440 L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : AuxNs896 x β) (y : aux_sym_6440 L)
    (c : ℝ) : ⨆ a, x.step a ⊓ y.step (c - a) =
      Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a => ?_)
    (Finset.sup_le fun i _ => le_iSup (fun a => x.step a ⊓ y.step (c - a)) (β i))
  rcases h.next a with h0 | ⟨i, hi, he⟩
  · simp [h0]
  · rw [he]
    refine le_trans (inf_le_inf_left _ (y.anti ?_)) 
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ i))
    linarith

theorem i_inf_le_lem_2 (y : aux_sym_6440 L) (c b : ℝ) : ⨅ c' : Iio c, y.step (c' - b) ≤ y.step (c - b) := by
  rw [y.left (c - b)]
  refine le_iInf₂ fun d hd => (iInf_le _ ⟨d + b, ?_⟩).trans (by simp)
  simp only [mem_Iio] at hd ⊢
  linarith

theorem i_sup_eq_lem_45 {x : aux_sym_6440 L} (hx : (range x.step).Finite) (y : aux_sym_6440 L) (c : ℝ) :
    (aux_sym_39 x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := aux_lem_16527 hx
  rw [aux_eq_lem_6176]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a =>
    inf_le_inf_left _ (y.anti (by simp only [mem_Iio] at hc'; linarith)))
  rw [h.finset_i_sup_lem, iInf_subtype']
  simp_rw [h.finset_i_sup_lem]
  have : Nonempty (Iio c) := ⟨⟨c - 1, by simp⟩⟩
  refine (i_inf_le_of_finset_lem (u := fun i (c' : Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i a b hab => inf_le_inf_left _ (y.anti (by
      have : (a : ℝ) ≤ b := hab
      linarith))) _).trans (Finset.sup_mono_fun fun i _ => ?_)
  exact le_inf (iInf_le_of_le ⟨c - 1, by simp⟩ inf_le_left)
    ((iInf_mono fun _ => inf_le_right).trans (i_inf_le_lem_2 y c (β i)))

theorem aux_mem_lem_1750 {S : Sublattice L} {x y : aux_sym_6440 L} (hx : (range x.step).Finite)
    (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (aux_sym_39 x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := aux_lem_16527 hx
  rw [i_sup_eq_lem_45 hx, h.finset_i_sup_lem]
  exact S.supClosed.finsetSup_mem Finset.univ_nonempty fun i _ => S.infClosed (hxS _) (hyS _)

private theorem i_sup_le_lem (x y : aux_sym_6440 L) (c : ℝ) :
    ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
  iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])

theorem aux_eq_lem_129 (x y : aux_sym_6440 L) : aux_sym_39 x y = aux_sym_39 y x := by
  ext c
  simp only [aux_eq_lem_6176]
  exact le_antisymm (iInf₂_mono fun c' _ => i_sup_le_lem x y c')
    (iInf₂_mono fun c' _ => i_sup_le_lem y x c')

end aux_sym_4249.aux_sym_6440.AuxNs4192
