import Mathlib
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset3

namespace AuxNs6572

namespace AuxNs982

private theorem le_of_finset_lem_44 {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableEq β] (f : α → β) (hf : StrictMono f) (s : Finset α) :
    (s.image f).sort (· ≤ ·) = (s.sort (· ≤ ·)).map f := by
  have hlt' : List.Pairwise (· < ·) ((s.image f).sort (· ≤ ·)) :=
    (Finset.sortedLT_sort (s.image f)).pairwise
  have aux_sym_5060 : List.Pairwise (· < ·) ((s.sort (· ≤ ·)).map f) :=
    (Finset.sortedLT_sort s).pairwise.map f (fun _ _ hab => hf hab)
  refine List.Pairwise.eq_of_mem_iff hlt' aux_sym_5060 ?_
  intro b
  simp [Finset.mem_sort]

theorem le_of_finset_lem_62 {n n' : ℕ} [DecidableEq (Fin n')]
    (φ : Fin n → Fin n') (hφ : StrictMono φ) (J : Finset (Fin n)) :
    listDef_79 (J.image φ) = (J.sort (· ≤ ·)).map (fun j => ((φ j : Fin n') : ℕ)) := by
  rw [le_of_finset_lem_105, le_of_finset_lem_44 φ hφ J, List.map_map]
  rfl

theorem list_iff_lem_5 {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : StrictMono f) (l l' : List α) :
    List.Lex (· < ·) (l.map f) (l'.map f) ↔ List.Lex (· < ·) l l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil =>
      simp only [List.map_nil]
      exact iff_of_false (by rintro ⟨⟩) (by rintro ⟨⟩)
    | cons b t =>
      simp only [List.map_nil, List.map_cons]
      exact iff_of_true List.Lex.nil List.Lex.nil
  | cons a s ih =>
    cases l' with
    | nil =>
      simp only [List.map_nil, List.map_cons]
      exact iff_of_false (by rintro ⟨⟩) (by rintro ⟨⟩)
    | cons b t =>
      simp only [List.map_cons, List.cons_lex_cons_iff]
      constructor
      · rintro (h | ⟨h, h2⟩)
        · exact Or.inl (hf.lt_iff_lt.mp h)
        · exact Or.inr ⟨hf.injective h, (ih t).mp h2⟩
      · rintro (h | ⟨rfl, h2⟩)
        · exact Or.inl (hf h)
        · exact Or.inr ⟨rfl, (ih t).mpr h2⟩

theorem list_iff_of_finset_lem {n n' : ℕ} [DecidableEq (Fin n')]
    (φ : Fin n → Fin n') (hφ : StrictMono φ) (J J' : Finset (Fin n)) :
    List.Lex (· < ·) (listDef_79 (J.image φ)) (listDef_79 (J'.image φ)) ↔
      List.Lex (· < ·) (listDef_79 J) (listDef_79 J') := by
  have hg : StrictMono (fun j : Fin n => ((φ j : Fin n') : ℕ)) :=
    fun a b h => Fin.val_strictMono (hφ h)
  have h1 := list_iff_lem_5 _ hg (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  have h2 := list_iff_lem_5 (Fin.val : Fin n → ℕ) Fin.val_strictMono
    (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  rw [le_of_finset_lem_62 φ hφ J, le_of_finset_lem_62 φ hφ J',
    le_of_finset_lem_105, le_of_finset_lem_105]
  exact h1.trans h2.symm

theorem aux_lem_18835 : finsetCardListDef :=
  fun _ _ f hf J J' _ => (list_iff_of_finset_lem f hf J J').symm

theorem iff_of_finset_lem_8 {α : Type*} [LinearOrder α] [DecidableEq α] (s t : Finset α) :
    (∃ a ∈ s, a ∉ t ∧ ∀ b ∈ t, b ∉ s → a < b) ↔
      (∃ a ∈ s, a ∉ t ∧ ∀ b, b < a → (b ∈ s ↔ b ∈ t)) := by
  constructor
  · rintro ⟨a, aux_sym_10975, hat, aux_sym_2099⟩
    have h_step_11217 : a ∈ (s \ t) ∪ (t \ s) :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨aux_sym_10975, hat⟩)
    have aux_sym_8036 : ((s \ t) ∪ (t \ s)).Nonempty := ⟨a, h_step_11217⟩
    have h_step_22292 : ((s \ t) ∪ (t \ s)).min' aux_sym_8036 ∈ (s \ t) ∪ (t \ s) :=
      Finset.min'_mem _ aux_sym_8036
    have h_step_2030 : ((s \ t) ∪ (t \ s)).min' aux_sym_8036 ∈ s ∧ ((s \ t) ∪ (t \ s)).min' aux_sym_8036 ∉ t := by
      rcases Finset.mem_union.mp h_step_22292 with h | h
      · exact ⟨(Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
        exact absurd (Finset.min'_le ((s \ t) ∪ (t \ s)) a h_step_11217)
          (not_le.mpr (aux_sym_2099 _ h1 h2))
    refine ⟨((s \ t) ∪ (t \ s)).min' aux_sym_8036, h_step_2030.1, h_step_2030.2, ?_⟩
    intro b hb
    have h_step_34884 : b ∉ (s \ t) ∪ (t \ s) := fun h =>
      absurd (Finset.min'_le ((s \ t) ∪ (t \ s)) b h) (not_le.mpr hb)
    constructor
    · intro h
      by_contra h'
      exact h_step_34884 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, h'⟩))
    · intro h
      by_contra h'
      exact h_step_34884 (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, h'⟩))
  · rintro ⟨a, aux_sym_10975, hat, aux_sym_2099⟩
    refine ⟨a, aux_sym_10975, hat, ?_⟩
    intro b hbt hbs
    rcases lt_trichotomy a b with h | rfl | h
    · exact h
    · exact absurd hbt hat
    · exact absurd ((aux_sym_2099 b h).mpr hbt) hbs

def auxDef_6907 (n : ℕ) (j : Fin n) : ℕ := n - 1 - (j : ℕ)

theorem aux_iff_lem_1682 {n : ℕ} (j j' : Fin n) :
    auxDef_6907 n j < auxDef_6907 n j' ↔ j' < j := by
  have hj := j.isLt
  have hj' := j'.isLt
  simp only [auxDef_6907, Fin.lt_def]
  omega

theorem aux_injective_lem_250 {n : ℕ} : Function.Injective (auxDef_6907 n) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  have h' : n - 1 - (a : ℕ) = n - 1 - (b : ℕ) := h
  exact Fin.val_injective (by omega)

theorem sum_eq_of_finset_lem_117 {n : ℕ} (J : Finset (Fin n)) :
    _root_.AuxNs6572.finsetSumDef_132 J = ∑ e ∈ J.image (auxDef_6907 n), 2 ^ e := by
  have hinj : ∀ a ∈ J, ∀ b ∈ J, auxDef_6907 n a = auxDef_6907 n b → a = b :=
    fun a _ b _ h => aux_injective_lem_250 h
  rw [Finset.sum_image hinj]
  rfl

theorem iff_of_finset_lem_40 {n : ℕ} (J J' : Finset (Fin n)) :
    _root_.AuxNs6572.finsetSumDef_132 J' < _root_.AuxNs6572.finsetSumDef_132 J ↔
      (∃ a ∈ J, a ∉ J' ∧ ∀ b ∈ J', b ∉ J → a < b) := by
  simp only [sum_eq_of_finset_lem_117]
  rw [(Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (le_refl 2)).trans
    Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  constructor
  · rintro ⟨e, he, aux_sym_7719, hmax⟩
    obtain ⟨a, haJ, rfl⟩ := Finset.mem_image.mp he
    refine ⟨a, haJ, ?_, ?_⟩
    · intro h_step_36030
      exact aux_sym_7719 (Finset.mem_image_of_mem _ h_step_36030)
    · intro b hb h_step_47458
      have hb1 : auxDef_6907 n b ∈ J'.image (auxDef_6907 n) := Finset.mem_image_of_mem _ hb
      have hb2 : auxDef_6907 n b ∉ J.image (auxDef_6907 n) := by
        intro hmem
        obtain ⟨c, hc, h_step_12045⟩ := Finset.mem_image.mp hmem
        have hcb : c = b := aux_injective_lem_250 h_step_12045
        rw [hcb] at hc
        exact h_step_47458 hc
      exact (aux_iff_lem_1682 b a).mp (hmax _ hb1 hb2)
  · rintro ⟨a, haJ, h_step_36030, aux_sym_2099⟩
    refine ⟨auxDef_6907 n a, Finset.mem_image_of_mem _ haJ, ?_, ?_⟩
    · intro hmem
      obtain ⟨c, hc, h_step_12045⟩ := Finset.mem_image.mp hmem
      have hca : c = a := aux_injective_lem_250 h_step_12045
      rw [hca] at hc
      exact h_step_36030 hc
    · rintro f hf h_step_36328
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
      have h_step_47458 : b ∉ J := by
        intro h_step_47458
        exact h_step_36328 (Finset.mem_image_of_mem _ h_step_47458)
      exact (aux_iff_lem_1682 b a).mpr (aux_sym_2099 b hb h_step_47458)

private theorem list_iff_lem_6 {α : Type*} [LinearOrder α] :
    ∀ (L L' : List α), L.length = L'.length → List.Pairwise (· < ·) L →
      List.Pairwise (· < ·) L' →
      (List.Lex (· < ·) L L' ↔ ∃ a ∈ L, a ∉ L' ∧ ∀ b ∈ L', b ∉ L → a < b) := by
  intro L
  induction L with
  | nil =>
    intro L' hlen _ _
    cases L' with
    | nil =>
      constructor
      · intro h
        cases h
      · rintro ⟨a, ha, -⟩
        simp at ha
    | cons b t => simp at hlen
  | cons a s ih =>
    intro L' hlen hs hL'
    cases L' with
    | nil => simp at hlen
    | cons b t =>
      rw [List.pairwise_cons] at hs hL'
      have hlen' : s.length = t.length := by simpa using hlen
      rw [List.cons_lex_cons_iff]
      rcases lt_trichotomy a b with hab | hab | hab
      · constructor
        · intro _
          refine ⟨a, by simp, ?_, ?_⟩
          · intro hmem
            rcases List.mem_cons.mp hmem with h | h
            · rw [h] at hab
              exact absurd hab (lt_irrefl b)
            · exact absurd (hL'.1 a h) (not_lt.mpr hab.le)
          · intro y hy _
            rcases List.mem_cons.mp hy with h | h
            · rw [h]
              exact hab
            · exact lt_trans hab (hL'.1 y h)
        · intro _
          exact Or.inl hab
      · subst hab
        have h_step_36474 := ih t hlen' hs.2 hL'.2
        constructor
        · rintro (h | ⟨-, h⟩)
          · exact absurd h (lt_irrefl _)
          · obtain ⟨x, hxs, hxt, aux_sym_2099⟩ := h_step_36474.mp h
            refine ⟨x, List.mem_cons.mpr (Or.inr hxs), ?_, ?_⟩
            · intro hx
              rcases List.mem_cons.mp hx with heq | hx
              · rw [heq] at hxs
                exact absurd (hs.1 _ hxs) (lt_irrefl _)
              · exact hxt hx
            · intro y hy h_step_16070
              rcases List.mem_cons.mp hy with heq | hy
              · refine absurd ?_ h_step_16070
                rw [heq]
                simp
              · exact aux_sym_2099 y hy (fun aux_sym_3988 => h_step_16070 (List.mem_cons.mpr (Or.inr aux_sym_3988)))
        · rintro ⟨x, hx, hxn, aux_sym_2099⟩
          refine Or.inr ⟨rfl, h_step_36474.mpr ?_⟩
          have hxs : x ∈ s := by
            rcases List.mem_cons.mp hx with h | h
            · refine absurd ?_ hxn
              rw [h]
              simp
            · exact h
          refine ⟨x, hxs, ?_, ?_⟩
          · intro hxt
            exact hxn (List.mem_cons.mpr (Or.inr hxt))
          · intro y hy aux_sym_3988
            refine aux_sym_2099 y (List.mem_cons.mpr (Or.inr hy)) ?_
            intro hy'
            rcases List.mem_cons.mp hy' with h | h
            · rw [h] at hy
              exact absurd (hL'.1 _ hy) (lt_irrefl _)
            · exact aux_sym_3988 h
      · constructor
        · rintro (h | ⟨h, -⟩)
          · exact absurd h (not_lt.mpr hab.le)
          · rw [h] at hab
            exact absurd hab (lt_irrefl b)
        · rintro ⟨x, hx, hxn, aux_sym_2099⟩
          have hbs : b ∉ a :: s := by
            intro hb
            rcases List.mem_cons.mp hb with h | h
            · rw [h] at hab
              exact absurd hab (lt_irrefl a)
            · exact absurd (hs.1 b h) (not_lt.mpr hab.le)
          have hxb : x < b := aux_sym_2099 b (by simp) hbs
          have hax : a ≤ x := by
            rcases List.mem_cons.mp hx with h | h
            · exact le_of_eq h.symm
            · exact le_of_lt (hs.1 x h)
          exact absurd hxb (not_lt.mpr (le_trans hab.le hax))

theorem list_iff_of_finset_card_lem {n : ℕ} (J J' : Finset (Fin n)) (hcard : J.card = J'.card) :
    _root_.AuxNs6572.finsetSumDef_132 J' < _root_.AuxNs6572.finsetSumDef_132 J ↔
      List.Lex (· < ·) (listDef_79 J) (listDef_79 J') := by
  have hlen : (J.sort (· ≤ ·)).length = (J'.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, Finset.length_sort, hcard]
  have h_step_19081 : List.Pairwise (· < ·) (J.sort (· ≤ ·)) := (Finset.sortedLT_sort J).pairwise
  have h_step_50575 : List.Pairwise (· < ·) (J'.sort (· ≤ ·)) := (Finset.sortedLT_sort J').pairwise
  have aux_sym_5060 := list_iff_lem_5 (Fin.val : Fin n → ℕ) Fin.val_strictMono
    (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  have hA := list_iff_lem_6 (J.sort (· ≤ ·)) (J'.sort (· ≤ ·)) hlen h_step_19081 h_step_50575
  have hfin : (∃ a ∈ J.sort (· ≤ ·), a ∉ J'.sort (· ≤ ·) ∧
      ∀ b ∈ J'.sort (· ≤ ·), b ∉ J.sort (· ≤ ·) → a < b) ↔
      (∃ a ∈ J, a ∉ J' ∧ ∀ b ∈ J', b ∉ J → a < b) := by
    simp only [Finset.mem_sort]
  rw [le_of_finset_lem_105, le_of_finset_lem_105]
  exact (iff_of_finset_lem_40 J J').trans (hfin.symm.trans (hA.symm.trans aux_sym_5060.symm))

theorem finset_injective_lem {n : ℕ} :
    Function.Injective (fun J : Finset (Fin n) => _root_.AuxNs6572.finsetSumDef_132 J) := by
  intro J J' h
  have aux_sym_5952 := sum_eq_of_finset_lem_117 J
  have hJ' := sum_eq_of_finset_lem_117 J'
  have h1 : (∑ e ∈ J.image (auxDef_6907 n), 2 ^ e) = (∑ e ∈ J'.image (auxDef_6907 n), 2 ^ e) := by
    rw [← aux_sym_5952, ← hJ']
    exact h
  exact Finset.image_injective aux_injective_lem_250 (Finset.geomSum_injective (le_refl 2) h1)

end AuxNs982

end AuxNs6572
