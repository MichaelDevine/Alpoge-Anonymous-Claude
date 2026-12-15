import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2

namespace SchemesCurvesNs936

namespace SchemesCurvesNs122

private theorem core_arithmetic_le_lem_2386 {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableEq β] (f : α → β) (hf : StrictMono f) (s : Finset α) :
    (s.image f).sort (· ≤ ·) = (s.sort (· ≤ ·)).map f := by
  have hlt' : List.Pairwise (· < ·) ((s.image f).sort (· ≤ ·)) :=
    (Finset.sortedLT_sort (s.image f)).pairwise
  have mvpoly_poly_coeff_eq_lem_106 : List.Pairwise (· < ·) ((s.sort (· ≤ ·)).map f) :=
    (Finset.sortedLT_sort s).pairwise.map f (fun _ _ hab => hf hab)
  refine List.Pairwise.eq_of_mem_iff hlt' mvpoly_poly_coeff_eq_lem_106 ?_
  intro b
  simp [Finset.mem_sort]

theorem core_arithmetic_le_lem_3006 {n n' : ℕ} [DecidableEq (Fin n')]
    (φ : Fin n → Fin n') (hφ : StrictMono φ) (J : Finset (Fin n)) :
    IsSchemesCurvesLePred36 (J.image φ) = (J.sort (· ≤ ·)).map (fun j => ((φ j : Fin n') : ℕ)) := by
  rw [schemes_curves_le_lem_322, core_arithmetic_le_lem_2386 φ hφ J, List.map_map]
  rfl

theorem core_arithmetic_iff_lem_278 {α β : Type*} [LinearOrder α] [LinearOrder β]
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

theorem core_arithmetic_iff_lem_606 {n n' : ℕ} [DecidableEq (Fin n')]
    (φ : Fin n → Fin n') (hφ : StrictMono φ) (J J' : Finset (Fin n)) :
    List.Lex (· < ·) (IsSchemesCurvesLePred36 (J.image φ)) (IsSchemesCurvesLePred36 (J'.image φ)) ↔
      List.Lex (· < ·) (IsSchemesCurvesLePred36 J) (IsSchemesCurvesLePred36 J') := by
  have hg : StrictMono (fun j : Fin n => ((φ j : Fin n') : ℕ)) :=
    fun a b h => Fin.val_strictMono (hφ h)
  have h1 := core_arithmetic_iff_lem_278 _ hg (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  have h2 := core_arithmetic_iff_lem_278 (Fin.val : Fin n → ℕ) Fin.val_strictMono
    (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  rw [core_arithmetic_le_lem_3006 φ hφ J, core_arithmetic_le_lem_3006 φ hφ J',
    schemes_curves_le_lem_322, schemes_curves_le_lem_322]
  exact h1.trans h2.symm

theorem core_arithmetic_iff_lem_632 : IsCardIffPred2 :=
  fun _ _ f hf J J' _ => (core_arithmetic_iff_lem_606 f hf J J').symm

theorem core_arithmetic_iff_lem_124 {α : Type*} [LinearOrder α] [DecidableEq α] (s t : Finset α) :
    (∃ a ∈ s, a ∉ t ∧ ∀ b ∈ t, b ∉ s → a < b) ↔
      (∃ a ∈ s, a ∉ t ∧ ∀ b, b < a → (b ∈ s ↔ b ∈ t)) := by
  constructor
  · rintro ⟨a, convex_measure_prop_lem_1812, hat, artin_galois_exists_of_submodule_matrix_lem⟩
    have h_le_hyp_3044 : a ∈ (s \ t) ∪ (t \ s) :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨convex_measure_prop_lem_1812, hat⟩)
    have coeff_ne_zero_of_val_lem : ((s \ t) ∪ (t \ s)).Nonempty := ⟨a, h_le_hyp_3044⟩
    have h_mem_hyp_1790 : ((s \ t) ∪ (t \ s)).min' coeff_ne_zero_of_val_lem ∈ (s \ t) ∪ (t \ s) :=
      Finset.min'_mem _ coeff_ne_zero_of_val_lem
    have h_eq_hyp_322 : ((s \ t) ∪ (t \ s)).min' coeff_ne_zero_of_val_lem ∈ s ∧ ((s \ t) ∪ (t \ s)).min' coeff_ne_zero_of_val_lem ∉ t := by
      rcases Finset.mem_union.mp h_mem_hyp_1790 with h | h
      · exact ⟨(Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
        exact absurd (Finset.min'_le ((s \ t) ∪ (t \ s)) a h_le_hyp_3044)
          (not_le.mpr (artin_galois_exists_of_submodule_matrix_lem _ h1 h2))
    refine ⟨((s \ t) ∪ (t \ s)).min' coeff_ne_zero_of_val_lem, h_eq_hyp_322.1, h_eq_hyp_322.2, ?_⟩
    intro b hb
    have h_step_hyp_39484 : b ∉ (s \ t) ∪ (t \ s) := fun h =>
      absurd (Finset.min'_le ((s \ t) ∪ (t \ s)) b h) (not_le.mpr hb)
    constructor
    · intro h
      by_contra h'
      exact h_step_hyp_39484 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, h'⟩))
    · intro h
      by_contra h'
      exact h_step_hyp_39484 (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, h'⟩))
  · rintro ⟨a, convex_measure_prop_lem_1812, hat, artin_galois_exists_of_submodule_matrix_lem⟩
    refine ⟨a, convex_measure_prop_lem_1812, hat, ?_⟩
    intro b hbt hbs
    rcases lt_trichotomy a b with h | rfl | h
    · exact h
    · exact absurd hbt hat
    · exact absurd ((artin_galois_exists_of_submodule_matrix_lem b h).mpr hbt) hbs

def IsCoreArithmeticIffPred50 (n : ℕ) (j : Fin n) : ℕ := n - 1 - (j : ℕ)

theorem core_arithmetic_iff_lem_842 {n : ℕ} (j j' : Fin n) :
    IsCoreArithmeticIffPred50 n j < IsCoreArithmeticIffPred50 n j' ↔ j' < j := by
  have hj := j.isLt
  have hj' := j'.isLt
  simp only [IsCoreArithmeticIffPred50, Fin.lt_def]
  omega

theorem inj_eq_lem_344 {n : ℕ} : Function.Injective (IsCoreArithmeticIffPred50 n) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  have h' : n - 1 - (a : ℕ) = n - 1 - (b : ℕ) := h
  exact Fin.val_injective (by omega)

theorem sum_mem_lem_1512 {n : ℕ} (J : Finset (Fin n)) :
    _root_.SchemesCurvesNs936.idealSumDef_4 J = ∑ e ∈ J.image (IsCoreArithmeticIffPred50 n), 2 ^ e := by
  have hinj : ∀ a ∈ J, ∀ b ∈ J, IsCoreArithmeticIffPred50 n a = IsCoreArithmeticIffPred50 n b → a = b :=
    fun a _ b _ h => inj_eq_lem_344 h
  rw [Finset.sum_image hinj]
  rfl

theorem core_arithmetic_iff_lem_644 {n : ℕ} (J J' : Finset (Fin n)) :
    _root_.SchemesCurvesNs936.idealSumDef_4 J' < _root_.SchemesCurvesNs936.idealSumDef_4 J ↔
      (∃ a ∈ J, a ∉ J' ∧ ∀ b ∈ J', b ∉ J → a < b) := by
  simp only [sum_mem_lem_1512]
  rw [(Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (le_refl 2)).trans
    Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  constructor
  · rintro ⟨e, he, matrix_linear_eq_zero_lem_1192, hmax⟩
    obtain ⟨a, haJ, rfl⟩ := Finset.mem_image.mp he
    refine ⟨a, haJ, ?_, ?_⟩
    · intro h_mem_hyp_2776
      exact matrix_linear_eq_zero_lem_1192 (Finset.mem_image_of_mem _ h_mem_hyp_2776)
    · intro b hb h_step_hyp_53618
      have hb1 : IsCoreArithmeticIffPred50 n b ∈ J'.image (IsCoreArithmeticIffPred50 n) := Finset.mem_image_of_mem _ hb
      have hb2 : IsCoreArithmeticIffPred50 n b ∉ J.image (IsCoreArithmeticIffPred50 n) := by
        intro hmem
        obtain ⟨c, hc, h_step_hyp_13646⟩ := Finset.mem_image.mp hmem
        have hcb : c = b := inj_eq_lem_344 h_step_hyp_13646
        rw [hcb] at hc
        exact h_step_hyp_53618 hc
      exact (core_arithmetic_iff_lem_842 b a).mp (hmax _ hb1 hb2)
  · rintro ⟨a, haJ, h_mem_hyp_2776, artin_galois_exists_of_submodule_matrix_lem⟩
    refine ⟨IsCoreArithmeticIffPred50 n a, Finset.mem_image_of_mem _ haJ, ?_, ?_⟩
    · intro hmem
      obtain ⟨c, hc, h_step_hyp_13646⟩ := Finset.mem_image.mp hmem
      have hca : c = a := inj_eq_lem_344 h_step_hyp_13646
      rw [hca] at hc
      exact h_mem_hyp_2776 hc
    · rintro f hf h_step_hyp_41154
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
      have h_step_hyp_53618 : b ∉ J := by
        intro h_step_hyp_53618
        exact h_step_hyp_41154 (Finset.mem_image_of_mem _ h_step_hyp_53618)
      exact (core_arithmetic_iff_lem_842 b a).mpr (artin_galois_exists_of_submodule_matrix_lem b hb h_step_hyp_53618)

private theorem core_arithmetic_iff_lem_284 {α : Type*} [LinearOrder α] :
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
        have h_eq_hyp_6334 := ih t hlen' hs.2 hL'.2
        constructor
        · rintro (h | ⟨-, h⟩)
          · exact absurd h (lt_irrefl _)
          · obtain ⟨x, hxs, hxt, artin_galois_exists_of_submodule_matrix_lem⟩ := h_eq_hyp_6334.mp h
            refine ⟨x, List.mem_cons.mpr (Or.inr hxs), ?_, ?_⟩
            · intro hx
              rcases List.mem_cons.mp hx with heq | hx
              · rw [heq] at hxs
                exact absurd (hs.1 _ hxs) (lt_irrefl _)
              · exact hxt hx
            · intro y hy h_step_hyp_18182
              rcases List.mem_cons.mp hy with heq | hy
              · refine absurd ?_ h_step_hyp_18182
                rw [heq]
                simp
              · exact artin_galois_exists_of_submodule_matrix_lem y hy (fun core_arithmetic_eq_lem_9086 => h_step_hyp_18182 (List.mem_cons.mpr (Or.inr core_arithmetic_eq_lem_9086)))
        · rintro ⟨x, hx, hxn, artin_galois_exists_of_submodule_matrix_lem⟩
          refine Or.inr ⟨rfl, h_eq_hyp_6334.mpr ?_⟩
          have hxs : x ∈ s := by
            rcases List.mem_cons.mp hx with h | h
            · refine absurd ?_ hxn
              rw [h]
              simp
            · exact h
          refine ⟨x, hxs, ?_, ?_⟩
          · intro hxt
            exact hxn (List.mem_cons.mpr (Or.inr hxt))
          · intro y hy core_arithmetic_eq_lem_9086
            refine artin_galois_exists_of_submodule_matrix_lem y (List.mem_cons.mpr (Or.inr hy)) ?_
            intro hy'
            rcases List.mem_cons.mp hy' with h | h
            · rw [h] at hy
              exact absurd (hL'.1 _ hy) (lt_irrefl _)
            · exact core_arithmetic_eq_lem_9086 h
      · constructor
        · rintro (h | ⟨h, -⟩)
          · exact absurd h (not_lt.mpr hab.le)
          · rw [h] at hab
            exact absurd hab (lt_irrefl b)
        · rintro ⟨x, hx, hxn, artin_galois_exists_of_submodule_matrix_lem⟩
          have hbs : b ∉ a :: s := by
            intro hb
            rcases List.mem_cons.mp hb with h | h
            · rw [h] at hab
              exact absurd hab (lt_irrefl a)
            · exact absurd (hs.1 b h) (not_lt.mpr hab.le)
          have hxb : x < b := artin_galois_exists_of_submodule_matrix_lem b (by simp) hbs
          have hax : a ≤ x := by
            rcases List.mem_cons.mp hx with h | h
            · exact le_of_eq h.symm
            · exact le_of_lt (hs.1 x h)
          exact absurd hxb (not_lt.mpr (le_trans hab.le hax))

theorem core_arithmetic_iff_of_card_lem_2 {n : ℕ} (J J' : Finset (Fin n)) (hcard : J.card = J'.card) :
    _root_.SchemesCurvesNs936.idealSumDef_4 J' < _root_.SchemesCurvesNs936.idealSumDef_4 J ↔
      List.Lex (· < ·) (IsSchemesCurvesLePred36 J) (IsSchemesCurvesLePred36 J') := by
  have hlen : (J.sort (· ≤ ·)).length = (J'.sort (· ≤ ·)).length := by
    rw [Finset.length_sort, Finset.length_sort, hcard]
  have h_le_hyp_5314 : List.Pairwise (· < ·) (J.sort (· ≤ ·)) := (Finset.sortedLT_sort J).pairwise
  have h_step_hyp_57138 : List.Pairwise (· < ·) (J'.sort (· ≤ ·)) := (Finset.sortedLT_sort J').pairwise
  have mvpoly_poly_coeff_eq_lem_106 := core_arithmetic_iff_lem_278 (Fin.val : Fin n → ℕ) Fin.val_strictMono
    (J.sort (· ≤ ·)) (J'.sort (· ≤ ·))
  have hA := core_arithmetic_iff_lem_284 (J.sort (· ≤ ·)) (J'.sort (· ≤ ·)) hlen h_le_hyp_5314 h_step_hyp_57138
  have hfin : (∃ a ∈ J.sort (· ≤ ·), a ∉ J'.sort (· ≤ ·) ∧
      ∀ b ∈ J'.sort (· ≤ ·), b ∉ J.sort (· ≤ ·) → a < b) ↔
      (∃ a ∈ J, a ∉ J' ∧ ∀ b ∈ J', b ∉ J → a < b) := by
    simp only [Finset.mem_sort]
  rw [schemes_curves_le_lem_322, schemes_curves_le_lem_322]
  exact (core_arithmetic_iff_lem_644 J J').trans (hfin.symm.trans (hA.symm.trans mvpoly_poly_coeff_eq_lem_106.symm))

theorem inj_eq_lem_312 {n : ℕ} :
    Function.Injective (fun J : Finset (Fin n) => _root_.SchemesCurvesNs936.idealSumDef_4 J) := by
  intro J J' h
  have matrix_eq_zero_lem_168 := sum_mem_lem_1512 J
  have hJ' := sum_mem_lem_1512 J'
  have h1 : (∑ e ∈ J.image (IsCoreArithmeticIffPred50 n), 2 ^ e) = (∑ e ∈ J'.image (IsCoreArithmeticIffPred50 n), 2 ^ e) := by
    rw [← matrix_eq_zero_lem_168, ← hJ']
    exact h
  exact Finset.image_injective inj_eq_lem_344 (Finset.geomSum_injective (le_refl 2) h1)

end SchemesCurvesNs122

end SchemesCurvesNs936
