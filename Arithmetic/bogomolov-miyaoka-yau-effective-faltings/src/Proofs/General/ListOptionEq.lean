import Proofs.General.AuxLemmas866

namespace aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs1540.ListOptionNs
open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102

variable {d : ℕ}

private lemma aux_sym_2502 (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

private lemma aux_sym_2779 (x : Fin d) (g : aux_sym_348 d) : gen x * (gen x * g) = g := by
  rw [← mul_assoc, aux_sym_2502, one_mul]

private lemma list_eq_lem_9 : aux_sym_133 ([] : List (Fin d)) = 1 := by simp [aux_sym_133]

private lemma aux_lem_4608 (x : Fin d) (l : List (Fin d)) : aux_sym_133 (x :: l) = gen x * aux_sym_133 l := by
  simp [aux_sym_133]

private lemma eq_of_list_lem_117 (l m : List (Fin d)) : aux_sym_133 (l ++ m) = aux_sym_133 l * aux_sym_133 m := by
  simp [aux_sym_133]

private lemma eq_of_list_lem_105 (x : Fin d) (l : List (Fin d)) :
    aux_sym_7863 (x :: l) = aux_sym_302 (some x) l.head? + aux_sym_7863 l := by
  cases l <;> rfl

private def aux_decl_98 (a b i : Fin d) : Fin d := if i = a then b else a

private def optionDef_71 (b : Fin d) (o : Option (Fin d)) : ℤ := if o = some b then 1 else 0

private lemma aux_eq_lem_4570 (b : Fin d) : optionDef_71 b (some b) = 1 := by simp [optionDef_71]

private lemma aux_eq_zero_lem_224 {a b : Fin d} (h : a ≠ b) : optionDef_71 b (some a) = 0 := by
  simp [optionDef_71, h]

private lemma aux_eq_lem_9109 (a b : Fin d) : aux_decl_98 a b a = b := by simp [aux_decl_98]

private lemma aux_eq_lem_9846 {a b : Fin d} (h : a ≠ b) : aux_decl_98 a b b = a := by
  simp [aux_decl_98, Ne.symm h]

private lemma aux_eq_lem_15154 {a b : Fin d} (hab : (b : ℕ) = a + 1) : aux_sym_302 (some a) (some b) = 1 := by
  show Int.sign (((b : ℕ) : ℤ) - (a : ℕ)) = 1
  rw [hab]; push_cast; simp

private lemma aux_eq_lem_10753 {a b : Fin d} (hab : (b : ℕ) = a + 1) : aux_sym_302 (some b) (some a) = -1 := by
  show Int.sign (((a : ℕ) : ℤ) - (b : ℕ)) = -1
  rw [hab]; push_cast; simp

private lemma eq_of_list_lem_113 {a b : Fin d} (hab : (b : ℕ) = a + 1) (l : List (Fin d)) (h : aux_sym_22 l)
    (hp : ∀ i ∈ l, i = a ∨ i = b) : aux_sym_7863 l = optionDef_71 b l.getLast? - optionDef_71 b l.head? := by
  have aux_sym_8036 : a ≠ b := fun e => by rw [e] at hab; omega
  induction l with
  | nil => simp [aux_sym_7863, optionDef_71]
  | cons x t ih =>
    cases t with
    | nil => simp [aux_sym_7863, optionDef_71]
    | cons y l =>
      have h' := List.isChain_cons_cons.mp h
      rw [eq_of_list_lem_105, ih h'.2 (fun i hi => hp i (List.mem_cons_of_mem _ hi))]
      simp only [List.head?_cons, List.getLast?_cons_cons]
      rcases hp x (by simp) with hx | hx <;> rcases hp y (by simp) with hy | hy <;> rw [hx, hy] <;>
        rw [hx, hy] at h'
      · exact absurd rfl h'.1
      · rw [aux_eq_lem_15154 hab, aux_eq_lem_4570, aux_eq_zero_lem_224 aux_sym_8036]; ring
      · rw [aux_eq_lem_10753 hab, aux_eq_lem_4570, aux_eq_zero_lem_224 aux_sym_8036]; ring
      · exact absurd rfl h'.1

private lemma list_eq_lem_35 {a b : Fin d} (aux_sym_8036 : a ≠ b) : ∀ l : List (Fin d), aux_sym_22 l → (∀ i ∈ l, i = a ∨ i = b) →
    aux_sym_22 (l.map (aux_decl_98 a b))
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | x :: y :: l, h, hp => by
      have h' := List.isChain_cons_cons.mp h
      have ih := list_eq_lem_35 aux_sym_8036 (y :: l) h'.2 (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      rw [List.map_cons] at ih ⊢
      refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
      rcases hp x (by simp) with hx | hx <;> rcases hp y (by simp) with hy | hy <;> rw [hx, hy] <;>
        rw [hx, hy] at h'
      · exact absurd rfl h'.1
      · rw [aux_eq_lem_9109, aux_eq_lem_9846 aux_sym_8036]; exact Ne.symm aux_sym_8036
      · rw [aux_eq_lem_9109, aux_eq_lem_9846 aux_sym_8036]; exact aux_sym_8036
      · exact absurd rfl h'.1

private lemma eq_of_list_lem_31 {a b : Fin d} (aux_sym_8036 : a ≠ b) (l : List (Fin d)) (hp : ∀ i ∈ l, i = a ∨ i = b) :
    ∀ i ∈ l.map (aux_decl_98 a b), i = a ∨ i = b := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  rcases hp j hj with h | h <;> rw [h]
  · rw [aux_eq_lem_9109]; exact Or.inr rfl
  · rw [aux_eq_lem_9846 aux_sym_8036]; exact Or.inl rfl

private lemma list_eq_lem_26 {a b : Fin d} (aux_sym_8036 : a ≠ b) (φ : MulAut (aux_sym_348 d)) (ha : φ (gen a) = gen b)
    (hb : φ (gen b) = gen b * gen a * gen b) : ∀ l : List (Fin d), (∀ i ∈ l, i = a ∨ i = b) →
    gen b * φ (aux_sym_133 l) * gen b = aux_sym_133 (l.map (aux_decl_98 a b))
  | [], _ => by simp [list_eq_lem_9, aux_sym_2502]
  | x :: l, hp => by
      have hx : gen b * φ (gen x) * gen b = gen (aux_decl_98 a b x) := by
        rcases hp x (by simp) with h | h <;> rw [h]
        · rw [ha, aux_eq_lem_9109, mul_assoc, aux_sym_2779]
        · rw [hb, aux_eq_lem_9846 aux_sym_8036]; simp only [mul_assoc, aux_sym_2779, aux_sym_2502, mul_one]
      rw [aux_lem_4608, map_mul, List.map_cons, aux_lem_4608,
        ← list_eq_lem_26 aux_sym_8036 φ ha hb l (fun i hi => hp i (List.mem_cons_of_mem _ hi)), ← hx]
      simp only [mul_assoc, aux_sym_2779]

theorem aux_ne_lem_199 (hN : AuxNs40) (hB : AuxNs364) {a b : Fin d}
    (φ : MulAut (Order.aux_sym_348 d)) (hφ : auxDef_2442 a b φ) (x : Order.aux_sym_348 d) (hl : ∀ i ∈ aux_sym_1319 x, i = a ∨ i = b) :
    ((aux_sym_1319 x).head? = some b → aux_decl_501 (gen b * φ x) = aux_decl_501 x + 1 ∧ gen b * φ x ≠ 1) ∧
    ((aux_sym_1319 x).getLast? = some b → aux_decl_501 (φ x * gen b) = aux_decl_501 x - 1 ∧ φ x * gen b ≠ 1) ∧
    ((aux_sym_1319 x).head? = some b → (aux_sym_1319 x).getLast? = some b →
      aux_decl_501 (gen b * φ x * gen b) = aux_decl_501 x ∧ gen b * φ x * gen b ≠ 1) := by
  obtain ⟨hab, ha, hb, -⟩ := hφ
  have aux_sym_8036 : a ≠ b := fun e => by rw [e] at hab; omega
  have hspec : aux_sym_22 (aux_sym_1319 x) ∧ aux_sym_133 (aux_sym_1319 x) = x := Classical.epsilon_spec (hN d x).exists
  have hwx : aux_decl_501 x = aux_sym_7863 (aux_sym_1319 x) := rfl
  generalize aux_sym_1319 x = r at hspec hwx hl
  obtain ⟨hr, hx⟩ := hspec
  have h_step_11964 : ∀ l, aux_sym_22 l → (∀ i ∈ l, i = a ∨ i = b) →
      aux_decl_501 (aux_sym_133 l) = optionDef_71 b l.getLast? - optionDef_71 b l.head? := fun l h hp => by
    rw [(hB d).1 l h, eq_of_list_lem_113 hab l h hp]
  have aux_sym_3753 : ∀ l : List (Fin d), aux_sym_22 l → aux_sym_133 l = 1 → l = [] := fun l h hw =>
    (hN d 1).unique ⟨h, hw⟩ ⟨List.isChain_nil, list_eq_lem_9⟩
  have hconj : gen b * φ x * gen b = aux_sym_133 (r.map (aux_decl_98 a b)) := by rw [← hx]; exact list_eq_lem_26 aux_sym_8036 φ ha hb r hl
  rw [hwx, eq_of_list_lem_113 hab r hr hl]
  have hy1 : gen b * φ x = aux_sym_133 (r.map (aux_decl_98 a b)) * gen b := by
    rw [← hconj, mul_assoc _ (gen b) (gen b), aux_sym_2502, mul_one]
  have hy2 : φ x * gen b = gen b * aux_sym_133 (r.map (aux_decl_98 a b)) := by
    rw [← hconj]; simp only [mul_assoc, aux_sym_2779]
  have h_step_37784 := list_eq_lem_35 aux_sym_8036 r hr hl
  have hmp := eq_of_list_lem_31 aux_sym_8036 r hl
  refine ⟨fun hh => ?_, fun hl' => ?_, fun hh hl' => ?_⟩
  · rw [hy1]
    rcases hlast : r.getLast? with _ | z
    · rw [List.getLast?_eq_none_iff] at hlast; simp [hlast] at hh
    obtain ⟨aux_sym_6612, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    rcases hl z (by simp) with hz | hz <;> subst hz
    ·
      have hr0 : aux_sym_6612 ≠ [] := by rintro rfl; simp at hh; exact aux_sym_8036 hh
      have hc := List.isChain_append.mp hr
      have hp0 : ∀ i ∈ aux_sym_6612, i = z ∨ i = b := fun i hi => hl i (by simp [hi])
      have h_step_33258 : aux_sym_6612.getLast? = some b := by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr0)
        rw [hw]
        rcases hp0 w (List.mem_of_getLast? hw) with e | e
        · exact absurd e (hc.2.2 w (by simp [hw]) z (by simp))
        · rw [e]
      have h_step_6409 : aux_sym_6612.head? = some b := by
        cases aux_sym_6612 with
        | nil => exact absurd rfl hr0
        | cons w t => simpa using hh
      rw [List.map_append, eq_of_list_lem_117, List.map_singleton, aux_eq_lem_9109, mul_assoc, aux_lem_4608, list_eq_lem_9,
        mul_one, aux_sym_2502, mul_one]
      have hm0 := list_eq_lem_35 aux_sym_8036 aux_sym_6612 hc.1 hp0
      refine ⟨?_, fun e => ?_⟩
      · rw [h_step_11964 _ hm0 (eq_of_list_lem_31 aux_sym_8036 aux_sym_6612 hp0), List.getLast?_map, List.head?_map, h_step_33258, h_step_6409]
        simp only [hh, Option.map_some, aux_eq_lem_9846 aux_sym_8036, aux_eq_lem_4570, aux_eq_zero_lem_224 aux_sym_8036]
        norm_num
      · exact (List.map_eq_nil_iff.mp (aux_sym_3753 _ hm0 e)) |> hr0
    ·
      have h_step_23599 : aux_sym_22 ((aux_sym_6612 ++ [z]).map (aux_decl_98 a z) ++ [z]) := by
        refine List.isChain_append.mpr ⟨h_step_37784, List.isChain_singleton _, fun p hp q hq => ?_⟩
        rw [List.getLast?_map, hlast] at hp
        simp only [Option.map_some, aux_eq_lem_9846 aux_sym_8036, Option.mem_def, Option.some.injEq] at hp
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
        rw [← hp, ← hq]; exact aux_sym_8036
      have hw := h_step_11964 _ h_step_23599 (fun i hi => by
        rcases List.mem_append.mp hi with h | h
        · exact hmp i h
        · exact Or.inr (List.mem_singleton.mp h))
      rw [eq_of_list_lem_117, aux_lem_4608, list_eq_lem_9, mul_one] at hw
      refine ⟨?_, fun e => ?_⟩
      · rw [hw]
        simp only [hh, List.getLast?_concat, List.head?_append, List.head?_map, Option.map_some,
          aux_eq_lem_9846 aux_sym_8036, Option.some_or, aux_eq_lem_4570, aux_eq_zero_lem_224 aux_sym_8036]
        norm_num
      · have e' : aux_sym_133 ((aux_sym_6612 ++ [z]).map (aux_decl_98 a z) ++ [z]) = 1 := by
          rw [eq_of_list_lem_117, aux_lem_4608, list_eq_lem_9, mul_one]; exact e
        simpa using aux_sym_3753 _ h_step_23599 e'
  · rw [hy2]
    rcases hhead : r.head? with _ | z
    · rw [List.head?_eq_none_iff] at hhead; simp [hhead] at hl'
    obtain ⟨r1, rfl⟩ := List.head?_eq_some_iff.mp hhead
    rcases hl z (by simp) with hz | hz <;> subst hz
    ·
      have hr1 : r1 ≠ [] := by rintro rfl; simp at hl'; exact aux_sym_8036 hl'
      have hc := List.isChain_cons.mp hr
      have hp1 : ∀ i ∈ r1, i = z ∨ i = b := fun i hi => hl i (by simp [hi])
      have h_step_6999 : r1.head? = some b := by
        cases r1 with
        | nil => exact absurd rfl hr1
        | cons w t =>
          rcases hp1 w (by simp) with e | e
          · exact absurd e.symm (hc.1 w (by simp))
          · rw [e]; rfl
      have h_step_26799 : r1.getLast? = some b := by
        rw [List.getLast?_cons] at hl'
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr1)
        rw [hw] at hl' ⊢; simpa using hl'
      rw [List.map_cons, aux_eq_lem_9109, aux_lem_4608, aux_sym_2779]
      have hm1 := list_eq_lem_35 aux_sym_8036 r1 hc.2 hp1
      refine ⟨?_, fun e => ?_⟩
      · rw [h_step_11964 _ hm1 (eq_of_list_lem_31 aux_sym_8036 r1 hp1), List.getLast?_map, List.head?_map, h_step_26799, h_step_6999]
        simp only [hl', Option.map_some, aux_eq_lem_9846 aux_sym_8036, aux_eq_lem_4570, aux_eq_zero_lem_224 aux_sym_8036]
        norm_num
      · exact (List.map_eq_nil_iff.mp (aux_sym_3753 _ hm1 e)) |> hr1
    ·
      have h_step_23599 : aux_sym_22 (z :: (z :: r1).map (aux_decl_98 a z)) := by
        refine List.isChain_cons.mpr ⟨fun q hq => ?_, h_step_37784⟩
        simp only [List.map_cons, List.head?_cons, aux_eq_lem_9846 aux_sym_8036, Option.mem_def, Option.some.injEq] at hq
        rw [← hq]; exact Ne.symm aux_sym_8036
      refine ⟨?_, fun e => ?_⟩
      · rw [← aux_lem_4608, (hB d).1 _ h_step_23599, eq_of_list_lem_105, eq_of_list_lem_113 hab _ h_step_37784 hmp, List.getLast?_map, List.head?_map]
        simp only [hl', hhead, Option.map_some, aux_eq_lem_9846 aux_sym_8036, aux_eq_lem_10753 hab,
          aux_eq_lem_4570, aux_eq_zero_lem_224 aux_sym_8036]
        norm_num
      · rw [← aux_lem_4608] at e
        simpa using aux_sym_3753 _ h_step_23599 e
  · rw [hconj]
    have hw := h_step_11964 _ h_step_37784 hmp
    refine ⟨?_, fun e => ?_⟩
    · rw [hw, List.getLast?_map, List.head?_map]
      simp only [hh, hl', Option.map_some, aux_eq_lem_9846 aux_sym_8036, aux_eq_zero_lem_224 aux_sym_8036, aux_eq_lem_4570]
      norm_num
    · have := aux_sym_3753 _ h_step_37784 e
      rw [List.map_eq_nil_iff] at this
      simp [this] at hh

end aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs1540.ListOptionNs
