import Proofs.General.AuxLemmas772

namespace aux_sym_5167.aux_sym_7962.Order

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

private lemma aux_sym_9776 (x y : Fin d) : aux_sym_302 (some x) (some y) =
    if (x : ℕ) < y then 1 else if (y : ℕ) < x then -1 else 0 := by
  show Int.sign (((y : ℕ) : ℤ) - (x : ℕ)) = _
  split_ifs with h1 h2
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have h : ((y : ℕ) : ℤ) - (x : ℕ) = 0 := by omega
    rw [h]
    rfl

private lemma aux_eq_lem_1280 {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hxa : x ≠ a)
    (hxb : x ≠ b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    aux_sym_302 (some x) (some y) = aux_sym_302 (some x) (some z) := by
  have h_step_18079 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
  have h_step_16346 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [aux_sym_9776] <;>
    split_ifs <;> omega

private lemma aux_eq_lem_11267 {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hxa : x ≠ a)
    (hxb : x ≠ b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    aux_sym_302 (some y) (some x) = aux_sym_302 (some z) (some x) := by
  have h_step_18079 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
  have h_step_16346 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [aux_sym_9776] <;>
    split_ifs <;> omega

private lemma aux_eq_lem_8461 {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hx : x = a ∨ x = b)
    (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    aux_sym_302 (some x) (some y) + aux_sym_302 (some y) (some z) = aux_sym_302 (some x) (some z) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp only [aux_sym_9776] <;> split_ifs <;> omega

private lemma aux_eq_lem_15889 {a b x y z : Fin d} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hz : z = a ∨ z = b) (hzx : z ≠ x) (hxy : x ≠ y) : z = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | exact absurd rfl hzx | exact absurd rfl hxy

private lemma list_eq_lem_19 {a b : Fin d} (hab : (b : ℕ) = a + 1) :
    ∀ (B : List (Fin d)) (x : Fin d), aux_sym_22 (x :: B) → (∀ y ∈ x :: B, y = a ∨ y = b) →
      aux_sym_7863 (x :: B) = aux_sym_302 (some x) (some ((x :: B).getLast (List.cons_ne_nil x B)))
  | [], x, _, _ => by simp [aux_sym_7863, aux_sym_9776]
  | y :: B, x, hr, hx => by
    have hr' := List.isChain_cons_cons.mp hr
    have ih := list_eq_lem_19 hab B y hr'.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    rw [show aux_sym_7863 (x :: y :: B) = aux_sym_302 (some x) (some y) + aux_sym_7863 (y :: B) from rfl, ih,
      List.getLast_cons_cons]
    exact aux_eq_lem_8461 hab (hx x (by simp)) (hx y (by simp))
      (hx _ (List.mem_cons_of_mem _ (List.getLast_mem _)))

private lemma aux_eq_lem_7876 {a b : Fin d} {φ : MulAut (aux_sym_348 d)} (hφ : auxDef_2442 a b φ) (x : Fin d)
    (hx : x = a ∨ x = b) : φ (gen x) = gen b * gen a * gen x := by
  rcases hx with rfl | rfl
  · rw [hφ.2.1, mul_assoc, aux_sym_2502, mul_one]
  · rw [hφ.2.2.1]

private lemma aux_eq_lem_1161 {a b : Fin d} (x : Fin d) (hx : x = a ∨ x = b) :
    gen b * gen a * gen x * (gen b * gen a) = gen x := by
  rcases hx with rfl | rfl <;> simp only [mul_assoc, aux_sym_2502, aux_sym_2779, mul_one]

private lemma list_ne_lem {a b : Fin d} {φ : MulAut (aux_sym_348 d)} (hφ : auxDef_2442 a b φ) :
    ∀ (B : List (Fin d)) (x : Fin d), aux_sym_22 (x :: B) → (∀ y ∈ x :: B, y = a ∨ y = b) →
      ((x :: B).getLast (List.cons_ne_nil x B) = x → φ (aux_sym_133 (x :: B)) = gen b * gen a * aux_sym_133 (x :: B)) ∧
      ((x :: B).getLast (List.cons_ne_nil x B) ≠ x → φ (aux_sym_133 (x :: B)) = aux_sym_133 (x :: B))
  | [], x, _, hx => by
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    simp only [aux_lem_4608, list_eq_lem_9, mul_one]
    exact aux_eq_lem_7876 hφ x (hx x (by simp))
  | y :: B, x, hr, hx => by
    have hr' := List.isChain_cons_cons.mp hr
    have ih := list_ne_lem hφ B y hr'.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    have hxab := hx x (by simp)
    have h_step_21539 := hx y (by simp)
    have h_step_2995 := hx _ (List.mem_cons_of_mem _ (List.getLast_mem (List.cons_ne_nil y B)))
    rw [List.getLast_cons_cons]
    constructor
    · intro hzx
      have hzy : (y :: B).getLast (List.cons_ne_nil y B) ≠ y := by
        rw [hzx]
        exact hr'.1
      rw [aux_lem_4608, map_mul, ih.2 hzy, aux_eq_lem_7876 hφ x hxab, mul_assoc (gen b * gen a)]
    · intro hzx
      have hzy := aux_eq_lem_15889 hxab h_step_21539 h_step_2995 hzx hr'.1
      rw [aux_lem_4608, map_mul, ih.1 hzy, aux_eq_lem_7876 hφ x hxab]
      calc gen b * gen a * gen x * (gen b * gen a * aux_sym_133 (y :: B))
          = gen b * gen a * gen x * (gen b * gen a) * aux_sym_133 (y :: B) := by simp only [mul_assoc]
        _ = gen x * aux_sym_133 (y :: B) := by rw [aux_eq_lem_1161 x hxab]

private lemma eq_of_list_lem_130 {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (aux_sym_348 d)}
    (hφ : auxDef_2442 a b φ) (x : Fin d) (B : List (Fin d)) (hr : aux_sym_22 (x :: B))
    (hx : ∀ y ∈ x :: B, y = a ∨ y = b) :
    ∃ c C, aux_sym_22 (c :: C) ∧ (∀ y ∈ c :: C, y = a ∨ y = b) ∧ aux_sym_133 (c :: C) = φ (aux_sym_133 (x :: B)) ∧
      aux_sym_7863 (c :: C) = aux_sym_7863 (x :: B) := by
  have aux_sym_8036 : a ≠ b := fun h => by rw [h] at hab; omega
  have h_step_22666 := list_ne_lem hφ B x hr hx
  have h_step_20935 := list_eq_lem_19 hab B x hr hx
  by_cases hzx : (x :: B).getLast (List.cons_ne_nil x B) = x
  · rcases hx x (by simp) with hxa | hxb
    · subst hxa
      rcases B with _ | ⟨y, C⟩
      · refine ⟨b, [], List.isChain_singleton _, by simp, ?_, rfl⟩
        rw [aux_lem_4608, aux_lem_4608, list_eq_lem_9, mul_one, mul_one, hφ.2.1]
      · have hr' := List.isChain_cons_cons.mp hr
        have hy : y = b := by
          rcases hx y (by simp) with h | h
          · exact absurd h.symm hr'.1
          · exact h
        subst hy
        rcases C with _ | ⟨w, D⟩
        · exact absurd (by simpa using hzx) aux_sym_8036.symm
        · have h_step_13460 := List.isChain_cons_cons.mp hr'.2
          have h_step_37703 : ∀ t ∈ w :: D, t = x ∨ t = y := fun t ht => hx t (by simp [ht])
          have hw : w = x := by
            rcases h_step_37703 w (by simp) with h | h
            · exact h
            · exact absurd h.symm h_step_13460.1
          refine ⟨w, D, h_step_13460.2, h_step_37703, ?_, ?_⟩
          · rw [h_step_22666.1 hzx]
            simp only [aux_lem_4608, mul_assoc, aux_sym_2779]
          · rw [list_eq_lem_19 hab D w h_step_13460.2 h_step_37703, h_step_20935, hzx]
            simp only [List.getLast_cons_cons] at hzx
            rw [hzx, hw]
    · subst hxb
      refine ⟨x, a :: x :: B, ?_, ?_, ?_, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨aux_sym_8036.symm, List.isChain_cons_cons.mpr ⟨aux_sym_8036, hr⟩⟩
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exact hx t (by simp [h])
      · rw [h_step_22666.1 hzx, aux_lem_4608, aux_lem_4608, mul_assoc]
      · have hB' : aux_sym_22 (x :: a :: x :: B) :=
          List.isChain_cons_cons.mpr ⟨aux_sym_8036.symm, List.isChain_cons_cons.mpr ⟨aux_sym_8036, hr⟩⟩
        have hab' : ∀ t ∈ x :: a :: x :: B, t = a ∨ t = x := by
          intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · exact hx t (by simp [h])
        rw [list_eq_lem_19 hab (a :: x :: B) x hB' hab', h_step_20935, List.getLast_cons_cons,
          List.getLast_cons_cons]
  · exact ⟨x, B, hr, hx, (h_step_22666.2 hzx).symm, rfl⟩

private lemma list_eq_lem_6 (a b : Fin d) :
    ∀ l : List (Fin d), ∃ B m, l = B ++ m ∧ (∀ y ∈ B, y = a ∨ y = b) ∧
      ∀ y ∈ m.head?, ¬ (y = a ∨ y = b)
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | x :: l => by
    by_cases hx : x = a ∨ x = b
    · obtain ⟨B, m, rfl, hB, hm⟩ := list_eq_lem_6 a b l
      exact ⟨x :: B, m, rfl, by simpa [hx] using hB, hm⟩
    · exact ⟨[], x :: l, rfl, by simp, fun y hy => by simp at hy; exact hy ▸ hx⟩

private lemma list_le_lem_12 (hB : AuxNs364) {a b : Fin d} (hab : (b : ℕ) = a + 1)
    {φ : MulAut (aux_sym_348 d)} (hφ : auxDef_2442 a b φ) :
    ∀ (n : ℕ) (l : List (Fin d)), l.length ≤ n → aux_sym_22 l → ∃ l', aux_sym_22 l' ∧ aux_sym_133 l' = φ (aux_sym_133 l) ∧
      aux_sym_7863 l' = aux_sym_7863 l ∧ (l = [] → l' = []) ∧
      (∀ y, l.head? = some y → y ≠ a → y ≠ b → l'.head? = some y) ∧
      (∀ y, l.head? = some y → (y = a ∨ y = b) → ∃ y', l'.head? = some y' ∧ (y' = a ∨ y' = b)) := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    have h : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h
    exact ⟨[], List.isChain_nil, by simp [list_eq_lem_9], rfl, fun _ => rfl, by simp, by simp⟩
  | succ n ih =>
    intro l hl h_step_23599
    obtain ⟨B, m, rfl, h_step_53630, hm⟩ := list_eq_lem_6 a b l
    rcases B with _ | ⟨x, B⟩
    · rcases m with _ | ⟨x, m⟩
      · exact ⟨[], List.isChain_nil, by simp [list_eq_lem_9], rfl, fun _ => rfl, by simp, by simp⟩
      · have hx : ¬ (x = a ∨ x = b) := hm x rfl
        push Not at hx
        have h_step_30032 : aux_sym_22 (x :: m) := h_step_23599
        have hlen : m.length ≤ n := by simp at hl; omega
        obtain ⟨m', hr', hw', ht', hnil, hout, aux_sym_7472⟩ := ih m hlen (List.isChain_cons.mp h_step_30032).2
        have hhead : ∀ y ∈ m'.head?, x ≠ y := by
          intro y hy
          rcases h_step_20972 : m.head? with _ | w
          · rw [hnil (List.head?_eq_none_iff.mp h_step_20972)] at hy
            simp at hy
          · by_cases hw : w = a ∨ w = b
            · obtain ⟨y', hy', h_step_26109⟩ := aux_sym_7472 w h_step_20972 hw
              rw [hy'] at hy
              have h_step_17688 : y' = y := Option.some.inj hy
              rw [← h_step_17688]
              rintro rfl
              rcases h_step_26109 with h | h
              · exact hx.1 h
              · exact hx.2 h
            · push Not at hw
              rw [hout w h_step_20972 hw.1 hw.2] at hy
              have hwy : w = y := Option.some.inj hy
              rw [← hwy]
              exact (List.isChain_cons.mp h_step_30032).1 w h_step_20972
        have aux_sym_5024 : aux_sym_302 (some x) m'.head? = aux_sym_302 (some x) m.head? := by
          rcases h_step_20972 : m.head? with _ | w
          · rw [hnil (List.head?_eq_none_iff.mp h_step_20972)]
            rfl
          · by_cases hw : w = a ∨ w = b
            · obtain ⟨y', hy', h_step_26109⟩ := aux_sym_7472 w h_step_20972 hw
              rw [hy']
              exact aux_eq_lem_1280 hab hx.1 hx.2 h_step_26109 hw
            · push Not at hw
              rw [hout w h_step_20972 hw.1 hw.2]
        refine ⟨x :: m', List.isChain_cons.mpr ⟨hhead, hr'⟩, ?_, ?_, by simp, ?_, ?_⟩
        · rw [List.nil_append, aux_lem_4608, aux_lem_4608, map_mul, hw', hφ.2.2.2 x hx.1 hx.2]
        · rw [List.nil_append]
          rw [eq_of_list_lem_105, eq_of_list_lem_105, aux_sym_5024, ht']
        · intro y hy _ _
          simpa using hy
        · intro y hy h_step_21539
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hy
          subst hy
          exact absurd h_step_21539 (by push Not; exact hx)
    · have h_step_30032 := List.isChain_append.mp h_step_23599
      obtain ⟨h_step_16523, hrm, -⟩ := h_step_30032
      have hlen : m.length ≤ n := by simp at hl; omega
      obtain ⟨m', hr', hw', ht', hnil, hout, -⟩ := ih m hlen hrm
      have hmm : m'.head? = m.head? := by
        rcases h_step_20972 : m.head? with _ | w
        · rw [hnil (List.head?_eq_none_iff.mp h_step_20972)]
          rfl
        · have hw := hm w h_step_20972
          push Not at hw
          exact hout w h_step_20972 hw.1 hw.2
      obtain ⟨c, C, h_step_2550, h_step_11510, h_step_52511, h_step_43123⟩ := eq_of_list_lem_130 hab hφ x B h_step_16523 h_step_53630
      have hlast : ∀ p q : Fin d, (p = a ∨ p = b) → (q = a ∨ q = b) →
          aux_sym_302 (some p) m.head? = aux_sym_302 (some q) m.head? := by
        intro p q hp hq
        rcases h_step_20972 : m.head? with _ | w
        · rfl
        · have hw := hm w h_step_20972
          push Not at hw
          exact aux_eq_lem_11267 hab hw.1 hw.2 hp hq
      refine ⟨(c :: C) ++ m', ?_, ?_, ?_, by simp, ?_, ?_⟩
      · refine List.isChain_append.mpr ⟨h_step_2550, hr', fun p hp q hq => ?_⟩
        rw [hmm] at hq
        have hpab := h_step_11510 p (List.mem_of_getLast? hp)
        rintro rfl
        exact hm p hq hpab
      · rw [eq_of_list_lem_117, eq_of_list_lem_117, map_mul, h_step_52511, hw']
      · rw [(hB d).2.1 (c :: C) m', (hB d).2.1 (x :: B) m, h_step_43123, ht', hmm,
          List.getLast?_eq_some_getLast (List.cons_ne_nil c C),
          List.getLast?_eq_some_getLast (List.cons_ne_nil x B),
          hlast _ _ (h_step_11510 _ (List.getLast_mem _)) (h_step_53630 _ (List.getLast_mem _))]
      · intro y hy hya hyb
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hy
        rcases h_step_53630 x (by simp) with h | h
        · exact absurd (hy.symm.trans h) hya
        · exact absurd (hy.symm.trans h) hyb
      · intro y _ _
        exact ⟨c, rfl, h_step_11510 c (by simp)⟩

theorem aux_lem_31580 : auxDef_12489 := by
  intro hNF hB d a b φ hφ g
  obtain ⟨l, ⟨hl, rfl⟩, -⟩ := hNF d g
  obtain ⟨l', hr', hw', ht', -⟩ := list_le_lem_12 hB hφ.1 hφ l.length l le_rfl hl
  rw [← hw', (hB d).1 l' hr', (hB d).1 l hl, ht']

end aux_sym_5167.aux_sym_7962.Order
