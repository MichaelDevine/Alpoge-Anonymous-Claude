import Proofs.CoreArithmetic.OrderCoreArithmeticEq

namespace Arithmetic2.MilnorWood.Order

variable {d : ℕ}

private lemma core_arithmetic_eq_lem_5416 (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

private lemma core_arithmetic_eq_lem_6164 (x : Fin d) (g : CoreArithmeticNs212 d) : gen x * (gen x * g) = g := by
  rw [← mul_assoc, core_arithmetic_eq_lem_5416, one_mul]

private lemma core_arithmetic_ne_lem_70 : abs_sum_exists_of_deg_lem ([] : List (Fin d)) = 1 := by simp [abs_sum_exists_of_deg_lem]

private lemma matrix_linear_prop_lem_332 (x : Fin d) (l : List (Fin d)) : abs_sum_exists_of_deg_lem (x :: l) = gen x * abs_sum_exists_of_deg_lem l := by
  simp [abs_sum_exists_of_deg_lem]

private lemma core_arithmetic_eq_lem_20256 (l m : List (Fin d)) : abs_sum_exists_of_deg_lem (l ++ m) = abs_sum_exists_of_deg_lem l * abs_sum_exists_of_deg_lem m := by
  simp [abs_sum_exists_of_deg_lem]

private lemma core_arithmetic_eq_lem_17008 (x : Fin d) (l : List (Fin d)) :
    coreArithmeticDef_2112 (x :: l) = matrix_linear_eq_lem_192 (some x) l.head? + coreArithmeticDef_2112 l := by
  cases l <;> rfl

private lemma core_arithmetic_lt_lem_802 (x y : Fin d) : matrix_linear_eq_lem_192 (some x) (some y) =
    if (x : ℕ) < y then 1 else if (y : ℕ) < x then -1 else 0 := by
  show Int.sign (((y : ℕ) : ℤ) - (x : ℕ)) = _
  split_ifs with h1 h2
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have h : ((y : ℕ) : ℤ) - (x : ℕ) = 0 := by omega
    rw [h]
    rfl

private lemma core_arithmetic_eq_lem_1790 {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hxa : x ≠ a)
    (hxb : x ≠ b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    matrix_linear_eq_lem_192 (some x) (some y) = matrix_linear_eq_lem_192 (some x) (some z) := by
  have h_step_hyp_20434 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
  have h_step_hyp_18494 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [core_arithmetic_lt_lem_802] <;>
    split_ifs <;> omega

private lemma core_arithmetic_eq_lem_17512 {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hxa : x ≠ a)
    (hxb : x ≠ b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    matrix_linear_eq_lem_192 (some y) (some x) = matrix_linear_eq_lem_192 (some z) (some x) := by
  have h_step_hyp_20434 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
  have h_step_hyp_18494 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [core_arithmetic_lt_lem_802] <;>
    split_ifs <;> omega

private lemma core_arithmetic_eq_lem_13164 {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hx : x = a ∨ x = b)
    (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    matrix_linear_eq_lem_192 (some x) (some y) + matrix_linear_eq_lem_192 (some y) (some z) = matrix_linear_eq_lem_192 (some x) (some z) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp only [core_arithmetic_lt_lem_802] <;> split_ifs <;> omega

private lemma combinatorics_graph_eq_lem_6102 {a b x y z : Fin d} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hz : z = a ∨ z = b) (hzx : z ≠ x) (hxy : x ≠ y) : z = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | exact absurd rfl hzx | exact absurd rfl hxy

private lemma core_arithmetic_eq_of_abs_lem_30 {a b : Fin d} (hab : (b : ℕ) = a + 1) :
    ∀ (B : List (Fin d)) (x : Fin d), PolynomialRingsNs6 (x :: B) → (∀ y ∈ x :: B, y = a ∨ y = b) →
      coreArithmeticDef_2112 (x :: B) = matrix_linear_eq_lem_192 (some x) (some ((x :: B).getLast (List.cons_ne_nil x B)))
  | [], x, _, _ => by simp [coreArithmeticDef_2112, core_arithmetic_lt_lem_802]
  | y :: B, x, hr, hx => by
    have hr' := List.isChain_cons_cons.mp hr
    have ih := core_arithmetic_eq_of_abs_lem_30 hab B y hr'.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    rw [show coreArithmeticDef_2112 (x :: y :: B) = matrix_linear_eq_lem_192 (some x) (some y) + coreArithmeticDef_2112 (y :: B) from rfl, ih,
      List.getLast_cons_cons]
    exact core_arithmetic_eq_lem_13164 hab (hx x (by simp)) (hx y (by simp))
      (hx _ (List.mem_cons_of_mem _ (List.getLast_mem _)))

private lemma core_arithmetic_eq_lem_12232 {a b : Fin d} {φ : MulAut (CoreArithmeticNs212 d)} (hφ : IsCoreArithmeticEqPred504 a b φ) (x : Fin d)
    (hx : x = a ∨ x = b) : φ (gen x) = gen b * gen a * gen x := by
  rcases hx with rfl | rfl
  · rw [hφ.2.1, mul_assoc, core_arithmetic_eq_lem_5416, mul_one]
  · rw [hφ.2.2.1]

private lemma core_arithmetic_eq_lem_1622 {a b : Fin d} (x : Fin d) (hx : x = a ∨ x = b) :
    gen b * gen a * gen x * (gen b * gen a) = gen x := by
  rcases hx with rfl | rfl <;> simp only [mul_assoc, core_arithmetic_eq_lem_5416, core_arithmetic_eq_lem_6164, mul_one]

private lemma abs_ne_lem {a b : Fin d} {φ : MulAut (CoreArithmeticNs212 d)} (hφ : IsCoreArithmeticEqPred504 a b φ) :
    ∀ (B : List (Fin d)) (x : Fin d), PolynomialRingsNs6 (x :: B) → (∀ y ∈ x :: B, y = a ∨ y = b) →
      ((x :: B).getLast (List.cons_ne_nil x B) = x → φ (abs_sum_exists_of_deg_lem (x :: B)) = gen b * gen a * abs_sum_exists_of_deg_lem (x :: B)) ∧
      ((x :: B).getLast (List.cons_ne_nil x B) ≠ x → φ (abs_sum_exists_of_deg_lem (x :: B)) = abs_sum_exists_of_deg_lem (x :: B))
  | [], x, _, hx => by
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    simp only [matrix_linear_prop_lem_332, core_arithmetic_ne_lem_70, mul_one]
    exact core_arithmetic_eq_lem_12232 hφ x (hx x (by simp))
  | y :: B, x, hr, hx => by
    have hr' := List.isChain_cons_cons.mp hr
    have ih := abs_ne_lem hφ B y hr'.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    have hxab := hx x (by simp)
    have h_mem_hyp_1730 := hx y (by simp)
    have h_eq_hyp_476 := hx _ (List.mem_cons_of_mem _ (List.getLast_mem (List.cons_ne_nil y B)))
    rw [List.getLast_cons_cons]
    constructor
    · intro hzx
      have hzy : (y :: B).getLast (List.cons_ne_nil y B) ≠ y := by
        rw [hzx]
        exact hr'.1
      rw [matrix_linear_prop_lem_332, map_mul, ih.2 hzy, core_arithmetic_eq_lem_12232 hφ x hxab, mul_assoc (gen b * gen a)]
    · intro hzx
      have hzy := combinatorics_graph_eq_lem_6102 hxab h_mem_hyp_1730 h_eq_hyp_476 hzx hr'.1
      rw [matrix_linear_prop_lem_332, map_mul, ih.1 hzy, core_arithmetic_eq_lem_12232 hφ x hxab]
      calc gen b * gen a * gen x * (gen b * gen a * abs_sum_exists_of_deg_lem (y :: B))
          = gen b * gen a * gen x * (gen b * gen a) * abs_sum_exists_of_deg_lem (y :: B) := by simp only [mul_assoc]
        _ = gen x * abs_sum_exists_of_deg_lem (y :: B) := by rw [core_arithmetic_eq_lem_1622 x hxab]

private lemma core_arithmetic_exists_lem_1204 {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (CoreArithmeticNs212 d)}
    (hφ : IsCoreArithmeticEqPred504 a b φ) (x : Fin d) (B : List (Fin d)) (hr : PolynomialRingsNs6 (x :: B))
    (hx : ∀ y ∈ x :: B, y = a ∨ y = b) :
    ∃ c C, PolynomialRingsNs6 (c :: C) ∧ (∀ y ∈ c :: C, y = a ∨ y = b) ∧ abs_sum_exists_of_deg_lem (c :: C) = φ (abs_sum_exists_of_deg_lem (x :: B)) ∧
      coreArithmeticDef_2112 (c :: C) = coreArithmeticDef_2112 (x :: B) := by
  have coeff_ne_zero_of_val_lem : a ≠ b := fun h => by rw [h] at hab; omega
  have h_step_hyp_25648 := abs_ne_lem hφ B x hr hx
  have h_step_hyp_23630 := core_arithmetic_eq_of_abs_lem_30 hab B x hr hx
  by_cases hzx : (x :: B).getLast (List.cons_ne_nil x B) = x
  · rcases hx x (by simp) with hxa | hxb
    · subst hxa
      rcases B with _ | ⟨y, C⟩
      · refine ⟨b, [], List.isChain_singleton _, by simp, ?_, rfl⟩
        rw [matrix_linear_prop_lem_332, matrix_linear_prop_lem_332, core_arithmetic_ne_lem_70, mul_one, mul_one, hφ.2.1]
      · have hr' := List.isChain_cons_cons.mp hr
        have hy : y = b := by
          rcases hx y (by simp) with h | h
          · exact absurd h.symm hr'.1
          · exact h
        subst hy
        rcases C with _ | ⟨w, D⟩
        · exact absurd (by simpa using hzx) coeff_ne_zero_of_val_lem.symm
        · have h_step_hyp_15236 := List.isChain_cons_cons.mp hr'.2
          have h_mem_hyp_2902 : ∀ t ∈ w :: D, t = x ∨ t = y := fun t ht => hx t (by simp [ht])
          have hw : w = x := by
            rcases h_mem_hyp_2902 w (by simp) with h | h
            · exact h
            · exact absurd h.symm h_step_hyp_15236.1
          refine ⟨w, D, h_step_hyp_15236.2, h_mem_hyp_2902, ?_, ?_⟩
          · rw [h_step_hyp_25648.1 hzx]
            simp only [matrix_linear_prop_lem_332, mul_assoc, core_arithmetic_eq_lem_6164]
          · rw [core_arithmetic_eq_of_abs_lem_30 hab D w h_step_hyp_15236.2 h_mem_hyp_2902, h_step_hyp_23630, hzx]
            simp only [List.getLast_cons_cons] at hzx
            rw [hzx, hw]
    · subst hxb
      refine ⟨x, a :: x :: B, ?_, ?_, ?_, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨coeff_ne_zero_of_val_lem.symm, List.isChain_cons_cons.mpr ⟨coeff_ne_zero_of_val_lem, hr⟩⟩
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exact hx t (by simp [h])
      · rw [h_step_hyp_25648.1 hzx, matrix_linear_prop_lem_332, matrix_linear_prop_lem_332, mul_assoc]
      · have hB' : PolynomialRingsNs6 (x :: a :: x :: B) :=
          List.isChain_cons_cons.mpr ⟨coeff_ne_zero_of_val_lem.symm, List.isChain_cons_cons.mpr ⟨coeff_ne_zero_of_val_lem, hr⟩⟩
        have hab' : ∀ t ∈ x :: a :: x :: B, t = a ∨ t = x := by
          intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · exact hx t (by simp [h])
        rw [core_arithmetic_eq_of_abs_lem_30 hab (a :: x :: B) x hB' hab', h_step_hyp_23630, List.getLast_cons_cons,
          List.getLast_cons_cons]
  · exact ⟨x, B, hr, hx, (h_step_hyp_25648.2 hzx).symm, rfl⟩

private lemma core_arithmetic_eq_of_abs_lem_8 (a b : Fin d) :
    ∀ l : List (Fin d), ∃ B m, l = B ++ m ∧ (∀ y ∈ B, y = a ∨ y = b) ∧
      ∀ y ∈ m.head?, ¬ (y = a ∨ y = b)
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | x :: l => by
    by_cases hx : x = a ∨ x = b
    · obtain ⟨B, m, rfl, hB, hm⟩ := core_arithmetic_eq_of_abs_lem_8 a b l
      exact ⟨x :: B, m, rfl, by simpa [hx] using hB, hm⟩
    · exact ⟨[], x :: l, rfl, by simp, fun y hy => by simp at hy; exact hy ▸ hx⟩

private lemma core_arithmetic_exists_lem_1002 (hB : MatrixLinearNs118) {a b : Fin d} (hab : (b : ℕ) = a + 1)
    {φ : MulAut (CoreArithmeticNs212 d)} (hφ : IsCoreArithmeticEqPred504 a b φ) :
    ∀ (n : ℕ) (l : List (Fin d)), l.length ≤ n → PolynomialRingsNs6 l → ∃ l', PolynomialRingsNs6 l' ∧ abs_sum_exists_of_deg_lem l' = φ (abs_sum_exists_of_deg_lem l) ∧
      coreArithmeticDef_2112 l' = coreArithmeticDef_2112 l ∧ (l = [] → l' = []) ∧
      (∀ y, l.head? = some y → y ≠ a → y ≠ b → l'.head? = some y) ∧
      (∀ y, l.head? = some y → (y = a ∨ y = b) → ∃ y', l'.head? = some y' ∧ (y' = a ∨ y' = b)) := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    have h : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h
    exact ⟨[], List.isChain_nil, by simp [core_arithmetic_ne_lem_70], rfl, fun _ => rfl, by simp, by simp⟩
  | succ n ih =>
    intro l hl h_step_hyp_26672
    obtain ⟨B, m, rfl, h_step_hyp_60586, hm⟩ := core_arithmetic_eq_of_abs_lem_8 a b l
    rcases B with _ | ⟨x, B⟩
    · rcases m with _ | ⟨x, m⟩
      · exact ⟨[], List.isChain_nil, by simp [core_arithmetic_ne_lem_70], rfl, fun _ => rfl, by simp, by simp⟩
      · have hx : ¬ (x = a ∨ x = b) := hm x rfl
        push Not at hx
        have h_deg_eq_hyp : PolynomialRingsNs6 (x :: m) := h_step_hyp_26672
        have hlen : m.length ≤ n := by simp at hl; omega
        obtain ⟨m', hr', hw', ht', hnil, hout, core_arithmetic_prop_lem_2620⟩ := ih m hlen (List.isChain_cons.mp h_deg_eq_hyp).2
        have hhead : ∀ y ∈ m'.head?, x ≠ y := by
          intro y hy
          rcases h_le_hyp_5840 : m.head? with _ | w
          · rw [hnil (List.head?_eq_none_iff.mp h_le_hyp_5840)] at hy
            simp at hy
          · by_cases hw : w = a ∨ w = b
            · obtain ⟨y', hy', h_step_hyp_29546⟩ := core_arithmetic_prop_lem_2620 w h_le_hyp_5840 hw
              rw [hy'] at hy
              have h_step_hyp_19990 : y' = y := Option.some.inj hy
              rw [← h_step_hyp_19990]
              rintro rfl
              rcases h_step_hyp_29546 with h | h
              · exact hx.1 h
              · exact hx.2 h
            · push Not at hw
              rw [hout w h_le_hyp_5840 hw.1 hw.2] at hy
              have hwy : w = y := Option.some.inj hy
              rw [← hwy]
              exact (List.isChain_cons.mp h_deg_eq_hyp).1 w h_le_hyp_5840
        have core_arithmetic_exists_lem_630 : matrix_linear_eq_lem_192 (some x) m'.head? = matrix_linear_eq_lem_192 (some x) m.head? := by
          rcases h_le_hyp_5840 : m.head? with _ | w
          · rw [hnil (List.head?_eq_none_iff.mp h_le_hyp_5840)]
            rfl
          · by_cases hw : w = a ∨ w = b
            · obtain ⟨y', hy', h_step_hyp_29546⟩ := core_arithmetic_prop_lem_2620 w h_le_hyp_5840 hw
              rw [hy']
              exact core_arithmetic_eq_lem_1790 hab hx.1 hx.2 h_step_hyp_29546 hw
            · push Not at hw
              rw [hout w h_le_hyp_5840 hw.1 hw.2]
        refine ⟨x :: m', List.isChain_cons.mpr ⟨hhead, hr'⟩, ?_, ?_, by simp, ?_, ?_⟩
        · rw [List.nil_append, matrix_linear_prop_lem_332, matrix_linear_prop_lem_332, map_mul, hw', hφ.2.2.2 x hx.1 hx.2]
        · rw [List.nil_append]
          rw [core_arithmetic_eq_lem_17008, core_arithmetic_eq_lem_17008, core_arithmetic_exists_lem_630, ht']
        · intro y hy _ _
          simpa using hy
        · intro y hy h_mem_hyp_1730
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hy
          subst hy
          exact absurd h_mem_hyp_1730 (by push Not; exact hx)
    · have h_deg_eq_hyp := List.isChain_append.mp h_step_hyp_26672
      obtain ⟨h_step_hyp_18696, hrm, -⟩ := h_deg_eq_hyp
      have hlen : m.length ≤ n := by simp at hl; omega
      obtain ⟨m', hr', hw', ht', hnil, hout, -⟩ := ih m hlen hrm
      have hmm : m'.head? = m.head? := by
        rcases h_le_hyp_5840 : m.head? with _ | w
        · rw [hnil (List.head?_eq_none_iff.mp h_le_hyp_5840)]
          rfl
        · have hw := hm w h_le_hyp_5840
          push Not at hw
          exact hout w h_le_hyp_5840 hw.1 hw.2
      obtain ⟨c, C, h_finrank_hyp, h_step_hyp_13056, h_step_hyp_59352, h_step_hyp_48720⟩ := core_arithmetic_exists_lem_1204 hab hφ x B h_step_hyp_18696 h_step_hyp_60586
      have hlast : ∀ p q : Fin d, (p = a ∨ p = b) → (q = a ∨ q = b) →
          matrix_linear_eq_lem_192 (some p) m.head? = matrix_linear_eq_lem_192 (some q) m.head? := by
        intro p q hp hq
        rcases h_le_hyp_5840 : m.head? with _ | w
        · rfl
        · have hw := hm w h_le_hyp_5840
          push Not at hw
          exact core_arithmetic_eq_lem_17512 hab hw.1 hw.2 hp hq
      refine ⟨(c :: C) ++ m', ?_, ?_, ?_, by simp, ?_, ?_⟩
      · refine List.isChain_append.mpr ⟨h_finrank_hyp, hr', fun p hp q hq => ?_⟩
        rw [hmm] at hq
        have hpab := h_step_hyp_13056 p (List.mem_of_getLast? hp)
        rintro rfl
        exact hm p hq hpab
      · rw [core_arithmetic_eq_lem_20256, core_arithmetic_eq_lem_20256, map_mul, h_step_hyp_59352, hw']
      · rw [(hB d).2.1 (c :: C) m', (hB d).2.1 (x :: B) m, h_step_hyp_48720, ht', hmm,
          List.getLast?_eq_some_getLast (List.cons_ne_nil c C),
          List.getLast?_eq_some_getLast (List.cons_ne_nil x B),
          hlast _ _ (h_step_hyp_13056 _ (List.getLast_mem _)) (h_step_hyp_60586 _ (List.getLast_mem _))]
      · intro y hy hya hyb
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hy
        rcases h_step_hyp_60586 x (by simp) with h | h
        · exact absurd (hy.symm.trans h) hya
        · exact absurd (hy.symm.trans h) hyb
      · intro y _ _
        exact ⟨c, rfl, h_step_hyp_13056 c (by simp)⟩

theorem core_arithmetic_eq_lem_24442 : IsCoreArithmeticEqPred2690 := by
  intro hNF hB d a b φ hφ g
  obtain ⟨l, ⟨hl, rfl⟩, -⟩ := hNF d g
  obtain ⟨l', hr', hw', ht', -⟩ := core_arithmetic_exists_lem_1002 hB hφ.1 hφ l.length l le_rfl hl
  rw [← hw', (hB d).1 l' hr', (hB d).1 l hl, ht']

end Arithmetic2.MilnorWood.Order
