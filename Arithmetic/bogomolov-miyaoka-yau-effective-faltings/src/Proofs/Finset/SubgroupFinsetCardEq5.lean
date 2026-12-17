import Proofs.General.AuxLemmas866
import Proofs.Topology.SubgroupFilterFinsetEq

namespace aux_sym_5167.aux_sym_7962.AuxNs102
open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102.SubgroupFilterNs

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma eq_of_list_lem_77 {m : ℕ} {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.aux_sym_348 (d + 2))}
    (hφ : auxDef_9720 col m φ) (a : Fin (d + 2)) (l : List (Fin (d + 2))) (hl : ∀ i ∈ l, col i = col a) :
    φ (aux_sym_133 l) = (aux_sym_160 (aux_sym_55 col a) ^ m)⁻¹ * aux_sym_133 l * aux_sym_160 (aux_sym_55 col a) ^ m := by
  induction l with
  | nil => simp [aux_sym_133]
  | cons i l ih =>
    have hb : aux_sym_55 col i = aux_sym_55 col a := by
      unfold aux_sym_55
      rw [hl i (by simp)]
    have hw : aux_sym_133 (i :: l) = gen i * aux_sym_133 l := by simp [aux_sym_133]
    rw [hw, map_mul, hφ i, hb, ih fun j hj => hl j (by simp [hj])]
    group

omit [Fintype V] in
private lemma aux_eq_lem_6305 {e : Sym2 V} {v : V} (h : v ∉ e) : aux_sym_159 e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at h
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

private lemma eq_of_card_lem_22 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.aux_sym_348 (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : auxDef_9720 col m φ)
    (v : V) (i : Fin (d + 2)) : auxDef_106 ε v (φ (gen i)) = aux_sym_159 (ε i) v := by
  rw [hφ i, aux_eq_lem_9116 hW ε, aux_eq_lem_9116 hW ε, eq_of_card_lem_8 hW ε m hm, eq_of_card_lem_32 hW ε m hm,
    ((hW d V ε v).2.2.2.1 i).1]

private lemma eq_of_card_lem_31 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.aux_sym_348 (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : auxDef_9720 col m φ)
    (v : V) (i : Fin (d + 2)) (aux_sym_6589 : v ∉ ε i) : aux_sym_310 ε v (φ (gen i)) = 1 := by
  have hg := (hW d V ε v).2.2.2.1 i
  simp only [aux_sym_6589, ↓reduceIte, aux_eq_lem_6305 aux_sym_6589] at hg
  have h1 := aux_eq_lem_2196 hW ε v (aux_sym_160 (aux_sym_55 col i) ^ m)⁻¹ (aux_sym_160 (aux_sym_55 col i) ^ m)
  rw [inv_mul_cancel, aux_eq_lem_5705 hW ε, eq_of_card_lem_8 hW ε m hm] at h1
  rw [hφ i, aux_eq_lem_2196 hW ε, aux_eq_lem_2196 hW ε, aux_eq_lem_9116 hW ε, eq_of_card_lem_8 hW ε m hm, hg.1, hg.2,
    mul_one, h1]

private lemma eq_of_card_list_lem_2 (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.aux_sym_348 (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : auxDef_9720 col m φ)
    (v : V) (l : List (Fin (d + 2))) : auxDef_106 ε v (φ (aux_sym_133 l)) = (aux_sym_7360 ε v l).1 := by
  induction l generalizing v with
  | nil => simp [aux_sym_133, aux_sym_7360, aux_eq_lem_14782 hW ε]
  | cons i l ih =>
    have hw : aux_sym_133 (i :: l) = gen i * aux_sym_133 l := by simp [aux_sym_133]
    rw [hw, map_mul, aux_eq_lem_9116 hW ε, eq_of_card_lem_22 hW ε hm hφ, ih]
    by_cases aux_sym_6589 : v ∈ ε i
    · simp [aux_sym_7360, aux_sym_6589]
    · simp [aux_sym_7360, aux_sym_6589, aux_eq_lem_6305 aux_sym_6589]

private lemma eq_of_card_list_lem (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V) {m : ℕ}
    {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.aux_sym_348 (d + 2))} (hm : (Fintype.card V).factorial ∣ m)
    (hφ : auxDef_9720 col m φ) (v : V) (l : List (Fin (d + 2))) :
    aux_sym_310 ε v (φ (aux_sym_133 l)) = aux_sym_310 ε v (φ (aux_sym_133 (aux_sym_7360 ε v l).2)) := by
  induction l generalizing v with
  | nil => simp [aux_sym_7360]
  | cons i l ih =>
    have hw : ∀ l' : List (Fin (d + 2)), aux_sym_133 (i :: l') = gen i * aux_sym_133 l' := fun l' => by simp [aux_sym_133]
    rw [hw, map_mul, aux_eq_lem_2196 hW ε, eq_of_card_lem_22 hW ε hm hφ, ih]
    by_cases aux_sym_6589 : v ∈ ε i
    · simp only [aux_sym_7360, aux_sym_6589, ↓reduceIte]
      rw [hw, map_mul, aux_eq_lem_2196 hW ε, eq_of_card_lem_22 hW ε hm hφ]
    · simp only [aux_sym_7360, aux_sym_6589, ↓reduceIte]
      rw [eq_of_card_lem_31 hW ε hm hφ v i aux_sym_6589, one_mul, aux_eq_lem_6305 aux_sym_6589]

private lemma aux_eq_lem_12661 (hN : AuxNs40) (g : Order.aux_sym_348 (d + 2)) : aux_sym_22 (aux_sym_1319 g) ∧ aux_sym_133 (aux_sym_1319 g) = g :=
  Classical.epsilon_spec (p := fun l => aux_sym_22 l ∧ aux_sym_133 l = g) (hN _ g).exists

private lemma aux_eq_lem_12513 {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {a b : Fin (d + 2)}
    (h : col a ≠ col b) : aux_sym_302 (some a) (some b) = Int.sign ((col b : ℤ) - col a) := by
  simp only [aux_sym_302]
  rcases lt_trichotomy a b with hab | hab | hab
  · have h1 : col a < col b := lt_of_le_of_ne (hcol hab.le) h
    have h2 : (a : ℕ) < (b : ℕ) := hab
    rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
  · exact absurd (congrArg col hab) h
  · have h1 : col b < col a := lt_of_le_of_ne (hcol hab.le) (Ne.symm h)
    have h2 : (b : ℕ) < (a : ℕ) := hab
    rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]

private lemma eq_zero_of_option_lem_3 (y : Option (Fin (d + 2))) : aux_sym_302 none y = 0 := rfl

private lemma eq_zero_of_option_lem_10 (x : Option (Fin (d + 2))) : aux_sym_302 x none = 0 := by
  cases x <;> rfl

private lemma list_eq_lem_42 : aux_sym_133 ([] : List (Fin (d + 2))) = 1 := by simp [aux_sym_133]

private lemma eq_of_list_lem_142 (l₁ l₂ : List (Fin (d + 2))) : aux_sym_133 (l₁ ++ l₂) = aux_sym_133 l₁ * aux_sym_133 l₂ := by
  simp [aux_sym_133]

private lemma list_lem_17 : aux_sym_22 ([] : List (Fin (d + 2))) := List.IsChain.nil

private lemma eq_of_list_lem_131 (hN : AuxNs40) {l : List (Fin (d + 2))} (hl : aux_sym_22 l) : aux_sym_1319 (aux_sym_133 l) = l :=
  (hN _ (aux_sym_133 l)).unique (aux_eq_lem_12661 hN (aux_sym_133 l)) ⟨hl, rfl⟩

private lemma aux_lem_4664 (S : Finset (Fin (d + 2))) :
    ∀ l : List (Fin (d + 2)), (∀ i ∈ l, i ∈ S) → aux_sym_133 l ∈ aux_sym_60 S
  | [], _ => by rw [list_eq_lem_42]; exact one_mem _
  | i :: l, h => by
    have : aux_sym_133 (i :: l) = gen i * aux_sym_133 l := by simp [aux_sym_133]
    rw [this]
    exact mul_mem (Subgroup.subset_closure ⟨i, h i (by simp), rfl⟩)
      (aux_lem_4664 S l fun j hj => h j (by simp [hj]))

omit [Fintype V] in
private lemma aux_lem_26732 (ε : Fin (d + 2) → Sym2 V) (l₁ l₂ : List (Fin (d + 2))) (v : V) :
    aux_sym_7360 ε v (l₁ ++ l₂) =
      ((aux_sym_7360 ε (aux_sym_7360 ε v l₁).1 l₂).1, (aux_sym_7360 ε v l₁).2 ++ (aux_sym_7360 ε (aux_sym_7360 ε v l₁).1 l₂).2) := by
  induction l₁ generalizing v with
  | nil => simp [aux_sym_7360]
  | cons i l ih =>
    simp only [List.cons_append, aux_sym_7360]
    split_ifs <;> simp [ih]

omit [Fintype V] in
private lemma list_lem_3 (ε : Fin (d + 2) → Sym2 V) :
    ∀ (l : List (Fin (d + 2))) (v : V), List.Sublist (aux_sym_7360 ε v l).2 l
  | [], v => by simp [aux_sym_7360]
  | i :: l, v => by
    simp only [aux_sym_7360]
    split_ifs
    · exact (list_lem_3 ε l _).cons_cons i
    · exact (list_lem_3 ε l _).cons i

omit [Fintype V] in
private lemma eq_of_list_lem_104 (ε : Fin (d + 2) → Sym2 V) (l₁ l₂ : List (Fin (d + 2))) (v : V)
    (h : (aux_sym_7360 ε v (l₁ ++ l₂)).2 = l₁ ++ l₂) :
    (aux_sym_7360 ε v l₁).2 = l₁ ∧ (aux_sym_7360 ε (aux_sym_7360 ε v l₁).1 l₂).2 = l₂ := by
  rw [aux_lem_26732] at h
  dsimp only at h
  have s₁ := (list_lem_3 ε l₁ v).length_le
  have s₂ := (list_lem_3 ε l₂ (aux_sym_7360 ε v l₁).1).length_le
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have e₁ : (aux_sym_7360 ε v l₁).2.length = l₁.length := by omega
  exact ⟨(list_lem_3 ε l₁ v).eq_of_length e₁,
    (list_lem_3 ε l₂ _).eq_of_length (by omega)⟩

private lemma list_option_eq_lem_2 {α : Type} (p : α → Bool) :
    ∀ (l : List α), ∀ x ∈ (l.dropWhile p).head?, p x = false
  | [] => by simp
  | b :: l => by
    intro x hx
    by_cases hb : p b = true
    · rw [List.dropWhile_cons_of_pos hb] at hx
      exact list_option_eq_lem_2 p l x hx
    · rw [List.dropWhile_cons_of_neg hb] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      simpa using hb

private lemma eq_of_list_lem_96 (hB : AuxNs364) {col : Fin (d + 2) → ℕ} (hcol : Monotone col)
    (p X Y : List (Fin (d + 2))) (hX : aux_sym_22 (p ++ X)) (hY : aux_sym_22 (p ++ Y)) (x y : Fin (d + 2))
    (hx : X.head? = some x) (hy : Y.head? = some y) (hxy : col x = col y)
    (hp : ∀ l ∈ p.getLast?, col l ≠ col x) :
    aux_decl_989 aux_decl_501 (aux_sym_133 (p ++ X)) (aux_sym_133 (p ++ Y)) = aux_decl_989 aux_decl_501 (aux_sym_133 X) (aux_sym_133 Y) := by
  obtain ⟨s, x', y', rfl, rfl, aux_sym_8036⟩ := (hB (d + 2)).2.2.2.1 X Y
  have F := (hB (d + 2)).2.2.2.2
  rw [← List.append_assoc, ← List.append_assoc,
    F (p ++ s) x' y' (by simpa [List.append_assoc] using hX) (by simpa [List.append_assoc] using hY) aux_sym_8036,
    F s x' y' hX.right_of_append hY.right_of_append aux_sym_8036]
  by_cases hs : s = []
  · subst hs
    simp only [List.nil_append] at hx hy
    rw [List.append_nil, List.getLast?_nil, hx, hy, eq_zero_of_option_lem_3, eq_zero_of_option_lem_3]
    rcases hl : p.getLast? with _ | l
    · rw [eq_zero_of_option_lem_3, eq_zero_of_option_lem_3]
    · have h_step_13788 : col l ≠ col x := hp l hl
      have h_step_18595 : col l ≠ col y := by rw [← hxy]; exact h_step_13788
      have e : aux_sym_302 (some l) (some x) = aux_sym_302 (some l) (some y) := by
        rw [aux_eq_lem_12513 hcol h_step_13788, aux_eq_lem_12513 hcol h_step_18595, hxy]
      rw [e]
      ring
  · rw [List.getLast?_append_of_ne_nil _ hs]

private lemma eq_of_list_lem_64 (hB : AuxNs364) {col : Fin (d + 2) → ℕ} (hcol : Monotone col)
    (A B X Y : List (Fin (d + 2))) (k : ℕ) (h_step_34477 : aux_sym_22 (A ++ X)) (aux_sym_2192 : aux_sym_22 (B ++ Y))
    (hA : ∀ i ∈ A, col i = k) (hB' : ∀ i ∈ B, col i = k) (hX : ∀ x ∈ X.head?, col x ≠ k)
    (hY : ∀ y ∈ Y.head?, col y ≠ k) (h_step_19507 : A ≠ []) (h_step_3820 : B ≠ []) (hAB : A ≠ B) :
    aux_decl_989 aux_decl_501 (aux_sym_133 (A ++ X)) (aux_sym_133 (B ++ Y)) = aux_decl_989 aux_decl_501 (aux_sym_133 A) (aux_sym_133 B) := by
  obtain ⟨s, x', y', rfl, rfl, aux_sym_8036⟩ := (hB (d + 2)).2.2.2.1 A B
  have F := (hB (d + 2)).2.2.2.2
  have hlast : ∀ l ∈ s.getLast?, col l = k := fun l hl =>
    hA l (List.mem_append_left _ (List.mem_of_getLast? hl))
  rcases x' with _ | ⟨a, x''⟩ <;> rcases y' with _ | ⟨b, y''⟩
  · exact absurd rfl hAB
  · obtain ⟨l, hl⟩ : ∃ l, s.getLast? = some l := by
      rcases h : s.getLast? with _ | l
      · exact absurd (by simpa using List.getLast?_eq_none_iff.1 h) h_step_19507
      · exact ⟨l, rfl⟩
    have hlk := hlast l hl
    have h_step_2843 := hB' b (by simp)
    have G := F s [] (b :: y'') h_step_34477.left_of_append aux_sym_2192.left_of_append (by simp)
    have H := F s X (b :: (y'' ++ Y)) (by simpa using h_step_34477) (by simpa [List.append_assoc] using aux_sym_2192)
      (fun x hx h => by
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact hX b hx h_step_2843)
    rw [List.append_nil] at G h_step_34477 ⊢
    rw [List.append_assoc, List.cons_append, H, G, hl]
    simp only [List.head?_cons, List.head?_nil, eq_zero_of_option_lem_3, eq_zero_of_option_lem_10]
    rcases hxh : X.head? with _ | x
    · rw [eq_zero_of_option_lem_3, eq_zero_of_option_lem_10]
    · have hxk := hX x hxh
      have e : aux_sym_302 (some l) (some x) + aux_sym_302 (some x) (some b) = 0 := by
        rw [aux_eq_lem_12513 hcol (by omega : col l ≠ col x), aux_eq_lem_12513 hcol (by omega : col x ≠ col b),
          hlk, h_step_2843, show ((k : ℤ) - col x) = -((col x : ℤ) - k) by ring, Int.sign_neg]
        ring
      omega
  · obtain ⟨l, hl⟩ : ∃ l, s.getLast? = some l := by
      rcases h : s.getLast? with _ | l
      · exact absurd (by simpa using List.getLast?_eq_none_iff.1 h) h_step_3820
      · exact ⟨l, rfl⟩
    have hlk := hlast l hl
    have hak := hA a (by simp)
    have G := F s (a :: x'') [] h_step_34477.left_of_append aux_sym_2192.left_of_append (by simp)
    have H := F s (a :: (x'' ++ X)) Y (by simpa [List.append_assoc] using h_step_34477) (by simpa using aux_sym_2192)
      (fun x hx h => by
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        exact hY a h hak)
    rw [List.append_nil] at G aux_sym_2192 ⊢
    rw [List.append_assoc, List.cons_append, H, G, hl]
    simp only [List.head?_cons, List.head?_nil, eq_zero_of_option_lem_10]
    rcases hyh : Y.head? with _ | y
    · rw [eq_zero_of_option_lem_10, eq_zero_of_option_lem_10]
    · have hyk := hY y hyh
      have e : aux_sym_302 (some a) (some y) = aux_sym_302 (some l) (some y) := by
        rw [aux_eq_lem_12513 hcol (by omega : col a ≠ col y), aux_eq_lem_12513 hcol (by omega : col l ≠ col y),
          hlk, hak]
      rw [e]
      ring
  · rw [List.append_assoc, List.append_assoc, List.cons_append, List.cons_append,
      F s (a :: (x'' ++ X)) (b :: (y'' ++ Y)) (by simpa [List.append_assoc] using h_step_34477)
        (by simpa [List.append_assoc] using aux_sym_2192) (by simpa using aux_sym_8036),
      F s (a :: x'') (b :: y'') h_step_34477.left_of_append aux_sym_2192.left_of_append (by simpa using aux_sym_8036)]
    simp

private lemma list_le_of_card_lem (hN : AuxNs40) (hB : AuxNs364) (hC : finsetDef_7) (hW : cardDef_3) (h_step_24630 : AuxNs423)
    (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.aux_sym_348 (d + 2))}
    (hm : (Fintype.card V).factorial ∣ m) (hcol : Monotone col) (hφ : auxDef_9720 col m φ) :
    ∀ (n : ℕ) (K : List (Fin (d + 2))) (v : V), K.length ≤ n → aux_sym_22 K → (aux_sym_7360 ε v K).2 = K →
      (aux_sym_310 ε v (φ (aux_sym_133 K)) = aux_sym_133 K ∨ aux_decl_989 aux_decl_501 (aux_sym_133 K) (aux_sym_310 ε v (φ (aux_sym_133 K))) = 1) ∧
      ∀ a, K.head? = some a → ∃ b, (aux_sym_1319 (aux_sym_310 ε v (φ (aux_sym_133 K)))).head? = some b ∧ col b = col a := by
  intro n
  induction n with
  | zero =>
    intro K v hlen _ _
    have hK : K = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hK
    refine ⟨Or.inl ?_, by simp⟩
    rw [list_eq_lem_42, map_one, aux_eq_lem_5705 hW]
  | succ n ih =>
    intro K v hlen h_step_23599 h_step_47818
    rcases K with _ | ⟨a, K'⟩
    · refine ⟨Or.inl ?_, by simp⟩
      rw [list_eq_lem_42, map_one, aux_eq_lem_5705 hW]
    set p : Fin (d + 2) → Bool := fun i => decide (col i = col a) with hp
    set r := a :: K'.takeWhile p with hr
    set X := K'.dropWhile p with h_step_47152
    set S := aux_sym_55 col a with hS
    have h_step_49611 : a :: K' = r ++ X := by simp [r, X]
    have h_step_23274 : ∀ i ∈ r, col i = col a := by
      intro i hi
      rcases List.mem_cons.1 hi with h | h
      · rw [h]
      · simpa [p] using List.mem_takeWhile_imp h
    have h_step_55623 : ∀ i ∈ r, i ∈ S := fun i hi => by simp [S, aux_sym_55, h_step_23274 i hi]
    have h_step_4446 : r ≠ [] := List.cons_ne_nil _ _
    have h_step_22447 : ∀ x ∈ X.head?, col x ≠ col a := fun x hx => by
      simpa [p] using list_option_eq_lem_2 p K' x hx
    have h_step_28827 : X.length ≤ n := by
      have : X.length ≤ K'.length := (List.dropWhile_suffix p).length_le
      simp only [List.length_cons] at hlen
      omega
    rw [h_step_49611] at h_step_23599 h_step_47818 ⊢
    have h_step_28151 : aux_sym_22 r := h_step_23599.left_of_append
    have h_step_2870 : aux_sym_22 X := h_step_23599.right_of_append
    obtain ⟨h_step_34930, h_step_46031⟩ := eq_of_list_lem_104 ε r X v h_step_47818
    set u₁ := (aux_sym_7360 ε v r).1 with hu₁
    have h_step_51256 : aux_sym_310 ε v (aux_sym_133 r) = aux_sym_133 r := by
      rw [((hW d V ε v).1 r).2, h_step_34930]
    set c := aux_sym_160 S ^ m with hc
    have h_step_50472 : φ (aux_sym_133 r) = c⁻¹ * aux_sym_133 r * c := eq_of_list_lem_77 hφ a r h_step_23274
    have hsplit : aux_sym_310 ε v (φ (aux_sym_133 (r ++ X))) = aux_sym_310 ε v (c⁻¹ * aux_sym_133 r * c) * aux_sym_310 ε u₁ (φ (aux_sym_133 X)) := by
      rw [eq_of_list_lem_142, map_mul, aux_eq_lem_2196 hW, eq_of_card_list_lem_2 hW ε hm hφ, h_step_50472]
    have hr_sub : aux_sym_133 r ∈ aux_sym_60 S := aux_lem_4664 S r h_step_55623
    have aux_sym_1728 := eq_of_finset_card_lem_9 hC hW h_step_24630 ε m hm S v (aux_sym_133 r) hr_sub
    rw [h_step_51256] at aux_sym_1728
    set R' := aux_sym_310 ε v (c⁻¹ * aux_sym_133 r * c) with hR'
    have h_step_21162 : c⁻¹ * aux_sym_133 r * c ∈ aux_sym_60 S :=
      mul_mem (mul_mem (inv_mem (pow_mem (aux_sym_5626 S) m)) hr_sub) (pow_mem (aux_sym_5626 S) m)
    have h_step_43538 : R' ∈ aux_sym_60 S := (((hW d V ε v).2.2.2.2 _).2.2.2.2.2 S h_step_21162).1
    have h_step_38847 : ∀ i ∈ aux_sym_1319 R', i ∈ S := (((hW d V ε v).2.2.2.2 R').2.2.2.2.2 S h_step_43538).2
    have h_step_35191 : ∀ i ∈ aux_sym_1319 R', col i = col a := fun i hi => by
      simpa [S, aux_sym_55] using h_step_38847 i hi
    obtain ⟨IH1, IH2⟩ := ih X u₁ h_step_28827 h_step_2870 h_step_46031
    set Y' := aux_sym_310 ε u₁ (φ (aux_sym_133 X)) with hY'
    have h_step_24145 := aux_eq_lem_12661 hN R'
    have h_step_5914 := aux_eq_lem_12661 hN Y'
    have h_step_47257 : aux_sym_133 r ≠ 1 := by
      intro h
      have := (hN _ (1 : Order.aux_sym_348 (d + 2))).unique ⟨h_step_28151, h⟩ ⟨list_lem_17, list_eq_lem_42⟩
      exact h_step_4446 this
    have h_step_21760 : R' ≠ 1 := by
      rcases aux_sym_1728 with h | h
      · rw [h]; exact h_step_47257
      · exact (aux_ne_lem_187 hC _ _ h).2
    have h_step_47622 : aux_sym_1319 R' ≠ [] := by
      intro h
      apply h_step_21760
      rw [← h_step_24145.2, h, list_eq_lem_42]
    have h_step_18567 : ∀ y ∈ (aux_sym_1319 Y').head?, col y ≠ col a := by
      intro y hy
      rcases hXe : X with _ | ⟨x, t⟩
      · exfalso
        have h_step_40752 : Y' = 1 := by
          rcases IH1 with h | h
          · rw [h, hXe, list_eq_lem_42]
          · rw [hXe, list_eq_lem_42] at h
            exact absurd rfl (aux_ne_lem_187 hC _ _ h).1
        rw [h_step_40752, show (1 : Order.aux_sym_348 (d + 2)) = aux_sym_133 [] from list_eq_lem_42.symm, eq_of_list_lem_131 hN list_lem_17] at hy
        simp at hy
      · obtain ⟨b, hb, hbx⟩ := IH2 x (by rw [hXe]; rfl)
        rw [hb] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        subst hy
        rw [hbx]
        exact h_step_22447 x (by rw [hXe]; rfl)
    have h_step_53179 : aux_sym_22 (aux_sym_1319 R' ++ aux_sym_1319 Y') := by
      refine List.IsChain.append h_step_24145.1 h_step_5914.1 ?_
      intro x hx y hy hxy
      subst hxy
      exact h_step_18567 x hy (h_step_35191 x (List.mem_of_getLast? hx))
    have hnew : aux_sym_310 ε v (φ (aux_sym_133 (r ++ X))) = aux_sym_133 (aux_sym_1319 R' ++ aux_sym_1319 Y') := by
      rw [hsplit, eq_of_list_lem_142, h_step_24145.2, h_step_5914.2]
    rw [hnew, eq_of_list_lem_131 hN h_step_53179]
    refine ⟨?_, ?_⟩
    · rcases aux_sym_1728 with h | h
      · have h_step_33797 : aux_sym_1319 R' = r := by rw [h, eq_of_list_lem_131 hN h_step_28151]
        rw [h_step_33797]
        rcases IH1 with h' | h'
        · left
          rw [h', eq_of_list_lem_131 hN h_step_2870]
        · right
          have h_step_46345 : X ≠ [] := by
            intro h_step_54353
            rw [h_step_54353, list_eq_lem_42] at         h'
            exact (aux_ne_lem_187                   hC _ _ h').1 rfl
          obtain ⟨x, t, hXe⟩ := List.exists_cons_of_ne_nil h_step_46345
          obtain ⟨b, hb, hbx⟩ := IH2         x (by rw [hXe]; rfl)
          rw [eq_of_list_lem_96 hB hcol                r X (aux_sym_1319 Y') h_step_23599 (by rw [← h_step_33797]; exact h_step_53179) x b
            (by rw [hXe]; rfl) hb hbx.symm,  h_step_5914.2]
          · exact h'
          · intro l hl
            rw [h_step_23274 l (List.mem_of_getLast? hl)]
            exact fun e => h_step_22447 x         (by rw [hXe]; rfl) e.symm
      · right
        have aux_sym_8036 : r ≠ aux_sym_1319 R' := by
          intro e
          rw [← h_step_24145.2, ← e] at h
          have h0 := (hC d).inv 1
          rw [inv_one] at h0
          simp only [aux_decl_989, inv_mul_cancel] at h
          omega
        rw [eq_of_list_lem_64 hB hcol r (aux_sym_1319 R') X (aux_sym_1319 Y') (col a) h_step_23599 h_step_53179 h_step_23274 h_step_35191 h_step_22447
          h_step_18567 h_step_4446 h_step_47622 aux_sym_8036, h_step_24145.2]
        exact h
    · intro a' ha'
      rw [hr, List.cons_append, List.head?_cons, Option.some.injEq] at ha'
      subst ha'
      obtain ⟨b, t, hb⟩ := List.exists_cons_of_ne_nil h_step_47622
      refine ⟨b, by rw [hb]; rfl, h_step_35191 b (by rw [hb]; simp)⟩


theorem aux_lem_3688 : auxDef_5783 := by
  intro hN hB hC hW h_step_24630 d V _ _ ε m col φ hm hcol hφ v g
  have hK := aux_eq_lem_12661 hN (aux_sym_310 ε v g)
  have h_step_47818 : (aux_sym_7360 ε v (aux_sym_1319 (aux_sym_310 ε v g))).2 = aux_sym_1319 (aux_sym_310 ε v g) := ((hW d V ε v).2.2.2.2 g).2.2.2.1
  have hg : aux_sym_310 ε v (φ g) = aux_sym_310 ε v (φ (aux_sym_133 (aux_sym_1319 (aux_sym_310 ε v g)))) := by
    conv_lhs => rw [← (aux_eq_lem_12661 hN g).2]
    rw [eq_of_card_list_lem hW ε hm hφ v, hK.2, ← ((hW d V ε v).1 (aux_sym_1319 g)).2, (aux_eq_lem_12661 hN g).2]
  have key := (list_le_of_card_lem hN hB hC hW h_step_24630 ε hm hcol hφ _ _ v le_rfl hK.1 h_step_47818).1
  rw [hK.2] at hg key
  rw [← hg] at key
  refine ⟨?_, key⟩
  rcases key with h | h
  · rw [h]
  · obtain ⟨h1, h2⟩ := aux_ne_lem_187 hC _ _ h
    exact ⟨fun h' => absurd h' h2, fun h' => absurd h' h1⟩

end aux_sym_5167.aux_sym_7962.AuxNs102
