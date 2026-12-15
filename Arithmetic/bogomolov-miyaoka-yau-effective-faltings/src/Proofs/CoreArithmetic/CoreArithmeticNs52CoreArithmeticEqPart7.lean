import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5
import Proofs.CoreArithmetic.CoreArithmeticWalkNsWalkCoreArithmeticEq

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52.CoreArithmeticWalkNs

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma core_arithmetic_eq_lem_12370 {m : ℕ} {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.CoreArithmeticNs212 (d + 2))}
    (hφ : IsCombinatoricsGraphEqPred20 col m φ) (a : Fin (d + 2)) (l : List (Fin (d + 2))) (hl : ∀ i ∈ l, col i = col a) :
    φ (abs_sum_exists_of_deg_lem l) = (coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col a) ^ m)⁻¹ * abs_sum_exists_of_deg_lem l * coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col a) ^ m := by
  induction l with
  | nil => simp [abs_sum_exists_of_deg_lem]
  | cons i l ih =>
    have hb : core_arithmetic_prop_of_matrix_lem col i = core_arithmetic_prop_of_matrix_lem col a := by
      unfold core_arithmetic_prop_of_matrix_lem
      rw [hl i (by simp)]
    have hw : abs_sum_exists_of_deg_lem (i :: l) = gen i * abs_sum_exists_of_deg_lem l := by simp [abs_sum_exists_of_deg_lem]
    rw [hw, map_mul, hφ i, hb, ih fun j hj => hl j (by simp [hj])]
    group

omit [Fintype V] in
private lemma card_abs_dvd_lem {e : Sym2 V} {v : V} (h : v ∉ e) : matrix_lt_lem e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at h
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

private lemma core_arithmetic_eq_of_card_lem_14 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.CoreArithmeticNs212 (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : IsCombinatoricsGraphEqPred20 col m φ)
    (v : V) (i : Fin (d + 2)) : combinatoricsGraphDef_16 ε v (φ (gen i)) = matrix_lt_lem (ε i) v := by
  rw [hφ i, core_arithmetic_eq_lem_14152 hW ε, core_arithmetic_eq_lem_14152 hW ε, core_arithmetic_eq_of_card_lem_2 hW ε m hm, core_arithmetic_eq_of_card_lem_18 hW ε m hm,
    ((hW d V ε v).2.2.2.1 i).1]

private lemma core_arithmetic_eq_of_card_lem_16 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.CoreArithmeticNs212 (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : IsCombinatoricsGraphEqPred20 col m φ)
    (v : V) (i : Fin (d + 2)) (core_arithmetic_eq_lem_15176 : v ∉ ε i) : derivDef_8 ε v (φ (gen i)) = 1 := by
  have hg := (hW d V ε v).2.2.2.1 i
  simp only [core_arithmetic_eq_lem_15176, ↓reduceIte, card_abs_dvd_lem core_arithmetic_eq_lem_15176] at hg
  have h1 := core_arithmetic_eq_lem_3216 hW ε v (coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) ^ m)⁻¹ (coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) ^ m)
  rw [inv_mul_cancel, core_arithmetic_eq_lem_8886 hW ε, core_arithmetic_eq_of_card_lem_2 hW ε m hm] at h1
  rw [hφ i, core_arithmetic_eq_lem_3216 hW ε, core_arithmetic_eq_lem_3216 hW ε, core_arithmetic_eq_lem_14152 hW ε, core_arithmetic_eq_of_card_lem_2 hW ε m hm, hg.1, hg.2,
    mul_one, h1]

private lemma core_arithmetic_eq_of_card_lem_10 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.CoreArithmeticNs212 (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : IsCombinatoricsGraphEqPred20 col m φ)
    (v : V) (l : List (Fin (d + 2))) : combinatoricsGraphDef_16 ε v (φ (abs_sum_exists_of_deg_lem l)) = (sum_eq_lem_1714 ε v l).1 := by
  induction l generalizing v with
  | nil => simp [abs_sum_exists_of_deg_lem, sum_eq_lem_1714, core_arithmetic_eq_lem_22938 hW ε]
  | cons i l ih =>
    have hw : abs_sum_exists_of_deg_lem (i :: l) = gen i * abs_sum_exists_of_deg_lem l := by simp [abs_sum_exists_of_deg_lem]
    rw [hw, map_mul, core_arithmetic_eq_lem_14152 hW ε, core_arithmetic_eq_of_card_lem_14 hW ε hm hφ, ih]
    by_cases core_arithmetic_eq_lem_15176 : v ∈ ε i
    · simp [sum_eq_lem_1714, core_arithmetic_eq_lem_15176]
    · simp [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, card_abs_dvd_lem core_arithmetic_eq_lem_15176]

private lemma core_arithmetic_eq_of_card_lem_4 (hW : IsCombinatoricsGraphMemPred) (ε : Fin (d + 2) → Sym2 V) {m : ℕ}
    {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.CoreArithmeticNs212 (d + 2))} (hm : (Fintype.card V).factorial ∣ m)
    (hφ : IsCombinatoricsGraphEqPred20 col m φ) (v : V) (l : List (Fin (d + 2))) :
    derivDef_8 ε v (φ (abs_sum_exists_of_deg_lem l)) = derivDef_8 ε v (φ (abs_sum_exists_of_deg_lem (sum_eq_lem_1714 ε v l).2)) := by
  induction l generalizing v with
  | nil => simp [sum_eq_lem_1714]
  | cons i l ih =>
    have hw : ∀ l' : List (Fin (d + 2)), abs_sum_exists_of_deg_lem (i :: l') = gen i * abs_sum_exists_of_deg_lem l' := fun l' => by simp [abs_sum_exists_of_deg_lem]
    rw [hw, map_mul, core_arithmetic_eq_lem_3216 hW ε, core_arithmetic_eq_of_card_lem_14 hW ε hm hφ, ih]
    by_cases core_arithmetic_eq_lem_15176 : v ∈ ε i
    · simp only [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, ↓reduceIte]
      rw [hw, map_mul, core_arithmetic_eq_lem_3216 hW ε, core_arithmetic_eq_of_card_lem_14 hW ε hm hφ]
    · simp only [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, ↓reduceIte]
      rw [core_arithmetic_eq_of_card_lem_16 hW ε hm hφ v i core_arithmetic_eq_lem_15176, one_mul, card_abs_dvd_lem core_arithmetic_eq_lem_15176]

private lemma core_arithmetic_eq_lem_19626 (hN : DyadicSignedPlaquetteExpansion) (g : Order.CoreArithmeticNs212 (d + 2)) : PolynomialRingsNs6 (sum_exists_of_lin_indep_lem g) ∧ abs_sum_exists_of_deg_lem (sum_exists_of_lin_indep_lem g) = g :=
  Classical.epsilon_spec (p := fun l => PolynomialRingsNs6 l ∧ abs_sum_exists_of_deg_lem l = g) (hN _ g).exists

private lemma core_arithmetic_eq_of_mono_lem_12 {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {a b : Fin (d + 2)}
    (h : col a ≠ col b) : matrix_linear_eq_lem_192 (some a) (some b) = Int.sign ((col b : ℤ) - col a) := by
  simp only [matrix_linear_eq_lem_192]
  rcases lt_trichotomy a b with hab | hab | hab
  · have h1 : col a < col b := lt_of_le_of_ne (hcol hab.le) h
    have h2 : (a : ℕ) < (b : ℕ) := hab
    rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
  · exact absurd (congrArg col hab) h
  · have h1 : col b < col a := lt_of_le_of_ne (hcol hab.le) (Ne.symm h)
    have h2 : (b : ℕ) < (a : ℕ) := hab
    rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]

private lemma core_arithmetic_eq_zero_lem_208 (y : Option (Fin (d + 2))) : matrix_linear_eq_lem_192 none y = 0 := rfl

private lemma core_arithmetic_eq_zero_lem_1020 (x : Option (Fin (d + 2))) : matrix_linear_eq_lem_192 x none = 0 := by
  cases x <;> rfl

private lemma core_arithmetic_eq_lem_22628 : abs_sum_exists_of_deg_lem ([] : List (Fin (d + 2))) = 1 := by simp [abs_sum_exists_of_deg_lem]

private lemma core_arithmetic_eq_lem_25278 (l₁ l₂ : List (Fin (d + 2))) : abs_sum_exists_of_deg_lem (l₁ ++ l₂) = abs_sum_exists_of_deg_lem l₁ * abs_sum_exists_of_deg_lem l₂ := by
  simp [abs_sum_exists_of_deg_lem]

private lemma core_arithmetic_eq_lem_21524 : PolynomialRingsNs6 ([] : List (Fin (d + 2))) := List.IsChain.nil

private lemma core_arithmetic_eq_lem_22442 (hN : DyadicSignedPlaquetteExpansion) {l : List (Fin (d + 2))} (hl : PolynomialRingsNs6 l) : sum_exists_of_lin_indep_lem (abs_sum_exists_of_deg_lem l) = l :=
  (hN _ (abs_sum_exists_of_deg_lem l)).unique (core_arithmetic_eq_lem_19626 hN (abs_sum_exists_of_deg_lem l)) ⟨hl, rfl⟩

private lemma core_arithmetic_mem_lem_202 (S : Finset (Fin (d + 2))) :
    ∀ l : List (Fin (d + 2)), (∀ i ∈ l, i ∈ S) → abs_sum_exists_of_deg_lem l ∈ core_arithmetic_prop_lem_12 S
  | [], _ => by rw [core_arithmetic_eq_lem_22628]; exact one_mem _
  | i :: l, h => by
    have : abs_sum_exists_of_deg_lem (i :: l) = gen i * abs_sum_exists_of_deg_lem l := by simp [abs_sum_exists_of_deg_lem]
    rw [this]
    exact mul_mem (Subgroup.subset_closure ⟨i, h i (by simp), rfl⟩)
      (core_arithmetic_mem_lem_202 S l fun j hj => h j (by simp [hj]))

omit [Fintype V] in
private lemma core_arithmetic_mem_of_abs_lem_6 (ε : Fin (d + 2) → Sym2 V) (l₁ l₂ : List (Fin (d + 2))) (v : V) :
    sum_eq_lem_1714 ε v (l₁ ++ l₂) =
      ((sum_eq_lem_1714 ε (sum_eq_lem_1714 ε v l₁).1 l₂).1, (sum_eq_lem_1714 ε v l₁).2 ++ (sum_eq_lem_1714 ε (sum_eq_lem_1714 ε v l₁).1 l₂).2) := by
  induction l₁ generalizing v with
  | nil => simp [sum_eq_lem_1714]
  | cons i l ih =>
    simp only [List.cons_append, sum_eq_lem_1714]
    split_ifs <;> simp [ih]

omit [Fintype V] in
private lemma core_arithmetic_eq_of_abs_lem_10 (ε : Fin (d + 2) → Sym2 V) :
    ∀ (l : List (Fin (d + 2))) (v : V), List.Sublist (sum_eq_lem_1714 ε v l).2 l
  | [], v => by simp [sum_eq_lem_1714]
  | i :: l, v => by
    simp only [sum_eq_lem_1714]
    split_ifs
    · exact (core_arithmetic_eq_of_abs_lem_10 ε l _).cons_cons i
    · exact (core_arithmetic_eq_of_abs_lem_10 ε l _).cons i

omit [Fintype V] in
private lemma core_arithmetic_eq_lem_16978 (ε : Fin (d + 2) → Sym2 V) (l₁ l₂ : List (Fin (d + 2))) (v : V)
    (h : (sum_eq_lem_1714 ε v (l₁ ++ l₂)).2 = l₁ ++ l₂) :
    (sum_eq_lem_1714 ε v l₁).2 = l₁ ∧ (sum_eq_lem_1714 ε (sum_eq_lem_1714 ε v l₁).1 l₂).2 = l₂ := by
  rw [core_arithmetic_mem_of_abs_lem_6] at h
  dsimp only at h
  have s₁ := (core_arithmetic_eq_of_abs_lem_10 ε l₁ v).length_le
  have s₂ := (core_arithmetic_eq_of_abs_lem_10 ε l₂ (sum_eq_lem_1714 ε v l₁).1).length_le
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have e₁ : (sum_eq_lem_1714 ε v l₁).2.length = l₁.length := by omega
  exact ⟨(core_arithmetic_eq_of_abs_lem_10 ε l₁ v).eq_of_length e₁,
    (core_arithmetic_eq_of_abs_lem_10 ε l₂ _).eq_of_length (by omega)⟩

private lemma core_arithmetic_eq_of_abs_lem_62 {α : Type} (p : α → Bool) :
    ∀ (l : List α), ∀ x ∈ (l.dropWhile p).head?, p x = false
  | [] => by simp
  | b :: l => by
    intro x hx
    by_cases hb : p b = true
    · rw [List.dropWhile_cons_of_pos hb] at hx
      exact core_arithmetic_eq_of_abs_lem_62 p l x hx
    · rw [List.dropWhile_cons_of_neg hb] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      simpa using hb

private lemma core_arithmetic_eq_of_mono_lem_8 (hB : MatrixLinearNs118) {col : Fin (d + 2) → ℕ} (hcol : Monotone col)
    (p X Y : List (Fin (d + 2))) (hX : PolynomialRingsNs6 (p ++ X)) (hY : PolynomialRingsNs6 (p ++ Y)) (x y : Fin (d + 2))
    (hx : X.head? = some x) (hy : Y.head? = some y) (hxy : col x = col y)
    (hp : ∀ l ∈ p.getLast?, col l ≠ col x) :
    coreArithmeticDef_2784 coreArithmeticDef_330 (abs_sum_exists_of_deg_lem (p ++ X)) (abs_sum_exists_of_deg_lem (p ++ Y)) = coreArithmeticDef_2784 coreArithmeticDef_330 (abs_sum_exists_of_deg_lem X) (abs_sum_exists_of_deg_lem Y) := by
  obtain ⟨s, x', y', rfl, rfl, coeff_ne_zero_of_val_lem⟩ := (hB (d + 2)).2.2.2.1 X Y
  have F := (hB (d + 2)).2.2.2.2
  rw [← List.append_assoc, ← List.append_assoc,
    F (p ++ s) x' y' (by simpa [List.append_assoc] using hX) (by simpa [List.append_assoc] using hY) coeff_ne_zero_of_val_lem,
    F s x' y' hX.right_of_append hY.right_of_append coeff_ne_zero_of_val_lem]
  by_cases hs : s = []
  · subst hs
    simp only [List.nil_append] at hx hy
    rw [List.append_nil, List.getLast?_nil, hx, hy, core_arithmetic_eq_zero_lem_208, core_arithmetic_eq_zero_lem_208]
    rcases hl : p.getLast? with _ | l
    · rw [core_arithmetic_eq_zero_lem_208, core_arithmetic_eq_zero_lem_208]
    · have h_step_hyp_15620 : col l ≠ col x := hp l hl
      have h_step_hyp_21018 : col l ≠ col y := by rw [← hxy]; exact h_step_hyp_15620
      have e : matrix_linear_eq_lem_192 (some l) (some x) = matrix_linear_eq_lem_192 (some l) (some y) := by
        rw [core_arithmetic_eq_of_mono_lem_12 hcol h_step_hyp_15620, core_arithmetic_eq_of_mono_lem_12 hcol h_step_hyp_21018, hxy]
      rw [e]
      ring
  · rw [List.getLast?_append_of_ne_nil _ hs]

private lemma core_arithmetic_eq_of_mono_lem_2 (hB : MatrixLinearNs118) {col : Fin (d + 2) → ℕ} (hcol : Monotone col)
    (A B X Y : List (Fin (d + 2))) (k : ℕ) (h_log_hyp_334 : PolynomialRingsNs6 (A ++ X)) (val_fld_1154 : PolynomialRingsNs6 (B ++ Y))
    (hA : ∀ i ∈ A, col i = k) (hB' : ∀ i ∈ B, col i = k) (hX : ∀ x ∈ X.head?, col x ≠ k)
    (hY : ∀ y ∈ Y.head?, col y ≠ k) (h_ne_zero_hyp_666 : A ≠ []) (h_exists_hyp_30 : B ≠ []) (hAB : A ≠ B) :
    coreArithmeticDef_2784 coreArithmeticDef_330 (abs_sum_exists_of_deg_lem (A ++ X)) (abs_sum_exists_of_deg_lem (B ++ Y)) = coreArithmeticDef_2784 coreArithmeticDef_330 (abs_sum_exists_of_deg_lem A) (abs_sum_exists_of_deg_lem B) := by
  obtain ⟨s, x', y', rfl, rfl, coeff_ne_zero_of_val_lem⟩ := (hB (d + 2)).2.2.2.1 A B
  have F := (hB (d + 2)).2.2.2.2
  have hlast : ∀ l ∈ s.getLast?, col l = k := fun l hl =>
    hA l (List.mem_append_left _ (List.mem_of_getLast? hl))
  rcases x' with _ | ⟨a, x''⟩ <;> rcases y' with _ | ⟨b, y''⟩
  · exact absurd rfl hAB
  · obtain ⟨l, hl⟩ : ∃ l, s.getLast? = some l := by
      rcases h : s.getLast? with _ | l
      · exact absurd (by simpa using List.getLast?_eq_none_iff.1 h) h_ne_zero_hyp_666
      · exact ⟨l, rfl⟩
    have hlk := hlast l hl
    have h_le_hyp_774 := hB' b (by simp)
    have G := F s [] (b :: y'') h_log_hyp_334.left_of_append val_fld_1154.left_of_append (by simp)
    have H := F s X (b :: (y'' ++ Y)) (by simpa using h_log_hyp_334) (by simpa [List.append_assoc] using val_fld_1154)
      (fun x hx h => by
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact hX b hx h_le_hyp_774)
    rw [List.append_nil] at G h_log_hyp_334 ⊢
    rw [List.append_assoc, List.cons_append, H, G, hl]
    simp only [List.head?_cons, List.head?_nil, core_arithmetic_eq_zero_lem_208, core_arithmetic_eq_zero_lem_1020]
    rcases hxh : X.head? with _ | x
    · rw [core_arithmetic_eq_zero_lem_208, core_arithmetic_eq_zero_lem_1020]
    · have hxk := hX x hxh
      have e : matrix_linear_eq_lem_192 (some l) (some x) + matrix_linear_eq_lem_192 (some x) (some b) = 0 := by
        rw [core_arithmetic_eq_of_mono_lem_12 hcol (by omega : col l ≠ col x), core_arithmetic_eq_of_mono_lem_12 hcol (by omega : col x ≠ col b),
          hlk, h_le_hyp_774, show ((k : ℤ) - col x) = -((col x : ℤ) - k) by ring, Int.sign_neg]
        ring
      omega
  · obtain ⟨l, hl⟩ : ∃ l, s.getLast? = some l := by
      rcases h : s.getLast? with _ | l
      · exact absurd (by simpa using List.getLast?_eq_none_iff.1 h) h_exists_hyp_30
      · exact ⟨l, rfl⟩
    have hlk := hlast l hl
    have hak := hA a (by simp)
    have G := F s (a :: x'') [] h_log_hyp_334.left_of_append val_fld_1154.left_of_append (by simp)
    have H := F s (a :: (x'' ++ X)) Y (by simpa [List.append_assoc] using h_log_hyp_334) (by simpa using val_fld_1154)
      (fun x hx h => by
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        exact hY a h hak)
    rw [List.append_nil] at G val_fld_1154 ⊢
    rw [List.append_assoc, List.cons_append, H, G, hl]
    simp only [List.head?_cons, List.head?_nil, core_arithmetic_eq_zero_lem_1020]
    rcases hyh : Y.head? with _ | y
    · rw [core_arithmetic_eq_zero_lem_1020, core_arithmetic_eq_zero_lem_1020]
    · have hyk := hY y hyh
      have e : matrix_linear_eq_lem_192 (some a) (some y) = matrix_linear_eq_lem_192 (some l) (some y) := by
        rw [core_arithmetic_eq_of_mono_lem_12 hcol (by omega : col a ≠ col y), core_arithmetic_eq_of_mono_lem_12 hcol (by omega : col l ≠ col y),
          hlk, hak]
      rw [e]
      ring
  · rw [List.append_assoc, List.append_assoc, List.cons_append, List.cons_append,
      F s (a :: (x'' ++ X)) (b :: (y'' ++ Y)) (by simpa [List.append_assoc] using h_log_hyp_334)
        (by simpa [List.append_assoc] using val_fld_1154) (by simpa using coeff_ne_zero_of_val_lem),
      F s (a :: x'') (b :: y'') h_log_hyp_334.left_of_append val_fld_1154.left_of_append (by simpa using coeff_ne_zero_of_val_lem)]
    simp

private lemma core_arithmetic_le_of_mono_card_lem (hN : DyadicSignedPlaquetteExpansion) (hB : MatrixLinearNs118) (hC : IsCoreArithmeticEqPred12) (hW : IsCombinatoricsGraphMemPred) (h_card_hyp_78 : Chain2)
    (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.CoreArithmeticNs212 (d + 2))}
    (hm : (Fintype.card V).factorial ∣ m) (hcol : Monotone col) (hφ : IsCombinatoricsGraphEqPred20 col m φ) :
    ∀ (n : ℕ) (K : List (Fin (d + 2))) (v : V), K.length ≤ n → PolynomialRingsNs6 K → (sum_eq_lem_1714 ε v K).2 = K →
      (derivDef_8 ε v (φ (abs_sum_exists_of_deg_lem K)) = abs_sum_exists_of_deg_lem K ∨ coreArithmeticDef_2784 coreArithmeticDef_330 (abs_sum_exists_of_deg_lem K) (derivDef_8 ε v (φ (abs_sum_exists_of_deg_lem K))) = 1) ∧
      ∀ a, K.head? = some a → ∃ b, (sum_exists_of_lin_indep_lem (derivDef_8 ε v (φ (abs_sum_exists_of_deg_lem K)))).head? = some b ∧ col b = col a := by
  intro n
  induction n with
  | zero =>
    intro K v hlen _ _
    have hK : K = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hK
    refine ⟨Or.inl ?_, by simp⟩
    rw [core_arithmetic_eq_lem_22628, map_one, core_arithmetic_eq_lem_8886 hW]
  | succ n ih =>
    intro K v hlen h_step_hyp_26672 h_step_hyp_54034
    rcases K with _ | ⟨a, K'⟩
    · refine ⟨Or.inl ?_, by simp⟩
      rw [core_arithmetic_eq_lem_22628, map_one, core_arithmetic_eq_lem_8886 hW]
    set p : Fin (d + 2) → Bool := fun i => decide (col i = col a) with hp
    set r := a :: K'.takeWhile p with hr
    set X := K'.dropWhile p with h_step_hyp_53260
    set S := core_arithmetic_prop_of_matrix_lem col a with hS
    have h_step_hyp_56026 : a :: K' = r ++ X := by simp [r, X]
    have h_mem_hyp_1848 : ∀ i ∈ r, col i = col a := by
      intro i hi
      rcases List.mem_cons.1 hi with h | h
      · rw [h]
      · simpa [p] using List.mem_takeWhile_imp h
    have h_mem_hyp_4338 : ∀ i ∈ r, i ∈ S := fun i hi => by simp [S, core_arithmetic_prop_of_matrix_lem, h_mem_hyp_1848 i hi]
    have h_ne_hyp_38 : r ≠ [] := List.cons_ne_nil _ _
    have h_ne_hyp_190 : ∀ x ∈ X.head?, col x ≠ col a := fun x hx => by
      simpa [p] using core_arithmetic_eq_of_abs_lem_62 p K' x hx
    have h_le_hyp_8034 : X.length ≤ n := by
      have : X.length ≤ K'.length := (List.dropWhile_suffix p).length_le
      simp only [List.length_cons] at hlen
      omega
    rw [h_step_hyp_56026] at h_step_hyp_26672 h_step_hyp_54034 ⊢
    have h_step_hyp_31926 : PolynomialRingsNs6 r := h_step_hyp_26672.left_of_append
    have h_step_hyp_3310 : PolynomialRingsNs6 X := h_step_hyp_26672.right_of_append
    obtain ⟨h_step_hyp_39546, h_step_hyp_51986⟩ := core_arithmetic_eq_lem_16978 ε r X v h_step_hyp_54034
    set u₁ := (sum_eq_lem_1714 ε v r).1 with hu₁
    have h_step_hyp_57934 : derivDef_8 ε v (abs_sum_exists_of_deg_lem r) = abs_sum_exists_of_deg_lem r := by
      rw [((hW d V ε v).1 r).2, h_step_hyp_39546]
    set c := coreArithmeticDef_36 S ^ m with hc
    have h_step_hyp_57022 : φ (abs_sum_exists_of_deg_lem r) = c⁻¹ * abs_sum_exists_of_deg_lem r * c := core_arithmetic_eq_lem_12370 hφ a r h_mem_hyp_1848
    have hsplit : derivDef_8 ε v (φ (abs_sum_exists_of_deg_lem (r ++ X))) = derivDef_8 ε v (c⁻¹ * abs_sum_exists_of_deg_lem r * c) * derivDef_8 ε u₁ (φ (abs_sum_exists_of_deg_lem X)) := by
      rw [core_arithmetic_eq_lem_25278, map_mul, core_arithmetic_eq_lem_3216 hW, core_arithmetic_eq_of_card_lem_10 hW ε hm hφ, h_step_hyp_57022]
    have hr_sub : abs_sum_exists_of_deg_lem r ∈ core_arithmetic_prop_lem_12 S := core_arithmetic_mem_lem_202 S r h_mem_hyp_4338
    have MatrixLinearNs502 := core_arithmetic_eq_of_card_lem_22 hC hW h_card_hyp_78 ε m hm S v (abs_sum_exists_of_deg_lem r) hr_sub
    rw [h_step_hyp_57934] at MatrixLinearNs502
    set R' := derivDef_8 ε v (c⁻¹ * abs_sum_exists_of_deg_lem r * c) with hR'
    have h_mem_hyp_1698 : c⁻¹ * abs_sum_exists_of_deg_lem r * c ∈ core_arithmetic_prop_lem_12 S :=
      mul_mem (mul_mem (inv_mem (pow_mem (core_arithmetic_mem_lem_654 S) m)) hr_sub) (pow_mem (core_arithmetic_mem_lem_654 S) m)
    have h_mem_hyp_3340 : R' ∈ core_arithmetic_prop_lem_12 S := (((hW d V ε v).2.2.2.2 _).2.2.2.2.2 S h_mem_hyp_1698).1
    have h_mem_hyp_3010 : ∀ i ∈ sum_exists_of_lin_indep_lem R', i ∈ S := (((hW d V ε v).2.2.2.2 R').2.2.2.2.2 S h_mem_hyp_3340).2
    have h_mem_hyp_2716 : ∀ i ∈ sum_exists_of_lin_indep_lem R', col i = col a := fun i hi => by
      simpa [S, core_arithmetic_prop_of_matrix_lem] using h_mem_hyp_3010 i hi
    obtain ⟨IH1, IH2⟩ := ih X u₁ h_le_hyp_8034 h_step_hyp_3310 h_step_hyp_51986
    set Y' := derivDef_8 ε u₁ (φ (abs_sum_exists_of_deg_lem X)) with hY'
    have h_step_hyp_27298 := core_arithmetic_eq_lem_19626 hN R'
    have h_le_hyp_1588 := core_arithmetic_eq_lem_19626 hN Y'
    have h_ne_hyp_378 : abs_sum_exists_of_deg_lem r ≠ 1 := by
      intro h
      have := (hN _ (1 : Order.CoreArithmeticNs212 (d + 2))).unique ⟨h_step_hyp_31926, h⟩ ⟨core_arithmetic_eq_lem_21524, core_arithmetic_eq_lem_22628⟩
      exact h_ne_hyp_38 this
    have h_ne_hyp_180 : R' ≠ 1 := by
      rcases MatrixLinearNs502 with h | h
      · rw [h]; exact h_ne_hyp_378
      · exact (core_arithmetic_ne_lem_174 hC _ _ h).2
    have h_ne_hyp_380 : sum_exists_of_lin_indep_lem R' ≠ [] := by
      intro h
      apply h_ne_hyp_180
      rw [← h_step_hyp_27298.2, h, core_arithmetic_eq_lem_22628]
    have h_mem_hyp_1510 : ∀ y ∈ (sum_exists_of_lin_indep_lem Y').head?, col y ≠ col a := by
      intro y hy
      rcases hXe : X with _ | ⟨x, t⟩
      · exfalso
        have h_le_hyp_11368 : Y' = 1 := by
          rcases IH1 with h | h
          · rw [h, hXe, core_arithmetic_eq_lem_22628]
          · rw [hXe, core_arithmetic_eq_lem_22628] at h
            exact absurd rfl (core_arithmetic_ne_lem_174 hC _ _ h).1
        rw [h_le_hyp_11368, show (1 : Order.CoreArithmeticNs212 (d + 2)) = abs_sum_exists_of_deg_lem [] from core_arithmetic_eq_lem_22628.symm, core_arithmetic_eq_lem_22442 hN core_arithmetic_eq_lem_21524] at hy
        simp at hy
      · obtain ⟨b, hb, hbx⟩ := IH2 x (by rw [hXe]; rfl)
        rw [hb] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        subst hy
        rw [hbx]
        exact h_ne_hyp_190 x (by rw [hXe]; rfl)
    have h_step_hyp_60076 : PolynomialRingsNs6 (sum_exists_of_lin_indep_lem R' ++ sum_exists_of_lin_indep_lem Y') := by
      refine List.IsChain.append h_step_hyp_27298.1 h_le_hyp_1588.1 ?_
      intro x hx y hy hxy
      subst hxy
      exact h_mem_hyp_1510 x hy (h_mem_hyp_2716 x (List.mem_of_getLast? hx))
    have hnew : derivDef_8 ε v (φ (abs_sum_exists_of_deg_lem (r ++ X))) = abs_sum_exists_of_deg_lem (sum_exists_of_lin_indep_lem R' ++ sum_exists_of_lin_indep_lem Y') := by
      rw [hsplit, core_arithmetic_eq_lem_25278, h_step_hyp_27298.2, h_le_hyp_1588.2]
    rw [hnew, core_arithmetic_eq_lem_22442 hN h_step_hyp_60076]
    refine ⟨?_, ?_⟩
    · rcases MatrixLinearNs502 with h | h
      · have h_step_hyp_38272 : sum_exists_of_lin_indep_lem R' = r := by rw [h, core_arithmetic_eq_lem_22442 hN h_step_hyp_31926]
        rw [h_step_hyp_38272]
        rcases IH1 with h' | h'
        · left
          rw [h', core_arithmetic_eq_lem_22442 hN h_step_hyp_3310]
        · right
          have h_mem_hyp_3608 : X ≠ [] := by
            intro h_step_hyp_61424
            rw [h_step_hyp_61424, core_arithmetic_eq_lem_22628] at         h'
            exact (core_arithmetic_ne_lem_174                   hC _ _ h').1 rfl
          obtain ⟨x, t, hXe⟩ := List.exists_cons_of_ne_nil h_mem_hyp_3608
          obtain ⟨b, hb, hbx⟩ := IH2         x (by rw [hXe]; rfl)
          rw [core_arithmetic_eq_of_mono_lem_8 hB hcol                r X (sum_exists_of_lin_indep_lem Y') h_step_hyp_26672 (by rw [← h_step_hyp_38272]; exact h_step_hyp_60076) x b
            (by rw [hXe]; rfl) hb hbx.symm,  h_le_hyp_1588.2]
          · exact h'
          · intro l hl
            rw [h_mem_hyp_1848 l (List.mem_of_getLast? hl)]
            exact fun e => h_ne_hyp_190 x         (by rw [hXe]; rfl) e.symm
      · right
        have coeff_ne_zero_of_val_lem : r ≠ sum_exists_of_lin_indep_lem R' := by
          intro e
          rw [← h_step_hyp_27298.2, ← e] at h
          have h0 := (hC d).inv 1
          rw [inv_one] at h0
          simp only [coreArithmeticDef_2784, inv_mul_cancel] at h
          omega
        rw [core_arithmetic_eq_of_mono_lem_2 hB hcol r (sum_exists_of_lin_indep_lem R') X (sum_exists_of_lin_indep_lem Y') (col a) h_step_hyp_26672 h_step_hyp_60076 h_mem_hyp_1848 h_mem_hyp_2716 h_ne_hyp_190
          h_mem_hyp_1510 h_ne_hyp_38 h_ne_hyp_380 coeff_ne_zero_of_val_lem, h_step_hyp_27298.2]
        exact h
    · intro a' ha'
      rw [hr, List.cons_append, List.head?_cons, Option.some.injEq] at ha'
      subst ha'
      obtain ⟨b, t, hb⟩ := List.exists_cons_of_ne_nil h_ne_hyp_380
      refine ⟨b, by rw [hb]; rfl, h_mem_hyp_2716 b (by rw [hb]; simp)⟩


theorem core_arithmetic_eq_lem_2770 : IsCoreArithmeticEqPred1220 := by
  intro hN hB hC hW h_card_hyp_78 d V _ _ ε m col φ hm hcol hφ v g
  have hK := core_arithmetic_eq_lem_19626 hN (derivDef_8 ε v g)
  have h_step_hyp_54034 : (sum_eq_lem_1714 ε v (sum_exists_of_lin_indep_lem (derivDef_8 ε v g))).2 = sum_exists_of_lin_indep_lem (derivDef_8 ε v g) := ((hW d V ε v).2.2.2.2 g).2.2.2.1
  have hg : derivDef_8 ε v (φ g) = derivDef_8 ε v (φ (abs_sum_exists_of_deg_lem (sum_exists_of_lin_indep_lem (derivDef_8 ε v g)))) := by
    conv_lhs => rw [← (core_arithmetic_eq_lem_19626 hN g).2]
    rw [core_arithmetic_eq_of_card_lem_4 hW ε hm hφ v, hK.2, ← ((hW d V ε v).1 (sum_exists_of_lin_indep_lem g)).2, (core_arithmetic_eq_lem_19626 hN g).2]
  have key := (core_arithmetic_le_of_mono_card_lem hN hB hC hW h_card_hyp_78 ε hm hcol hφ _ _ v le_rfl hK.1 h_step_hyp_54034).1
  rw [hK.2] at hg key
  rw [← hg] at key
  refine ⟨?_, key⟩
  rcases key with h | h
  · rw [h]
  · obtain ⟨h1, h2⟩ := core_arithmetic_ne_lem_174 hC _ _ h
    exact ⟨fun h' => absurd h' h2, fun h' => absurd h' h1⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs52
