import Proofs.WittSubspace.LevelSevenIrredNatDeg

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Classical

theorem artin_galois_le_of_val_lem {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem combinatorics_graph_iff_lem_46 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : matrixLinearDef_900 a = matrixLinearDef_900 b) (h' : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) : a = b :=
  le_antisymm ((artin_galois_le_of_val_lem ha hb).2 (.inr ⟨h, h'.ge⟩)) ((artin_galois_le_of_val_lem hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem combinatorics_graph_iff_lem_280 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b ∨ (matrixLinearDef_900 a = matrixLinearDef_900 b ∧ IsPolynomialRingsIffPred48 b < IsPolynomialRingsIffPred48 a) := by
  rw [← not_le, artin_galois_le_of_val_lem hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (matrixLinearDef_900 a) (matrixLinearDef_900 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem artin_galois_le_lem_1172 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, matrixLinearDef_900, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem artin_galois_ne_zero_lem_252 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _

theorem matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 1 = 0 := by have := artin_galois_le_lem_1172 one_ne_zero one_ne_zero; simp at this; exact this
theorem norm_eventually_lem_12 : IsPolynomialRingsIffPred48 1 = 0 := by have := artin_galois_ne_zero_lem_252 one_ne_zero one_ne_zero; simp at this; exact this
theorem card_eq_lem_550 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [matrix_linear_eq_zero_lem_146]
  | succ n h => rw [pow_succ, artin_galois_le_lem_1172 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem abs_ne_zero_lem_230 {a : Γ} (ha : a ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero => simp [norm_eventually_lem_12]
  | succ n h => rw [pow_succ, artin_galois_ne_zero_lem_252 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem combinatorics_graph_ne_zero_lem_146 (r : ℝ) : ∃ Y : Γ, Y ≠ 0 ∧ matrixLinearDef_900 Y = r ∧ IsPolynomialRingsIffPred48 Y = 0 :=
  ⟨((Multiplicative.ofAdd (toLex (r, 0)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, by simp [matrixLinearDef_900], by simp [IsPolynomialRingsIffPred48]⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem polynomial_rings_eq_lem_5668 (N : ℕ) (L : List F) : (IsPolynomialRingsLePred30 N L).Finite := by
  have h : {e : Fin L.length → ℤ | ∀ i, e i ∈ Set.Icc (-(N : ℤ)) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

theorem card_le_lem_556 {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) : a ∈ IsPolynomialRingsLePred30 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem combinatorics_graph_mem_lem_190 {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h0 : b ≠ 0) :
    a / b ∈ IsPolynomialRingsLePred30 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem abs_lt_lem_226 (u : Fin 4 → F) : (ArtinGaloisStruct12 u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c : Fin 4 × Fin 4 => u c.1 + u c.2)).subset <| by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]

theorem combinatorics_graph_mem_lem_4 (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ complex_analytic_eq_lem_98 D δ u := by
  unfold complex_analytic_eq_lem_98
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem card_eq_lem_2 {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w v : Valuation F Γ}
    (h : ∀ g ∈ sum_eq_lem_2612 D δ u, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) (i : Fin 4) : nat_deg_exists_lem w u i = nat_deg_exists_lem v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have core_arithmetic_eq_lem_15176 : norm_le_lem v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ j))
    have h1 := (h _ (combinatorics_graph_mem_lem_190 (by norm_num) (combinatorics_graph_mem_lem_4 D δ u k) (combinatorics_graph_mem_lem_4 D δ u j) (hu j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2 (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (card_le_lem_556 (by norm_num) (combinatorics_graph_mem_lem_4 D δ u k))).1
  unfold nat_deg_exists_lem
  rw [core_arithmetic_eq_lem_15176, show norm_le_lem w u = w (u j) from hj, e, e]

end Arithmetic2.LevelSeven
