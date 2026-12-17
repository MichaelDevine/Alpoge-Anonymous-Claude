import Proofs.Valuation.ValuationDerivationPoly10

namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 Classical

theorem aux_sym_2097 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b ≤ aux_sym_9748 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem aux_eq_lem_1849 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : aux_sym_6360 a = aux_sym_6360 b) (h' : aux_sym_9748 a = aux_sym_9748 b) : a = b :=
  le_antisymm ((aux_sym_2097 ha hb).2 (.inr ⟨h, h'.ge⟩)) ((aux_sym_2097 hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem aux_sym_6745 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ aux_sym_6360 a < aux_sym_6360 b ∨ (aux_sym_6360 a = aux_sym_6360 b ∧ aux_sym_9748 b < aux_sym_9748 a) := by
  rw [← not_le, aux_sym_2097 hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (aux_sym_6360 a) (aux_sym_6360 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem aux_lem_10854 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, aux_sym_6360, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem aux_lem_10337 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, aux_sym_9748, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _

theorem aux_sym_1385 : aux_sym_6360 1 = 0 := by have := aux_lem_10854 one_ne_zero one_ne_zero; simp at this; exact this
theorem aux_lem_10182 : aux_sym_9748 1 = 0 := by have := aux_lem_10337 one_ne_zero one_ne_zero; simp at this; exact this
theorem aux_lem_27474 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero => simp [aux_sym_1385]
  | succ n h => rw [pow_succ, aux_lem_10854 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem aux_eq_lem_11043 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero => simp [aux_lem_10182]
  | succ n h => rw [pow_succ, aux_lem_10337 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem aux_ne_zero_lem_312 (r : ℝ) : ∃ Y : Γ, Y ≠ 0 ∧ aux_sym_6360 Y = r ∧ aux_sym_9748 Y = 0 :=
  ⟨((Multiplicative.ofAdd (toLex (r, 0)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, by simp [aux_sym_6360], by simp [aux_sym_9748]⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem of_list_lem_46 (N : ℕ) (L : List F) : (auxDef_1897 N L).Finite := by
  have h : {e : Fin L.length → ℤ | ∀ i, e i ∈ Set.Icc (-(N : ℤ)) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

theorem aux_mem_lem_1255 {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) : a ∈ auxDef_1897 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem mem_of_list_lem_32 {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h0 : b ≠ 0) :
    a / b ∈ auxDef_1897 N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem aux_lem_14174 (u : Fin 4 → F) : (aux_sym_363 u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c : Fin 4 × Fin 4 => u c.1 + u c.2)).subset <| by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]

theorem mem_of_derivation_lem (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ aux_sym_1281 D δ u := by
  unfold aux_sym_1281
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem aux_lem_198 {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w v : Valuation F Γ}
    (h : ∀ g ∈ aux_sym_10853 D δ u, aux_sym_9748 (w g) = aux_sym_9748 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) (i : Fin 4) : aux_sym_61 w u i = aux_sym_61 v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have aux_sym_6589 : aux_sym_4 v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ j))
    have h1 := (h _ (mem_of_list_lem_32 (by norm_num) (mem_of_derivation_lem D δ u k) (mem_of_derivation_lem D δ u j) (hu j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2 (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (aux_mem_lem_1255 (by norm_num) (mem_of_derivation_lem D δ u k))).1
  unfold aux_sym_61
  rw [aux_sym_6589, show aux_sym_4 w u = w (u j) from hj, e, e]

end aux_sym_5167.aux_sym_6426
