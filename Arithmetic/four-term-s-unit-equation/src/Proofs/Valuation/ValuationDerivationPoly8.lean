import Proofs.Valuation.ValuationDerivationPolyMem3

noncomputable section
namespace aux_sym_5167.AuxNs1900.aux_sym_5576
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900 aux_sym_5167.AuxNs1900.aux_sym_7915

def aux_sym_7426 (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)
theorem aux_eq_lem_4990 (x y : ℝ) (k j : ℤ) : aux_sym_7426 x k * aux_sym_7426 y j = aux_sym_7426 (x + y) (k + j) := by
  unfold aux_sym_7426; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl
theorem aux_eq_lem_10532 (x : ℝ) (k : ℤ) : (aux_sym_7426 x k)⁻¹ = aux_sym_7426 (-x) (-k) := by
  unfold aux_sym_7426; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl
theorem aux_eq_lem_3962 (x : ℝ) (k : ℤ) : aux_sym_6360 (aux_sym_7426 x k) = x := by simp [aux_sym_6360, aux_sym_7426]
theorem aux_eq_lem_7219 (x : ℝ) (k : ℤ) : aux_sym_9748 (aux_sym_7426 x k) = -k := by simp [aux_sym_9748, aux_sym_7426]
theorem aux_eq_lem_3457 (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = aux_sym_7426 x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [aux_sym_7426]⟩
theorem aux_eq_lem_9262 : (1 : Γ) = aux_sym_7426 0 0 := rfl
theorem aux_sym_1385 : aux_sym_6360 (1 : Γ) = 0 := by rw [aux_eq_lem_9262, aux_eq_lem_3962]
theorem aux_lem_10182 : aux_sym_9748 (1 : Γ) = 0 := by rw [aux_eq_lem_9262, aux_eq_lem_7219]; rfl
theorem aux_lem_10854 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3457 a ha; obtain ⟨y, j, rfl⟩ := aux_eq_lem_3457 b hb
  rw [aux_eq_lem_4990, aux_eq_lem_3962, aux_eq_lem_3962, aux_eq_lem_3962]
theorem aux_lem_10337 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3457 a ha; obtain ⟨y, j, rfl⟩ := aux_eq_lem_3457 b hb
  rw [aux_eq_lem_4990, aux_eq_lem_7219, aux_eq_lem_7219, aux_eq_lem_7219]; ring
theorem aux_eq_lem_503 {a : Γ} (ha : a ≠ 0) : aux_sym_6360 a⁻¹ = -aux_sym_6360 a := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3457 a ha; rw [aux_eq_lem_10532, aux_eq_lem_3962, aux_eq_lem_3962]
theorem aux_eq_lem_4225 {a : Γ} (ha : a ≠ 0) : aux_sym_9748 a⁻¹ = -aux_sym_9748 a := by
  obtain ⟨x, k, rfl⟩ := aux_eq_lem_3457 a ha; rw [aux_eq_lem_10532, aux_eq_lem_7219, aux_eq_lem_7219]
theorem aux_lem_27474 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero => simp [aux_sym_1385]
  | succ n ih => rw [pow_succ, aux_lem_10854 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem aux_eq_lem_11043 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero => simp [aux_lem_10182]
  | succ n ih => rw [pow_succ, aux_lem_10337 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem aux_eq_lem_12113 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : aux_sym_6360 a = aux_sym_6360 b) (h2 : aux_sym_9748 a = aux_sym_9748 b) : a = b :=
  le_antisymm ((aux_sym_2097 ha hb).2 (Or.inr ⟨h1, h2.ge⟩)) ((aux_sym_2097 hb ha).2 (Or.inr ⟨h1.symm, h2.le⟩))
theorem aux_sym_7012 {a : Γ} (ha : a ≠ 0) (h : a ≤ 1) : aux_sym_6360 a ≤ 0 := by
  rcases (aux_sym_2097 ha one_ne_zero).1 h with h | ⟨h, -⟩
  · rw [aux_sym_1385] at h; exact h.le
  · rw [aux_sym_1385] at h; exact h.le
theorem aux_lt_lem_754 {a : Γ} (ha : a ≠ 0) (h : aux_sym_6360 a < 0) : a < 1 :=
  lt_of_le_of_ne ((aux_sym_2097 ha one_ne_zero).2 (Or.inl (by rwa [aux_sym_1385])))
    fun e => by rw [e, aux_sym_1385] at h; exact lt_irrefl _ h
theorem aux_lt_lem_1264 {a : Γ} (ha : a ≠ 0) (h : 0 < aux_sym_6360 a) : 1 < a :=
  lt_of_le_of_ne ((aux_sym_2097 one_ne_zero ha).2 (Or.inl (by rwa [aux_sym_1385])))
    fun e => by rw [← e, aux_sym_1385] at h; exact lt_irrefl _ h
theorem aux_le_lem_3676 {a : Γ} (ha : a ≠ 0) (h1 : aux_sym_6360 a ≤ 0) (h2 : 0 ≤ aux_sym_9748 a) : a ≤ 1 := by
  refine (aux_sym_2097 ha one_ne_zero).2 ?_
  rcases h1.lt_or_eq with h | h
  · exact Or.inl (by rwa [aux_sym_1385])
  · exact Or.inr ⟨by rw [h, aux_sym_1385], by rw [aux_lem_10182]; exact h2⟩
theorem aux_le_lem_1947 {a : Γ} (ha : a ≠ 0) (h0 : aux_sym_6360 a = 0) (h : a ≤ 1) : 0 ≤ aux_sym_9748 a := by
  rcases (aux_sym_2097 ha one_ne_zero).1 h with h | ⟨-, h⟩
  · rw [aux_sym_1385, h0] at h; exact absurd h (lt_irrefl _)
  · rwa [aux_lem_10182] at h
theorem aux_le_lem_10442 {a : Γ} (ha : a ≠ 0) (h0 : aux_sym_6360 a = 0) (h : aux_sym_9748 a ≤ 0) : 1 ≤ a :=
  (aux_sym_2097 one_ne_zero ha).2 (Or.inr ⟨by rw [aux_sym_1385, h0], by rwa [aux_lem_10182]⟩)

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem eq_of_valuation_lem_453 {t : F} {w : Valuation F Γ} (hw : w ∈ AuxNs417 K t) : w t = 1 := by
  simpa using hw.2 Polynomial.X

def aux_decl_26 (S : aux_sym_348 2 K F D) (g t : F) (k : ℕ) : ℝ := aux_sym_6360 (S.aux_sym_6643 g) - k * max 0 (aux_sym_6360 (S.aux_sym_6643 t))
def aux_sym_8446 (S : aux_sym_348 2 K F D) (g t : F) (k : ℕ) (d : S.Dir) : ℤ :=
  aux_sym_9748 (S.w d g) - k * (if 0 < aux_sym_6360 (S.aux_sym_6643 t) then aux_sym_9748 (S.w d t) else 0)

theorem flat (S : aux_sym_348 2 K F D) {t : F} (ht : t ≠ 0) (hns : ¬ (S.aux_sym_6643 t = 1 ∧ ∀ c : K, ¬ S.aux_sym_6643 (t - ι c) < 1))
    (h0 : aux_sym_6360 (S.aux_sym_6643 t) = 0) (d : S.Dir) : S.w d t = 1 := by
  have e1 : S.aux_sym_6643 t = 1 := aux_eq_lem_12113 ((Valuation.ne_zero_iff _).2 ht) one_ne_zero (by rw [h0, aux_sym_1385])
    (by rw [S.aux_sym_4058, aux_lem_10182])
  push_neg at hns
  obtain ⟨c, hc⟩ := hns e1
  have hc1 : S.aux_sym_6643 (ι c) = 1 := by
    have := S.aux_sym_6643.map_sub_eq_of_lt_left (x := t) (y := t - ι c) (by rw [e1]; exact hc)
    rwa [sub_sub_cancel, e1] at this
  have c0 : ι c ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact zero_ne_one hc1
  have aux_sym_1538 : S.w d (ι c) = 1 := aux_eq_lem_12113 ((Valuation.ne_zero_iff _).2 c0) one_ne_zero
    (by rw [S.size, hc1, aux_sym_1385]) (by rw [S.const, aux_lem_10182])
  have := (S.w d).map_add_eq_of_lt_right (x := t - ι c) (y := ι c) (by rw [aux_sym_1538]; exact aux_lt_lem_684 (S := S) d hc)
  rwa [sub_add_cancel, aux_sym_1538] at this

variable {base : Set F} {aux_sym_10853 : (F → F) → Set F}

theorem lt_of_complex_lem_22 (C : Complex 2 K F D base aux_sym_10853) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (aux_sym_9449 : t ≠ 0)
    (hT : g ∈ aux_sym_10853 ((C.S z).δ d) ∧ t ∈ aux_sym_10853 ((C.S z).δ d) ∧ t⁻¹ ∈ aux_sym_10853 ((C.S z).δ d))
    (aux_sym_10493 : aux_sym_6360 ((C.S z).aux_sym_6643 t) = 0 → ∀ d, aux_sym_9748 ((C.S z).w d t) = 0) :
    ∃ len : ℝ, 0 < len ∧ aux_decl_26 (C.S z') g t k = aux_decl_26 (C.S z) g t k - len * aux_sym_8446 (C.S z) g t k d := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have aux_sym_4369 := (hl t hT.2.1).2.1
  have aux_sym_1143 := (hl t⁻¹ hT.2.2).2.2
  simp only [] at eg aux_sym_4369 aux_sym_1143
  rw [(C.S z').size, (C.S z).size] at eg aux_sym_4369
  have t0 : ∀ (S : aux_sym_348 2 K F D) (d : S.Dir), S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 aux_sym_9449
  refine ⟨len, hlen, ?_⟩
  unfold aux_decl_26 aux_sym_8446
  rcases lt_trichotomy (aux_sym_6360 ((C.S z).aux_sym_6643 t)) 0 with h | h | h
  · have h1 : (C.S z).w d t ≤ 1 := (aux_lt_lem_754 (t0 _ _) (by rw [(C.S z).size]; exact h)).le
    have h2 := aux_sym_7012 (t0 _ _) ((hl t hT.2.1).2.2.1 h1)
    rw [(C.S z').size] at h2
    rw [max_eq_left h.le, max_eq_left h2, if_neg (not_lt.2 h.le), eg]; push_cast; ring
  · have h2 : aux_sym_6360 ((C.S z').aux_sym_6643 t) = 0 := by rw [aux_sym_4369, h, aux_sym_10493 h d]; simp
    rw [h, h2, if_neg (lt_irrefl _), eg]; push_cast;  ring
  · have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (aux_lt_lem_1264 (t0 _ _) (by rw [(C.S z).size]; exact h))).le
    have h2 := aux_sym_7012 ((Valuation.ne_zero_iff _).2 (inv_ne_zero aux_sym_9449)) (aux_sym_1143.1 h1)
    rw [map_inv₀, aux_eq_lem_503 (t0 _ _), (C.S z').size] at h2
    rw [max_eq_right h.le, max_eq_right (by linarith), if_pos h, eg, aux_sym_4369]; push_cast; ring

theorem aux_lem_22251 (C : Complex 2 K F D base aux_sym_10853) {z : C.V} {g t : F} (k : ℕ) (hg0 : g ≠ 0) (aux_sym_9449 : t ≠ 0)
    (hmax : ∀ z', aux_decl_26 (C.S z') g t k ≤ aux_decl_26 (C.S z) g t k)
    (aux_sym_10493 : ∀ z : C.V, ¬ complexDef_615 C t z → aux_sym_6360 ((C.S z).aux_sym_6643 t) = 0 → ∀ d, aux_sym_9748 ((C.S z).w d t) = 0)
    (hz : ¬ complexDef_615 C t z) (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ aux_sym_10853 δ ∧ t ∈ aux_sym_10853 δ ∧ t⁻¹ ∈ aux_sym_10853 δ)
    (hgl : g ∈ AuxNs1678 K t k) : ∀ d, aux_sym_8446 (C.S z) g t k d = 0 := by
  have aux_sym_10007 : ∀ d, (C.S z).w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hg0
  have aux_sym_5630 : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 aux_sym_9449
  have nonneg : ∀ d, 0 ≤ aux_sym_8446 (C.S z) g t k d := by
    intro d
    rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨len, hlen, e⟩ := lt_of_complex_lem_22 C he k hg0 aux_sym_9449 (hT _) (aux_sym_10493 z hz)
      have := hmax z'
      rw [e] at this
      have : (0 : ℝ) ≤ aux_sym_8446 (C.S z) g t k d := by
        by_contra h; push_neg at h; nlinarith
      exact_mod_cast this
    · have aux_sym_9350 := (hR' g (hR g hb.1).1).2.2
      have aux_sym_2141 := (hR' t (hR t hb.2).1).2.2
      have aux_sym_4208 := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, aux_eq_lem_4225 (aux_sym_5630 d)] at aux_sym_4208
      have : aux_sym_9748 ((C.S z).w d t) = 0 := by omega
      unfold aux_sym_8446; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact aux_sym_9350
    · have hP : aux_sym_9762 K u := ⟨hu1, hu2⟩
      have aux_sym_10248 := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨aux_sym_4369, aux_sym_799⟩ := hu t (hT _).2.1
      obtain ⟨-, hi1⟩ := hu t⁻¹ (hT _).2.2
      have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
      unfold aux_sym_8446; rw [eg]
      rcases lt_trichotomy (aux_sym_6360 ((C.S z).aux_sym_6643 t)) 0 with h | h | h
      · rw [if_neg (not_lt.2 h.le)]
        have := aux_sym_799 (aux_lt_lem_754 (aux_sym_5630 d) (by rw [(C.S z).size]; exact h)).le
        rw [max_eq_left this, one_pow] at aux_sym_10248
        simpa using aux_le_lem_1947 (un g hg0) (hu1 g) aux_sym_10248
      · rw [if_neg (by rw [h]; exact lt_irrefl _)]
        have := aux_sym_799 (aux_le_lem_3676 (aux_sym_5630 d) (by rw [(C.S z).size, h]) (by rw [aux_sym_10493 z hz h d]))
        rw [max_eq_left this, one_pow] at aux_sym_10248
        simpa using aux_le_lem_1947 (un g hg0) (hu1 g) aux_sym_10248
      · rw [if_pos h, aux_sym_4369]
        have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
          rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (aux_lt_lem_1264 (aux_sym_5630 d) (by rw [(C.S z).size]; exact h))).le
        have := aux_le_lem_1947 (un _ (inv_ne_zero aux_sym_9449)) (hu1 _) (hi1 h1)
        rw [map_inv₀, aux_eq_lem_4225 (un t aux_sym_9449)] at this
        have h_step_13165 : 1 ≤ u t := aux_le_lem_10442 (un t aux_sym_9449) (hu1 t) (by omega)
        rw [max_eq_right h_step_13165] at aux_sym_10248
        rcases (aux_sym_2097 (un g hg0) (pow_ne_zero _ (un t aux_sym_9449))).1 aux_sym_10248 with h' | ⟨-, h'⟩
        · rw [hu1, aux_lem_27474 (un t aux_sym_9449), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rw [aux_eq_lem_11043 (un t aux_sym_9449)] at h'; omega
  have fg := (C.S z).fin g
  have aux_sym_8806 := (C.S z).fin t
  have fin : (Function.support fun d => aux_sym_8446 (C.S z) g t k d).Finite := by
    refine (fg.union aux_sym_8806).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [aux_sym_8446, h.1, h.2])
  have sum : ∑ᶠ d, aux_sym_8446 (C.S z) g t k d = 0 := by
    unfold aux_sym_8446
    by_cases h : 0 < aux_sym_6360 ((C.S z).aux_sym_6643 t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (aux_sym_8806.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => aux_sym_9748 ((C.S z).w d t)) (k : ℤ), (C.S z).sum g, (C.S z).sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact (C.S z).sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

theorem aux_sym_7991 [IsUltrametricDist K] [IsAlgClosed K] (C : Complex 2 K F D base aux_sym_10853) (core : Core C)
    (hN : ∀ x, norm_aux K (C.S x).aux_sym_6643) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (hD : D t ≠ 0) (h1 : (1 : F) ∈ base)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ aux_sym_10853 δ ∧ t ∈ aux_sym_10853 δ ∧ t⁻¹ ∈ aux_sym_10853 δ) (hgl : g ∈ AuxNs1678 K t k)
    (hle : ∀ x, complexDef_615 C t x → aux_sym_6360 ((C.S x).aux_sym_6643 g) ≤ 0) : ∀ z, aux_decl_26 (C.S z) g t k ≤ 0 := by
  have aux_sym_9449 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have aux_sym_10493 : ∀ z : C.V, ¬ complexDef_615 C t z → aux_sym_6360 ((C.S z).aux_sym_6643 t) = 0 → ∀ d, aux_sym_9748 ((C.S z).w d t) = 0 :=
    fun z hz h0 d => by
      rw [flat (C.S z) aux_sym_9449 (fun ⟨a, b⟩ => hz (aux_lem_11373 _ (hN z) a b)) h0 d, aux_lem_10182]
  have hV : ∀ x, complexDef_615 C t x → aux_decl_26 (C.S x) g t k ≤ 0 := fun x hx => by
    unfold aux_decl_26; rw [eq_of_valuation_lem_453 hx, aux_sym_1385, max_self, mul_zero, sub_zero]; exact hle x hx
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => aux_decl_26 (C.S z) g t k
  suffices aux_decl_26 (C.S z) g t k ≤ 0 from fun y => (hz y).trans this
  by_contra hpos
  push_neg at hpos
  obtain ⟨x, hx⟩ := exists_of_complex_lem_34 C core hN h1 hb.2 (fun δ => (hT δ).2.1) hD
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      aux_decl_26 (C.S y) g t k = aux_decl_26 (C.S z) g t k := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail y y' _ h_step_17688 ih =>
      obtain ⟨d, d', he⟩ := h_step_17688
      have ny : ¬ complexDef_615 C t y := fun h => by have := hV y h; linarith
      have hmax : ∀ z', aux_decl_26 (C.S z') g t k ≤ aux_decl_26 (C.S y) g t k := fun z' => ih ▸ hz z'
      obtain ⟨len, -, e⟩ := lt_of_complex_lem_22 C he k hg0 aux_sym_9449 (hT _) (aux_sym_10493 y ny)
      rw [e, aux_lem_22251 C k hg0 aux_sym_9449 hmax aux_sym_10493 ny hb hT hgl d, ih]; simp
  have := key x (aux_sym_6605 C _ _)
  have := hV x hx
  linarith

end aux_sym_5167.AuxNs1900.aux_sym_5576
