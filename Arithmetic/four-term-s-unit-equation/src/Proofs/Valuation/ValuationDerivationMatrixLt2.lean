import Proofs.Valuation.ValuationDerivationAlgHom4

noncomputable section

namespace aux_sym_5167.AuxNs1603

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426
open Equiv

namespace aux_sym_7101

theorem aux_lt_lem_1332 {a b : Γ} (hb : b ≠ 0) (h : aux_sym_6360 a < aux_sym_6360 b) : a < b := by
  by_cases ha : a = 0
  · subst ha; exact zero_lt_iff.2 hb
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
    unfold aux_sym_6360 at h
    simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
    rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
    exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem aux_eq_lem_9624 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : aux_sym_6360 a = aux_sym_6360 b) (h2 : aux_sym_9748 a = aux_sym_9748 b) :
    a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold aux_sym_6360 at h1
  unfold aux_sym_9748 at h2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 h2
  have h : ofLex (Multiplicative.toAdd x) = ofLex (Multiplicative.toAdd y) := Prod.ext h1 h2
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem eq_zero_of_derivation_lem_46 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 p K F D) (g : F) (h : ∀ d, 0 ≤ aux_sym_9748 (S.w d g)) (d : S.Dir) : aux_sym_9748 (S.w d g) = 0 := by
  have hsum := S.sum g
  rw [finsum_eq_sum_of_support_subset_of_finite _ (s := {d | aux_sym_9748 (S.w d g) ≠ 0})
    (fun x hx => hx) (S.fin g)] at hsum
  by_contra hd
  exact hd ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).1 hsum d (by simpa using hd))

theorem aux_eq_lem_15615 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 p K F D) (d : S.Dir) {g e : F} (hg : g ≠ 0) (h : aux_sym_6360 (S.aux_sym_6643 e) < aux_sym_6360 (S.aux_sym_6643 g)) :
    S.w d (g + e) = S.w d g := by
  apply Valuation.map_eq_of_sub_lt
  rw [add_sub_cancel_left]
  apply aux_lt_lem_1332 ((Valuation.ne_zero_iff _).2 hg)
  rw [S.size, S.size]
  exact h

theorem eq_of_valuation_lem_386 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    aux_sym_9590 w (aux_sym_648 u) = aux_sym_648 (aux_sym_9590 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h3 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [aux_sym_9590, aux_sym_648, h1, h3, Equiv.swap_apply_def]

theorem aux_sym_1385 : aux_sym_6360 (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]; unfold aux_sym_6360
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem aux_lem_10182 : aux_sym_9748 (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]; unfold aux_sym_9748
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem aux_lt_lem_586 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : aux_sym_9748 a = aux_sym_9748 b) (h : a < b) :
    aux_sym_6360 a < aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold aux_sym_6360
  unfold aux_sym_9748 at h1
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · exact absurd h1 (ne_of_lt h)

theorem aux_lt_lem_171 {a : Γ} (ha : a ≠ 0) (ho : aux_sym_9748 a = 0) (h : a < 1) : aux_sym_6360 a < 0 := by
  have h' := aux_lt_lem_586 ha one_ne_zero (by rw [ho, aux_lem_10182]) h
  rwa [aux_sym_1385] at h'

theorem eq_of_derivation_lem_724 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hm : ¬ AuxNs3684 u S) :
    ∃ i, S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u ∧ ∀ d, aux_sym_4 (S.w d) u = S.w d (u i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.aux_sym_6643 (u i))
  have hi' : S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u := hi.symm
  refine ⟨i, hi', fun d => le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup (f :=
    fun i => S.w d (u i)) (Finset.mem_univ i))⟩
  have hui : S.aux_sym_6643 (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  by_cases hj : S.aux_sym_6643 (u j) = aux_sym_4 S.aux_sym_6643 u
  · simp only [AuxNs3684, not_exists, not_and, not_forall, not_not] at hm
    obtain ⟨c, hc⟩ := hm i j hi'
    set q := u j / u i with hq
    have aux_sym_1386 : S.aux_sym_6643 q = 1 := by
      rw [hq, map_div₀, hj, ← hi', div_self hui]
    have hc1 : S.aux_sym_6643 (algebraMap K F c) = 1 := by
      rw [← aux_sym_1386]; apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap, aux_sym_1386]; exact hc
    have hdc : S.w d (algebraMap K F c) = 1 := by
      apply aux_eq_lem_9624 _ one_ne_zero
      · rw [S.size, hc1]
      · rw [S.const, aux_lem_10182]
      · intro h0
        have := S.size d (algebraMap K F c)
        rw [h0, hc1, aux_sym_1385] at this
        rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
        exact zero_ne_one hc1
    have h_step_49406 : S.w d q = 1 := by
      rw [← hdc]
      by_cases hqc : q - algebraMap K F c = 0
      · rw [sub_eq_zero.1 hqc]
      · apply Valuation.map_eq_of_sub_lt
        rw [Valuation.map_sub_swap]
        apply aux_lt_lem_1332 (by rw [hdc]; exact one_ne_zero)
        rw [S.size, S.size, hc1, aux_sym_1385]
        have h0 := aux_lt_lem_586 ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
          (by rw [S.aux_sym_4058, aux_lem_10182]) hc
        rw [Valuation.map_sub_swap]
        rwa [aux_sym_1385] at h0
    have : u j = q * u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
    rw [this, map_mul, h_step_49406, one_mul]
  · have hlt : S.aux_sym_6643 (u j) < S.aux_sym_6643 (u i) := by
      rw [hi']; exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.aux_sym_6643 (u i))
        (Finset.mem_univ j)) hj
    apply le_of_lt
    apply aux_lt_lem_1332 ((Valuation.ne_zero_iff _).2 (hu i))
    rw [S.size, S.size]
    exact aux_lt_lem_586 ((Valuation.ne_zero_iff _).2 (hu j)) hui (by rw [S.aux_sym_4058, S.aux_sym_4058]) hlt

theorem aux_le_lem_7431 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : aux_sym_6360 a = aux_sym_6360 b) (h : a ≤ b) :
    aux_sym_9748 b ≤ aux_sym_9748 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold aux_sym_6360 at h1
  unfold aux_sym_9748
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h1 ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd h1 (ne_of_lt h)
  · exact neg_le_neg h

theorem eq_of_derivation_lem_784 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {G : F} (hG : G ≠ 0)
    (h : ∀ d, S.w d G ≤ S.aux_sym_6643 G) (d : S.Dir) : S.w d G = S.aux_sym_6643 G := by
  have aux_sym_8036 : ∀ d, S.w d G ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hG
  have h0 : S.aux_sym_6643 G ≠ 0 := (Valuation.ne_zero_iff _).2 hG
  have aux_sym_1338 : ∀ d, 0 ≤ aux_sym_9748 (S.w d G) := fun d => by
    have := aux_le_lem_7431 (aux_sym_8036 d) h0 (S.size d G) (h d)
    rwa [S.aux_sym_4058] at this
  exact aux_eq_lem_9624 (aux_sym_8036 d) h0 (S.size d G) (by rw [eq_zero_of_derivation_lem_46 S G aux_sym_1338 d, S.aux_sym_4058])

theorem le_of_valuation_lem_349 {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (h : ∀ i, ∃ j, a i = b j) : aux_sym_4 w a ≤ aux_sym_4 w b := by
  unfold aux_sym_4
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨j, hj⟩ := h i
  rw [hj]
  exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ j)

theorem eq_of_valuation_lem_408 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ τ : Perm (Fin 4)) : aux_sym_4 w (u ∘ σ ∘ τ) = aux_sym_4 w u := by
  apply le_antisymm
  · exact le_of_valuation_lem_349 w _ _ fun i => ⟨σ (τ i), rfl⟩
  · exact le_of_valuation_lem_349 w _ _ fun i => ⟨τ.symm (σ.symm i), by simp⟩

theorem eq_of_valuation_lem_234 {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hb : b ∈ [u, aux_sym_648 u]) :
    aux_sym_4 w (aux_sym_9590 w b) = aux_sym_4 w u := by
  have hs : aux_sym_4 w (aux_sym_9590 w b) = aux_sym_4 w b := eq_of_valuation_lem_408 w b _ _
  rw [hs]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · rfl
  · apply le_antisymm
    · apply le_of_valuation_lem_349
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    · apply le_of_valuation_lem_349
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

theorem eq_of_derivation_lem_70 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hm : ¬ AuxNs3684 u S) {i j : Fin 4}
    (hi : S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u) (hj : S.aux_sym_6643 (u j) = aux_sym_4 S.aux_sym_6643 u) (d : S.Dir) :
    S.w d (u j) = S.w d (u i) := by
  have hui : S.aux_sym_6643 (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  simp only [AuxNs3684, not_exists, not_and, not_forall, not_not] at hm
  obtain ⟨c, hc⟩ := hm i j hi
  set q := u j / u i with hq
  have aux_sym_1386 : S.aux_sym_6643 q = 1 := by
    rw [hq, map_div₀, hj, ← hi, div_self hui]
  have hc1 : S.aux_sym_6643 (algebraMap K F c) = 1 := by
    rw [← aux_sym_1386]; apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, aux_sym_1386]; exact hc
  have hdc : S.w d (algebraMap K F c) = 1 := by
    apply aux_eq_lem_9624 _ one_ne_zero
    · rw [S.size, hc1]
    · rw [S.const, aux_lem_10182]
    · intro h0
      have := S.size d (algebraMap K F c)
      rw [h0, hc1, aux_sym_1385] at this
      rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
      exact zero_ne_one hc1
  have h_step_49406 : S.w d q = 1 := by
    rw [← hdc]
    by_cases hqc : q - algebraMap K F c = 0
    · rw [sub_eq_zero.1 hqc]
    · apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap]
      apply aux_lt_lem_1332 (by rw [hdc]; exact one_ne_zero)
      rw [S.size, S.size, hc1, aux_sym_1385]
      have h0 := aux_lt_lem_586 ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
        (by rw [S.aux_sym_4058, aux_lem_10182]) hc
      rw [Valuation.map_sub_swap]
      rwa [aux_sym_1385] at h0
  have : u j = q * u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
  rw [this, map_mul, h_step_49406, one_mul]

theorem lt_of_derivation_lem_141 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.aux_sym_6643 x < S.aux_sym_6643 y) : S.w d x < S.w d y := by
  apply aux_lt_lem_1332 ((Valuation.ne_zero_iff _).2 hy)
  rw [S.size, S.size]
  exact aux_lt_lem_586 ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (by rw [S.aux_sym_4058, S.aux_sym_4058]) h

theorem eq_of_valuation_lem_89 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hxy : w (x + y) < N) (h : w y = N ∨ w x = N) :
    w x = N ∧ w y = N := by
  by_contra aux_sym_8036
  have hd : w x ≠ w y := by
    intro heq
    rcases h with h | h
    · exact aux_sym_8036 ⟨heq.trans h, h⟩
    · exact aux_sym_8036 ⟨h, heq.symm.trans h⟩
  have hm := (Valuation.map_add_of_distinct_val _ hd) ▸ hxy
  rcases h with h | h
  · exact (lt_of_le_of_lt (le_max_right _ _) hm).ne h
  · exact (lt_of_le_of_lt (le_max_left _ _) hm).ne h

theorem aux_sym_4362 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hY : auxDef_10785 u S Θ) (hM : ¬ AuxNs3684 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, aux_sym_648 u]) (hmax : aux_sym_7712 D S.aux_sym_6643 S.δ0 b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u) (d : S.Dir)
        (h3 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 u) :
    aux_sym_9590 (S.w d) b = aux_sym_9590 S.aux_sym_6643 b ∨ (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) = S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) ∧
      S.w d (aux_sym_9590 S.aux_sym_6643 b 1) < S.w d (aux_sym_9590 S.aux_sym_6643 b 0) ∧
      aux_sym_9590 (S.w d) b = aux_sym_9590 S.aux_sym_6643 b ∘ (Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))) := by
  have hnb : ∀ k, b k ≠ 0 := by
    intro k
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne k
    · rw [List.mem_singleton.1 h]; fin_cases k <;> simp [aux_sym_648, hu.ne]
  have aux_sym_3145 : S.aux_sym_6643 (u 0 + u 1) < aux_sym_4 S.aux_sym_6643 u := hN.2.2.2.2.2.1.2.1
  have h_step_54981 : S.aux_sym_6643 (b 3) = aux_sym_4 S.aux_sym_6643 u ∨ S.aux_sym_6643 (b 2) = aux_sym_4 S.aux_sym_6643 u := by
    unfold aux_sym_9590 at h3
    by_cases h1 : S.aux_sym_6643 (b 1) < S.aux_sym_6643 (b 0) <;> by_cases h2 : S.aux_sym_6643 (b 3) < S.aux_sym_6643 (b 2) <;>
      simp [h1, h2, Equiv.swap_apply_def] at h3 <;> tauto
  have key : S.aux_sym_6643 (b 2) = S.aux_sym_6643 (b 3) ∧ S.w d (b 2) = S.w d (b 3) := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h] at h_step_54981 ⊢
      have hsum : u 2 + u 3 = -(u 0 + u 1) := by
        have := hu.eq
        rw [Fin.sum_univ_four] at this
        linear_combination this
      obtain ⟨h2, h3⟩ := eq_of_valuation_lem_89 S.aux_sym_6643
        (by rw [hsum, Valuation.map_neg]; exact aux_sym_3145) h_step_54981
      exact ⟨h2.trans h3.symm, (eq_of_derivation_lem_70 S u hu.ne hM h2 h3 d).symm⟩
    · rw [List.mem_singleton.1 h] at h_step_54981 ⊢
      have h_step_13938 : S.aux_sym_6643 (u 1) = aux_sym_4 S.aux_sym_6643 u ∨ S.aux_sym_6643 (u 0) = aux_sym_4 S.aux_sym_6643 u := h_step_54981
      obtain ⟨h0, h1⟩ := eq_of_valuation_lem_89 S.aux_sym_6643 aux_sym_3145 h_step_13938
      exact ⟨h0.trans h1.symm, (eq_of_derivation_lem_70 S u hu.ne hM h0 h1 d).symm⟩
  have aux_sym_514 : ¬ S.aux_sym_6643 (b 3) < S.aux_sym_6643 (b 2) := by rw [key.1]; exact lt_irrefl _
  have aux_sym_5488 : ¬ S.w d (b 3) < S.w d (b 2) := by rw [key.2]; exact lt_irrefl _
  by_cases hA : S.aux_sym_6643 (b 1) < S.aux_sym_6643 (b 0)
  · left
    unfold aux_sym_9590
    simp only [hA, lt_of_derivation_lem_141 S d (hnb 1) (hnb 0) hA, aux_sym_514, aux_sym_5488, ↓reduceIte]
  · by_cases hB : S.aux_sym_6643 (b 0) < S.aux_sym_6643 (b 1)
    · left
      unfold aux_sym_9590
      simp only [hA, lt_asymm (lt_of_derivation_lem_141 S d (hnb 0) (hnb 1) hB), aux_sym_514, aux_sym_5488, ↓reduceIte]
    · have h_step_2177 : S.aux_sym_6643 (b 0) = S.aux_sym_6643 (b 1) := le_antisymm (not_lt.1 hA) (not_lt.1 hB)
      by_cases h_step_8017 : S.w d (b 1) < S.w d (b 0)
      · right
        unfold aux_sym_9590
        simp only [hA, h_step_8017, aux_sym_514, aux_sym_5488, ↓reduceIte, Equiv.Perm.coe_one, Function.comp_id,
          Function.comp_apply, id, and_true]
        exact h_step_2177
      · left
        unfold aux_sym_9590
        simp only [hA, h_step_8017, aux_sym_514, aux_sym_5488, ↓reduceIte]

theorem eq_of_derivation_lem_770 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 p K F D) (d : S.Dir) (x Y aux_sym_3415 : F) (hx : x ≠ 0) (h_step_33655 : aux_sym_3415 ≠ 0)
    (h : aux_sym_6360 (S.aux_sym_6643 (Y - aux_sym_3415)) < aux_sym_6360 (S.aux_sym_6643 aux_sym_3415)) : S.w d (x * Y ^ 4) = S.w d (x * aux_sym_3415 ^ 4) := by
  by_cases h0 : Y - aux_sym_3415 = 0
  · rw [sub_eq_zero.1 h0]
  have h_step_39734 : S.aux_sym_6643 aux_sym_3415 ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_33655
  have hlt : S.aux_sym_6643 (Y - aux_sym_3415) < S.aux_sym_6643 aux_sym_3415 := aux_lt_lem_1332 h_step_39734 h
  have hY : S.aux_sym_6643 Y = S.aux_sym_6643 aux_sym_3415 := Valuation.map_eq_of_sub_lt _ hlt
  have h_step_12739 : S.aux_sym_6643 (Y ^ 3 + Y ^ 2 * aux_sym_3415 + Y * aux_sym_3415 ^ 2 + aux_sym_3415 ^ 3) ≤ S.aux_sym_6643 aux_sym_3415 ^ 3 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_ <;>
      simp only [map_mul, map_pow, hY] <;>
      first
        | exact le_rfl
        | exact le_of_eq (pow_succ _ 2).symm
        | exact le_of_eq (pow_succ' _ 2).symm
  have he : x * Y ^ 4 =
      x * aux_sym_3415 ^ 4 + x * ((Y - aux_sym_3415) * (Y ^ 3 + Y ^ 2 * aux_sym_3415 + Y * aux_sym_3415 ^ 2 + aux_sym_3415 ^ 3)) := by
    ring
  rw [he]
  have hg : x * aux_sym_3415 ^ 4 ≠ 0 := mul_ne_zero hx (pow_ne_zero 4 h_step_33655)
  by_cases he0 : x * ((Y - aux_sym_3415) * (Y ^ 3 + Y ^ 2 * aux_sym_3415 + Y * aux_sym_3415 ^ 2 + aux_sym_3415 ^ 3)) = 0
  · rw [he0, add_zero]
  apply aux_eq_lem_15615 S d hg
  apply aux_lt_lem_586 ((Valuation.ne_zero_iff _).2 he0) ((Valuation.ne_zero_iff _).2 hg)
    (by rw [S.aux_sym_4058, S.aux_sym_4058])
  rw [map_mul, map_mul, map_mul, map_pow]
  have hx0 : 0 < S.aux_sym_6643 x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  apply mul_lt_mul_of_pos_left _ hx0
  calc S.aux_sym_6643 (Y - aux_sym_3415) * S.aux_sym_6643 (Y ^ 3 + Y ^ 2 * aux_sym_3415 + Y * aux_sym_3415 ^ 2 + aux_sym_3415 ^ 3)
        ≤ S.aux_sym_6643 (Y - aux_sym_3415) * S.aux_sym_6643 aux_sym_3415 ^ 3 := by gcongr
    _ < S.aux_sym_6643 aux_sym_3415 * S.aux_sym_6643 aux_sym_3415 ^ 3 := mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.2 h_step_39734) 3)
    _ = S.aux_sym_6643 aux_sym_3415 ^ 4 := (pow_succ' _ 3).symm


theorem aux_eq_lem_982 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold aux_sym_6360
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem aux_eq_lem_1873 {a : Γ} (ha : a ≠ 0) : aux_sym_6360 a⁻¹ = -aux_sym_6360 a := by
  have h := aux_eq_lem_982 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, aux_sym_1385] at h
  linarith

theorem aux_eq_lem_2075 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a / b) = aux_sym_6360 a - aux_sym_6360 b := by
  rw [div_eq_mul_inv, aux_eq_lem_982 ha (inv_ne_zero hb), aux_eq_lem_1873 hb]
  ring

theorem aux_eq_lem_7446 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero => simp [aux_sym_1385]
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_982 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem aux_eq_zero_lem_426 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0) : aux_sym_9748 (a * b) = 0 := by
  by_cases h0 : a = 0
  · rw [h0, zero_mul]; exact ha ▸ h0 ▸ rfl
  by_cases h1 : b = 0
  · rw [h1, mul_zero]; exact hb ▸ h1 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 h1
  rw [← WithZero.coe_mul]
  unfold aux_sym_9748 at ha hb ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha hb ⊢
  show -((ofLex (Multiplicative.toAdd x)).2 + (ofLex (Multiplicative.toAdd y)).2) = 0
  linarith

theorem aux_eq_zero_lem_1091 {a : Γ} (ha : aux_sym_9748 a = 0) : aux_sym_9748 a⁻¹ = 0 := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero]; exact ha ▸ h0 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  rw [← WithZero.coe_inv]
  unfold aux_sym_9748 at ha ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha ⊢
  show -(-(ofLex (Multiplicative.toAdd x)).2) = 0
  linarith

theorem aux_eq_zero_lem_1356 {a b : Γ} (ha : aux_sym_9748 a = 0) (hb : aux_sym_9748 b = 0) : aux_sym_9748 (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact aux_eq_zero_lem_426 ha (aux_eq_zero_lem_1091 hb)

theorem aux_eq_zero_lem_957 {a : Γ} (ha : aux_sym_9748 a = 0) (n : ℕ) : aux_sym_9748 (a ^ n) = 0 := by
  induction n with
  | zero => simpa using aux_lem_10182
  | succ n ih => rw [pow_succ]; exact aux_eq_zero_lem_426 ih ha

theorem aux_iff_lem_294 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h_step_25904 : aux_sym_9748 a = 0) (h_step_55938 : aux_sym_9748 b = 0) :
    a ≤ b ↔ aux_sym_6360 a ≤ aux_sym_6360 b := by
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h | h
    · rw [h]
    · exact le_of_lt (aux_lt_lem_586 ha hb (h_step_25904.trans h_step_55938.symm) h)
  · intro h
    by_contra h'
    have := aux_lt_lem_586 hb ha (h_step_55938.trans h_step_25904.symm) (not_le.1 h')
    linarith

theorem aux_iff_lem_1420 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h_step_25904 : aux_sym_9748 a = 0) (h_step_55938 : aux_sym_9748 b = 0) :
    a < b ↔ aux_sym_6360 a < aux_sym_6360 b := by
  rw [← not_le, ← not_le, aux_iff_lem_294 hb ha h_step_55938 h_step_25904]

theorem of_derivation_lem_27 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (h_step_52365 δ0 : F → F) (φ c : F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hl : lam D a ≠ 0) (h2 : (2 : F) ≠ 0) :
    aux_sym_3429 D h_step_52365 a c - aux_sym_3429 D δ0 a c =
      (h_step_52365 (aux_sym_6470 D a) - δ0 (aux_sym_6470 D a) - φ * D (aux_sym_6470 D a)) -
      (h_step_52365 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) *
        (D (aux_sym_6470 D a) / lam D a) +
      c * aux_sym_6470 D a * ((h_step_52365 (a 0 / a 1) - δ0 (a 0 / a 1) - φ * D (a 0 / a 1)) / (a 0 / a 1) -
        (h_step_52365 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) * aux_sym_6470 D a) := by
  have hg : a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have hT : D (a 0 / a 1) = aux_sym_6470 D a * lam D a * (a 0 / a 1) := by
    unfold aux_sym_6470; rw [div_mul_cancel₀ _ hl]; unfold aux_sym_165; field_simp
  have hL : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by
    unfold lam aux_sym_165; field_simp
  unfold aux_sym_3429 aux_sym_8124 aux_sym_4775 symbol
  rw [hT, hL]
  generalize D (aux_sym_6470 D a) = X at *
  generalize aux_sym_6470 D a = T at *
  generalize lam D a = l at *
  generalize a 0 / a 1 = g at *
  generalize a 1 / a 3 = h at *
  field_simp
  ring

theorem le_of_valuation_derivation_lem_144 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (h_step_52365 δ0 : F → F) (φ c : F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0)
    (h3 : a 3 ≠ 0) (h2 : (2 : F) ≠ 0) (he : ∀ g, w (h_step_52365 g - δ0 g - φ * D g) ≤ w 2 * w g)
    (hc : w c ≤ 1) (ht : w (aux_sym_6470 D a) ≤ 1) :
    w (aux_sym_3429 D h_step_52365 a c - aux_sym_3429 D δ0 a c) ≤ w 2 * max (w (aux_sym_6470 D a)) (w (D (aux_sym_6470 D a) / lam D a)) := by
  by_cases hl : lam D a = 0
  · have hT : aux_sym_6470 D a = 0 := by unfold aux_sym_6470; rw [hl, div_zero]
    have hd : aux_sym_3429 D h_step_52365 a c - aux_sym_3429 D δ0 a c = h_step_52365 0 - δ0 0 - φ * D 0 := by
      unfold aux_sym_3429; rw [hT, hl]; simp
    rw [hd]
    refine le_trans (he 0) ?_
    rw [map_zero, mul_zero]
    exact zero_le
  rw [of_derivation_lem_27 D h_step_52365 δ0 φ c a h0 h1 h3 hl h2]
  have hE : ∀ g, g ≠ 0 → w ((h_step_52365 g - δ0 g - φ * D g) / g) ≤ w 2 := by
    intro g hg
    have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc w (h_step_52365 g - δ0 g - φ * D g) * (w g)⁻¹ ≤ w 2 * w g * (w g)⁻¹ :=
          mul_le_mul' (he g) le_rfl
      _ = w 2 := mul_inv_cancel_right₀ hw _
  have h_step_29080 := hE _ (div_ne_zero h1 h3)
  have h_step_6029 := hE _ (div_ne_zero h0 h1)
  set M := max (w (aux_sym_6470 D a)) (w (D (aux_sym_6470 D a) / lam D a)) with hM
  have h_step_9608 : w (aux_sym_6470 D a) ≤ M := le_max_left _ _
  have h_step_10494 : w (D (aux_sym_6470 D a) / lam D a) ≤ M := le_max_right _ _
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact le_trans (he _) (mul_le_mul' le_rfl h_step_9608)
    · rw [map_mul]; exact mul_le_mul' h_step_29080 h_step_10494
  · have aux_sym_7472 : w ((h_step_52365 (a 0 / a 1) - δ0 (a 0 / a 1) - φ * D (a 0 / a 1)) / (a 0 / a 1) -
        (h_step_52365 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) * aux_sym_6470 D a) ≤ w 2 := by
      apply Valuation.map_sub_le _ h_step_6029
      rw [map_mul]
      calc _ ≤ w 2 * 1 := mul_le_mul' h_step_29080 ht
        _ = w 2 := mul_one _
    rw [map_mul, map_mul]
    calc w c * w (aux_sym_6470 D a) * _ ≤ 1 * M * w 2 := mul_le_mul' (mul_le_mul' hc h_step_9608) aux_sym_7472
      _ = w 2 * M := by rw [one_mul, mul_comm]

theorem le_of_valuation_lem_477 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (aux_sym_9590 w b 0) ≤ w (aux_sym_9590 w b 1) := by
  unfold aux_sym_9590
  split_ifs with h1 h2 <;> simp [Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1

theorem eq_of_valuation_lem_347 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_9590 w b 2 + aux_sym_9590 w b 3 = b 2 + b 3 := by
  unfold aux_sym_9590
  split_ifs <;> simp [Equiv.swap_apply_def] <;> ring

theorem lt_of_derivation_lem_109 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hY : auxDef_10785 u S Θ) (hM : ¬ AuxNs3684 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, aux_sym_648 u]) (hmax : aux_sym_7712 D S.aux_sym_6643 S.δ0 b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u) (d : S.Dir)
        (h3 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 u) (hz : aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b))
    (ht : S.aux_sym_6643 (aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b)) ≤ 1) (c : F) (hc : c = 0 ∨ c = 1 / 7) (aux_sym_8036 : aux_sym_3429 D (S.δ d)
        (aux_sym_9590 S.aux_sym_6643 b) c ≠ aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) c) :
    aux_sym_6360 (S.aux_sym_6643 (aux_sym_3429 D (S.δ d) (aux_sym_9590 S.aux_sym_6643 b) c - aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) c)) <
      aux_sym_6360 (S.aux_sym_6643 (aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b)
               (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then 1 / 7 else 0))) := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [aux_sym_648, hu.ne]
  have hbs : S.aux_sym_6643 (b 2 + b 3) = S.aux_sym_6643 (u 0 + u 1) := by
    rcases List.mem_cons.1 hb with h | h
    · have h4 := hu.eq
      rw [Fin.sum_univ_four] at h4
      have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
      rw [h, this, Valuation.map_neg]
    · rw [List.mem_singleton.1 h]; simp [aux_sym_648]
  have h_step_3689 := eq_of_valuation_lem_347 S.aux_sym_6643 b
  have aux_sym_3145 := le_of_valuation_lem_477 S.aux_sym_6643 b
  have h_step_35558 : aux_sym_4 S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b) = S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) := (eq_of_valuation_lem_234 S.aux_sym_6643 u b hb).trans h3.symm
  obtain ⟨-, aux_sym_4595, h_step_6656, h_step_43708⟩ := hN.2.2.2.2.2.1
  have h_step_9969 : AuxNs6656 D S.aux_sym_6643 S.δ0 (aux_sym_9590 S.aux_sym_6643 b) Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact h_step_6656
    · rw [List.mem_singleton.1 h, eq_of_valuation_lem_386]; exact h_step_43708
  have h_step_5914 : S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ aux_sym_9215 D S.aux_sym_6643 S.δ0 (aux_sym_9590 S.aux_sym_6643 b) := by
    have := hY.1; rw [← hmax] at this; exact this
  have h_step_40506 : aux_sym_6603 D S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b) ≤ S.aux_sym_6643 2 ^ 4 * Θ ^ 2 := by rw [← hz]; exact aux_sym_5944.1
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by have := S.small; simpa using this
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hθ := hN.2.2.1
  have h_step_235 := hN.2.2.2.1
  have h_step_14488 := hN.2.2.2.2.1
  set a := aux_sym_9590 S.aux_sym_6643 b with h_step_6211
  have ha : ∀ i, a i ≠ 0 := fun i => hb' _
  obtain ⟨-, -, hc3, -, -⟩ := h_step_9969 h_step_35558.symm
  have h13 : S.aux_sym_6643 (a 1) ≤ S.aux_sym_6643 (a 3) := by
    rw [← h_step_35558]; exact Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ 1)
  have h_step_27316 : S.aux_sym_6643 (a 2) = S.aux_sym_6643 (a 3) := by
    have hs : S.aux_sym_6643 (a 2 + a 3) < S.aux_sym_6643 (a 3) := by rw [h_step_3689, hbs, h3]; exact aux_sym_4595
    have he : a 2 = (a 2 + a 3) - a 3 := by ring
    conv_lhs => rw [he]
    exact Valuation.map_sub_eq_of_lt_right _ hs
  have h_step_481 : S.aux_sym_6643 (3 : F) = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]; exact Valuation.map_one_add_of_lt _ aux_sym_5848
  have h_step_27333 : S.aux_sym_6643 (7 : F) = 1 := by
    rw [show (7 : F) = 1 + 2 * 3 by norm_num]
    apply Valuation.map_one_add_of_lt
    rw [map_mul, h_step_481, mul_one]; exact aux_sym_5848
  have h_step_19795 : S.aux_sym_6643 c ≤ 1 := by
    rcases hc with h | h <;> rw [h]
    · simp
    · rw [map_div₀, map_one, h_step_27333, div_one]
  have he : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := hφ
  have hB := le_of_valuation_derivation_lem_144 D S.aux_sym_6643 (S.δ d) S.δ0 φ c a (ha 0) (ha 1) (ha 3) h_step_15702 he h_step_19795 ht
  set c' : F := if S.aux_sym_6643 (a 0) < S.aux_sym_6643 (a 1) then 1 / 7 else 1 with hc'
  have h_step_2007 : S.aux_sym_6643 c' ≤ 1 := by
    rw [hc']; split_ifs
    · rw [map_div₀, map_one, h_step_27333, div_one]
    · rw [map_one]
  have hQ : S.aux_sym_6643 (D (aux_sym_6470 D a) / lam D a) ≤ max (S.aux_sym_6643 (aux_sym_364 D a c')) (S.aux_sym_6643 (aux_sym_6470 D a)) := by
    have hq : D (aux_sym_6470 D a) / lam D a = aux_sym_364 D a c' - aux_sym_6470 D a - c' * aux_sym_6470 D a ^ 2 := by unfold aux_sym_364; ring
    rw [hq]
    apply Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_max_left _ _) (le_max_right _ _))
    rw [map_mul, map_pow, pow_two]
    calc S.aux_sym_6643 c' * (S.aux_sym_6643 (aux_sym_6470 D a) * S.aux_sym_6643 (aux_sym_6470 D a)) ≤ 1 * (S.aux_sym_6643 (aux_sym_6470 D a) * 1) :=
          mul_le_mul' h_step_2007 (mul_le_mul' le_rfl ht)
      _ = S.aux_sym_6643 (aux_sym_6470 D a) := by rw [one_mul, mul_one]
      _ ≤ _ := le_max_right _ _

  set c0 : F := if S.aux_sym_6643 (a 0) < S.aux_sym_6643 (a 1) then 1 / 7 else 0 with hc0
  have h_step_33132 : S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤
      S.aux_sym_6643 (a 0) * S.aux_sym_6643 (a 1) * S.aux_sym_6643 (aux_sym_3429 D S.δ0 a c0) ^ 4 / S.aux_sym_6643 (a 3) ^ 2 := by
    have := h_step_5914; unfold aux_sym_9215 at this; rw [h_step_35558, map_mul, map_mul, map_pow] at this; exact this
  have h_step_23715 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_15702
  have hwa : ∀ i, S.aux_sym_6643 (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (ha i)
  have h_step_24675 : aux_sym_3429 D S.δ0 a c0 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow (by norm_num), mul_zero, zero_div] at h_step_33132
    exact mul_ne_zero (pow_ne_zero _ h_step_23715) (pow_ne_zero _ hθ) (le_antisymm h_step_33132 zero_le)
  have hwy : S.aux_sym_6643 (aux_sym_3429 D S.δ0 a c0) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_24675
  have h_step_16288 := (aux_iff_lem_294 (by simp [h_step_23715, hθ]) (by simp [hwa, hwy])
    (aux_eq_zero_lem_426 (aux_eq_zero_lem_957 (S.aux_sym_4058 _) _) (aux_eq_zero_lem_957 h_step_235 _))
    (aux_eq_zero_lem_1356 (aux_eq_zero_lem_426 (aux_eq_zero_lem_426 (S.aux_sym_4058 _) (S.aux_sym_4058 _))
      (aux_eq_zero_lem_957 (S.aux_sym_4058 _) _)) (aux_eq_zero_lem_957 (S.aux_sym_4058 _) _))).1 h_step_33132
  rw [aux_eq_lem_982 (pow_ne_zero _ h_step_23715) (pow_ne_zero _ hθ), aux_eq_lem_7446 h_step_23715,
    aux_eq_lem_7446 hθ, aux_eq_lem_2075 (by simp [hwa, hwy]) (pow_ne_zero _ (hwa 3)),
    aux_eq_lem_982 (by simp [hwa]) (pow_ne_zero _ hwy), aux_eq_lem_982 (hwa 0) (hwa 1),
    aux_eq_lem_7446 hwy, aux_eq_lem_7446 (hwa 3)] at h_step_16288
  have aux_sym_4050 : aux_sym_6360 (S.aux_sym_6643 2) < 0 := by
    have := (aux_iff_lem_1420 h_step_23715 one_ne_zero (S.aux_sym_4058 _) aux_lem_10182).1 aux_sym_5848
    rwa [aux_sym_1385] at this
  have h_step_21041 : aux_sym_6360 Θ < 0 := aux_lt_lem_171 hθ h_step_235 h_step_14488
  have h_step_52969 : aux_sym_6360 (S.aux_sym_6643 (a 0)) ≤ aux_sym_6360 (S.aux_sym_6643 (a 1)) :=
    (aux_iff_lem_294 (hwa 0) (hwa 1) (S.aux_sym_4058 _) (S.aux_sym_4058 _)).1 aux_sym_3145
  have h_step_19371 : aux_sym_6360 (S.aux_sym_6643 (a 1)) ≤ aux_sym_6360 (S.aux_sym_6643 (a 3)) :=
    (aux_iff_lem_294 (hwa 1) (hwa 3) (S.aux_sym_4058 _) (S.aux_sym_4058 _)).1 h13
  have hK2 : S.aux_sym_6643 2 * S.aux_sym_6643 (aux_sym_364 D a c') < S.aux_sym_6643 (aux_sym_3429 D S.δ0 a c0) := by
    by_cases h_step_18726 : aux_sym_364 D a c' = 0
    · rw [h_step_18726, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwz : S.aux_sym_6643 (aux_sym_364 D a c') ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_18726
    have hZ' : S.aux_sym_6643 (a 0) * S.aux_sym_6643 (a 1) * S.aux_sym_6643 (a 3) * S.aux_sym_6643 (aux_sym_364 D a c') ^ 4 / S.aux_sym_6643 (a 3) ^ 3 ≤
        S.aux_sym_6643 2 ^ 4 * Θ ^ 2 := by
      have := h_step_40506; unfold aux_sym_6603 at this
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, h_step_27316] at this
      exact this
    have h_step_35543 := (aux_iff_lem_294 (by simp [hwa, hwz])
      (mul_ne_zero (pow_ne_zero _ h_step_23715) (pow_ne_zero _ hθ))
      (aux_eq_zero_lem_1356 (aux_eq_zero_lem_426 (aux_eq_zero_lem_426 (aux_eq_zero_lem_426 (S.aux_sym_4058 _)
        (S.aux_sym_4058 _)) (S.aux_sym_4058 _)) (aux_eq_zero_lem_957 (S.aux_sym_4058 _) _)) (aux_eq_zero_lem_957 (S.aux_sym_4058 _) _))
      (aux_eq_zero_lem_426 (aux_eq_zero_lem_957 (S.aux_sym_4058 _) _)
        (aux_eq_zero_lem_957 h_step_235 _))).1 hZ'
    rw [aux_eq_lem_2075 (by simp [hwa, hwz]) (pow_ne_zero _ (hwa 3)),
      aux_eq_lem_982 (by simp [hwa]) (pow_ne_zero _ hwz),
      aux_eq_lem_982 (by simp [hwa]) (hwa 3), aux_eq_lem_982 (hwa 0) (hwa 1),
      aux_eq_lem_7446 hwz, aux_eq_lem_7446 (hwa 3),
      aux_eq_lem_982 (pow_ne_zero _ h_step_23715) (pow_ne_zero _ hθ),
      aux_eq_lem_7446 h_step_23715, aux_eq_lem_7446 hθ] at h_step_35543
    rw [aux_iff_lem_1420 (mul_ne_zero h_step_23715 hwz) hwy (aux_eq_zero_lem_426 (S.aux_sym_4058 _) (S.aux_sym_4058 _))
      (S.aux_sym_4058 _), aux_eq_lem_982 h_step_23715 hwz]
    push_cast at h_step_16288 h_step_35543
    nlinarith
  have hK1 : S.aux_sym_6643 2 * S.aux_sym_6643 (aux_sym_6470 D a) < S.aux_sym_6643 (aux_sym_3429 D S.δ0 a c0) := by
    by_cases aux_sym_9449 : aux_sym_6470 D a = 0
    · rw [aux_sym_9449, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwt : S.aux_sym_6643 (aux_sym_6470 D a) ≠ 0 := (Valuation.ne_zero_iff _).2 aux_sym_9449
    have aux_sym_4786 : aux_sym_6360 (S.aux_sym_6643 (aux_sym_6470 D a)) ≤ 0 := by
      have := (aux_iff_lem_294 hwt one_ne_zero (S.aux_sym_4058 _) aux_lem_10182).1 ht
      rwa [aux_sym_1385] at this
    rw [map_mul, map_div₀, map_pow, map_div₀] at hc3
    have hL : aux_sym_6360 (S.aux_sym_6643 (a 0) / S.aux_sym_6643 (a 1) * S.aux_sym_6643 (aux_sym_6470 D a) ^ 7) =
        aux_sym_6360 (S.aux_sym_6643 (a 0)) - aux_sym_6360 (S.aux_sym_6643 (a 1)) + 7 * aux_sym_6360 (S.aux_sym_6643 (aux_sym_6470 D a)) := by
      rw [aux_eq_lem_982 (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt),
        aux_eq_lem_2075 (hwa 0) (hwa 1), aux_eq_lem_7446 hwt]
      push_cast; ring
    have h_step_31796 : aux_sym_9748 (S.aux_sym_6643 (a 0) / S.aux_sym_6643 (a 1) * S.aux_sym_6643 (aux_sym_6470 D a) ^ 7) = 0 :=
      aux_eq_zero_lem_426 (aux_eq_zero_lem_1356 (S.aux_sym_4058 _) (S.aux_sym_4058 _)) (aux_eq_zero_lem_957 (S.aux_sym_4058 _) _)
    have aux_sym_6924 : S.aux_sym_6643 (a 0) / S.aux_sym_6643 (a 1) * S.aux_sym_6643 (aux_sym_6470 D a) ^ 7 ≠ 0 :=
      mul_ne_zero (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt)
    have h_step_49023 : aux_sym_6360 (S.aux_sym_6643 (a 0)) - aux_sym_6360 (S.aux_sym_6643 (a 1)) + 7 * aux_sym_6360 (S.aux_sym_6643 (aux_sym_6470 D a)) ≤
        7 * aux_sym_6360 (S.aux_sym_6643 2) + 4 * aux_sym_6360 Θ - 3 * (aux_sym_6360 (S.aux_sym_6643 (a 1)) - aux_sym_6360 (S.aux_sym_6643 (a 3))) ∨
        aux_sym_6360 (S.aux_sym_6643 (a 0)) - aux_sym_6360 (S.aux_sym_6643 (a 1)) + 7 * aux_sym_6360 (S.aux_sym_6643 (aux_sym_6470 D a)) ≤ 7 * aux_sym_6360 Θ := by
      rcases le_max_iff.1 hc3 with h | h
      · left
        have hx : S.aux_sym_6643 (a 1) / S.aux_sym_6643 (a 3) ≠ 0 := div_ne_zero (hwa 1) (hwa 3)
        have hr : S.aux_sym_6643 2 ^ 7 * Θ ^ 4 / (S.aux_sym_6643 (a 1) / S.aux_sym_6643 (a 3)) ^ 3 ≠ 0 :=
          div_ne_zero (mul_ne_zero (pow_ne_zero _ h_step_23715) (pow_ne_zero _ hθ)) (pow_ne_zero _ hx)
        have hg := (aux_iff_lem_294 aux_sym_6924 hr h_step_31796 (aux_eq_zero_lem_1356 (aux_eq_zero_lem_426
          (aux_eq_zero_lem_957 (S.aux_sym_4058 _) _) (aux_eq_zero_lem_957 h_step_235 _))
          (aux_eq_zero_lem_957 (aux_eq_zero_lem_1356 (S.aux_sym_4058 _) (S.aux_sym_4058 _)) _))).1 h
        rw [hL, aux_eq_lem_2075 (mul_ne_zero (pow_ne_zero _ h_step_23715) (pow_ne_zero _ hθ))
          (pow_ne_zero _ hx), aux_eq_lem_982 (pow_ne_zero _ h_step_23715) (pow_ne_zero _ hθ),
          aux_eq_lem_7446 h_step_23715, aux_eq_lem_7446 hθ, aux_eq_lem_7446 hx,
          aux_eq_lem_2075 (hwa 1) (hwa 3)] at hg
        push_cast at hg
        linarith
      · right
        have hg := (aux_iff_lem_294 aux_sym_6924 (pow_ne_zero _ hθ) h_step_31796 (aux_eq_zero_lem_957 h_step_235 _)).1 h
        rw [hL, aux_eq_lem_7446 hθ] at hg
        push_cast at hg
        linarith
    rw [aux_iff_lem_1420 (mul_ne_zero h_step_23715 hwt) hwy (aux_eq_zero_lem_426 (S.aux_sym_4058 _) (S.aux_sym_4058 _))
      (S.aux_sym_4058 _), aux_eq_lem_982 h_step_23715 hwt]
    push_cast at h_step_16288
    rcases h_step_49023 with h | h <;> nlinarith
  have hlt : ∀ x, x ≤ max (S.aux_sym_6643 (aux_sym_364 D a c')) (S.aux_sym_6643 (aux_sym_6470 D a)) →
      S.aux_sym_6643 2 * x < S.aux_sym_6643 (aux_sym_3429 D S.δ0 a c0) := fun x hx => by
    rcases le_max_iff.1 hx with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK2
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK1
  have hdiff := lt_of_le_of_lt hB (hlt _ (max_le (le_max_right _ _) hQ))
  exact aux_lt_lem_586 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 aux_sym_8036)) hwy
    (by rw [S.aux_sym_4058, S.aux_sym_4058]) hdiff

theorem ne_zero_of_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) {b : Fin 4 → F} (hb : b ∈ [u, aux_sym_648 u]) :
    ∀ j, b j ≠ 0 := by
  rcases List.mem_cons.1 hb with h | h
  · rw [h]; exact hu.ne
  · rw [List.mem_singleton.1 h]
    intro j
    fin_cases j <;> simp [aux_sym_648, hu.ne]

theorem lt_of_derivation_lem_104 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hY : auxDef_10785 u S Θ) (hM : ¬ AuxNs3684 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, aux_sym_648 u]) (hmax : aux_sym_7712 D S.aux_sym_6643 S.δ0 b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u) (d : S.Dir)
        (h3 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 u) (hz : aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b))
    (hs : aux_sym_9590 (S.w d) b = aux_sym_9590 S.aux_sym_6643 b)
        (hc : (S.w d (aux_sym_9590 S.aux_sym_6643 b 0) < S.w d (aux_sym_9590 S.aux_sym_6643 b 1) ↔ S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b
        1)))
    (ht : S.aux_sym_6643 (aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b)) ≤ 1) :
    S.w d (aux_sym_9590 (S.w d) b 0 * aux_sym_9590 (S.w d) b 1 * aux_sym_3429 D (S.δ d) (aux_sym_9590 (S.w d) b)
      (if S.w d (aux_sym_9590 (S.w d) b 0) < S.w d (aux_sym_9590 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (aux_sym_9590 S.aux_sym_6643 b 0 * aux_sym_9590 S.aux_sym_6643 b 1 * aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b)
      (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then 1 / 7 else 0) ^ 4) := by
  have hB : ∀ j, aux_sym_9590 S.aux_sym_6643 b j ≠ 0 := fun j => by unfold aux_sym_9590; exact ne_zero_of_derivation_lem_2 hu hb _
  rw [hs]
  have hif : (if S.w d (aux_sym_9590 S.aux_sym_6643 b 0) < S.w d (aux_sym_9590 S.aux_sym_6643 b 1) then (1 / 7 : F) else 0) =
      (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then (1 / 7 : F) else 0) := by
    exact if_congr hc rfl rfl
  rw [hif]
  have hc' : (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then (1 / 7 : F) else 0) = 0 ∨
      (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then (1 / 7 : F) else 0) = 1 / 7 := by
    split_ifs <;> simp
  by_cases h_step_10306 : aux_sym_3429 D (S.δ d) (aux_sym_9590 S.aux_sym_6643 b)
      (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then (1 / 7 : F) else 0) =
      aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then (1 / 7 : F) else 0)
  · rw [h_step_10306]
  have hD := lt_of_derivation_lem_109 hu S hN aux_sym_5944 hY hM hb hmax d h3 hz ht _ hc' h_step_10306
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_step_33655 : aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b)
      (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then (1 / 7 : F) else 0) ≠ 0 := by
    intro h0
    have h1 := hY.1
    rw [← hmax] at h1
    unfold aux_sym_7712 aux_sym_9215 at h1
    rw [h0] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, map_zero,
      zero_div] at h1
    have h2 : S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 h_step_15702)) (pow_ne_zero _ hN.2.2.1)
    exact h2 (le_antisymm h1 zero_le)
  exact eq_of_derivation_lem_770 S d _ _ _ (mul_ne_zero (hB 0) (hB 1)) h_step_33655 hD

theorem aux_eq_lem_5784 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold aux_sym_6360
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem aux_eq_lem_13574 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero => simp [aux_sym_1385]
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_5784 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem aux_eq_lem_1487 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a / b) = aux_sym_6360 a - aux_sym_6360 b := by
  have h := aux_eq_lem_5784 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem aux_le_lem_9183 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  by_contra h'
  exact absurd h (not_le.2 (aux_lt_lem_1332 ha (not_le.1 h')))

theorem ne_zero_of_valuation_lem_11 {F : Type} [Field F] (w : Valuation F Γ) {u b : Fin 4 → F}
    (hu : ∀ i, u i ≠ 0) (hb : b ∈ [u, aux_sym_648 u]) (i : Fin 4) : aux_sym_9590 w b i ≠ 0 := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [aux_sym_648, hu]
  unfold aux_sym_9590
  simp only [Function.comp_apply]
  exact hb' _

theorem le_of_valuation_lem_225 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (aux_sym_9590 w b 0) ≤ w (aux_sym_9590 w b 1) := by
  unfold aux_sym_9590
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    simp [h1, h3, Equiv.swap_apply_def]
  all_goals first | exact le_of_lt h1 | exact not_lt.1 h1

theorem eq_of_valuation_lem_249 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) : w 7 = 1 := by
  have h3 : w 3 = 1 := by
    have h : (3 : F) = 1 + 2 := by norm_num
    rw [h]; exact Valuation.map_one_add_of_lt w h2
  have aux_sym_10106 : w 6 < 1 := by
    have h : (6 : F) = 2 * 3 := by norm_num
    rw [h, map_mul, h3, mul_one]; exact h2
  have h : (7 : F) = 1 + 6 := by norm_num
  rw [h]; exact Valuation.map_one_add_of_lt w aux_sym_10106


theorem lt_of_derivation_lem_88 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hY : auxDef_10785 u S Θ) (hM : ¬ AuxNs3684 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, aux_sym_648 u]) (hmax : aux_sym_7712 D S.aux_sym_6643 S.δ0 b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u) (d : S.Dir)
        (h3 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 u) (hz : aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b))
    (hs : aux_sym_9590 (S.w d) b = aux_sym_9590 S.aux_sym_6643 b)
        (hc : ¬ (S.w d (aux_sym_9590 S.aux_sym_6643 b 0) < S.w d (aux_sym_9590 S.aux_sym_6643 b 1) ↔ S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643
        b 1))) :
    S.w d (aux_sym_9590 (S.w d) b 0 * aux_sym_9590 (S.w d) b 1 * aux_sym_3429 D (S.δ d) (aux_sym_9590 (S.w d) b)
      (if S.w d (aux_sym_9590 (S.w d) b 0) < S.w d (aux_sym_9590 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (aux_sym_9590 S.aux_sym_6643 b 0 * aux_sym_9590 S.aux_sym_6643 b 1 * aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b)
      (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then 1 / 7 else 0) ^ 4) := by
  have aux_sym_8036 : ∀ i, aux_sym_9590 S.aux_sym_6643 b i ≠ 0 := ne_zero_of_valuation_lem_11 S.aux_sym_6643 hu.ne hb
  have aux_sym_6589 : ∀ i, S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (aux_sym_8036 i)
  have h_step_35814 := le_of_valuation_lem_225 S.aux_sym_6643 b
  have h_step_2177 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) = S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) := by
    by_contra h
    have hlt := lt_of_le_of_ne h_step_35814 h
    have h_step_21330 : S.w d (aux_sym_9590 S.aux_sym_6643 b 0) < S.w d (aux_sym_9590 S.aux_sym_6643 b 1) := by
      apply aux_lt_lem_1332 ((Valuation.ne_zero_iff _).2 (aux_sym_8036 1))
      rw [S.size, S.size]
      exact aux_lt_lem_586 (aux_sym_6589 0) (aux_sym_6589 1) (by rw [S.aux_sym_4058, S.aux_sym_4058]) hlt
    exact hc ⟨fun _ => hlt, fun _ => h_step_21330⟩
  have aux_sym_1930 : ¬ S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) := by rw [h_step_2177]; exact lt_irrefl _
  have h_step_21330 : S.w d (aux_sym_9590 S.aux_sym_6643 b 0) < S.w d (aux_sym_9590 S.aux_sym_6643 b 1) := by
    by_contra h
    exact hc ⟨fun h' => absurd h' h, fun h' => absurd h' aux_sym_1930⟩
  rw [hs, ite_eq_left h_step_21330, ite_eq_right aux_sym_1930]
  have hnA : aux_sym_4 S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b) = aux_sym_4 S.aux_sym_6643 u := eq_of_valuation_lem_234 S.aux_sym_6643 u b hb
  have h_step_38136 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b) := by rw [hnA]; exact h3
  have h_step_9969 : AuxNs6656 D S.aux_sym_6643 S.δ0 (aux_sym_9590 S.aux_sym_6643 b) Θ := by
    have h_step_17529 := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact h_step_17529.2.2.1
    · rw [List.mem_singleton.1 h, eq_of_valuation_lem_386]; exact h_step_17529.2.2.2
  obtain ⟨hc1, -, hc3, h_step_8279, -⟩ := h_step_9969 h_step_38136
  have aux_sym_5826 : S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤
      S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0 * aux_sym_9590 S.aux_sym_6643 b 1 * aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0 ^ 4) /
        aux_sym_4 S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b) ^ 2 := by
    have h := hY.1
    rw [← hmax] at h
    unfold aux_sym_7712 aux_sym_9215 at h
    rwa [ite_eq_right aux_sym_1930] at h
  have h2 : S.aux_sym_6643 2 < 1 := by
    have h := S.small
    simpa using h
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_step_41701 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_15702
  have hΘ : Θ ≠ 0 := hN.2.2.1
  have h7 : S.aux_sym_6643 7 = 1 := eq_of_valuation_lem_249 S.aux_sym_6643 h2
  have h_step_33655 : aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0 ≠ 0 := by
    intro h0
    have h_step_51736 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0 * aux_sym_9590 S.aux_sym_6643 b 1 * aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0 ^ 4) /
        aux_sym_4 S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b) ^ 2 = 0 := by
      rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div]
    rw [h_step_51736] at aux_sym_5826
    exact mul_ne_zero (pow_ne_zero _ h_step_41701) (pow_ne_zero _ hΘ) (le_antisymm aux_sym_5826 zero_le)
  have h_step_15657 : S.aux_sym_6643 (aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_33655
  have hr1 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0 / aux_sym_9590 S.aux_sym_6643 b 1) = 1 := by rw [map_div₀, h_step_2177, div_self (aux_sym_6589 1)]
  have hx0 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1 / aux_sym_9590 S.aux_sym_6643 b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
  have h_step_41491 : aux_sym_6360 (S.aux_sym_6643 2) < 0 := by
    have h := aux_lt_lem_586 h_step_41701 one_ne_zero (by rw [S.aux_sym_4058, aux_lem_10182]) h2
    rwa [aux_sym_1385] at h
  have h_step_4653 : aux_sym_6360 Θ < 0 := aux_lt_lem_171 hΘ hN.2.2.2.1 hN.2.2.2.2.1
  have h_step_9498 : aux_sym_6360 Θ ≤ aux_sym_6360 (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1 / aux_sym_9590 S.aux_sym_6643 b 3)) := aux_le_lem_9183 hΘ hc1
  have aux_sym_2152 : aux_sym_6360 (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1 / aux_sym_9590 S.aux_sym_6643 b 3)) =
      aux_sym_6360 (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1)) - aux_sym_6360 (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3)) := by
    rw [map_div₀, aux_eq_lem_1487 (aux_sym_6589 1) (aux_sym_6589 3)]
  have aux_sym_5844 : aux_sym_6360 (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1)) ≤ aux_sym_6360 (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3)) := by
    apply aux_le_lem_9183 (aux_sym_6589 1)
    rw [h_step_38136]
    exact Finset.le_sup (f := fun i => S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b i)) (Finset.mem_univ 1)
  have h_step_30380 : aux_sym_6360 (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0)) = aux_sym_6360 (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1)) := by rw [h_step_2177]
  have AuxStruct291 : 4 * aux_sym_6360 (S.aux_sym_6643 2) + 2 * aux_sym_6360 Θ ≤ aux_sym_6360 (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0)) + aux_sym_6360 (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1)) +
      4 * aux_sym_6360 (S.aux_sym_6643 (aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0)) - 2 * aux_sym_6360 (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3)) := by
    rw [← h_step_38136, map_mul, map_mul, map_pow] at aux_sym_5826
    have L := aux_le_lem_9183 (mul_ne_zero (pow_ne_zero 4 h_step_41701) (pow_ne_zero 2 hΘ)) aux_sym_5826
    rw [aux_eq_lem_5784 (pow_ne_zero 4 h_step_41701) (pow_ne_zero 2 hΘ), aux_eq_lem_13574 h_step_41701,
      aux_eq_lem_13574 hΘ, aux_eq_lem_1487 (mul_ne_zero (mul_ne_zero (aux_sym_6589 0) (aux_sym_6589 1))
      (pow_ne_zero 4 h_step_15657)) (pow_ne_zero 2 (aux_sym_6589 3)), aux_eq_lem_5784 (mul_ne_zero (aux_sym_6589 0) (aux_sym_6589 1))
      (pow_ne_zero 4 h_step_15657), aux_eq_lem_5784 (aux_sym_6589 0) (aux_sym_6589 1), aux_eq_lem_13574 h_step_15657,
      aux_eq_lem_13574 (aux_sym_6589 3)] at L
    push_cast at L
    linarith
  rw [map_mul, hr1, one_mul, map_pow] at hc3
  rw [map_mul, map_pow, hr1, one_pow, one_mul, map_pow] at h_step_8279
  have Lt : aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b) ≠ 0 →
      2 * aux_sym_6360 (S.aux_sym_6643 (aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b))) + aux_sym_6360 (S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1 / aux_sym_9590 S.aux_sym_6643 b 3)) < aux_sym_6360 Θ ∧
      aux_sym_6360 (S.aux_sym_6643 (aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b))) < 0 := by
    intro hT
    have hT' : S.aux_sym_6643 (aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    rcases le_max_iff.1 hc3 with h | h
    · have L := aux_le_lem_9183 (pow_ne_zero 7 hT') h
      rw [aux_eq_lem_13574 hT', aux_eq_lem_1487 (mul_ne_zero (pow_ne_zero _ h_step_41701)
        (pow_ne_zero _ hΘ)) (pow_ne_zero _ hx0), aux_eq_lem_5784 (pow_ne_zero _ h_step_41701)
        (pow_ne_zero _ hΘ), aux_eq_lem_13574 h_step_41701, aux_eq_lem_13574 hΘ,
        aux_eq_lem_13574 hx0] at L
      push_cast at L
      constructor <;> linarith
    · have L := aux_le_lem_9183 (pow_ne_zero 7 hT') h
      rw [aux_eq_lem_13574 hT', aux_eq_lem_13574 hΘ] at L
      push_cast at L
      constructor <;> linarith
  have ht : S.aux_sym_6643 (aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b)) ≤ 1 := by
    by_cases hT : aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b) = 0
    · rw [hT, map_zero]; exact zero_le
    apply le_of_lt
    apply aux_lt_lem_1332 one_ne_zero
    rw [aux_sym_1385]
    exact (Lt hT).2
  have hX2 : S.aux_sym_6643 (aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) (1 / 7) - aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0) <
      S.aux_sym_6643 (aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0) := by
    have he : aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) (1 / 7) - aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0 =
        2 / 7 * (aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b) * aux_sym_8124 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b)) := by
      unfold aux_sym_3429; ring
    rw [he]
    by_cases hT : aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b) = 0
    · rw [hT, zero_mul, mul_zero, map_zero]; exact zero_lt_iff.2 h_step_15657
    by_cases aux_sym_5952 : aux_sym_8124 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) = 0
    · rw [aux_sym_5952, mul_zero, mul_zero, map_zero]; exact zero_lt_iff.2 h_step_15657
    have hT' : S.aux_sym_6643 (aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    have hJ' : S.aux_sym_6643 (aux_sym_8124 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b)) ≠ 0 := (Valuation.ne_zero_iff _).2 aux_sym_5952
    have h_step_21805 : aux_sym_6360 (S.aux_sym_6643 (aux_sym_8124 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b))) ≤ 0 := by
      rcases le_max_iff.1 h_step_8279 with h | h
      · have L := aux_le_lem_9183 (pow_ne_zero 14 hJ') h
        rw [aux_eq_lem_13574 hJ', aux_eq_lem_13574 h_step_41701] at L
        push_cast at L
        linarith
      · have L := aux_le_lem_9183 (pow_ne_zero 14 hJ') h
        rw [aux_eq_lem_13574 hJ', aux_sym_1385] at L
        push_cast at L
        linarith
    have h_step_32773 := (Lt hT).1
    apply aux_lt_lem_1332 h_step_15657
    rw [map_mul, map_div₀, h7, div_one, map_mul, aux_eq_lem_5784 h_step_41701 (mul_ne_zero hT' hJ'),
      aux_eq_lem_5784 hT' hJ']
    linarith
  have hD := fun h_step_10306 => lt_of_derivation_lem_109 hu S hN aux_sym_5944 hY hM hb hmax d h3 hz ht (1 / 7) (Or.inr rfl) h_step_10306
  rw [ite_eq_right aux_sym_1930] at hD
  have hX1 : S.aux_sym_6643 (aux_sym_3429 D (S.δ d) (aux_sym_9590 S.aux_sym_6643 b) (1 / 7) - aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) (1 / 7)) <
      S.aux_sym_6643 (aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0) := by
    by_cases h_step_10306 : aux_sym_3429 D (S.δ d) (aux_sym_9590 S.aux_sym_6643 b) (1 / 7) = aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) (1 / 7)
    · rw [h_step_10306, sub_self, map_zero]; exact zero_lt_iff.2 h_step_15657
    · exact aux_lt_lem_1332 h_step_15657 (hD h_step_10306)
  by_cases h_step_16517 : aux_sym_3429 D (S.δ d) (aux_sym_9590 S.aux_sym_6643 b) (1 / 7) - aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0 = 0
  · rw [sub_eq_zero.1 h_step_16517]
  have hsum : aux_sym_3429 D (S.δ d) (aux_sym_9590 S.aux_sym_6643 b) (1 / 7) - aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0 =
      (aux_sym_3429 D (S.δ d) (aux_sym_9590 S.aux_sym_6643 b) (1 / 7) - aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) (1 / 7)) +
      (aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) (1 / 7) - aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0) := by ring
  have hlt : S.aux_sym_6643 (aux_sym_3429 D (S.δ d) (aux_sym_9590 S.aux_sym_6643 b) (1 / 7) - aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0) <
      S.aux_sym_6643 (aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0) := by
    rw [hsum]
    exact Valuation.map_add_lt _ hX1 hX2
  exact eq_of_derivation_lem_770 S d _ _ _ (mul_ne_zero (aux_sym_8036 0) (aux_sym_8036 1)) h_step_33655
    (aux_lt_lem_586 ((Valuation.ne_zero_iff _).2 h_step_16517) h_step_15657 (by rw [S.aux_sym_4058, S.aux_sym_4058]) hlt)

theorem aux_eq_lem_14116 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold aux_sym_6360
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem aux_eq_lem_12192 {a : Γ} (ha : a ≠ 0) : aux_sym_6360 a⁻¹ = -aux_sym_6360 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold aux_sym_6360
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem aux_eq_lem_2484 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a / b) = aux_sym_6360 a - aux_sym_6360 b := by
  rw [div_eq_mul_inv, aux_eq_lem_14116 ha (inv_ne_zero hb), aux_eq_lem_12192 hb, sub_eq_add_neg]

theorem aux_eq_lem_14560 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero => simp [aux_sym_1385]
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_14116 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem aux_le_lem_1488 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  have hb : b ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 ha) h).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold aux_sym_6360
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem eq_of_derivation_lem_732 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hl : lam D a ≠ 0)
    (ht : 1 + aux_sym_6470 D a ≠ 0) :
    lam D (a ∘ swap (0 : Fin 4) 1) = lam D a * (1 + aux_sym_6470 D a) ∧
    aux_sym_6470 D (a ∘ swap (0 : Fin 4) 1) = -aux_sym_6470 D a / (1 + aux_sym_6470 D a) ∧
    D (aux_sym_6470 D (a ∘ swap (0 : Fin 4) 1)) = -D (aux_sym_6470 D a) / (1 + aux_sym_6470 D a) ^ 2 := by
  have h_step_39816 : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by
    simp only [lam, aux_sym_165]; field_simp
  have h_step_5815 : D (a 0 / a 1) = aux_sym_6470 D a * lam D a * (a 0 / a 1) := by
    simp only [aux_sym_6470, aux_sym_165]; field_simp
  have e1 : (a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3 = a 0 / a 1 * (a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have e0 : (a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by
    simp
  have hl' : lam D (a ∘ swap (0 : Fin 4) 1) = lam D a * (1 + aux_sym_6470 D a) := by
    rw [show lam D (a ∘ swap (0 : Fin 4) 1) = D ((a ∘ swap (0 : Fin 4) 1) 1 /
      (a ∘ swap (0 : Fin 4) 1) 3) / ((a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3)
      from rfl, e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_step_39816, h_step_5815]
    field_simp
  have ht' : aux_sym_6470 D (a ∘ swap (0 : Fin 4) 1) = -aux_sym_6470 D a / (1 + aux_sym_6470 D a) := by
    rw [show aux_sym_6470 D (a ∘ swap (0 : Fin 4) 1) = D ((a ∘ swap (0 : Fin 4) 1) 0 /
      (a ∘ swap (0 : Fin 4) 1) 1) / ((a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1) /
      lam D (a ∘ swap (0 : Fin 4) 1) from rfl, e0, hl', Derivation.leibniz_inv, smul_eq_mul, h_step_5815]
    field_simp
  refine ⟨hl', ht', ?_⟩
  rw [ht', neg_div, map_neg, Derivation.leibniz_div, map_add, Derivation.map_one_eq_zero,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem le_of_valuation_derivation_lem_296 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hε : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (h0 : c 0 ≠ 0)
    (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) (hl : lam D c ≠ 0) (h2 : (2 : F) ≠ 0) (k : F) (hk : w k ≤ 1)
    (ht : w (aux_sym_6470 D c) ≤ 1) :
    w (aux_sym_3429 D δ' c k - aux_sym_3429 D δ c k) ≤ w 2 * max (w (aux_sym_6470 D c)) (w (D (aux_sym_6470 D c) / lam D c)) := by
  obtain ⟨e, he, hb⟩ : ∃ e : F → F, (∀ y, δ' y = δ y + φ * D y + e y) ∧
      ∀ y, w (e y) ≤ w 2 * w y :=
    ⟨fun y => δ' y - δ y - φ * D y, fun y => by ring, hε⟩
  have h_step_39816 : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    simp only [lam, aux_sym_165]; field_simp
  have h_step_5815 : D (c 0 / c 1) = aux_sym_6470 D c * lam D c * (c 0 / c 1) := by
    simp only [aux_sym_6470, aux_sym_165]; field_simp
  have hg : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : aux_sym_3429 D δ' c k - aux_sym_3429 D δ c k = e (aux_sym_6470 D c) - e (c 1 / c 3) / (c 1 / c 3) *
      (D (aux_sym_6470 D c) / lam D c) + k * aux_sym_6470 D c * (e (c 0 / c 1) / (c 0 / c 1) -
      e (c 1 / c 3) / (c 1 / c 3) * aux_sym_6470 D c) := by
    simp only [aux_sym_3429, aux_sym_8124, aux_sym_4775, symbol, he, h_step_39816, h_step_5815]
    field_simp
    ring
  rw [key]
  have aux_sym_10597 : w (e (c 1 / c 3) / (c 1 / c 3)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh))]; exact hb _
  have aux_sym_8675 : w (e (c 0 / c 1) / (c 0 / c 1)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg))]; exact hb _
  have hT : w 2 * w (aux_sym_6470 D c) ≤ w 2 * max (w (aux_sym_6470 D c)) (w (D (aux_sym_6470 D c) / lam D c)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact (hb _).trans hT
    · rw [map_mul]; exact mul_le_mul' aux_sym_10597 (le_max_right _ _)
  · rw [map_mul, map_mul]
    have hs : w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3) * aux_sym_6470 D c) ≤ w 2 :=
      Valuation.map_sub_le _ aux_sym_8675 (by
        rw [map_mul]; exact (mul_le_mul' aux_sym_10597 ht).trans (le_of_eq (mul_one _)))
    calc w k * w (aux_sym_6470 D c) * w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3) * aux_sym_6470 D c)
        ≤ 1 * w (aux_sym_6470 D c) * w 2 := mul_le_mul' (mul_le_mul' hk le_rfl) hs
      _ = w 2 * w (aux_sym_6470 D c) := by rw [one_mul, mul_comm]
      _ ≤ _ := hT

theorem le_of_valuation_derivation_lem_321 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (a : Fin 4 → F) (h0 : a 0 ≠ 0)
    (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hl : lam D a ≠ 0) (h2 : (2 : F) ≠ 0) (aux_sym_5848 : w 2 < 1)
    (h_step_2001 : w 7 = 1) (hT : w (aux_sym_6470 D a) < 1) (aux_sym_5952 : w (aux_sym_8124 D δ a) ≤ 1) :
    w (aux_sym_3429 D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) + aux_sym_3429 D δ a 0) ≤
      max (w (aux_sym_3429 D δ a 0) * w (aux_sym_6470 D a)) (w 2 * max (w (aux_sym_6470 D a)) (w (D (aux_sym_6470 D a) / lam D a))) := by
  have hX1 : w (1 + aux_sym_6470 D a) = 1 := Valuation.map_one_add_of_lt _ hT
  have h_step_54353 : 1 + aux_sym_6470 D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := eq_of_derivation_lem_732 D a h0 h1 h3 hl h_step_54353
  have h7 : (7 : F) ≠ 0 := by intro h; rw [h, map_zero] at h_step_2001; exact zero_ne_one h_step_2001
  have hg : a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have h_step_39816 : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by simp only [lam, aux_sym_165]; field_simp
  have h_step_5815 : D (a 0 / a 1) = aux_sym_6470 D a * lam D a * (a 0 / a 1) := by
    simp only [aux_sym_6470, aux_sym_165]; field_simp
  have aux_sym_1264 := hδ.add
  have hmul := hδ.mul
  simp only [Nat.cast_ofNat] at aux_sym_1264 hmul
  have aux_sym_6035 : δ 0 = 0 := by
    have h' := aux_sym_1264 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hδ1 : w (δ 1) ≤ w 2 := by
    have h' := hmul 1 1
    simp only [mul_one, one_mul, map_one] at h'
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h'
  obtain ⟨e1, he1, hb1⟩ : ∃ e1, δ (-aux_sym_6470 D a / (1 + aux_sym_6470 D a)) =
      e1 - δ (aux_sym_6470 D a) / (1 + aux_sym_6470 D a) ^ 2 ∧ w e1 ≤ w 2 * w (aux_sym_6470 D a) := by
    have hwy : w (-aux_sym_6470 D a / (1 + aux_sym_6470 D a)) = w (aux_sym_6470 D a) := by
      rw [map_div₀, Valuation.map_neg, hX1, div_one]
    have h_step_44705 : -aux_sym_6470 D a / (1 + aux_sym_6470 D a) * (1 + aux_sym_6470 D a) = -aux_sym_6470 D a := by field_simp
    have m1 := hmul (-aux_sym_6470 D a / (1 + aux_sym_6470 D a)) (1 + aux_sym_6470 D a)
    have a1 := aux_sym_1264 (aux_sym_6470 D a) (-aux_sym_6470 D a)
    have a2 := aux_sym_1264 1 (aux_sym_6470 D a)
    rw [h_step_44705, hwy, hX1, mul_one] at m1
    rw [add_neg_cancel, aux_sym_6035, Valuation.map_neg, max_self] at a1
    rw [map_one, max_eq_left hT.le, mul_one] at a2
    refine ⟨δ (-aux_sym_6470 D a / (1 + aux_sym_6470 D a)) + δ (aux_sym_6470 D a) / (1 + aux_sym_6470 D a) ^ 2, by ring, ?_⟩
    generalize δ (-aux_sym_6470 D a / (1 + aux_sym_6470 D a)) = aux_sym_8322 at m1 ⊢
    generalize δ (-aux_sym_6470 D a) = aux_sym_3558 at m1 a1 ⊢
    generalize δ (1 + aux_sym_6470 D a) = h_step_29232 at m1 a2 ⊢
    generalize δ (aux_sym_6470 D a) = dX at a1 a2 ⊢
    generalize δ 1 = d1 at a2 hδ1 ⊢
    have key : aux_sym_8322 + dX / (1 + aux_sym_6470 D a) ^ 2 = -((0 - dX - aux_sym_3558) + -aux_sym_6470 D a / (1 + aux_sym_6470 D a) * d1 +
        -aux_sym_6470 D a / (1 + aux_sym_6470 D a) * (h_step_29232 - d1 - dX) + (aux_sym_3558 - -aux_sym_6470 D a / (1 + aux_sym_6470 D a) * h_step_29232 -
        (1 + aux_sym_6470 D a) * aux_sym_8322)) / (1 + aux_sym_6470 D a) := by
      field_simp; ring
    rw [key, map_div₀, hX1, div_one, Valuation.map_neg]
    have hB : w 2 * w (aux_sym_6470 D a) = w (aux_sym_6470 D a) * w 2 := mul_comm _ _
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact a1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl hδ1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl a2
    · exact m1
  obtain ⟨e2, aux_sym_5187, hb2⟩ : ∃ e2, δ (a 0 / a 1 * (a 1 / a 3)) = (e2 + δ (a 0 / a 1) / (a 0 / a 1) +
      δ (a 1 / a 3) / (a 1 / a 3)) * (a 0 / a 1 * (a 1 / a 3)) ∧ w e2 ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 1 / a 3)
    refine ⟨(δ (a 0 / a 1 * (a 1 / a 3)) - a 0 / a 1 * δ (a 1 / a 3) -
      a 1 / a 3 * δ (a 0 / a 1)) / (a 0 / a 1 * (a 1 / a 3)), by field_simp; ring, ?_⟩
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh))),
      map_mul, mul_comm (w 2)]
    exact m.trans (le_of_eq (mul_comm _ _))
  obtain ⟨aux_sym_7858, h_step_9279, h_step_52102⟩ : ∃ aux_sym_7858, δ (a 0 / a 1)⁻¹ = (aux_sym_7858 - δ (a 0 / a 1) / (a 0 / a 1)) *
      (a 0 / a 1)⁻¹ ∧ w aux_sym_7858 ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 0 / a 1)⁻¹
    rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hg),
      mul_one] at m
    refine ⟨δ 1 - (δ 1 - a 0 / a 1 * δ (a 0 / a 1)⁻¹ - (a 0 / a 1)⁻¹ * δ (a 0 / a 1)),
      by field_simp; ring, ?_⟩
    exact Valuation.map_sub_le _ hδ1 m
  have h_step_44587 : (a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3 =
      a 0 / a 1 * (a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have h_step_13168 : (a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by simp
  have hyc : aux_sym_3429 D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) = δ (aux_sym_6470 D (a ∘ swap (0 : Fin 4) 1)) -
      δ (a 0 / a 1 * (a 1 / a 3)) / (a 0 / a 1 * (a 1 / a 3)) * D (aux_sym_6470 D (a ∘ swap (0 : Fin 4) 1)) /
      lam D (a ∘ swap (0 : Fin 4) 1) + 1 / 7 * aux_sym_6470 D (a ∘ swap (0 : Fin 4) 1) * 2 *
      (symbol D δ (a 0 / a 1)⁻¹ (a 0 / a 1 * (a 1 / a 3)) / 2 /
        lam D (a ∘ swap (0 : Fin 4) 1)) := by
    simp only [aux_sym_3429, aux_sym_8124, aux_sym_4775]; rw [h_step_44587, h_step_13168]
  have key : aux_sym_3429 D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) + aux_sym_3429 D δ a 0 =
      aux_sym_3429 D δ a 0 * (aux_sym_6470 D a * (2 + aux_sym_6470 D a) / (1 + aux_sym_6470 D a) ^ 2) +
      2 * aux_sym_8124 D δ a * (D (aux_sym_6470 D a) / lam D a / (1 + aux_sym_6470 D a) + aux_sym_6470 D a / 7) / (1 + aux_sym_6470 D a) ^ 2 +
      (e1 + e2 * (D (aux_sym_6470 D a) / lam D a) / (1 + aux_sym_6470 D a) ^ 3 +
        1 / 7 * (-aux_sym_6470 D a / (1 + aux_sym_6470 D a)) * (aux_sym_7858 + e2 * aux_sym_6470 D a / (1 + aux_sym_6470 D a))) := by
    rw [hyc]
    simp only [symbol]
    rw [hD', ht', hl', he1, aux_sym_5187, h_step_9279, Derivation.leibniz, Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    rw [h_step_39816, h_step_5815]
    simp only [aux_sym_3429, aux_sym_8124, aux_sym_4775, symbol, h_step_39816, h_step_5815]
    field_simp
    ring
  rw [key]
  have hw1 : ∀ n : ℕ, w ((1 + aux_sym_6470 D a) ^ n) = 1 := fun n => by rw [map_pow, hX1, one_pow]
  have hB : w 2 * w (aux_sym_6470 D a) ≤ w 2 * max (w (aux_sym_6470 D a)) (w (D (aux_sym_6470 D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  have h_step_50631 : w 2 * w (D (aux_sym_6470 D a) / lam D a) ≤
      w 2 * max (w (aux_sym_6470 D a)) (w (D (aux_sym_6470 D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have h_step_16774 : w (1 / 7 : F) = 1 := by rw [map_div₀, map_one, h_step_2001, div_one]
  have h_step_37235 : w (-aux_sym_6470 D a / (1 + aux_sym_6470 D a)) = w (aux_sym_6470 D a) := by
    rw [map_div₀, Valuation.map_neg, hX1, div_one]
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · apply le_max_of_le_left
    rw [map_mul, map_div₀, map_mul, hw1, div_one]
    exact mul_le_mul' le_rfl (mul_le_of_le_one_right' (Valuation.map_add_le _ aux_sym_5848.le hT.le))
  · apply le_max_of_le_right
    rw [map_div₀, hw1, div_one, map_mul, map_mul]
    have hs : w (D (aux_sym_6470 D a) / lam D a / (1 + aux_sym_6470 D a) + aux_sym_6470 D a / 7) ≤
        max (w (aux_sym_6470 D a)) (w (D (aux_sym_6470 D a) / lam D a)) := by
      apply Valuation.map_add_le
      · rw [map_div₀, hX1, div_one]; exact le_max_right _ _
      · rw [map_div₀, h_step_2001, div_one]; exact le_max_left _ _
    exact (mul_le_mul' (mul_le_mul' le_rfl aux_sym_5952) hs).trans (le_of_eq (by rw [mul_one]))
  · apply le_max_of_le_right
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact hb1.trans hB
    · rw [map_div₀, hw1, div_one, map_mul]; exact (mul_le_mul' hb2 le_rfl).trans h_step_50631
    · rw [map_mul, map_mul, h_step_16774, one_mul, h_step_37235]
      have hs : w (aux_sym_7858 + e2 * aux_sym_6470 D a / (1 + aux_sym_6470 D a)) ≤ w 2 := Valuation.map_add_le _ h_step_52102 (by
        rw [map_div₀, hX1, div_one, map_mul]
        exact (mul_le_mul' hb2 hT.le).trans (le_of_eq (mul_one _)))
      exact ((mul_le_mul' le_rfl hs).trans (le_of_eq (mul_comm _ _))).trans hB

theorem lt_of_derivation_lem_6 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hY : auxDef_10785 u S Θ) (hM : ¬ AuxNs3684 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, aux_sym_648 u]) (hmax : aux_sym_7712 D S.aux_sym_6643 S.δ0 b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u) (d : S.Dir)
        (h3 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 u) (hz : aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b))
    (h_step_2177 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) = S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1))
    (hlt : S.w d (aux_sym_9590 S.aux_sym_6643 b 1) < S.w d (aux_sym_9590 S.aux_sym_6643 b 0))
    (hs : aux_sym_9590 (S.w d) b = aux_sym_9590 S.aux_sym_6643 b ∘ (Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))) :
    S.w d (aux_sym_9590 (S.w d) b 0 * aux_sym_9590 (S.w d) b 1 * aux_sym_3429 D (S.δ d) (aux_sym_9590 (S.w d) b)
      (if S.w d (aux_sym_9590 (S.w d) b 0) < S.w d (aux_sym_9590 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (aux_sym_9590 S.aux_sym_6643 b 0 * aux_sym_9590 S.aux_sym_6643 b 1 * aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b)
      (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then 1 / 7 else 0) ^ 4) := by
  generalize ha : aux_sym_9590 S.aux_sym_6643 b = a at hs h_step_2177 hlt h3 hz ⊢
  have hnt : ¬ S.aux_sym_6643 (a 0) < S.aux_sym_6643 (a 1) := by rw [h_step_2177]; exact lt_irrefl _
  rw [hs]
  simp only [Function.comp_apply, swap_apply_left, swap_apply_right]
  rw [if_pos hlt, if_neg hnt]
  have aux_sym_9715 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [aux_sym_648, hu.ne]
  have han : ∀ i, a i ≠ 0 := by
    intro i; rw [← ha]; simp only [aux_sym_9590, Function.comp_apply]; exact aux_sym_9715 _
  have hwn : ∀ x : F, x ≠ 0 → S.aux_sym_6643 x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hnA : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a 3) := by
    have h' := eq_of_valuation_lem_234 S.aux_sym_6643 u b hb
    rw [ha] at h'
    exact h'.trans h3.symm
  have h_step_38850 : ∀ i, S.aux_sym_6643 (a i) ≤ S.aux_sym_6643 (a 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ i)
  have h_step_17529 := hN.2.2.2.2.2.1
  have h_step_9969 : AuxNs6656 D S.aux_sym_6643 S.δ0 a Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [← ha, h]; exact h_step_17529.2.2.1
    · rw [← ha, List.mem_singleton.1 h, eq_of_valuation_lem_386]; exact h_step_17529.2.2.2
  obtain ⟨h_step_6656, -, h_step_2822, h_step_28446, -⟩ := h_step_9969 hnA.symm
  have hr : S.aux_sym_6643 (a 0 / a 1) = 1 := by rw [map_div₀, h_step_2177, div_self (hwn _ (han 1))]
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_step_46805 := hwn 2 h_step_15702
  have h_step_31734 : S.aux_sym_6643 8 = S.aux_sym_6643 2 ^ 3 := by rw [← map_pow]; norm_num
  have h_step_2001 : S.aux_sym_6643 7 = 1 := by
    rw [show (7 : F) = -1 + 8 by norm_num, Valuation.map_add_eq_of_lt_left, Valuation.map_neg,
      map_one]
    rw [Valuation.map_neg, map_one, h_step_31734]; exact pow_lt_one' aux_sym_5848 (by norm_num)
  have aux_sym_5952 : S.aux_sym_6643 (aux_sym_8124 D S.δ0 a) ≤ 1 := by
    rw [map_mul, map_pow, hr, one_pow, one_mul, map_pow,
      max_eq_right (pow_le_one' aux_sym_5848.le 7)] at h_step_28446
    exact (pow_le_one_iff (by norm_num)).1 h_step_28446
  rw [map_mul, hr, one_mul, map_pow] at h_step_2822
  have h_step_5914 : S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ S.aux_sym_6643 (a 0 * a 1 * aux_sym_3429 D S.δ0 a 0 ^ 4) / S.aux_sym_6643 (a 3) ^ 2 := by
    have h' := hY.1
    rw [← hmax] at h'
    simp only [aux_sym_7712, aux_sym_9215] at h'
    rw [ha] at h'
    rwa [if_neg hnt, hnA] at h'
  have h_step_40506 : S.aux_sym_6643 (a 0 * a 1 * a 3 * aux_sym_364 D a 1 ^ 4 / a 2 ^ 3) ≤ S.aux_sym_6643 2 ^ 4 * Θ ^ 2 := by
    have h' := aux_sym_5944.1
    rw [hz] at h'
    simp only [aux_sym_6603] at h'
    rwa [if_neg hnt] at h'
  have hΘ := hN.2.2.1
  have h_step_8675 := hN.2.2.2.2.1
  have h_step_33655 : aux_sym_3429 D S.δ0 a 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at h_step_5914
    exact mul_ne_zero (pow_ne_zero _ h_step_46805) (pow_ne_zero _ hΘ) (le_antisymm h_step_5914 zero_le)
  have aux_sym_6035 : S.δ0 0 = 0 := by
    have h' := S.aux_sym_1668.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : S.δ0 0 - S.δ0 0 - S.δ0 0 = 0 :=
      (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hl : lam D a ≠ 0 := by
    intro h0
    apply h_step_33655
    simp only [aux_sym_3429, aux_sym_6470, h0, div_zero, map_zero, zero_mul, mul_zero, add_zero, sub_zero, aux_sym_6035]
  have aux_sym_1247 : aux_sym_6360 (S.aux_sym_6643 2) < 0 := by
    have h' := aux_lt_lem_586 h_step_46805 one_ne_zero (by rw [S.aux_sym_4058, aux_lem_10182]) aux_sym_5848
    rwa [aux_sym_1385] at h'
  have h_step_24738 : aux_sym_6360 Θ < 0 := aux_lt_lem_171 hΘ hN.2.2.2.1 h_step_8675
  have aux_sym_9521 : aux_sym_6360 Θ ≤ aux_sym_6360 (S.aux_sym_6643 (a 1)) - aux_sym_6360 (S.aux_sym_6643 (a 3)) := by
    have h' := aux_le_lem_1488 hΘ h_step_6656
    rwa [map_div₀, aux_eq_lem_2484 (hwn _ (han 1)) (hwn _ (han 3))] at h'
  have h_step_50066 : aux_sym_6360 (S.aux_sym_6643 (a 1)) ≤ aux_sym_6360 (S.aux_sym_6643 (a 3)) := aux_le_lem_1488 (hwn _ (han 1)) (h_step_38850 1)
  have l23 : aux_sym_6360 (S.aux_sym_6643 (a 2)) ≤ aux_sym_6360 (S.aux_sym_6643 (a 3)) := aux_le_lem_1488 (hwn _ (han 2)) (h_step_38850 2)
  have h_step_18443 : aux_sym_6360 (S.aux_sym_6643 (a 0)) = aux_sym_6360 (S.aux_sym_6643 (a 1)) := by rw [h_step_2177]
  have aux_sym_4378 : 4 * aux_sym_6360 (S.aux_sym_6643 2) + 2 * aux_sym_6360 Θ ≤ aux_sym_6360 (S.aux_sym_6643 (a 0)) + aux_sym_6360 (S.aux_sym_6643 (a 1)) +
      4 * aux_sym_6360 (S.aux_sym_6643 (aux_sym_3429 D S.δ0 a 0)) - 2 * aux_sym_6360 (S.aux_sym_6643 (a 3)) := by
    have h' := aux_le_lem_1488 (mul_ne_zero (pow_ne_zero _ h_step_46805) (pow_ne_zero _ hΘ)) h_step_5914
    simp (disch := simp [h_step_46805, hΘ, han, h_step_33655, Valuation.zero_iff, h_step_15702]) only [map_mul,
      map_pow, aux_eq_lem_14116, aux_eq_lem_2484, aux_eq_lem_14560] at h'
    push_cast at h'; linarith
  have h_step_48776 : aux_sym_6470 D a ≠ 0 → (7 * aux_sym_6360 (S.aux_sym_6643 (aux_sym_6470 D a)) ≤ 7 * aux_sym_6360 (S.aux_sym_6643 2) + 4 * aux_sym_6360 Θ -
      3 * (aux_sym_6360 (S.aux_sym_6643 (a 1)) - aux_sym_6360 (S.aux_sym_6643 (a 3))) ∨ 7 * aux_sym_6360 (S.aux_sym_6643 (aux_sym_6470 D a)) ≤ 7 * aux_sym_6360 Θ) := by
    intro aux_sym_4786
    rcases le_total (S.aux_sym_6643 2 ^ 7 * Θ ^ 4 / S.aux_sym_6643 (a 1 / a 3) ^ 3) (Θ ^ 7) with h | h
    · rw [max_eq_right h] at h_step_2822
      right
      have h' := aux_le_lem_1488 (pow_ne_zero _ (hwn _ aux_sym_4786)) h_step_2822
      rw [aux_eq_lem_14560 (hwn _ aux_sym_4786), aux_eq_lem_14560 hΘ] at h'
      push_cast at h'; linarith
    · rw [max_eq_left h] at h_step_2822
      left
      have h' := aux_le_lem_1488 (pow_ne_zero _ (hwn _ aux_sym_4786)) h_step_2822
      simp (disch := simp [h_step_46805, hΘ, han, aux_sym_4786, Valuation.zero_iff, h_step_15702]) only [map_div₀,
        aux_eq_lem_14116, aux_eq_lem_2484, aux_eq_lem_14560] at h'
      push_cast at h'; linarith
  have h_step_16490 : S.aux_sym_6643 (aux_sym_6470 D a) < 1 := by
    by_cases aux_sym_4786 : aux_sym_6470 D a = 0
    · rw [aux_sym_4786, map_zero]; exact zero_lt_one
    · apply aux_lt_lem_1332 one_ne_zero
      rw [aux_sym_1385]
      rcases h_step_48776 aux_sym_4786 with h | h <;> linarith
  have hTY : S.aux_sym_6643 2 * S.aux_sym_6643 (aux_sym_6470 D a) < S.aux_sym_6643 (aux_sym_3429 D S.δ0 a 0) := by
    by_cases aux_sym_4786 : aux_sym_6470 D a = 0
    · rw [aux_sym_4786, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ h_step_33655)
    · apply aux_lt_lem_1332 (hwn _ h_step_33655)
      rw [aux_eq_lem_14116 h_step_46805 (hwn _ aux_sym_4786)]
      rcases h_step_48776 aux_sym_4786 with h | h <;> linarith
  have h_step_36932 : S.aux_sym_6643 2 * S.aux_sym_6643 (aux_sym_364 D a 1) < S.aux_sym_6643 (aux_sym_3429 D S.δ0 a 0) := by
    by_cases h_step_1054 : aux_sym_364 D a 1 = 0
    · rw [h_step_1054, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ h_step_33655)
    · apply aux_lt_lem_1332 (hwn _ h_step_33655)
      rw [aux_eq_lem_14116 h_step_46805 (hwn _ h_step_1054)]
      have h' := aux_le_lem_1488 (hwn _ (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (han 0) (han 1)) (han 3)) (pow_ne_zero _ h_step_1054)) (pow_ne_zero _ (han 2)))) h_step_40506
      simp (disch := simp [h_step_46805, hΘ, han, h_step_1054, Valuation.zero_iff, h_step_15702]) only [map_mul, map_div₀,
        map_pow, aux_eq_lem_14116, aux_eq_lem_2484, aux_eq_lem_14560] at h'
      push_cast at h'; linarith
  have hQ : S.aux_sym_6643 (D (aux_sym_6470 D a) / lam D a) ≤ max (S.aux_sym_6643 (aux_sym_364 D a 1)) (S.aux_sym_6643 (aux_sym_6470 D a)) := by
    have e : D (aux_sym_6470 D a) / lam D a = aux_sym_364 D a 1 - aux_sym_6470 D a - aux_sym_6470 D a ^ 2 := by simp only [aux_sym_364]; ring
    rw [e]
    apply Valuation.map_sub_le
    apply Valuation.map_sub_le
    · exact le_max_left _ _
    · exact le_max_right _ _
    · rw [map_pow, pow_two]
      exact (mul_le_of_le_one_right' h_step_16490.le).trans (le_max_right _ _)
  have aux_sym_2192 : S.aux_sym_6643 2 * max (S.aux_sym_6643 (aux_sym_6470 D a)) (S.aux_sym_6643 (D (aux_sym_6470 D a) / lam D a)) <
      S.aux_sym_6643 (aux_sym_3429 D S.δ0 a 0) := by
    rcases le_total (S.aux_sym_6643 (aux_sym_6470 D a)) (S.aux_sym_6643 (D (aux_sym_6470 D a) / lam D a)) with h | h
    · rw [max_eq_right h]
      refine lt_of_le_of_lt (mul_le_mul' le_rfl hQ) ?_
      rcases le_total (S.aux_sym_6643 (aux_sym_364 D a 1)) (S.aux_sym_6643 (aux_sym_6470 D a)) with h' | h'
      · rw [max_eq_right h']; exact hTY
      · rw [max_eq_left h']; exact h_step_36932
    · rw [max_eq_left h]; exact hTY
  have h_step_27748 : S.aux_sym_6643 (aux_sym_3429 D S.δ0 a 0) * S.aux_sym_6643 (aux_sym_6470 D a) < S.aux_sym_6643 (aux_sym_3429 D S.δ0 a 0) :=
    mul_lt_of_lt_one_right (zero_lt_iff.2 (hwn _ h_step_33655)) h_step_16490
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hX1 : S.aux_sym_6643 (1 + aux_sym_6470 D a) = 1 := Valuation.map_one_add_of_lt _ h_step_16490
  have h_step_54353 : 1 + aux_sym_6470 D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := eq_of_derivation_lem_732 D a (han 0) (han 1) (han 3) hl h_step_54353
  have hT'' : S.aux_sym_6643 (aux_sym_6470 D (a ∘ swap (0 : Fin 4) 1)) = S.aux_sym_6643 (aux_sym_6470 D a) := by
    rw [ht', map_div₀, Valuation.map_neg, hX1, div_one]
  have h_step_16455 : S.aux_sym_6643 (D (aux_sym_6470 D (a ∘ swap (0 : Fin 4) 1)) / lam D (a ∘ swap (0 : Fin 4) 1)) =
      S.aux_sym_6643 (D (aux_sym_6470 D a) / lam D a) := by
    rw [hD', hl', map_div₀, map_div₀, map_mul, map_div₀, Valuation.map_neg, map_pow, hX1, one_pow,
      div_one, mul_one]
  have hc := le_of_valuation_derivation_lem_296 S.aux_sym_6643 S.δ0 (S.δ d) φ hφ (a ∘ swap (0 : Fin 4) 1) (by simpa using han 1)
    (by simpa using han 0) (by simpa [swap_apply_of_ne_of_ne] using han 3)
    (by rw [hl']; exact mul_ne_zero hl h_step_54353) h_step_15702 (1 / 7) (by rw [map_div₀, map_one, h_step_2001, div_one])
    (by rw [hT'']; exact h_step_16490.le)
  rw [hT'', h_step_16455] at hc
  have hm := le_of_valuation_derivation_lem_321 D S.aux_sym_6643 S.δ0 S.aux_sym_1668 a (han 0) (han 1) (han 3) hl h_step_15702 aux_sym_5848 h_step_2001 h_step_16490 aux_sym_5952
  have hsum : S.aux_sym_6643 (aux_sym_3429 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + aux_sym_3429 D S.δ0 a 0) <
      S.aux_sym_6643 (aux_sym_3429 D S.δ0 a 0) := by
    rw [show aux_sym_3429 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + aux_sym_3429 D S.δ0 a 0 =
      (aux_sym_3429 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) - aux_sym_3429 D S.δ0 (a ∘ swap (0 : Fin 4) 1) (1 / 7)) +
      (aux_sym_3429 D S.δ0 (a ∘ swap (0 : Fin 4) 1) (1 / 7) + aux_sym_3429 D S.δ0 a 0) by ring]
    exact Valuation.map_add_lt _ (lt_of_le_of_lt hc aux_sym_2192) (lt_of_le_of_lt hm (max_lt h_step_27748 aux_sym_2192))
  rw [mul_comm (a 1) (a 0)]
  by_cases hE : aux_sym_3429 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + aux_sym_3429 D S.δ0 a 0 = 0
  · rw [eq_neg_of_add_eq_zero_left hE]; congr 1; ring
  · rw [eq_of_derivation_lem_770 S d (a 0 * a 1) _ (-aux_sym_3429 D S.δ0 a 0) (mul_ne_zero (han 0) (han 1))
      (neg_ne_zero.2 h_step_33655) ?_]
    · congr 1; ring
    · rw [sub_neg_eq_add, Valuation.map_neg]
      exact aux_lt_lem_586 ((Valuation.ne_zero_iff _).2 hE) (hwn _ h_step_33655) (by rw [S.aux_sym_4058, S.aux_sym_4058]) hsum

theorem aux_eq_lem_1099 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold aux_sym_6360
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem aux_eq_lem_12241 {a : Γ} (ha : a ≠ 0) : aux_sym_6360 a⁻¹ = -aux_sym_6360 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold aux_sym_6360
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem aux_eq_lem_11709 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a / b) = aux_sym_6360 a - aux_sym_6360 b := by
  rw [div_eq_mul_inv, aux_eq_lem_1099 ha (inv_ne_zero hb), aux_eq_lem_12241 hb, sub_eq_add_neg]

theorem aux_eq_lem_3690 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero => simp [aux_sym_1385]
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_1099 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem aux_le_lem_9277 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : aux_sym_6360 a ≤ aux_sym_6360 b := by
  by_contra h'
  exact absurd h (not_le.2 (aux_lt_lem_1332 ha (lt_of_not_ge h')))

theorem of_derivation_lem_23 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (h_step_52365 δ0 : F → F) (φ : F) (u : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hg : u 0 / u 1 ≠ 0)
    (hh : u 1 / u 3 ≠ 0) (hl : lam D u ≠ 0) :
    aux_sym_3429 D h_step_52365 u (1 / 7) - aux_sym_3429 D δ0 u (1 / 7) =
      (h_step_52365 (aux_sym_6470 D u) - δ0 (aux_sym_6470 D u) - φ * D (aux_sym_6470 D u)) -
      (h_step_52365 (u 1 / u 3) - δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
        (aux_sym_364 D u (1 / 7) - aux_sym_6470 D u) +
      1 / 7 * aux_sym_6470 D u * ((h_step_52365 (u 0 / u 1) - δ0 (u 0 / u 1) - φ * D (u 0 / u 1)) / (u 0 / u 1)) := by
  have h_step_39816 : D (u 1 / u 3) = lam D u * (u 1 / u 3) := by
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl, div_mul_cancel₀ _ hh]
  have h_step_5815 : D (u 0 / u 1) = aux_sym_6470 D u * lam D u * (u 0 / u 1) := by
    rw [show aux_sym_6470 D u = D (u 0 / u 1) / (u 0 / u 1) / lam D u from rfl, div_mul_cancel₀ _ hl,
      div_mul_cancel₀ _ hg]
  simp only [aux_sym_3429, aux_sym_364, aux_sym_8124, aux_sym_4775, symbol]
  rw [h_step_39816, h_step_5815]
  generalize u 0 / u 1 = g at *
  generalize u 1 / u 3 = h at *
  field_simp
  ring

theorem lt_of_derivation_lem_129 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hY : auxDef_10785 u S Θ) (hM : ¬ AuxNs3684 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, aux_sym_648 u]) (hmax : aux_sym_7712 D S.aux_sym_6643 S.δ0 b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u) (d : S.Dir)
        (h3 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 u) (hz : aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b))
    (hs : aux_sym_9590 (S.w d) b = aux_sym_9590 S.aux_sym_6643 b)
        (hc : (S.w d (aux_sym_9590 S.aux_sym_6643 b 0) < S.w d (aux_sym_9590 S.aux_sym_6643 b 1) ↔ S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b
        1)))
    (ht : ¬ S.aux_sym_6643 (aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b)) ≤ 1) :
    S.w d (aux_sym_9590 (S.w d) b 0 * aux_sym_9590 (S.w d) b 1 * aux_sym_3429 D (S.δ d) (aux_sym_9590 (S.w d) b)
      (if S.w d (aux_sym_9590 (S.w d) b 0) < S.w d (aux_sym_9590 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (aux_sym_9590 S.aux_sym_6643 b 0 * aux_sym_9590 S.aux_sym_6643 b 1 * aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b)
      (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then 1 / 7 else 0) ^ 4) := by
  set c := aux_sym_9590 S.aux_sym_6643 b with h_step_47321
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_step_8747 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [aux_sym_648, hu.ne]
  have h_step_4310 : ∀ i, c i ≠ 0 := fun i => by
    simp only [h_step_47321, aux_sym_9590, Function.comp]; exact h_step_8747 _
  have hw : ∀ i, S.aux_sym_6643 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (h_step_4310 i)
  have hnA : aux_sym_4 S.aux_sym_6643 c = S.aux_sym_6643 (c 3) := by
    have hA := eq_of_valuation_lem_234 S.aux_sym_6643 u b hb
    rw [← h_step_47321] at hA
    rw [hA, h3]
  have h_step_38850 : ∀ i, S.aux_sym_6643 (c i) ≤ S.aux_sym_6643 (c 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.aux_sym_6643 (c i)) (Finset.mem_univ i)
  have h_step_9969 : AuxNs6656 D S.aux_sym_6643 S.δ0 c Θ := by
    have h_step_17529 := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [h_step_47321, h]; exact h_step_17529.2.2.1
    · rw [h_step_47321, List.mem_singleton.1 h, eq_of_valuation_lem_386]; exact h_step_17529.2.2.2
  obtain ⟨hx, -, h7, -⟩ := h_step_9969 hnA.symm
  have h_step_21213 : S.aux_sym_6643 (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_15702
  have aux_sym_4595 : S.aux_sym_6643 (2 : F) < 1 := by
    have h := S.small
    simpa only [Nat.cast_ofNat] using h
  have hL2 : aux_sym_6360 (S.aux_sym_6643 2) < 0 := by
    have h := aux_lt_lem_586 h_step_21213 one_ne_zero (by rw [S.aux_sym_4058, aux_lem_10182]) aux_sym_4595
    rwa [aux_sym_1385] at h
  have h_step_23845 : Θ ≠ 0 := hN.2.2.1
  have h_step_35979 : aux_sym_6360 Θ < 0 := aux_lt_lem_171 h_step_23845 hN.2.2.2.1 hN.2.2.2.2.1
  set t := aux_sym_6470 D c with h_step_40009
  have h_step_13577 : 1 < S.aux_sym_6643 t := lt_of_not_ge ht
  have htne : t ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_step_13577; exact absurd h_step_13577 (not_lt.2 zero_le)
  have h_step_50472 : S.aux_sym_6643 t ≠ 0 := (Valuation.ne_zero_iff _).2 htne
  have hat : 0 < aux_sym_6360 (S.aux_sym_6643 t) := by
    have h := aux_lt_lem_586 one_ne_zero h_step_50472 (by rw [S.aux_sym_4058, aux_lem_10182]) h_step_13577
    rwa [aux_sym_1385] at h
  have hl : lam D c ≠ 0 := by
    intro h0; apply htne; rw [h_step_40009, aux_sym_6470, h0, div_zero]
  have hxl : aux_sym_6360 Θ ≤ aux_sym_6360 (S.aux_sym_6643 (c 1)) - aux_sym_6360 (S.aux_sym_6643 (c 3)) := by
    have h := aux_le_lem_9277 h_step_23845 hx
    rwa [map_div₀, aux_eq_lem_11709 (hw 1) (hw 3)] at h
  have h13 : aux_sym_6360 (S.aux_sym_6643 (c 1)) ≤ aux_sym_6360 (S.aux_sym_6643 (c 3)) := aux_le_lem_9277 (hw 1) (h_step_38850 1)
  have h23 : aux_sym_6360 (S.aux_sym_6643 (c 2)) ≤ aux_sym_6360 (S.aux_sym_6643 (c 3)) := aux_le_lem_9277 (hw 2) (h_step_38850 2)
  have hq : S.aux_sym_6643 (c 1) / S.aux_sym_6643 (c 3) ≠ 0 := div_ne_zero (hw 1) (hw 3)
  have h_step_21577 : aux_sym_6360 (S.aux_sym_6643 (c 0)) - aux_sym_6360 (S.aux_sym_6643 (c 1)) + 7 * aux_sym_6360 (S.aux_sym_6643 t) ≤
        7 * aux_sym_6360 (S.aux_sym_6643 2) + 4 * aux_sym_6360 Θ - 3 * (aux_sym_6360 (S.aux_sym_6643 (c 1)) - aux_sym_6360 (S.aux_sym_6643 (c 3))) ∨
      aux_sym_6360 (S.aux_sym_6643 (c 0)) - aux_sym_6360 (S.aux_sym_6643 (c 1)) + 7 * aux_sym_6360 (S.aux_sym_6643 t) ≤ 7 * aux_sym_6360 Θ := by
    have h_step_17229 : S.aux_sym_6643 (c 0 / c 1 * t ^ 7) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero (div_ne_zero (h_step_4310 0) (h_step_4310 1)) (pow_ne_zero _ htne))
    have hL : aux_sym_6360 (S.aux_sym_6643 (c 0 / c 1 * t ^ 7)) =
        aux_sym_6360 (S.aux_sym_6643 (c 0)) - aux_sym_6360 (S.aux_sym_6643 (c 1)) + 7 * aux_sym_6360 (S.aux_sym_6643 t) := by
      rw [map_mul, map_div₀, map_pow,
        aux_eq_lem_1099 (div_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ h_step_50472),
        aux_eq_lem_11709 (hw 0) (hw 1), aux_eq_lem_3690 h_step_50472]
      push_cast; ring
    rcases le_max_iff.1 h7 with h | h
    · left
      have h' := aux_le_lem_9277 h_step_17229 h
      rw [hL, map_div₀, aux_eq_lem_11709 (mul_ne_zero (pow_ne_zero _ h_step_21213) (pow_ne_zero _ h_step_23845))
        (pow_ne_zero _ hq), aux_eq_lem_1099 (pow_ne_zero _ h_step_21213) (pow_ne_zero _ h_step_23845),
        aux_eq_lem_3690 h_step_21213, aux_eq_lem_3690 h_step_23845, aux_eq_lem_3690 hq,
        aux_eq_lem_11709 (hw 1) (hw 3)] at h'
      push_cast at h'; linarith
    · right
      have h' := aux_le_lem_9277 h_step_17229 h
      rw [hL, aux_eq_lem_3690 h_step_23845] at h'
      push_cast at h'; linarith
  have h_step_33749 : S.aux_sym_6643 (c 0) < S.aux_sym_6643 (c 1) :=
    aux_lt_lem_1332 (hw 1) (by rcases h_step_21577 with h | h <;> linarith)
  have h_step_40752 := hY.1
  rw [← hmax] at h_step_40752
  simp only [aux_sym_7712, aux_sym_9215, ← h_step_47321] at h_step_40752
  rw [if_pos h_step_33749, hnA] at h_step_40752
  set aux_sym_3129 := aux_sym_3429 D S.δ0 c (1 / 7) with h_step_4747
  have hy0 : aux_sym_3129 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at h_step_40752
    exact (mul_ne_zero (pow_ne_zero _ h_step_21213) (pow_ne_zero _ h_step_23845)) (le_antisymm h_step_40752 zero_le)
  have h_step_37802 : S.aux_sym_6643 aux_sym_3129 ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have h_step_5914 : 4 * aux_sym_6360 (S.aux_sym_6643 2) + 2 * aux_sym_6360 Θ ≤ aux_sym_6360 (S.aux_sym_6643 (c 0)) + aux_sym_6360 (S.aux_sym_6643 (c 1)) + 4 * aux_sym_6360 (S.aux_sym_6643 aux_sym_3129) -
      2 * aux_sym_6360 (S.aux_sym_6643 (c 3)) := by
    have aux_sym_8036 : S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h_step_21213) (pow_ne_zero _ h_step_23845)
    have h' := aux_le_lem_9277 aux_sym_8036 h_step_40752
    rw [map_mul, map_mul, map_pow,
      aux_eq_lem_11709 (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ h_step_37802))
        (pow_ne_zero _ (hw 3)),
      aux_eq_lem_1099 (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ h_step_37802),
      aux_eq_lem_1099 (hw 0) (hw 1), aux_eq_lem_3690 h_step_37802, aux_eq_lem_3690 (hw 3),
      aux_eq_lem_1099 (pow_ne_zero _ h_step_21213) (pow_ne_zero _ h_step_23845), aux_eq_lem_3690 h_step_21213,
      aux_eq_lem_3690 h_step_23845] at h'
    push_cast at h'; linarith
  have aux_sym_1266 := aux_sym_5944.1
  rw [hz] at aux_sym_1266
  simp only [aux_sym_6603] at aux_sym_1266
  rw [if_pos h_step_33749] at aux_sym_1266
  set z := aux_sym_364 D c (1 / 7) with h_step_4499
  have h_step_21241 : S.aux_sym_6643 (8 : F) = S.aux_sym_6643 2 ^ 3 := by
    rw [← map_pow]; norm_num
  have h_step_40506 : z ≠ 0 → aux_sym_6360 (S.aux_sym_6643 (c 0)) + aux_sym_6360 (S.aux_sym_6643 (c 1)) + aux_sym_6360 (S.aux_sym_6643 (c 3)) + 4 * aux_sym_6360 (S.aux_sym_6643 z) -
      3 * aux_sym_6360 (S.aux_sym_6643 (c 2)) ≤ 4 * aux_sym_6360 (S.aux_sym_6643 2) + 2 * aux_sym_6360 Θ := by
    intro h_step_18726
    have hzw : S.aux_sym_6643 z ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_18726
    have aux_sym_8036 : S.aux_sym_6643 (c 0 * c 1 * c 3 * z ^ 4 / c 2 ^ 3) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (h_step_4310 0)
        (h_step_4310 1)) (h_step_4310 3)) (pow_ne_zero _ h_step_18726)) (pow_ne_zero _ (h_step_4310 2)))
    have h' := aux_le_lem_9277 aux_sym_8036 aux_sym_1266
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow,
      aux_eq_lem_11709 (mul_ne_zero (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3))
        (pow_ne_zero _ hzw)) (pow_ne_zero _ (hw 2)),
      aux_eq_lem_1099 (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3)) (pow_ne_zero _ hzw),
      aux_eq_lem_1099 (mul_ne_zero (hw 0) (hw 1)) (hw 3), aux_eq_lem_1099 (hw 0) (hw 1),
      aux_eq_lem_3690 hzw, aux_eq_lem_3690 (hw 2),
      aux_eq_lem_1099 (pow_ne_zero _ h_step_21213) (pow_ne_zero _ h_step_23845),
      aux_eq_lem_3690 h_step_21213, aux_eq_lem_3690 h_step_23845] at h'
    push_cast at h'; linarith
  have hA : S.aux_sym_6643 2 * S.aux_sym_6643 t < S.aux_sym_6643 aux_sym_3129 := by
    apply aux_lt_lem_1332 h_step_37802
    rw [aux_eq_lem_1099 h_step_21213 h_step_50472]
    rcases h_step_21577 with h | h <;> linarith
  have hB : S.aux_sym_6643 2 * S.aux_sym_6643 z < S.aux_sym_6643 aux_sym_3129 := by
    by_cases h_step_18726 : z = 0
    · rw [h_step_18726, map_zero, mul_zero]; exact lt_of_le_of_ne zero_le (Ne.symm h_step_37802)
    · have hzw : S.aux_sym_6643 z ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_18726
      apply aux_lt_lem_1332 h_step_37802
      rw [aux_eq_lem_1099 h_step_21213 hzw]
      have := h_step_40506 h_step_18726
      linarith
  have h_step_54427 : S.aux_sym_6643 2 * max (S.aux_sym_6643 t) (S.aux_sym_6643 z) < S.aux_sym_6643 aux_sym_3129 := by
    rcases max_choice (S.aux_sym_6643 t) (S.aux_sym_6643 z) with h | h <;> rw [h]
    · exact hA
    · exact hB
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := by
    intro g; have h := hφ g; simpa only [Nat.cast_ofNat] using h
  have hquot : ∀ g, g ≠ 0 → S.aux_sym_6643 ((S.δ d g - S.δ0 g - φ * D g) / g) ≤ S.aux_sym_6643 2 := by
    intro g hg
    have h_step_41195 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) * (S.aux_sym_6643 g)⁻¹
        ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g * (S.aux_sym_6643 g)⁻¹ := mul_le_mul' (hφ' g) le_rfl
      _ = S.aux_sym_6643 2 := mul_inv_cancel_right₀ h_step_41195 _
  have h_step_51341 : S.aux_sym_6643 (1 / 7 : F) = 1 := by
    have h_step_42103 : (7 : F) = 8 + (-1) := by norm_num
    have h_step_3765 : S.aux_sym_6643 (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
    have h_step_6727 : S.aux_sym_6643 (7 : F) = 1 := by
      rw [h_step_42103, Valuation.map_add_eq_of_lt_right, h_step_3765]
      rw [h_step_3765, h_step_21241]
      exact pow_lt_one₀ zero_le aux_sym_4595 (by norm_num)
    rw [map_div₀, map_one, h_step_6727, div_one]
  have hg0 : c 0 / c 1 ≠ 0 := div_ne_zero (h_step_4310 0) (h_step_4310 1)
  have aux_sym_8602 : c 1 / c 3 ≠ 0 := div_ne_zero (h_step_4310 1) (h_step_4310 3)
  have hbound : S.aux_sym_6643 (aux_sym_3429 D (S.δ d) c (1 / 7) - aux_sym_3129) ≤ S.aux_sym_6643 2 * max (S.aux_sym_6643 t) (S.aux_sym_6643 z) := by
    rw [h_step_4747, of_derivation_lem_23 D (S.δ d) S.δ0 φ c h_step_15702 hg0 aux_sym_8602 hl, ← h_step_40009, ← h_step_4499]
    have aux_sym_9572 : S.aux_sym_6643 (S.δ d t - S.δ0 t - φ * D t) ≤ S.aux_sym_6643 2 * max (S.aux_sym_6643 t) (S.aux_sym_6643 z) :=
      (hφ' t).trans (mul_le_mul' le_rfl (le_max_left _ _))
    have aux_sym_10464 : S.aux_sym_6643 ((S.δ d (c 1 / c 3) - S.δ0 (c 1 / c 3) - φ * D (c 1 / c 3)) / (c 1 / c 3) *
        (z - t)) ≤ S.aux_sym_6643 2 * max (S.aux_sym_6643 t) (S.aux_sym_6643 z) := by
      rw [map_mul, max_comm]
      exact mul_le_mul' (hquot _ aux_sym_8602) (Valuation.map_sub _ _ _)
    have aux_sym_9278 : S.aux_sym_6643 (1 / 7 * t * ((S.δ d (c 0 / c 1) - S.δ0 (c 0 / c 1) - φ * D (c 0 / c 1)) /
        (c 0 / c 1))) ≤ S.aux_sym_6643 2 * max (S.aux_sym_6643 t) (S.aux_sym_6643 z) := by
      rw [map_mul, map_mul, h_step_51341, one_mul, mul_comm]
      exact mul_le_mul' (hquot _ hg0) (le_max_left _ _)
    exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
      (max_le aux_sym_9572 aux_sym_10464)) aux_sym_9278)
  rw [hs, if_pos (hc.2 h_step_33749), if_pos h_step_33749]
  by_cases hE : aux_sym_3429 D (S.δ d) c (1 / 7) - aux_sym_3129 = 0
  · rw [sub_eq_zero.1 hE]
  · have h_step_53491 : S.aux_sym_6643 (aux_sym_3429 D (S.δ d) c (1 / 7) - aux_sym_3129) ≠ 0 := (Valuation.ne_zero_iff _).2 hE
    have key : aux_sym_6360 (S.aux_sym_6643 (aux_sym_3429 D (S.δ d) c (1 / 7) - aux_sym_3129)) < aux_sym_6360 (S.aux_sym_6643 aux_sym_3129) :=
      aux_lt_lem_586 h_step_53491 h_step_37802 (by rw [S.aux_sym_4058, S.aux_sym_4058]) (hbound.trans_lt h_step_54427)
    have hd := aux_eq_lem_15615 S d hy0 key
    rw [add_sub_cancel] at hd
    rw [← h_step_4747]
    simp only [map_mul, map_pow, hd]

theorem aux_sym_8462 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b : F) (hb : b ≠ 0) : D (a / b) = (D a * b - a * D b) / b ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem aux_sym_5433 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((aux_sym_9590 w v 0 = v 0 ∧ aux_sym_9590 w v 1 = v 1) ∨ (aux_sym_9590 w v 0 = v 1 ∧ aux_sym_9590 w v 1 = v 0)) ∧
    ((aux_sym_9590 w v 2 = v 2 ∧ aux_sym_9590 w v 3 = v 3) ∨ (aux_sym_9590 w v 2 = v 3 ∧ aux_sym_9590 w v 3 = v 2)) := by
  unfold aux_sym_9590
  split_ifs <;> simp [Equiv.swap_apply_def]

theorem of_derivation_lem_235 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h0 : v 0 ≠ 0) (h1 : v 1 ≠ 0) (h3 : v 3 ≠ 0) (hl : D (v 1 / v 3) ≠ 0) :
    v 0 * v 1 * v 3 * lam D v ^ 3 * aux_sym_364 D v 1 =
      -(v 0 * (D (v 1) * D (D (v 3)) - D (D (v 1)) * D (v 3))
        - v 1 * (D (v 0) * D (D (v 3)) - D (D (v 0)) * D (v 3))
        + v 3 * (D (v 0) * D (D (v 1)) - D (D (v 0)) * D (v 1))) := by
  have hq : D (v 1) * v 3 - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hl; rw [aux_sym_8462 D _ _ h3, h, zero_div]
  have aux_sym_6910 : lam D v = (D (v 1) * v 3 - v 1 * D (v 3)) / (v 1 * v 3) := by
    unfold lam aux_sym_165; rw [aux_sym_8462 D _ _ h3]; field_simp
  have hM : v 0 * (D (v 1) * v 3 - v 1 * D (v 3)) ≠ 0 := mul_ne_zero h0 hq
  have htA : aux_sym_6470 D v = (D (v 0) * v 1 - v 0 * D (v 1)) * v 3 /
      (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) := by
    unfold aux_sym_6470; rw [aux_sym_6910]; unfold aux_sym_165; rw [aux_sym_8462 D _ _ h1]; field_simp
  have h_step_30121 : D (aux_sym_6470 D v) = (D ((D (v 0) * v 1 - v 0 * D (v 1)) * v 3) *
      (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) - (D (v 0) * v 1 - v 0 * D (v 1)) * v 3 *
      D (v 0 * (D (v 1) * v 3 - v 1 * D (v 3)))) / (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) ^ 2 := by
    rw [htA, aux_sym_8462 D _ _ hM]
  have hq' : v 3 * D (v 1) - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hq; linear_combination h
  unfold aux_sym_364
  rw [h_step_30121, htA, aux_sym_6910]
  simp only [Derivation.leibniz, map_sub, smul_eq_mul]
  field_simp [hq']
  ring

theorem of_derivation_lem_180 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (hs : v 0 + v 1 + v 2 + v 3 = 0) (aux_sym_8036 : ∀ i, v i ≠ 0)
    (hl : D (v 1 / v 3) ≠ 0) :
    v 0 * v 1 * v 3 * aux_sym_364 D v 1 ^ 4 / v 2 ^ 3 =
      aux_sym_648 v 0 * aux_sym_648 v 1 * aux_sym_648 v 3 * aux_sym_364 D (aux_sym_648 v) 1 ^ 4 / aux_sym_648 v 2 ^ 3 := by
  have a0 : aux_sym_648 v 0 = v 2 := rfl
  have a1 : aux_sym_648 v 1 = v 3 := rfl
  have a2 : aux_sym_648 v 2 = v 0 := rfl
  have a3 : aux_sym_648 v 3 = v 1 := rfl
  have hq : D (v 1) * v 3 - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hl; rw [aux_sym_8462 D _ _ (aux_sym_8036 3), h, zero_div]
  have hl' : D (aux_sym_648 v 1 / aux_sym_648 v 3) ≠ 0 := by
    rw [a1, a3, aux_sym_8462 D _ _ (aux_sym_8036 1)]
    refine div_ne_zero ?_ (pow_ne_zero _ (aux_sym_8036 1))
    intro h; apply hq; linear_combination -h
  have aux_sym_6910 : lam D v ≠ 0 := by
    unfold lam aux_sym_165; exact div_ne_zero hl (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
  have h_step_4369 : lam D (aux_sym_648 v) = -lam D v := by
    unfold lam aux_sym_165
    rw [a1, a3, aux_sym_8462 D _ _ (aux_sym_8036 1), aux_sym_8462 D _ _ (aux_sym_8036 3)]
    field_simp
    ring
  have e1 := of_derivation_lem_235 D v (aux_sym_8036 0) (aux_sym_8036 1) (aux_sym_8036 3) hl
  have e2 := of_derivation_lem_235 D (aux_sym_648 v) (aux_sym_8036 2) (aux_sym_8036 3) (aux_sym_8036 1) hl'
  rw [a0, a1, a3] at e2
  have aux_sym_3543 : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hs
  have aux_sym_8433 : D (v 2) = -(D (v 0) + D (v 1) + D (v 3)) := by
    rw [aux_sym_3543]; simp only [map_neg, map_add]
  have h_step_6290 : D (D (v 2)) = -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) := by
    rw [aux_sym_8433]; simp only [map_neg, map_add]
  rw [h_step_6290, aux_sym_8433] at e2
  have aux_sym_10234 : aux_sym_364 D v 1 = -(v 0 * (D (v 1) * D (D (v 3)) - D (D (v 1)) * D (v 3))
        - v 1 * (D (v 0) * D (D (v 3)) - D (D (v 0)) * D (v 3))
        + v 3 * (D (v 0) * D (D (v 1)) - D (D (v 0)) * D (v 1))) /
      (v 0 * v 1 * v 3 * lam D v ^ 3) := by
    rw [← e1]; field_simp [aux_sym_8036 0, aux_sym_8036 1, aux_sym_8036 3, aux_sym_6910]
  have hz2 : aux_sym_364 D (aux_sym_648 v) 1 = -(v 2 * (D (v 3) * D (D (v 1)) - D (D (v 3)) * D (v 1))
        - v 3 * (-(D (v 0) + D (v 1) + D (v 3)) * D (D (v 1))
          - -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) * D (v 1))
        + v 1 * (-(D (v 0) + D (v 1) + D (v 3)) * D (D (v 3))
          - -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) * D (v 3))) /
      (v 2 * v 3 * v 1 * lam D (aux_sym_648 v) ^ 3) := by
    rw [← e2, h_step_4369]; field_simp [aux_sym_8036 2, aux_sym_8036 1, aux_sym_8036 3, aux_sym_6910]
  rw [aux_sym_10234, hz2, a0, a1, a2, a3, h_step_4369]
  rw [aux_sym_3543]
  have h2' : -(v 0 + v 1 + v 3) ≠ 0 := aux_sym_3543 ▸ aux_sym_8036 2
  field_simp [aux_sym_8036 0, aux_sym_8036 1, aux_sym_8036 3, aux_sym_6910, h2']
  ring

theorem lt_of_derivation_lem_131 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hY : auxDef_10785 u S Θ) (hM : ¬ AuxNs3684 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, aux_sym_648 u]) (hmax : aux_sym_7712 D S.aux_sym_6643 S.δ0 b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u) (d : S.Dir)
        (h3 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 u)
    (hz : ¬ aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b)) :
    S.w d (aux_sym_9590 (S.w d) b 0 * aux_sym_9590 (S.w d) b 1 * aux_sym_3429 D (S.δ d) (aux_sym_9590 (S.w d) b)
      (if S.w d (aux_sym_9590 (S.w d) b 0) < S.w d (aux_sym_9590 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (aux_sym_9590 S.aux_sym_6643 b 0 * aux_sym_9590 S.aux_sym_6643 b 1 * aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b)
      (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then 1 / 7 else 0) ^ 4) := by
  exfalso
  have hO := hN.2.2.2.2.2.1
  have aux_sym_8036 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have h := hu.eq; simpa [Fin.sum_univ_four] using h
  have h_step_48799 : S.aux_sym_6643 (b 2 + b 3) < aux_sym_4 S.aux_sym_6643 u := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
      exact hO.2.1
    · rw [List.mem_singleton.1 h]; exact hO.2.1
  have h_step_2177 : S.aux_sym_6643 (b 2) = S.aux_sym_6643 (b 3) := by
    by_contra h23
    have aux_sym_1264 := Valuation.map_add_of_distinct_val S.aux_sym_6643 h23
    rw [aux_sym_1264] at h_step_48799
    rcases (aux_sym_5433 S.aux_sym_6643 b).2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at h3 <;> rw [← h3] at h_step_48799
    · exact absurd (le_max_right _ _) (not_le.2 h_step_48799)
    · exact absurd (le_max_left _ _) (not_le.2 h_step_48799)
  rcases List.mem_cons.1 hb with hbu | hbu
  · subst hbu
    unfold aux_sym_5578 at hz
    rw [ite_eq_left_of_eq_true _ _ (eq_true h_step_2177)] at hz
    exact hz rfl
  · rw [List.mem_singleton.1 hbu] at hz h_step_2177
    have aux_sym_3145 : S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1) := h_step_2177
    unfold aux_sym_5578 at hz
    rw [eq_of_valuation_lem_386] at hz
    split_ifs at hz with h23
    · apply hz
      set s := aux_sym_9590 S.aux_sym_6643 u with h_step_2211
      have h_step_3689 := aux_sym_5433 S.aux_sym_6643 u
      rw [← h_step_2211] at h_step_3689
      have hs0 : ¬ S.aux_sym_6643 (s 0) < S.aux_sym_6643 (s 1) := by
        rcases h_step_3689.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, aux_sym_3145] <;> exact lt_irrefl _
      have aux_sym_4074 : ¬ S.aux_sym_6643 (aux_sym_648 s 0) < S.aux_sym_6643 (aux_sym_648 s 1) := by
        show ¬ S.aux_sym_6643 (s 2) < S.aux_sym_6643 (s 3)
        rcases h_step_3689.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, h23] <;> exact lt_irrefl _
      have hss : s 0 + s 1 + s 2 + s 3 = 0 := by
        rcases h_step_3689.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h_step_3689.2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          rw [h0, h1, h2, h3] <;> linear_combination hsum
      have hsn : ∀ i, s i ≠ 0 := by
        intro i
        rw [h_step_2211]
        simp only [aux_sym_9590, Function.comp_apply]
        exact aux_sym_8036 _
      have hl : D (s 1 / s 3) ≠ 0 := by
        intro h0
        have h_step_18726 : lam D s = 0 := by unfold lam aux_sym_165; rw [h0, zero_div]
        apply hN.1
        rw [← hO.1, ← h_step_2211, h_step_18726, map_zero]
      unfold aux_sym_6603
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs0), ite_eq_right_of_eq_false _ _ (eq_false aux_sym_4074)]
      exact congrArg S.aux_sym_6643 (of_derivation_lem_180 D s hss hsn hl)
    · exact hz rfl

theorem sum_eq_zero_of_valuation_lem {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hu : ∑ i, u i = 0) (hb : b ∈ [u, aux_sym_648 u]) : ∑ i, aux_sym_9590 w b i = 0 := by
  have aux_sym_989 : b 0 + b 1 + b 2 + b 3 = 0 := by
    rw [Fin.sum_univ_four] at hu
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; simp only [aux_sym_648]
      simp; linear_combination hu
  unfold aux_sym_9590
  rw [Fin.sum_univ_four]
  split_ifs <;> simp [Equiv.swap_apply_def] <;> linear_combination aux_sym_989

theorem le_of_valuation_lem_456 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (aux_sym_9590 w b 0) ≤ w (aux_sym_9590 w b 1) ∧ w (aux_sym_9590 w b 2) ≤ w (aux_sym_9590 w b 3) := by
  unfold aux_sym_9590
  split_ifs with h1 h2 h2 <;> simp [Equiv.swap_apply_def] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1 | exact le_of_lt h2 | exact not_lt.1 h2

theorem le_of_valuation_lem_71 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) :
    w (a i) ≤ aux_sym_4 w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

theorem lt_of_valuation_sum_lem {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hu : ∑ i, u i = 0) (hb : b ∈ [u, aux_sym_648 u]) (h3 : ¬ w (aux_sym_9590 w b 3) = aux_sym_4 w u) :
    w (aux_sym_9590 w b 0) = aux_sym_4 w u ∧ w (aux_sym_9590 w b 1) = aux_sym_4 w u ∧ w (aux_sym_9590 w b 2) < aux_sym_4 w u ∧
      w (aux_sym_9590 w b 3) < aux_sym_4 w u := by
  set s := aux_sym_9590 w b with hs
  have hA : aux_sym_4 w s = aux_sym_4 w u := eq_of_valuation_lem_234 w u b hb
  have hle : ∀ i, w (s i) ≤ aux_sym_4 w u := fun i => hA ▸ le_of_valuation_lem_71 w s i
  obtain ⟨aux_sym_3145, h23⟩ := le_of_valuation_lem_456 w b
  rw [← hs] at aux_sym_3145 h23
  have h_step_18747 : w (s 3) < aux_sym_4 w u := lt_of_le_of_ne (hle 3) h3
  have h_step_28252 : w (s 2) < aux_sym_4 w u := lt_of_le_of_lt h23 h_step_18747
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (s i))
  have hi' : w (s i) = aux_sym_4 w u := by rw [← hA]; exact hi.symm
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := sum_eq_zero_of_valuation_lem w u b hu hb
    rwa [Fin.sum_univ_four] at this
  have h1 : w (s 1) = aux_sym_4 w u := by
    fin_cases i
    · exact le_antisymm (hle 1) (hi' ▸ aux_sym_3145)
    · exact hi'
    · exact absurd hi' (ne_of_lt h_step_28252)
    · exact absurd hi' (ne_of_lt h_step_18747)
  have h0 : w (s 0) = aux_sym_4 w u := by
    by_contra h0
    have h_step_51736 : w (s 0) < aux_sym_4 w u := lt_of_le_of_ne (hle 0) h0
    have he : s 1 = -(s 0 + s 2 + s 3) := by linear_combination hsum
    have : w (s 1) < aux_sym_4 w u := by
      rw [he, Valuation.map_neg]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h_step_51736 h_step_28252)) h_step_18747)
    exact ne_of_lt this h1
  exact ⟨h0, h1, h_step_28252, h_step_18747⟩

theorem eq_of_derivation_sum_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (u b : Fin 4 → F) (hu : ∑ i, u i = 0) (hb : b ∈ [u, aux_sym_648 u])
    (aux_sym_8036 : ∀ i, u i ≠ 0) (h3 : ¬ S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 u) (d : S.Dir) :
    S.w d (aux_sym_9590 S.aux_sym_6643 b 0) = S.w d (aux_sym_9590 S.aux_sym_6643 b 1) := by
  set s := aux_sym_9590 S.aux_sym_6643 b with hs
  obtain ⟨h0, h1, h2, h_step_54981⟩ := lt_of_valuation_sum_lem S.aux_sym_6643 u b hu hb h3
  rw [← hs] at h0 h1 h2 h_step_54981
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := sum_eq_zero_of_valuation_lem S.aux_sym_6643 u b hu hb
    rwa [Fin.sum_univ_four] at this
  have hnA : aux_sym_4 S.aux_sym_6643 u ≠ 0 := by
    intro h
    have := le_of_valuation_lem_71 S.aux_sym_6643 u 0
    rw [h] at this
    exact aux_sym_8036 0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hs1 : s 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact hnA h1.symm
  have hlt : S.aux_sym_6643 (-(s 2 + s 3)) < S.aux_sym_6643 (-s 1) := by
    rw [Valuation.map_neg, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h2 h_step_54981)
  have he : s 0 = -s 1 + -(s 2 + s 3) := by linear_combination hsum
  rw [he]
  by_cases hz : -(s 2 + s 3) = 0
  · rw [hz, add_zero, Valuation.map_neg]
  · rw [aux_eq_lem_15615 S d (neg_ne_zero.2 hs1)
      (aux_lt_lem_586 ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hs1)) (by rw [S.aux_sym_4058, S.aux_sym_4058]) hlt), Valuation.map_neg]

theorem lt_of_derivation_sum_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (u b : Fin 4 → F) (hu : ∑ i, u i = 0) (hb : b ∈ [u, aux_sym_648 u])
    (aux_sym_8036 : ∀ i, u i ≠ 0) (h3 : ¬ S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 u) (d : S.Dir) :
    aux_sym_9590 (S.w d) b 0 = aux_sym_9590 S.aux_sym_6643 b 0 ∧ aux_sym_9590 (S.w d) b 1 = aux_sym_9590 S.aux_sym_6643 b 1 ∧
      ¬ S.w d (aux_sym_9590 (S.w d) b 0) < S.w d (aux_sym_9590 (S.w d) b 1) ∧
      ¬ S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) := by
  obtain ⟨h0, h1, -, -⟩ := lt_of_valuation_sum_lem S.aux_sym_6643 u b hu hb h3
  have ht := eq_of_derivation_sum_lem_2 S u b hu hb aux_sym_8036 h3 d
  have hb01 : S.aux_sym_6643 (b 0) = S.aux_sym_6643 (b 1) := by
    unfold aux_sym_9590 at h0 h1
    split_ifs at h0 h1 <;> simp [Equiv.swap_apply_def] at h0 h1 <;> rw [h0, h1]
  have aux_sym_7917 : S.w d (b 0) = S.w d (b 1) := by
    unfold aux_sym_9590 at ht
    have hn : ¬ S.aux_sym_6643 (b 1) < S.aux_sym_6643 (b 0) := by rw [hb01]; exact lt_irrefl _
    simp only [hn, ite_false] at ht
    split_ifs at ht <;> simpa [Equiv.swap_apply_def] using ht
  have aux_sym_1930 : ¬ S.aux_sym_6643 (b 1) < S.aux_sym_6643 (b 0) := by rw [hb01]; exact lt_irrefl _
  have hnd : ¬ S.w d (b 1) < S.w d (b 0) := by rw [aux_sym_7917]; exact lt_irrefl _
  unfold aux_sym_9590
  simp only [aux_sym_1930, hnd, ite_false]
  split_ifs <;> simp [Equiv.swap_apply_def, hb01, aux_sym_7917]

theorem of_derivation_lem_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hs : s 0 + s 1 + s 2 + s 3 = 0) (aux_sym_8036 : ∀ i, s i ≠ 0)
    (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0) :
    s 0 * s 1 * s 3 * lam D s ^ 3 * aux_sym_364 D s 1 =
      s 2 * s 3 * s 1 * lam D (aux_sym_648 s) ^ 3 * aux_sym_364 D (aux_sym_648 s) 1 := by
  have h0 : s 0 = -(s 1 + s 2 + s 3) := by linear_combination hs
  have hD0 : D (s 0) = -(D (s 1) + D (s 2) + D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have h_step_24570 : D (D (s 0)) = -(D (D (s 1)) + D (D (s 2)) + D (D (s 3))) := by
    rw [hD0, map_neg, map_add, map_add]
  have hs0 := aux_sym_8036 0
  have hs1 := aux_sym_8036 1
  have aux_sym_4074 := aux_sym_8036 2
  have h_step_49251 := aux_sym_8036 3
  have hl' : s 1 * D (s 3) - s 3 * D (s 1) ≠ 0 := by
    intro h; apply hl; linear_combination -h
  simp only [aux_sym_364, aux_sym_6470, lam, aux_sym_165, aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv,
    smul_eq_mul, map_sub, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  rw [h_step_24570, hD0, h0]
  ring

theorem eq_of_derivation_lem_223 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0) (hl : lam D s ≠ 0) :
    aux_sym_3429 D δ' s 0 - aux_sym_3429 D δ s 0 = (δ' (aux_sym_6470 D s) - δ (aux_sym_6470 D s) - φ * D (aux_sym_6470 D s)) -
      (δ' (s 1 / s 3) - δ (s 1 / s 3) - φ * D (s 1 / s 3)) / (s 1 / s 3) * D (aux_sym_6470 D s) /
        lam D s := by
  have hL : lam D s = D (s 1 / s 3) / (s 1 / s 3) := rfl
  have hh : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have hD : D (s 1 / s 3) ≠ 0 := by
    intro h; apply hl; rw [hL, h, zero_div]
  simp only [aux_sym_3429, zero_mul, add_zero]
  rw [hL]
  field_simp
  ring

theorem le_of_derivation_lem_77 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0)
    (hl : lam D s ≠ 0) :
    S.aux_sym_6643 (aux_sym_3429 D (S.δ d) s 0 - aux_sym_3429 D S.δ0 s 0) ≤
      S.aux_sym_6643 2 * max (S.aux_sym_6643 (aux_sym_6470 D s)) (S.aux_sym_6643 (D (aux_sym_6470 D s) / lam D s)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  rw [eq_of_derivation_lem_223 D S.δ0 (S.δ d) φ s h1 h3 hl]
  have hh : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have e1 := hφ (aux_sym_6470 D s)
  have e2 := hφ (s 1 / s 3)
  have h2 : S.aux_sym_6643 ((S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ * D (s 1 / s 3)) / (s 1 / s 3) *
      D (aux_sym_6470 D s) / lam D s) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 (D (aux_sym_6470 D s) / lam D s) := by
    rw [mul_div_assoc, map_mul, map_div₀ _ _ (s 1 / s 3)]
    have hw : S.aux_sym_6643 (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 hh
    have : S.aux_sym_6643 (S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ * D (s 1 / s 3)) / S.aux_sym_6643 (s 1 / s 3)
        ≤ S.aux_sym_6643 2 := by
      rw [div_le_iff₀ (zero_lt_iff.2 hw)]
      have : ((2 : ℕ) : F) = 2 := by norm_num
      simpa [this] using e2
    exact mul_le_mul_left this _
  have h_step_48525 : S.aux_sym_6643 (S.δ d (aux_sym_6470 D s) - S.δ0 (aux_sym_6470 D s) - φ * D (aux_sym_6470 D s)) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 (aux_sym_6470 D s) := by
    have : ((2 : ℕ) : F) = 2 := by norm_num
    simpa [this] using e1
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · exact le_trans h_step_48525 (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans h2 (mul_le_mul_right (le_max_right _ _) _)

theorem eq_of_derivation_lem_393 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hs : s 0 + s 1 + s 2 + s 3 = 0) (aux_sym_8036 : ∀ i, s i ≠ 0)
    (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0) :
    s 0 * aux_sym_6470 D s = s 2 * aux_sym_6470 D (aux_sym_648 s) + (s 2 + s 3) := by
  have h0 : s 0 = -(s 1 + s 2 + s 3) := by linear_combination hs
  have hD0 : D (s 0) = -(D (s 1) + D (s 2) + D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have hs0 : s 1 + s 2 + s 3 ≠ 0 := by
    intro h; apply aux_sym_8036 0; rw [h0, h, neg_zero]
  have hs1 := aux_sym_8036 1
  have aux_sym_4074 := aux_sym_8036 2
  have h_step_49251 := aux_sym_8036 3
  simp only [aux_sym_6470, lam, aux_sym_165, aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Derivation.leibniz_div,
    smul_eq_mul]
  rw [hD0, h0]
  generalize s 1 = a at *
  generalize s 2 = b at *
  generalize s 3 = c at *
  generalize D a = A at *
  generalize D b = B at *
  generalize D c = C at *
  have hl' : a * C - c * A ≠ 0 := by intro h; apply hl; linear_combination -h
  field_simp
  ring

theorem eq_of_valuation_lem_369 {F : Type} [Field F] (w : Valuation F Γ) (s : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 s) = aux_sym_4 w s := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [aux_sym_648] <;> exact le_of_valuation_lem_71 w s _
  · refine Finset.sup_le fun i _ => ?_
    have h := le_of_valuation_lem_71 w (aux_sym_648 s)
    fin_cases i
    · simpa [aux_sym_648] using h 2
    · simpa [aux_sym_648] using h 3
    · simpa [aux_sym_648] using h 0
    · simpa [aux_sym_648] using h 1

theorem le_of_valuation_derivation_lem_212 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (aux_sym_8036 : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h0 : w (s 0) = aux_sym_4 w s) (h1 : w (s 1) = aux_sym_4 w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (hH : AuxNs6656 D w δ (aux_sym_648 s) Θ) :
    w (aux_sym_6470 D s) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (aux_sym_8036 i)
  obtain ⟨-, hY, hT, -, -⟩ := hH (by rw [eq_of_valuation_lem_369]; exact h1)
  have hY' : w ((s 2 + s 3) / s 1) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := hY
  have hT' : w (s 2 / s 3) * w (aux_sym_6470 D (aux_sym_648 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hY hT
  set X := w (s 3 / s 1) with h_step_37235
  set R := w (s 2 / s 3) with h_step_29834
  set T := w (aux_sym_6470 D (aux_sym_648 s)) with h_step_23456
  set Y := w ((s 2 + s 3) / s 1) with h_step_53363
  set M := max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) with hM
  have h_step_54353 : X ≠ 0 := by rw [h_step_37235, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1 : X ≤ 1 := by
    rw [h_step_37235, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1 : R ≤ 1 := by
    rw [h_step_29834, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have aux_sym_8526 := eq_of_derivation_lem_393 D s hs aux_sym_8036 hl
  have e : aux_sym_6470 D s = s 2 / s 3 * (s 3 / s 1) * aux_sym_6470 D (aux_sym_648 s) * (s 1 / s 0) +
      (s 2 + s 3) / s 1 * (s 1 / s 0) := by
    have := aux_sym_8036 0; have := aux_sym_8036 1; have := aux_sym_8036 3
    field_simp
    linear_combination aux_sym_8526
  have h_step_42554 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  have hle : w (aux_sym_6470 D s) ≤ max (R * X * T) Y := by
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max (le_of_eq ?_) (le_of_eq ?_)) <;>
      simp only [map_mul, h_step_42554, mul_one] <;> rfl
  have hP : (R * X * T) ^ 7 ≤ M := by
    have e2 : (R * X * T) ^ 7 = R ^ 6 * (X ^ 7 * (R * T ^ 7)) := by
      rw [mul_pow, mul_pow, pow_succ R 6]
      rw [mul_assoc, mul_assoc, mul_left_comm (X ^ 7), ← mul_assoc R]
    rw [e2]
    refine le_trans (mul_le_of_le_one_left' (pow_le_one' hR1 6)) ?_
    rcases le_max_iff.1 hT' with h | h
    · refine le_trans (mul_le_mul_right h _) ?_
      have aux_sym_7858 : X ^ 7 * (w 2 ^ 7 * Θ ^ 4 / X ^ 3) = w 2 ^ 7 * Θ ^ 4 * X ^ 4 := by
        rw [show X ^ 7 = X ^ 4 * X ^ 3 by rw [← pow_add], mul_comm, mul_comm (X ^ 4),
          ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 h_step_54353)]
      rw [aux_sym_7858]
      exact le_trans (mul_le_of_le_one_right' (pow_le_one' hX1 4)) (le_max_left _ _)
    · refine le_trans (mul_le_mul_right h _) ?_
      exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)
  calc w (aux_sym_6470 D s) ^ 7 ≤ (max (R * X * T) Y) ^ 7 := pow_le_pow_left' hle 7
    _ ≤ M := by
      rcases le_total (R * X * T) Y with h | h
      · rw [max_eq_right h]; exact hY'
      · rw [max_eq_left h]; exact hP

theorem aux_lt_lem_1108 {a m Θ : Γ} (h : a ^ 7 ≤ m) (hm : m ^ 4 < Θ ^ 14) : a ^ 4 < Θ ^ 2 := by
  apply lt_of_pow_lt_pow_left₀ 7 zero_le
  rw [← pow_mul, ← pow_mul]
  calc a ^ (4 * 7) = (a ^ 7) ^ 4 := by rw [← pow_mul, mul_comm]
    _ ≤ m ^ 4 := pow_le_pow_left' h 4
    _ < Θ ^ (2 * 7) := hm

theorem aux_lt_lem_1084 {c x : Γ} (hc : c < 1) (hx : x ≠ 0) : c * x < x := by
  have h := mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hx)
  rwa [one_mul] at h

theorem aux_lt_lem_426 {t Θ : Γ} (hΘ : Θ ≠ 0) (h_step_36657 : Θ < 1) (ht : t < 1) :
    (max (t ^ 7 * Θ ^ 4) (Θ ^ 7)) ^ 4 < Θ ^ 14 := by
  have h_step_24143 : Θ ^ 14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t ^ 7 * Θ ^ 4) (Θ ^ 7) with h | h
  · rw [max_eq_right h, ← pow_mul, show 7 * 4 = 14 + 14 by norm_num, pow_add]
    exact aux_lt_lem_1084 (pow_lt_one₀ zero_le h_step_36657 (by norm_num)) h_step_24143
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 4 * 4 = 2 + 14 by norm_num, pow_add, ← mul_assoc]
    apply aux_lt_lem_1084 _ h_step_24143
    have h1 : t ^ (7 * 4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2 : Θ ^ 2 ≤ 1 := pow_le_one₀ zero_le (le_of_lt h_step_36657)
    calc t ^ (7 * 4) * Θ ^ 2 ≤ t ^ (7 * 4) := mul_le_of_le_one_right' h2
      _ < 1 := h1

theorem aux_lt_lem_1213 {t Θ : Γ} (hΘ : Θ ≠ 0) (h_step_36657 : Θ < 1) (ht : t < 1) :
    (max (t ^ 14 * Θ ^ 8) (Θ ^ 14)) ^ 4 < Θ ^ 14 := by
  have h_step_24143 : Θ ^ 14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t ^ 14 * Θ ^ 8) (Θ ^ 14) with h | h
  · rw [max_eq_right h, ← pow_mul, show 14 * 4 = 42 + 14 by norm_num, pow_add]
    exact aux_lt_lem_1084 (pow_lt_one₀ zero_le h_step_36657 (by norm_num)) h_step_24143
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 8 * 4 = 18 + 14 by norm_num, pow_add, ← mul_assoc]
    apply aux_lt_lem_1084 _ h_step_24143
    have h1 : t ^ (14 * 4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2 : Θ ^ 18 ≤ 1 := pow_le_one₀ zero_le (le_of_lt h_step_36657)
    calc t ^ (14 * 4) * Θ ^ 18 ≤ t ^ (14 * 4) := mul_le_of_le_one_right' h2
      _ < 1 := h1

theorem eq_of_derivation_lem_273 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0) : lam D (aux_sym_648 s) = -lam D s := by
  have aux_sym_4153 : aux_sym_648 s 1 = s 3 := rfl
  have aux_sym_8664 : aux_sym_648 s 3 = s 1 := rfl
  simp only [lam, aux_sym_165]
  rw [aux_sym_4153, aux_sym_8664]
  simp only [Derivation.leibniz_div, smul_eq_mul]
  generalize s 1 = a at *
  generalize s 3 = c at *
  generalize D a = A
  generalize D c = C
  field_simp
  ring

theorem eq_of_valuation_lem_49 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) : w 7 = 1 := by
  have h_step_21241 : w 8 < w (-1) := by
    rw [Valuation.map_neg, map_one, show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have := Valuation.map_add_eq_of_lt_left w h_step_21241
  rwa [show (-1 + 8 : F) = 7 by norm_num, Valuation.map_neg, map_one] at this

theorem aux_lt_lem_654 {R X Z Θ t : Γ} (hR1 : R ≤ 1) (hX1 : X ≤ 1)
    (hz : R * X ^ 2 * Z ^ 4 ≤ t ^ 4 * Θ ^ 2) (ht : t < 1) (hΘ : Θ ≠ 0) :
    (R * X * Z) ^ 4 < Θ ^ 2 := by
  calc (R * X * Z) ^ 4 = R ^ 3 * X ^ 2 * (R * X ^ 2 * Z ^ 4) := by
        rw [mul_pow, mul_pow, pow_succ R 3, show X ^ 4 = X ^ 2 * X ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ R * X ^ 2 * Z ^ 4 := mul_le_of_le_one_left'
        (mul_le_one' (pow_le_one' hR1 3) (pow_le_one' hX1 2))
    _ ≤ t ^ 4 * Θ ^ 2 := hz
    _ < Θ ^ 2 := aux_lt_lem_1084 (pow_lt_one₀ zero_le ht (by norm_num)) (pow_ne_zero _ hΘ)

theorem aux_lt_lem_49 {R X T Θ t : Γ} (hR1 : R ≤ 1) (hX1 : X ≤ 1) (h_step_54353 : X ≠ 0)
    (hT : R * T ^ 7 ≤ max (t ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7)) (ht : t < 1) (hΘ : Θ ≠ 0)
    (h_step_36657 : Θ < 1) : (R * X * T ^ 2) ^ 4 < Θ ^ 2 := by
  refine aux_lt_lem_1108 ?_ (aux_lt_lem_1213 hΘ h_step_36657 ht)
  calc (R * X * T ^ 2) ^ 7 = R ^ 5 * (X ^ 7 * (R * T ^ 7) ^ 2) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul,
          show R ^ 7 = R ^ 5 * R ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ X ^ 7 * (R * T ^ 7) ^ 2 := mul_le_of_le_one_left' (pow_le_one' hR1 5)
    _ ≤ max (t ^ 14 * Θ ^ 8) (Θ ^ 14) := by
        rcases le_max_iff.1 hT with h | h
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          have aux_sym_755 : X ^ 7 * (t ^ 7 * Θ ^ 4 / X ^ 3) ^ 2 = X * (t ^ 14 * Θ ^ 8) := by
            rw [div_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
              show X ^ 7 = X * X ^ (3 * 2) by rw [← pow_succ'], mul_assoc,
              mul_div_cancel₀ _ (pow_ne_zero _ h_step_54353)]
          rw [aux_sym_755]
          exact le_trans (mul_le_of_le_one_left' hX1) (le_max_left _ _)
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          rw [← pow_mul]
          exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)

theorem lt_of_valuation_derivation_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (aux_sym_8036 : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h0 : w (s 0) = aux_sym_4 w s) (h1 : w (s 1) = aux_sym_4 w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (hH : AuxNs6656 D w δ (aux_sym_648 s) Θ) (hΘ : Θ ≠ 0) (h_step_36657 : Θ < 1)
    (h2 : w 2 < 1) (hz : aux_sym_6603 D w (aux_sym_648 s) ≤ w 2 ^ 4 * Θ ^ 2) :
    w (aux_sym_364 D s 1) ^ 4 < Θ ^ 2 := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (aux_sym_8036 i)
  have hs0 := aux_sym_8036 0
  have hs1 := aux_sym_8036 1
  have aux_sym_4074 := aux_sym_8036 2
  have h_step_49251 := aux_sym_8036 3
  obtain ⟨-, -, hT, -, -⟩ := hH (by rw [eq_of_valuation_lem_369]; exact h1)
  have hT' : w (s 2 / s 3) * w (aux_sym_6470 D (aux_sym_648 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hT
  set c : F := if w (s 2) < w (s 3) then 1 / 7 else 1 with hc
  have hz' : w (s 2 / s 3) * w (s 3 / s 1) ^ 2 * w (aux_sym_364 D (aux_sym_648 s) c) ^ 4 ≤ w 2 ^ 4 * Θ ^ 2 := by
    have e : s 2 * s 3 * s 1 * aux_sym_364 D (aux_sym_648 s) c ^ 4 / s 0 ^ 3 =
        s 2 / s 3 * (s 3 / s 1) ^ 2 * aux_sym_364 D (aux_sym_648 s) c ^ 4 * (s 1 / s 0) ^ 3 := by
      field_simp
    have h_step_42554 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
    have hz2 : aux_sym_6603 D w (aux_sym_648 s) = w (s 2 * s 3 * s 1 * aux_sym_364 D (aux_sym_648 s) c ^ 4 / s 0 ^ 3) := rfl
    rw [hz2, e, map_mul, map_pow w (s 1 / s 0), h_step_42554, one_pow, mul_one, map_mul, map_mul,
      map_pow, map_pow] at hz
    exact hz
  have h_step_17229 : lam D s ≠ 0 := by
    intro h_step_51736
    apply hl
    have : D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := h_step_51736
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 h_step_49251)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero h_step_49251))
    · simpa [smul_eq_mul] using h''
  have hwr := of_derivation_lem_5 D s hs aux_sym_8036 hl
  rw [eq_of_derivation_lem_273 D s hs1 h_step_49251] at hwr
  have e2 : aux_sym_364 D (aux_sym_648 s) 1 = aux_sym_364 D (aux_sym_648 s) c + (1 - c) * aux_sym_6470 D (aux_sym_648 s) ^ 2 := by
    simp only [aux_sym_364]; ring
  have hk : s 0 * aux_sym_364 D s 1 + s 2 * aux_sym_364 D (aux_sym_648 s) 1 = 0 := by
    have aux_sym_6142 : (s 1 * s 3 * lam D s ^ 3) * (s 0 * aux_sym_364 D s 1 + s 2 * aux_sym_364 D (aux_sym_648 s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 aux_sym_6142 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 h_step_49251) (pow_ne_zero _ h_step_17229))
    · exact h
  have aux_sym_7858 : aux_sym_364 D s 1 = -(s 2 / s 3 * (s 3 / s 1) * (s 1 / s 0)) *
      (aux_sym_364 D (aux_sym_648 s) c + (1 - c) * aux_sym_6470 D (aux_sym_648 s) ^ 2) := by
    rw [← e2, show s 2 / s 3 * (s 3 / s 1) * (s 1 / s 0) = s 2 / s 0 by field_simp]
    field_simp
    linear_combination hk
  have h_step_42554 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  set X := w (s 3 / s 1) with h_step_37235
  set R := w (s 2 / s 3) with h_step_29834
  set T := w (aux_sym_6470 D (aux_sym_648 s)) with h_step_23456
  set Z := w (aux_sym_364 D (aux_sym_648 s) c) with h_step_38057
  have h_step_54353 : X ≠ 0 := by rw [h_step_37235, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1 : X ≤ 1 := by
    rw [h_step_37235, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1 : R ≤ 1 := by
    rw [h_step_29834, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have hc1 : w (1 - c) ≤ 1 := by
    rw [hc]
    split_ifs
    · have h7 := eq_of_valuation_lem_49 w h2
      have h_step_21577 : (7 : F) ≠ 0 := by
        intro h; rw [h, map_zero] at h7; exact zero_ne_one h7
      refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_eq (map_one w)) (le_of_eq ?_))
      rw [map_div₀, map_one, h7, div_one]
    · rw [sub_self, map_zero]; exact zero_le
  have hle : w (aux_sym_364 D s 1) ≤ max (R * X * Z) (R * X * T ^ 2) := by
    rw [aux_sym_7858, map_mul, Valuation.map_neg, map_mul, map_mul, h_step_42554, mul_one]
    refine le_trans (mul_le_mul_right (Valuation.map_add _ _ _) _) ?_
    rcases le_total (w (aux_sym_364 D (aux_sym_648 s) c)) (w ((1 - c) * aux_sym_6470 D (aux_sym_648 s) ^ 2)) with h | h
    · rw [max_eq_right h]
      refine le_trans ?_ (le_max_right _ _)
      rw [map_mul, map_pow]
      exact mul_le_mul_right (mul_le_of_le_one_left' hc1) _
    · rw [max_eq_left h]; exact le_max_left _ _
  have h_step_31734 : w 8 < 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hA : (R * X * Z) ^ 4 < Θ ^ 2 := aux_lt_lem_654 hR1 hX1 hz' h2 hΘ
  have hB : (R * X * T ^ 2) ^ 4 < Θ ^ 2 := aux_lt_lem_49 hR1 hX1 h_step_54353 hT' h2 hΘ h_step_36657
  calc w (aux_sym_364 D s 1) ^ 4 ≤ (max (R * X * Z) (R * X * T ^ 2)) ^ 4 := pow_le_pow_left' hle 4
    _ < Θ ^ 2 := by
      rcases le_total (R * X * Z) (R * X * T ^ 2) with h | h
      · rw [max_eq_right h]; exact hB
      · rw [max_eq_left h]; exact hA

theorem ne_zero_of_valuation_lem_23 {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (aux_sym_8036 : ∀ i, u i ≠ 0) (hb : b ∈ [u, aux_sym_648 u]) (i : Fin 4) : aux_sym_9590 w b i ≠ 0 := by
  have hb' : ∀ j, b j ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact aux_sym_8036
    · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact aux_sym_8036 _
  unfold aux_sym_9590
  exact hb' _

theorem aux_eq_lem_1465 {F : Type} (s : Fin 4 → F) : aux_sym_648 (aux_sym_648 s) = s := by
  funext i; fin_cases i <;> rfl

theorem ne_zero_of_derivation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hl : lam D s ≠ 0) : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0 := by
  intro h; apply hl
  simp only [lam, aux_sym_165, Derivation.leibniz_div, smul_eq_mul, h, mul_zero, zero_div]

theorem aux_lt_lem_520 {a b c : Γ} (ha : a ^ 4 < c) (hb : b ^ 4 < c) : (max a b) ^ 4 < c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem lt_of_valuation_derivation_lem_64 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (Θ : Γ) (aux_sym_8036 : ∀ i, s i ≠ 0)
    (h0 : w (s 0) = aux_sym_4 w s) (h1 : w (s 1) = aux_sym_4 w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (h2 : w 2 < 1) (hΘ : Θ ≠ 0) (hz : aux_sym_6603 D w s ≤ w 2 ^ 4 * Θ ^ 2) :
    w (aux_sym_364 D s 1) ^ 4 < Θ ^ 2 := by
  have hs0 := aux_sym_8036 0
  have hs1 := aux_sym_8036 1
  have aux_sym_4074 := aux_sym_8036 2
  have h_step_49251 := aux_sym_8036 3
  have hc : ¬ w (s 0) < w (s 1) := by rw [h0, h1]; exact lt_irrefl _
  have hz2 : aux_sym_6603 D w s = w (s 0 * s 1 * s 3 * aux_sym_364 D s 1 ^ 4 / s 2 ^ 3) := by
    simp only [aux_sym_6603, hc, ite_false]
  have e : aux_sym_364 D s 1 ^ 4 = s 0 * s 1 * s 3 * aux_sym_364 D s 1 ^ 4 / s 2 ^ 3 *
      (s 2 ^ 3 / (s 0 * s 1 * s 3)) := by
    field_simp
  have h_step_41701 : w (s 2) ≤ w (s 0) := by rw [h0, ← h1]; exact le_trans h23 h3
  have h21 : w (s 2) ≤ w (s 1) := le_trans h23 h3
  have hq : w (s 2 ^ 3 / (s 0 * s 1 * s 3)) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
      (mul_ne_zero (mul_ne_zero hs0 hs1) h_step_49251))), map_pow, map_mul, map_mul]
    calc w (s 2) ^ 3 = w (s 2) * w (s 2) * w (s 2) := by rw [pow_succ, pow_two]
      _ ≤ w (s 0) * w (s 1) * w (s 3) := mul_le_mul' (mul_le_mul' h_step_41701 h21) h23
  have h_step_31734 : w 8 < 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  calc w (aux_sym_364 D s 1) ^ 4 = w (aux_sym_364 D s 1 ^ 4) := (map_pow _ _ _).symm
    _ = w (s 0 * s 1 * s 3 * aux_sym_364 D s 1 ^ 4 / s 2 ^ 3) * w (s 2 ^ 3 / (s 0 * s 1 * s 3)) := by
        conv_lhs => rw [e]
        rw [map_mul]
    _ ≤ w (s 0 * s 1 * s 3 * aux_sym_364 D s 1 ^ 4 / s 2 ^ 3) := mul_le_of_le_one_right' hq
    _ ≤ w 2 ^ 4 * Θ ^ 2 := by rw [← hz2]; exact hz
    _ < Θ ^ 2 := aux_lt_lem_1084 (pow_lt_one₀ zero_le h2 (by norm_num)) (pow_ne_zero _ hΘ)

theorem lt_of_derivation_lem_51 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (S : aux_sym_348 2 K F D) {L Θ : Γ} (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hY : auxDef_10785 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, aux_sym_648 u]) (hmax : aux_sym_7712 D S.aux_sym_6643 S.δ0 b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u)
    (d : S.Dir) (h3 : ¬ S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 u) (hs : aux_sym_9590 (S.w d) b = aux_sym_9590 S.aux_sym_6643 b) :
    S.w d (aux_sym_9590 (S.w d) b 0 * aux_sym_9590 (S.w d) b 1 * aux_sym_3429 D (S.δ d) (aux_sym_9590 (S.w d) b)
      (if S.w d (aux_sym_9590 (S.w d) b 0) < S.w d (aux_sym_9590 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (aux_sym_9590 S.aux_sym_6643 b 0 * aux_sym_9590 S.aux_sym_6643 b 1 * aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b)
      (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then 1 / 7 else 0) ^ 4) := by
  have hsum : ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := lt_of_derivation_sum_lem S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  have hsne : ∀ i, aux_sym_9590 S.aux_sym_6643 b i ≠ 0 := ne_zero_of_valuation_lem_23 S.aux_sym_6643 u b hu.ne hb
  have h_step_6837 : aux_sym_9590 S.aux_sym_6643 b 0 + aux_sym_9590 S.aux_sym_6643 b 1 + aux_sym_9590 S.aux_sym_6643 b 2 + aux_sym_9590 S.aux_sym_6643 b 3 = 0 := by
    have := sum_eq_zero_of_valuation_lem S.aux_sym_6643 u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, aux_sym_9222⟩ := lt_of_valuation_sum_lem S.aux_sym_6643 u b hsum hb h3
  have hA : aux_sym_4 S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b) = aux_sym_4 S.aux_sym_6643 u := eq_of_valuation_lem_234 S.aux_sym_6643 u b hb
  obtain ⟨-, h23⟩ := le_of_valuation_lem_456 S.aux_sym_6643 b
  have h_step_22072 : u ∈ [u, aux_sym_648 u] := by simp
  have h_step_35348 : AuxNs6656 D S.aux_sym_6643 S.δ0 (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 b)) Θ ∧ lam D (aux_sym_9590 S.aux_sym_6643 b) ≠ 0 ∧
      (aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b) ∨
        aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 b))) := by
    obtain ⟨h_step_14704, -, -, -, -, ⟨aux_sym_6910, -, h_step_6656, h_step_43708⟩, -⟩ := hN
    have h_step_17229 : lam D (aux_sym_9590 S.aux_sym_6643 u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at aux_sym_6910; exact h_step_14704 aux_sym_6910.symm
    have h_step_50665 : aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 u) ∨
        aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u)) := by
      unfold aux_sym_5578; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨h_step_43708, h_step_17229, h_step_50665⟩
    · rw [List.mem_singleton.1 h, eq_of_valuation_lem_386, aux_eq_lem_1465,
        eq_of_derivation_lem_273 D _ (ne_zero_of_valuation_lem_23 S.aux_sym_6643 u u hu.ne h_step_22072 1)
          (ne_zero_of_valuation_lem_23 S.aux_sym_6643 u u hu.ne h_step_22072 3)]
      exact ⟨h_step_6656, neg_ne_zero.2 h_step_17229, h_step_50665.symm⟩
  set s := aux_sym_9590 S.aux_sym_6643 b with aux_sym_4289
  have h_step_51736 : S.aux_sym_6643 (s 0) = aux_sym_4 S.aux_sym_6643 s := by rw [hA]; exact t0
  have h_step_48525 : S.aux_sym_6643 (s 1) = aux_sym_4 S.aux_sym_6643 s := by rw [hA]; exact t1
  have h31 : S.aux_sym_6643 (s 3) ≤ S.aux_sym_6643 (s 1) := by rw [t1]; exact le_of_lt aux_sym_9222
  obtain ⟨-, -, h_step_23845, -, h_step_8675, -, -⟩ := hN
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_36657 : Θ < 1 := h_step_8675
  have hl := ne_zero_of_derivation_lem_10 D s h_step_35348.2.1
  have htA : S.aux_sym_6643 (aux_sym_6470 D s) ^ 4 < Θ ^ 2 := aux_lt_lem_1108
    (le_of_valuation_derivation_lem_212 D S.aux_sym_6643 S.δ0 s Θ h_step_6837 hsne hl h_step_51736 h_step_48525 h23 h31 h_step_35348.1)
    (aux_lt_lem_426 h_step_23845 h_step_36657 aux_sym_5848)
  have aux_sym_1439 : S.aux_sym_6643 (aux_sym_364 D s 1) ^ 4 < Θ ^ 2 := by
    rcases h_step_35348.2.2 with h | h
    · exact lt_of_valuation_derivation_lem_64 D S.aux_sym_6643 s Θ hsne h_step_51736 h_step_48525 h23 h31 aux_sym_5848 h_step_23845 (by rw [← h]; exact aux_sym_5944.1)
    · exact lt_of_valuation_derivation_lem_20 D S.aux_sym_6643 S.δ0 s Θ h_step_6837 hsne hl h_step_51736 h_step_48525 h23 h31 h_step_35348.1 h_step_23845 h_step_36657 aux_sym_5848
        (by rw [← h]; exact aux_sym_5944.1)
  have h_step_46097 : S.aux_sym_6643 (aux_sym_6470 D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le h_step_36657 (by norm_num))))
  have aux_sym_1682 : D (aux_sym_6470 D s) / lam D s = aux_sym_364 D s 1 - aux_sym_6470 D s - aux_sym_6470 D s ^ 2 := by simp only [aux_sym_364]; ring
  have h_step_21322 : S.aux_sym_6643 (D (aux_sym_6470 D s) / lam D s) ^ 4 < Θ ^ 2 := by
    rw [aux_sym_1682]
    have hsq : S.aux_sym_6643 (aux_sym_6470 D s ^ 2) ≤ S.aux_sym_6643 (aux_sym_6470 D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' h_step_46097
    have hle : S.aux_sym_6643 (aux_sym_364 D s 1 - aux_sym_6470 D s - aux_sym_6470 D s ^ 2) ≤ max (S.aux_sym_6643 (aux_sym_364 D s 1)) (S.aux_sym_6643 (aux_sym_6470 D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (aux_lt_lem_520 aux_sym_1439 htA)
  have hM : (max (S.aux_sym_6643 (aux_sym_6470 D s)) (S.aux_sym_6643 (D (aux_sym_6470 D s) / lam D s))) ^ 4 < Θ ^ 2 :=
    aux_lt_lem_520 htA h_step_21322
  have hnA : aux_sym_4 S.aux_sym_6643 s ≠ 0 := by
    rw [← h_step_51736]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc : S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ S.aux_sym_6643 (aux_sym_3429 D S.δ0 s 0) ^ 4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e : aux_sym_7712 D S.aux_sym_6643 S.δ0 b = S.aux_sym_6643 (aux_sym_3429 D S.δ0 s 0) ^ 4 := by
      show S.aux_sym_6643 (s 0 * s 1 * aux_sym_3429 D S.δ0 s (if S.aux_sym_6643 (s 0) < S.aux_sym_6643 (s 1) then 1 / 7 else 0) ^ 4) /
        aux_sym_4 S.aux_sym_6643 s ^ 2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, h_step_51736, h_step_48525, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  have h_step_51817 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_15702
  have hlt : S.aux_sym_6643 2 * max (S.aux_sym_6643 (aux_sym_6470 D s)) (S.aux_sym_6643 (D (aux_sym_6470 D s) / lam D s)) <
      S.aux_sym_6643 (aux_sym_3429 D S.δ0 s 0) := by
    apply lt_of_pow_lt_pow_left₀ 4 zero_le
    rw [mul_pow]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hM (zero_lt_iff.2 (pow_ne_zero 4 h_step_51817))) hyc
  have aux_sym_4717 := le_of_derivation_lem_77 S d s (hsne 1) (hsne 3) h_step_35348.2.1
  have h_step_24675 : aux_sym_3429 D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt; exact not_lt_of_ge zero_le hlt
  have hx : s 0 * s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases h_step_24935 : aux_sym_3429 D (S.δ d) s 0 - aux_sym_3429 D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 h_step_24935]
  · exact eq_of_derivation_lem_770 S d (s 0 * s 1) (aux_sym_3429 D (S.δ d) s 0) (aux_sym_3429 D S.δ0 s 0) hx h_step_24675
      (aux_lt_lem_586 ((Valuation.ne_zero_iff _).2 h_step_24935) ((Valuation.ne_zero_iff _).2 h_step_24675)
        (by rw [S.aux_sym_4058, S.aux_sym_4058]) (lt_of_le_of_lt aux_sym_4717 hlt))

theorem lt_of_valuation_lem_135 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_9590 w b 2 = (if w (b 3) < w (b 2) then b 3 else b 2) ∧
      aux_sym_9590 w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold aux_sym_9590; split_ifs <;> simp [Equiv.swap_apply_def]

theorem lt_of_derivation_lem_29 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (b : Fin 4 → F) (aux_sym_8036 : ∀ i, b i ≠ 0) (d : S.Dir)
    (h0 : aux_sym_9590 (S.w d) b 0 = aux_sym_9590 S.aux_sym_6643 b 0) (h1 : aux_sym_9590 (S.w d) b 1 = aux_sym_9590 S.aux_sym_6643 b 1)
    (hs : aux_sym_9590 (S.w d) b ≠ aux_sym_9590 S.aux_sym_6643 b) :
    S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 2) = S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) ∧
      S.w d (aux_sym_9590 S.aux_sym_6643 b 3) < S.w d (aux_sym_9590 S.aux_sym_6643 b 2) ∧
      aux_sym_9590 (S.w d) b = aux_sym_9590 S.aux_sym_6643 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)) := by
  have hlt : ∀ {i j : Fin 4}, S.aux_sym_6643 (b i) < S.aux_sym_6643 (b j) → S.w d (b i) < S.w d (b j) := by
    intro i j h
    apply aux_lt_lem_1332 ((Valuation.ne_zero_iff _).2 (aux_sym_8036 j))
    rw [S.size, S.size]
    exact aux_lt_lem_586 ((Valuation.ne_zero_iff _).2 (aux_sym_8036 i)) ((Valuation.ne_zero_iff _).2 (aux_sym_8036 j))
      (by rw [S.aux_sym_4058, S.aux_sym_4058]) h
  obtain ⟨d2, d3⟩ := lt_of_valuation_lem_135 (S.w d) b
  obtain ⟨c2, aux_sym_10146⟩ := lt_of_valuation_lem_135 S.aux_sym_6643 b
  have key : ¬ S.aux_sym_6643 (b 3) < S.aux_sym_6643 (b 2) ∧ S.w d (b 3) < S.w d (b 2) := by
    by_contra hc
    apply hs
    have h_step_23490 : aux_sym_9590 (S.w d) b 2 = aux_sym_9590 S.aux_sym_6643 b 2 ∧ aux_sym_9590 (S.w d) b 3 = aux_sym_9590 S.aux_sym_6643 b 3 := by
      rw [d2, d3, c2, aux_sym_10146]
      by_cases hc0 : S.aux_sym_6643 (b 3) < S.aux_sym_6643 (b 2)
      · simp [hc0, hlt hc0]
      · have hcd : ¬ S.w d (b 3) < S.w d (b 2) := fun h => hc ⟨hc0, h⟩
        simp [hc0, hcd]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h_step_23490.1
    · exact h_step_23490.2
  obtain ⟨hc0, hcd⟩ := key
  have h_step_2177 : S.aux_sym_6643 (b 2) = S.aux_sym_6643 (b 3) := by
    rcases lt_or_eq_of_le (not_lt.1 hc0) with h | h
    · exact absurd (hlt h) (not_lt.2 (le_of_lt hcd))
    · exact h
  rw [c2, aux_sym_10146]
  simp only [hc0, ite_false]
  refine ⟨h_step_2177, hcd, ?_⟩
  funext i
  fin_cases i
  · simpa [Equiv.swap_apply_def] using h0
  · simpa [Equiv.swap_apply_def] using h1
  · simp [d2, aux_sym_10146, hc0, hcd]
  · simp [d3, c2, hc0, hcd]

theorem ne_zero_of_derivation_lem_24 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (S : aux_sym_348 2 K F D) {L Θ : Γ} (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hY : auxDef_10785 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, aux_sym_648 u]) (hmax : aux_sym_7712 D S.aux_sym_6643 S.δ0 b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u)
    (h3 : ¬ S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 u) :
    AuxNs6656 D S.aux_sym_6643 S.δ0 (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 b)) Θ ∧ lam D (aux_sym_9590 S.aux_sym_6643 b) ≠ 0 ∧
      (aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b) ∨ aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 b))) ∧
      S.aux_sym_6643 (aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b)) ^ 4 < Θ ^ 2 ∧
      S.aux_sym_6643 (D (aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b)) / lam D (aux_sym_9590 S.aux_sym_6643 b)) ^ 4 < Θ ^ 2 ∧
      S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ S.aux_sym_6643 (aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b) 0) ^ 4 := by
  have hsum : ∑ i, u i = 0 := hu.eq
  have hsne : ∀ i, aux_sym_9590 S.aux_sym_6643 b i ≠ 0 := ne_zero_of_valuation_lem_23 S.aux_sym_6643 u b hu.ne hb
  have h_step_6837 : aux_sym_9590 S.aux_sym_6643 b 0 + aux_sym_9590 S.aux_sym_6643 b 1 + aux_sym_9590 S.aux_sym_6643 b 2 + aux_sym_9590 S.aux_sym_6643 b 3 = 0 := by
    have := sum_eq_zero_of_valuation_lem S.aux_sym_6643 u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, aux_sym_9222⟩ := lt_of_valuation_sum_lem S.aux_sym_6643 u b hsum hb h3
  have hc0 : ¬ S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) := by rw [t0, t1]; exact lt_irrefl _
  have hA : aux_sym_4 S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b) = aux_sym_4 S.aux_sym_6643 u := eq_of_valuation_lem_234 S.aux_sym_6643 u b hb
  obtain ⟨-, h23⟩ := le_of_valuation_lem_456 S.aux_sym_6643 b
  have h_step_22072 : u ∈ [u, aux_sym_648 u] := by simp
  have h_step_35348 : AuxNs6656 D S.aux_sym_6643 S.δ0 (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 b)) Θ ∧ lam D (aux_sym_9590 S.aux_sym_6643 b) ≠ 0 ∧
      (aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b) ∨
        aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 b))) := by
    obtain ⟨h_step_14704, -, -, -, -, ⟨aux_sym_6910, -, h_step_6656, h_step_43708⟩, -⟩ := hN
    have h_step_17229 : lam D (aux_sym_9590 S.aux_sym_6643 u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at aux_sym_6910; exact h_step_14704 aux_sym_6910.symm
    have h_step_50665 : aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 u) ∨
        aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_648 (aux_sym_9590 S.aux_sym_6643 u)) := by
      unfold aux_sym_5578; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨h_step_43708, h_step_17229, h_step_50665⟩
    · rw [List.mem_singleton.1 h, eq_of_valuation_lem_386, aux_eq_lem_1465,
        eq_of_derivation_lem_273 D _ (ne_zero_of_valuation_lem_23 S.aux_sym_6643 u u hu.ne h_step_22072 1)
          (ne_zero_of_valuation_lem_23 S.aux_sym_6643 u u hu.ne h_step_22072 3)]
      exact ⟨h_step_6656, neg_ne_zero.2 h_step_17229, h_step_50665.symm⟩
  refine ⟨h_step_35348.1, h_step_35348.2.1, h_step_35348.2.2, ?_⟩
  set s := aux_sym_9590 S.aux_sym_6643 b with aux_sym_4289
  have h_step_51736 : S.aux_sym_6643 (s 0) = aux_sym_4 S.aux_sym_6643 s := by rw [hA]; exact t0
  have h_step_48525 : S.aux_sym_6643 (s 1) = aux_sym_4 S.aux_sym_6643 s := by rw [hA]; exact t1
  have h31 : S.aux_sym_6643 (s 3) ≤ S.aux_sym_6643 (s 1) := by rw [t1]; exact le_of_lt aux_sym_9222
  obtain ⟨-, -, h_step_23845, -, h_step_8675, -, -⟩ := hN
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_36657 : Θ < 1 := h_step_8675
  have hl := ne_zero_of_derivation_lem_10 D s h_step_35348.2.1
  have htA : S.aux_sym_6643 (aux_sym_6470 D s) ^ 4 < Θ ^ 2 := aux_lt_lem_1108
    (le_of_valuation_derivation_lem_212 D S.aux_sym_6643 S.δ0 s Θ h_step_6837 hsne hl h_step_51736 h_step_48525 h23 h31 h_step_35348.1)
    (aux_lt_lem_426 h_step_23845 h_step_36657 aux_sym_5848)
  have aux_sym_1439 : S.aux_sym_6643 (aux_sym_364 D s 1) ^ 4 < Θ ^ 2 := by
    rcases h_step_35348.2.2 with h | h
    · exact lt_of_valuation_derivation_lem_64 D S.aux_sym_6643 s Θ hsne h_step_51736 h_step_48525 h23 h31 aux_sym_5848 h_step_23845 (by rw [← h]; exact aux_sym_5944.1)
    · exact lt_of_valuation_derivation_lem_20 D S.aux_sym_6643 S.δ0 s Θ h_step_6837 hsne hl h_step_51736 h_step_48525 h23 h31 h_step_35348.1 h_step_23845 h_step_36657 aux_sym_5848
        (by rw [← h]; exact aux_sym_5944.1)
  have h_step_46097 : S.aux_sym_6643 (aux_sym_6470 D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le h_step_36657 (by norm_num))))
  have aux_sym_1682 : D (aux_sym_6470 D s) / lam D s = aux_sym_364 D s 1 - aux_sym_6470 D s - aux_sym_6470 D s ^ 2 := by simp only [aux_sym_364]; ring
  have h_step_21322 : S.aux_sym_6643 (D (aux_sym_6470 D s) / lam D s) ^ 4 < Θ ^ 2 := by
    rw [aux_sym_1682]
    have hsq : S.aux_sym_6643 (aux_sym_6470 D s ^ 2) ≤ S.aux_sym_6643 (aux_sym_6470 D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' h_step_46097
    have hle : S.aux_sym_6643 (aux_sym_364 D s 1 - aux_sym_6470 D s - aux_sym_6470 D s ^ 2) ≤ max (S.aux_sym_6643 (aux_sym_364 D s 1)) (S.aux_sym_6643 (aux_sym_6470 D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (aux_lt_lem_520 aux_sym_1439 htA)
  have hnA : aux_sym_4 S.aux_sym_6643 s ≠ 0 := by
    rw [← h_step_51736]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc : S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ S.aux_sym_6643 (aux_sym_3429 D S.δ0 s 0) ^ 4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e : aux_sym_7712 D S.aux_sym_6643 S.δ0 b = S.aux_sym_6643 (aux_sym_3429 D S.δ0 s 0) ^ 4 := by
      show S.aux_sym_6643 (s 0 * s 1 * aux_sym_3429 D S.δ0 s (if S.aux_sym_6643 (s 0) < S.aux_sym_6643 (s 1) then 1 / 7 else 0) ^ 4) /
        aux_sym_4 S.aux_sym_6643 s ^ 2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, h_step_51736, h_step_48525, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  exact ⟨htA, h_step_21322, hyc⟩

namespace ValuationDerivationNs8

theorem le_of_valuation_derivation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (aux_sym_8036 : ∀ i, s i ≠ 0)
    (h1 : w (s 1) = aux_sym_4 w s) (h23 : w (s 2) = w (s 3)) (aux_sym_1264 : w (s 2 + s 3) = w (s 3))
    (hH : AuxNs6656 D w δ (aux_sym_648 s) Θ) (h_step_36657 : Θ < 1) (h2 : w 2 < 1) :
    w (s 3 / s 1) = Θ ∧ w (aux_sym_6470 D (aux_sym_648 s)) < 1 ∧ w (aux_sym_8124 D δ (aux_sym_648 s)) ≤ 1 := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (aux_sym_8036 i)
  obtain ⟨-, -, hT, aux_sym_5952, hE⟩ := hH (by rw [eq_of_valuation_lem_369]; exact h1)
  have hc : ¬ w (aux_sym_648 s 0 + aux_sym_648 s 1) < w (aux_sym_648 s 1) := by
    change ¬ w (s 2 + s 3) < w (s 3)
    rw [aux_sym_1264]; exact lt_irrefl _
  rw [if_neg hc] at hE
  change w (s 3 / s 1) = Θ at hE
  have hT' : w (s 2 / s 3) * w (aux_sym_6470 D (aux_sym_648 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  have hJ' : w ((s 2 / s 3) ^ 2 * aux_sym_8124 D δ (aux_sym_648 s) ^ 14) ≤ max (w 2 ^ 7) (w (s 2 / s 3) ^ 2) :=
    aux_sym_5952
  clear hT aux_sym_5952
  have hR : w (s 2 / s 3) = 1 := by rw [map_div₀, h23, div_self (hw 3)]
  have h_step_23845 : Θ ≠ 0 := by
    rw [← hE, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have h_step_19903 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le' h2 (by norm_num)
  refine ⟨hE, ?_, ?_⟩
  · rw [hR, one_mul, hE] at hT'
    have e : w 2 ^ 7 * Θ ^ 4 / Θ ^ 3 = w 2 ^ 7 * Θ := by
      rw [mul_div_assoc, pow_succ Θ 3, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_step_23845)]
    rw [e] at hT'
    have hm : max (w 2 ^ 7 * Θ) (Θ ^ 7) < 1 := by
      refine max_lt ?_ (pow_lt_one₀ zero_le' h_step_36657 (by norm_num))
      calc w 2 ^ 7 * Θ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl h_step_36657.le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := h_step_19903
    by_contra h
    push_neg at h
    exact absurd (lt_of_le_of_lt hT' hm) (not_lt.2 (one_le_pow₀ h))
  · rw [map_mul, map_pow, map_pow, hR, one_pow, one_mul, max_eq_right h_step_19903.le] at hJ'
    by_contra h
    push_neg at h
    exact absurd hJ' (not_le.2 (one_lt_pow₀ h (by norm_num)))

theorem eq_of_derivation_lem_371 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (h_step_2177 : S.aux_sym_6643 g = S.aux_sym_6643 h) (hlt : S.w d h < S.w d g) : S.aux_sym_6643 (g + h) = S.aux_sym_6643 h := by
  by_contra aux_sym_8036
  have hle : S.aux_sym_6643 (g + h) ≤ S.aux_sym_6643 h := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq h_step_2177) le_rfl)
  have h_step_14694 : S.aux_sym_6643 (g + h) < S.aux_sym_6643 (-h) := by
    rw [Valuation.map_neg]; exact lt_of_le_of_ne hle aux_sym_8036
  have he : g = -h + (g + h) := by ring
  by_cases hz : g + h = 0
  · have hg' : g = -h := by linear_combination hz
    rw [hg', Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt
  · rw [he, aux_eq_lem_15615 S d (neg_ne_zero.2 hh)
      (aux_lt_lem_586 ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hh)) (by rw [S.aux_sym_4058, S.aux_sym_4058]) h_step_14694), Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt

theorem le_of_valuation_derivation_lem_425 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (aux_sym_8036 : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (aux_sym_3145 : w (s 0) = w (s 1)) (h23 : w (s 2) = w (s 3)) (hx : w (s 3 / s 1) = Θ)
    (h2 : w 2 < 1)
    (hz : aux_sym_6603 D w s ≤ w 2 ^ 4 * Θ ^ 2 ∨ aux_sym_6603 D w (aux_sym_648 s) ≤ w 2 ^ 4 * Θ ^ 2) :
    w (aux_sym_364 D (aux_sym_648 s) 1) ≤ 1 := by
  have hs0 := aux_sym_8036 0
  have hs1 := aux_sym_8036 1
  have aux_sym_4074 := aux_sym_8036 2
  have h_step_49251 := aux_sym_8036 3
  have h_step_17229 : lam D s ≠ 0 := by
    intro h_step_51736
    apply hl
    have : D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := h_step_51736
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 h_step_49251)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero h_step_49251))
    · simpa [smul_eq_mul] using h''
  have hwr := of_derivation_lem_5 D s hs aux_sym_8036 hl
  rw [eq_of_derivation_lem_273 D s hs1 h_step_49251] at hwr
  have hk : s 0 * aux_sym_364 D s 1 + s 2 * aux_sym_364 D (aux_sym_648 s) 1 = 0 := by
    have aux_sym_6142 : (s 1 * s 3 * lam D s ^ 3) * (s 0 * aux_sym_364 D s 1 + s 2 * aux_sym_364 D (aux_sym_648 s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 aux_sym_6142 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 h_step_49251) (pow_ne_zero _ h_step_17229))
    · exact h
  set e := aux_sym_364 D (aux_sym_648 s) 1 with he
  have hzs : aux_sym_364 D s 1 = -(s 2 * e) / s 0 := by
    field_simp; linear_combination hk
  have hc : ¬ w (s 0) < w (s 1) := by rw [aux_sym_3145]; exact lt_irrefl _
  have hca : ¬ w (aux_sym_648 s 0) < w (aux_sym_648 s 1) := by
    show ¬ w (s 2) < w (s 3); rw [h23]; exact lt_irrefl _
  have hA : aux_sym_6603 D w (aux_sym_648 s) = w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) := by
    unfold aux_sym_6603; simp only [hca, ite_false]; rfl
  have hS : aux_sym_6603 D w s = w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) := by
    unfold aux_sym_6603; simp only [hc, ite_false]; rw [hzs]; congr 1; field_simp
  have hE : s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3 =
      s 2 / s 3 * (s 3 / s 1) ^ 2 * (s 1 / s 0) ^ 3 * e ^ 4 := by
    field_simp
  have h_step_42554 : w (s 1 / s 0) = 1 := by
    rw [map_div₀, aux_sym_3145, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have h32 : w (s 2 / s 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff _).2 h_step_49251)]
  have aux_sym_6589 : w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) = Θ ^ 2 * w e ^ 4 := by
    rw [hE, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hx, h_step_42554, h32, one_pow,
      one_mul, mul_one]
  have hΘ : Θ ≠ 0 := by rw [← hx]; exact (Valuation.ne_zero_iff _).2 (div_ne_zero h_step_49251 hs1)
  have hb : Θ ^ 2 * w e ^ 4 ≤ Θ ^ 2 * w 2 ^ 4 := by
    rw [mul_comm (Θ ^ 2) (w 2 ^ 4), ← aux_sym_6589]
    rcases hz with h | h
    · rwa [hS] at h
    · rwa [hA] at h
  have h4 : w e ^ 4 ≤ w 2 ^ 4 := by
    have := mul_le_mul_left hb (Θ ^ 2)⁻¹
    rwa [mul_comm (Θ ^ 2) (w e ^ 4), mul_comm (Θ ^ 2) (w 2 ^ 4), mul_assoc, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hΘ), mul_one, mul_one] at this
  have h1 : w e ≤ w 2 := le_of_pow_le_pow_left₀ (by norm_num) zero_le h4
  exact h1.trans h2.le

theorem le_of_valuation_derivation_lem_264 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u b : Fin 4 → F) (Θ : Γ) (hb : b ∈ [u, aux_sym_648 u])
    (aux_sym_8036 : ∀ i, aux_sym_9590 w b i ≠ 0) (hmax : aux_sym_7712 D w δ b = aux_sym_6666 D w δ u)
    (aux_sym_3145 : w (aux_sym_9590 w b 0) = w (aux_sym_9590 w b 1)) (h23 : w (aux_sym_9590 w b 2) = w (aux_sym_9590 w b 3))
    (hx : w (aux_sym_9590 w b 3 / aux_sym_9590 w b 1) = Θ) :
    Θ ^ 2 * w (aux_sym_3429 D δ (aux_sym_648 (aux_sym_9590 w b)) 0) ^ 4 ≤ w (aux_sym_3429 D δ (aux_sym_9590 w b) 0) ^ 4 := by
  have hab : aux_sym_7712 D w δ (aux_sym_648 b) ≤ aux_sym_7712 D w δ b := by
    rw [hmax]
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_right _ _
    · rw [List.mem_singleton.1 h, aux_eq_lem_1465]; exact le_max_left _ _
  set s := aux_sym_9590 w b with hs
  have hc0 : ¬ w (s 0) < w (s 1) := by rw [aux_sym_3145]; exact lt_irrefl _
  have aux_sym_514 : ¬ w (s 2) < w (s 3) := by rw [h23]; exact lt_irrefl _
  have e1 : aux_sym_7712 D w δ b = w (s 0 * s 1 * aux_sym_3429 D δ s 0 ^ 4) / aux_sym_4 w s ^ 2 := by
    show w (s 0 * s 1 * aux_sym_3429 D δ s (if w (s 0) < w (s 1) then 1 / 7 else 0) ^ 4) / aux_sym_4 w s ^ 2 = _
    simp only [hc0, ite_false]
  have e2 : aux_sym_7712 D w δ (aux_sym_648 b) = w (s 2 * s 3 * aux_sym_3429 D δ (aux_sym_648 s) 0 ^ 4) / aux_sym_4 w s ^ 2 := by
    show aux_sym_9215 D w δ (aux_sym_9590 w (aux_sym_648 b)) = _
    rw [eq_of_valuation_lem_386, ← hs, ← eq_of_valuation_lem_369 w s]
    show w (s 2 * s 3 * aux_sym_3429 D δ (aux_sym_648 s) (if w (s 2) < w (s 3) then 1 / 7 else 0) ^ 4) /
      aux_sym_4 w (aux_sym_648 s) ^ 2 = _
    simp only [aux_sym_514, ite_false]
  have hnA : aux_sym_4 w s ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have h := le_of_valuation_lem_71 w s 0
    rw [h0] at h
    exact (Valuation.ne_zero_iff _).2 (aux_sym_8036 0) (le_antisymm h zero_le)
  rw [e1, e2] at hab
  have hab' : w (s 2 * s 3 * aux_sym_3429 D δ (aux_sym_648 s) 0 ^ 4) ≤ w (s 0 * s 1 * aux_sym_3429 D δ s 0 ^ 4) := by
    have := mul_le_mul_left hab (aux_sym_4 w s ^ 2)
    rwa [div_mul_cancel₀ _ hnA, div_mul_cancel₀ _ hnA] at this
  have h3 : w (s 3) = Θ * w (s 1) := by
    rw [← hx, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff _).2 (aux_sym_8036 1))]
  have h_step_40697 : w (s 0) * w (s 1) ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).2 (aux_sym_8036 0)) ((Valuation.ne_zero_iff _).2 (aux_sym_8036 1))
  simp only [map_mul, map_pow] at hab'
  rw [h23, h3, ← aux_sym_3145] at hab'
  have key : (w (s 0) * w (s 0)) * (Θ ^ 2 * w (aux_sym_3429 D δ (aux_sym_648 s) 0) ^ 4) ≤
      (w (s 0) * w (s 0)) * w (aux_sym_3429 D δ s 0) ^ 4 := by
    calc (w (s 0) * w (s 0)) * (Θ ^ 2 * w (aux_sym_3429 D δ (aux_sym_648 s) 0) ^ 4)
        = Θ * w (s 0) * (Θ * w (s 0)) * w (aux_sym_3429 D δ (aux_sym_648 s) 0) ^ 4 := by
          rw [pow_two]; ac_rfl
      _ ≤ w (s 0) * w (s 0) * w (aux_sym_3429 D δ s 0) ^ 4 := hab'
  rw [aux_sym_3145] at h_step_40697 key
  have := mul_le_mul_right key (w (s 1) * w (s 1))⁻¹
  rwa [inv_mul_cancel_left₀ h_step_40697, inv_mul_cancel_left₀ h_step_40697] at this

theorem eq_of_derivation_lem_132 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (aux_sym_8036 : ∀ i, s i ≠ 0) (hl : lam D s ≠ 0)
    (k : F) (hk : k * (1 + aux_sym_6470 D (aux_sym_648 s)) = 1) :
    lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = lam D s * (1 + aux_sym_6470 D (aux_sym_648 s)) ∧
    aux_sym_6470 D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = k * aux_sym_6470 D s ∧
    D (aux_sym_6470 D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)))) / lam D (s ∘ (Equiv.swap (2 : Fin 4) 3
        : Perm (Fin 4))) =
      k ^ 2 * (D (aux_sym_6470 D s) / lam D s) - k ^ 3 * aux_sym_6470 D s * (D (aux_sym_6470 D (aux_sym_648 s)) / lam D s) := by
  have e0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have e1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  have aux_sym_7858 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
  have hom : ∀ a b : F, a ≠ 0 → b ≠ 0 → aux_sym_165 D (a / b) = D a / a - D b / b := by
    intro a b ha hb
    unfold aux_sym_165
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  have hL : lam D s = D (s 1) / s 1 - D (s 3) / s 3 := hom _ _ h1 h3
  have hL' : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
      D (s 1) / s 1 - D (s 2) / s 2 := by
    unfold lam
    simp only [Function.comp_apply, e1, aux_sym_7858]
    exact hom _ _ h1 h2
  have h_step_20551 : lam D (aux_sym_648 s) = -lam D s := by
    unfold lam
    show aux_sym_165 D (s 3 / s 1) = -aux_sym_165 D (s 1 / s 3)
    rw [hom _ _ h3 h1, hom _ _ h1 h3]
    ring
  have hT : aux_sym_6470 D (aux_sym_648 s) * lam D s = -(D (s 2) / s 2 - D (s 3) / s 3) := by
    unfold aux_sym_6470
    rw [h_step_20551]
    show aux_sym_165 D (s 2 / s 3) / -lam D s * lam D s = _
    rw [hom _ _ h2 h3]
    field_simp
  have h_step_4369 : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
      lam D s * (1 + aux_sym_6470 D (aux_sym_648 s)) := by
    rw [mul_add, mul_one, mul_comm (lam D s), hT, hL', hL]
    ring
  have hu : 1 + aux_sym_6470 D (aux_sym_648 s) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact zero_ne_one hk
  have h_step_35470 : k = (1 + aux_sym_6470 D (aux_sym_648 s))⁻¹ := eq_inv_of_mul_eq_one_left hk
  have h_step_19624 : aux_sym_6470 D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = k * aux_sym_6470 D s := by
    have : aux_sym_6470 D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
        aux_sym_165 D (s 0 / s 1) / lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) := by
      unfold aux_sym_6470
      simp only [Function.comp_apply, e0, e1]
    rw [this, h_step_4369, h_step_35470]
    unfold aux_sym_6470
    field_simp
  have h_step_41247 : D k = -(k ^ 2 * D (aux_sym_6470 D (aux_sym_648 s))) := by
    have h := congrArg D hk
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul, smul_eq_mul] at h
    have : D k = -(k * D (aux_sym_6470 D (aux_sym_648 s))) * k := by
      calc D k = D k * (k * (1 + aux_sym_6470 D (aux_sym_648 s))) := by rw [hk, mul_one]
        _ = -(k * D (aux_sym_6470 D (aux_sym_648 s))) * k := by linear_combination k * h
    rw [this]
    ring
  refine ⟨h_step_4369, h_step_19624, ?_⟩
  rw [h_step_19624, h_step_4369, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_step_41247]
  set T := aux_sym_6470 D (aux_sym_648 s)
  have hk' : k * (1 + T) = 1 := hk
  field_simp
  linear_combination (D (aux_sym_6470 D s) * k ^ 2 - k ^ 3 * aux_sym_6470 D s * D T - k * (1 + k) * D (aux_sym_6470 D s) +
    k ^ 2 * (1 + k) * aux_sym_6470 D s * D T) * hk'

theorem eq_of_derivation_lem_581 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (aux_sym_8036 : ∀ i, s i ≠ 0) : lam D (aux_sym_648 s) = -lam D s := by
  have h1 := aux_sym_8036 1
  have h3 := aux_sym_8036 3
  show D (s 3 / s 1) / (s 3 / s 1) = -(D (s 1 / s 3) / (s 1 / s 3))
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem of_derivation_lem_256 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (s : Fin 4 → F) (aux_sym_8036 : ∀ i, s i ≠ 0) (hl : lam D s ≠ 0) (h2 : (2 : F) ≠ 0)
    (k : F) (hk : k * (1 + aux_sym_6470 D (aux_sym_648 s)) = 1) :
    aux_sym_3429 D δ (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 =
      k * aux_sym_3429 D δ s 0 - k ^ 2 * aux_sym_6470 D s * aux_sym_3429 D δ (aux_sym_648 s) 0 +
      k ^ 2 * (2 * aux_sym_8124 D δ (aux_sym_648 s)) *
        (D (aux_sym_6470 D s) / lam D s - k * aux_sym_6470 D s * (D (aux_sym_6470 D (aux_sym_648 s)) / lam D s)) +
      (aux_sym_6470 D s * (δ k + k ^ 2 * δ (aux_sym_6470 D (aux_sym_648 s))) +
        (δ (k * aux_sym_6470 D s) - k * δ (aux_sym_6470 D s) - aux_sym_6470 D s * δ k) -
        (δ (s 1 / s 2) / (s 1 / s 2) - δ (s 1 / s 3) / (s 1 / s 3) + δ (s 2 / s 3) / (s 2 / s 3)) *
          (k ^ 2 * (D (aux_sym_6470 D s) / lam D s) - k ^ 3 * aux_sym_6470 D s * (D (aux_sym_6470 D (aux_sym_648 s)) / lam D s)) +
        (δ (s 3 / s 1) / (s 3 / s 1) + δ (s 1 / s 3) / (s 1 / s 3)) *
          (k ^ 2 * aux_sym_6470 D s * (D (aux_sym_6470 D (aux_sym_648 s)) / lam D s) + aux_sym_6470 D (aux_sym_648 s) *
            (k ^ 2 * (D (aux_sym_6470 D s) / lam D s) - k ^ 3 * aux_sym_6470 D s * (D (aux_sym_6470 D (aux_sym_648 s)) / lam D s))))
                := by
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2' := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  obtain ⟨-, h_step_19624, hP⟩ := eq_of_derivation_lem_132 D s aux_sym_8036 hl k hk
  have e1 : (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 1 = s 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have aux_sym_7858 : (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 3 = s 2 := by
    simp [Equiv.swap_apply_right]
  have h_step_20551 : lam D (aux_sym_648 s) = -lam D s := eq_of_derivation_lem_581 D s aux_sym_8036
  have h_step_18881 : lam D (aux_sym_648 s) ≠ 0 := by rw [h_step_20551]; exact neg_ne_zero.2 hl
  have hh : D (s 3 / s 1) = s 3 / s 1 * lam D (aux_sym_648 s) := by
    rw [show lam D (aux_sym_648 s) = D (s 3 / s 1) / (s 3 / s 1) from rfl]
    field_simp
  have hT : D (s 2 / s 3) = s 2 / s 3 * (aux_sym_6470 D (aux_sym_648 s) * lam D (aux_sym_648 s)) := by
    rw [show aux_sym_6470 D (aux_sym_648 s) = D (s 2 / s 3) / (s 2 / s 3) / lam D (aux_sym_648 s) from rfl]
    field_simp
  have hj : 2 * aux_sym_8124 D δ (aux_sym_648 s) = δ (s 2 / s 3) / (s 2 / s 3) -
      δ (s 3 / s 1) / (s 3 / s 1) * aux_sym_6470 D (aux_sym_648 s) := by
    rw [show aux_sym_8124 D δ (aux_sym_648 s) = (δ (s 2 / s 3) * D (s 3 / s 1) - δ (s 3 / s 1) * D (s 2 / s 3)) /
      (s 2 / s 3 * (s 3 / s 1)) / 2 / lam D (aux_sym_648 s) from rfl, hT, hh]
    field_simp
  have aux_sym_4173 : aux_sym_3429 D δ (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 =
      δ (k * aux_sym_6470 D s) - δ (s 1 / s 2) / (s 1 / s 2) *
        (k ^ 2 * (D (aux_sym_6470 D s) / lam D s) - k ^ 3 * aux_sym_6470 D s * (D (aux_sym_6470 D (aux_sym_648 s)) / lam D s)) := by
    simp only [aux_sym_3429, zero_mul, add_zero]
    rw [mul_div_assoc, hP, h_step_19624, e1, aux_sym_7858]
  have hya : aux_sym_3429 D δ (aux_sym_648 s) 0 = δ (aux_sym_6470 D (aux_sym_648 s)) -
      δ (s 3 / s 1) / (s 3 / s 1) * D (aux_sym_6470 D (aux_sym_648 s)) / lam D (aux_sym_648 s) := by
    simp only [aux_sym_3429, zero_mul, add_zero]
    rfl
  have aux_sym_3988 : aux_sym_3429 D δ s 0 = δ (aux_sym_6470 D s) -
      δ (s 1 / s 3) / (s 1 / s 3) * D (aux_sym_6470 D s) / lam D s := by
    simp only [aux_sym_3429, zero_mul, add_zero]
  rw [aux_sym_4173, hya, hj, aux_sym_3988, h_step_20551]
  linear_combination (-(δ (s 1 / s 3) / (s 1 / s 3)) *
    (k * (D (aux_sym_6470 D s) / lam D s) - k ^ 2 * aux_sym_6470 D s * (D (aux_sym_6470 D (aux_sym_648 s)) / lam D s))) * hk

theorem le_of_valuation_lem_310 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ g⁻¹ / g⁻¹ + δ g / g) ≤ w 2 ∧ w (δ (g / h) / (g / h) - δ g / g + δ h / h) ≤ w 2 := by
  have hm := hδ.mul
  have h2 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  have hinv : ∀ x : F, x ≠ 0 → w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
    intro x hx
    have h1 := hm 1 1
    have h3 := hm x x⁻¹
    simp only [h2, mul_one, one_mul, map_one] at h1
    rw [h2, ← map_mul, mul_inv_cancel₀ hx, map_one, mul_one] at h3
    have e1 : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rw [e1, Valuation.map_neg] at h1
    have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - x * δ x⁻¹ - x⁻¹ * δ x) := by
      rw [div_inv_eq_mul, div_eq_mul_inv]; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h3)
  refine ⟨hinv g hg, ?_⟩
  have h4 := hm g h⁻¹
  rw [h2, ← map_mul, ← div_eq_mul_inv] at h4
  have hgh : g / h ≠ 0 := div_ne_zero hg hh
  have hw : w (g / h) ≠ 0 := (Valuation.ne_zero_iff w).2 hgh
  have h5 : w ((δ (g / h) - g * δ h⁻¹ - h⁻¹ * δ g) * (g / h)⁻¹) ≤ w 2 := by
    rw [map_mul, map_inv₀]
    calc _ ≤ w 2 * w (g / h) * (w (g / h))⁻¹ := by gcongr
      _ = w 2 := by rw [mul_assoc, mul_inv_cancel₀ hw, mul_one]
  have e : δ (g / h) / (g / h) - δ g / g + δ h / h =
      (δ (g / h) - g * δ h⁻¹ - h⁻¹ * δ g) * (g / h)⁻¹ + (δ h⁻¹ / h⁻¹ + δ h / h) := by
    generalize δ (g / h) = a
    generalize δ h⁻¹ = b
    generalize δ g = c
    generalize δ h = d
    field_simp
    ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h5 (hinv h hh))

theorem le_of_valuation_lem_339 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ)
    {T k : F} (hT : w T < 1) (hk : k * (1 + T) = 1) : w (δ k + k ^ 2 * δ T) ≤ w 2 := by
  have h_step_53852 : w ((2 : ℕ) : F) = w 2 := by norm_num
  have h_step_53592 : w (1 + T) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have hwk : w k = 1 := by
    have := congrArg w hk
    rwa [Valuation.map_mul, h_step_53592, mul_one, Valuation.map_one] at this
  have aux_sym_4735 : w (δ 1 - k * δ (1 + T) - (1 + T) * δ k) ≤ w 2 := by
    have := hδ.mul k (1 + T)
    rwa [hk, hwk, h_step_53592, mul_one, mul_one, h_step_53852] at this
  have aux_sym_2947 : w (δ (1 + T) - δ 1 - δ T) ≤ w 2 := by
    have := hδ.add 1 T
    rwa [Valuation.map_one, max_eq_left hT.le, mul_one, h_step_53852] at this
  have aux_sym_1538 : w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    rw [mul_one, Valuation.map_one, mul_one, mul_one, one_mul, h_step_53852] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have key : δ k + k ^ 2 * δ T = k * δ 1 - k ^ 2 * δ 1 - k ^ 2 * (δ (1 + T) - δ 1 - δ T) -
      k * (δ 1 - k * δ (1 + T) - (1 + T) * δ k) := by
    linear_combination (-δ k) * hk
  rw [key]
  have aux_sym_969 : w (k ^ 2) = 1 := by rw [Valuation.map_pow, hwk, one_pow]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
  · rw [Valuation.map_mul, hwk, one_mul]; exact aux_sym_1538
  · rw [Valuation.map_mul, aux_sym_969, one_mul]; exact aux_sym_1538
  · rw [Valuation.map_mul, aux_sym_969, one_mul]; exact aux_sym_2947
  · rw [Valuation.map_mul, hwk, one_mul]; exact aux_sym_4735

theorem aux_lt_lem_706 {a b c e Θ : Γ} (ha : a ^ 4 < Θ ^ 2) (hb : b ^ 4 < Θ ^ 2)
    (he : e ≠ 0) (hc : e ^ 4 * Θ ^ 2 ≤ c ^ 4) : e * max a b < c := by
  apply lt_of_pow_lt_pow_left₀ 4 zero_le
  rw [mul_pow]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (aux_lt_lem_520 ha hb)
    (zero_lt_iff.2 (pow_ne_zero 4 he))) hc

theorem lt_of_valuation_lem_189 {F : Type} [Field F] (w : Valuation F Γ)
    (Y Y' h_step_13639 k t T aux_sym_2453 J aux_sym_5514 q aux_sym_10280 E2 aux_sym_2639 aux_sym_6929 : F) (Θ : Γ) (h_step_41701 : w 2 ≠ 0)
    (hT : w T < 1) (hk : k * (1 + T) = 1) (aux_sym_5952 : w J ≤ 1) (hq : w q ≤ 1)
    (ht : w t ^ 4 < Θ ^ 2) (hQ : w aux_sym_5514 ^ 4 < Θ ^ 2)
    (hY : w 2 ^ 4 * Θ ^ 2 ≤ w Y ^ 4) (h_step_46113 : Θ ^ 2 * w aux_sym_2453 ^ 4 ≤ w Y ^ 4)
    (aux_sym_4735 : w aux_sym_10280 ≤ w 2) (aux_sym_2947 : w E2 ≤ w 2 * (w k * w t)) (aux_sym_3652 : w aux_sym_2639 ≤ w 2)
    (aux_sym_4384 : w aux_sym_6929 ≤ w 2)
    (aux_sym_4717 : w (Y' - h_step_13639) ≤ w 2 * max (w (k * t)) (w (k ^ 2 * aux_sym_5514 - k ^ 3 * t * q)))
    (hF : h_step_13639 = k * Y - k ^ 2 * t * aux_sym_2453 + k ^ 2 * (2 * J) * (aux_sym_5514 - k * t * q) +
      (t * aux_sym_10280 + E2 - aux_sym_2639 * (k ^ 2 * aux_sym_5514 - k ^ 3 * t * q) +
        aux_sym_6929 * (k ^ 2 * t * q + T * (k ^ 2 * aux_sym_5514 - k ^ 3 * t * q)))) :
    w (Y' - Y) < w Y := by
  have hB : w 2 * max (w t) (w aux_sym_5514) < w Y := aux_lt_lem_706 ht hQ h_step_41701 hY
  have h_step_33655 : w Y ≠ 0 := by
    intro h; rw [h] at hB; exact not_lt_of_ge zero_le hB
  have hwk : w k = 1 := by
    have h := congrArg w hk
    rwa [map_mul, Valuation.map_one_add_of_lt w hT, mul_one, map_one] at h
  have h_step_14942 : w t ≤ max (w t) (w aux_sym_5514) := le_max_left _ _
  have h_step_10494 : w aux_sym_5514 ≤ max (w t) (w aux_sym_5514) := le_max_right _ _
  have aux_sym_8012 : w (t * q) ≤ max (w t) (w aux_sym_5514) := by
    rw [map_mul]; exact le_trans (mul_le_of_le_one_right' hq) h_step_14942
  have hP : w (k ^ 2 * aux_sym_5514 - k ^ 3 * t * q) ≤ max (w t) (w aux_sym_5514) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [map_mul, map_pow, hwk, one_pow, one_mul]; exact h_step_10494
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact aux_sym_8012
  have hP2 : w (aux_sym_5514 - k * t * q) ≤ max (w t) (w aux_sym_5514) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le h_step_10494 ?_)
    rw [mul_assoc, map_mul, hwk, one_mul]; exact aux_sym_8012
  have hle : ∀ x : F, w x ≤ w 2 * max (w t) (w aux_sym_5514) → w x < w Y :=
    fun x hx => lt_of_le_of_lt hx hB
  have e : Y' - Y = (Y' - h_step_13639) + ((k - 1) * Y - k ^ 2 * t * aux_sym_2453 +
      k ^ 2 * (2 * J) * (aux_sym_5514 - k * t * q) + (t * aux_sym_10280 + E2 - aux_sym_2639 * (k ^ 2 * aux_sym_5514 - k ^ 3 * t * q) +
        aux_sym_6929 * (k ^ 2 * t * q + T * (k ^ 2 * aux_sym_5514 - k ^ 3 * t * q)))) := by
    rw [hF]; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_sub_lt _ ?_ ?_) ?_) (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ ?_ ?_) ?_) ?_))
  · apply hle
    refine le_trans aux_sym_4717 (mul_le_mul' le_rfl (max_le ?_ hP))
    rw [map_mul, hwk, one_mul]; exact h_step_14942
  · have aux_sym_6640 : k - 1 = -(k * T) := by linear_combination hk
    rw [aux_sym_6640, map_mul, Valuation.map_neg, map_mul, hwk, one_mul]
    exact aux_lt_lem_1084 hT h_step_33655
  · rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul]
    by_cases hya : w aux_sym_2453 = 0
    · rw [hya, mul_zero]; exact zero_lt_iff.2 h_step_33655
    · apply lt_of_pow_lt_pow_left₀ 4 zero_le
      rw [mul_pow]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ht (zero_lt_iff.2 (pow_ne_zero 4 hya))) h_step_46113
  · apply hle
    have e2 : w (k ^ 2 * (2 * J) * (aux_sym_5514 - k * t * q)) = w 2 * w J * w (aux_sym_5514 - k * t * q) := by
      rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul, map_mul]
    rw [e2]
    calc w 2 * w J * w (aux_sym_5514 - k * t * q) ≤ w 2 * 1 * max (w t) (w aux_sym_5514) :=
          mul_le_mul' (mul_le_mul' le_rfl aux_sym_5952) hP2
      _ = w 2 * max (w t) (w aux_sym_5514) := by rw [mul_one]
  · apply hle
    rw [map_mul]
    calc w t * w aux_sym_10280 ≤ max (w t) (w aux_sym_5514) * w 2 := mul_le_mul' h_step_14942 aux_sym_4735
      _ = w 2 * max (w t) (w aux_sym_5514) := mul_comm _ _
  · apply hle
    rw [hwk, one_mul] at aux_sym_2947
    exact le_trans aux_sym_2947 (mul_le_mul' le_rfl h_step_14942)
  · apply hle
    rw [map_mul]; exact mul_le_mul' aux_sym_3652 hP
  · apply hle
    rw [map_mul]; refine mul_le_mul' aux_sym_4384 ?_
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact aux_sym_8012
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' (le_of_lt hT)) hP

theorem lt_of_derivation_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (d : S.Dir) (s : Fin 4 → F) (Θ : Γ) (aux_sym_8036 : ∀ i, s i ≠ 0)
    (hl : lam D s ≠ 0) (h2 : (2 : F) ≠ 0) (hΘ : Θ ≠ 0)
    (hT : S.aux_sym_6643 (aux_sym_6470 D (aux_sym_648 s)) < 1) (aux_sym_5952 : S.aux_sym_6643 (aux_sym_8124 D S.δ0 (aux_sym_648 s)) ≤ 1)
    (hZc : S.aux_sym_6643 (aux_sym_364 D (aux_sym_648 s) 1) ≤ 1)
    (htA : S.aux_sym_6643 (aux_sym_6470 D s) ^ 4 < Θ ^ 2) (h_step_21322 : S.aux_sym_6643 (D (aux_sym_6470 D s) / lam D s) ^ 4 < Θ ^ 2)
    (hY : S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ S.aux_sym_6643 (aux_sym_3429 D S.δ0 s 0) ^ 4)
    (h_step_46113 : Θ ^ 2 * S.aux_sym_6643 (aux_sym_3429 D S.δ0 (aux_sym_648 s) 0) ^ 4 ≤ S.aux_sym_6643 (aux_sym_3429 D S.δ0 s 0) ^ 4) :
    S.aux_sym_6643 (aux_sym_3429 D (S.δ d)
        (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 - aux_sym_3429 D S.δ0 s 0) < S.aux_sym_6643 (aux_sym_3429 D S.δ0 s 0)
        := by
  have h_step_41701 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have aux_sym_9572 : 1 + aux_sym_6470 D (aux_sym_648 s) ≠ 0 := by
    intro h
    have h' := congrArg S.aux_sym_6643 h
    rw [Valuation.map_one_add_of_lt _ hT, map_zero] at h'
    exact one_ne_zero h'
  have hk : (1 + aux_sym_6470 D (aux_sym_648 s))⁻¹ * (1 + aux_sym_6470 D (aux_sym_648 s)) = 1 := inv_mul_cancel₀ aux_sym_9572
  obtain ⟨eL, aux_sym_4369, aux_sym_1682⟩ := eq_of_derivation_lem_132 D s aux_sym_8036 hl _ hk
  have hF := of_derivation_lem_256 D S.δ0 s aux_sym_8036 hl h2 _ hk
  have hl' : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) ≠ 0 := by
    rw [eL]; exact mul_ne_zero hl aux_sym_9572
  have aux_sym_4717 := le_of_derivation_lem_77 S d (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)))
    (by simpa [Equiv.swap_apply_def] using aux_sym_8036 1) (by simpa [Equiv.swap_apply_def] using aux_sym_8036 2) hl'
  rw [aux_sym_1682, aux_sym_4369] at aux_sym_4717
  have hq : S.aux_sym_6643 (D (aux_sym_6470 D (aux_sym_648 s)) / lam D s) ≤ 1 := by
    have e : D (aux_sym_6470 D (aux_sym_648 s)) / lam D s =
        -(aux_sym_364 D (aux_sym_648 s) 1 - aux_sym_6470 D (aux_sym_648 s) - 1 * aux_sym_6470 D (aux_sym_648 s) ^ 2) := by
      simp only [aux_sym_364, eq_of_derivation_lem_273 D s (aux_sym_8036 1) (aux_sym_8036 3), div_neg]; ring
    rw [e, Valuation.map_neg]
    refine le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le hZc hT.le)) ?_)
    rw [one_mul, map_pow]; exact pow_le_one₀ zero_le hT.le
  have aux_sym_4735 := le_of_valuation_lem_339 S.aux_sym_6643 S.δ0 S.aux_sym_1668 hT hk
  have aux_sym_2947 := S.aux_sym_1668.mul (1 + aux_sym_6470 D (aux_sym_648 s))⁻¹ (aux_sym_6470 D s)
  rw [Nat.cast_ofNat] at aux_sym_2947
  have h13 : s 1 / s 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have h23 : s 2 / s 3 ≠ 0 := div_ne_zero (aux_sym_8036 2) (aux_sym_8036 3)
  obtain ⟨aux_sym_4384, -⟩ := le_of_valuation_lem_310 S.aux_sym_6643 S.δ0 S.aux_sym_1668 h13 h23
  obtain ⟨-, aux_sym_3652⟩ := le_of_valuation_lem_310 S.aux_sym_6643 S.δ0 S.aux_sym_1668 h13 h23
  rw [inv_div] at aux_sym_4384
  have h_step_46467 : s 1 / s 3 / (s 2 / s 3) = s 1 / s 2 := by
    rw [div_div_div_cancel_right₀ (aux_sym_8036 3)]
  rw [h_step_46467] at aux_sym_3652
  exact lt_of_valuation_lem_189 S.aux_sym_6643 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Θ h_step_41701 hT hk aux_sym_5952 hq htA h_step_21322 hY h_step_46113
    aux_sym_4735 aux_sym_2947 aux_sym_3652 aux_sym_4384 aux_sym_4717 hF

end ValuationDerivationNs8

theorem lt_of_derivation_lem_11 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (S : aux_sym_348 2 K F D) {L Θ : Γ} (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hY : auxDef_10785 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, aux_sym_648 u])
    (hmax : aux_sym_7712 D S.aux_sym_6643 S.δ0 b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u) (d : S.Dir)
    (h3 : ¬ S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 u)
    (h_step_2177 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 2) = S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3))
    (hlt : S.w d (aux_sym_9590 S.aux_sym_6643 b 3) < S.w d (aux_sym_9590 S.aux_sym_6643 b 2))
    (hs : aux_sym_9590 (S.w d) b = aux_sym_9590 S.aux_sym_6643 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) :
    S.w d (aux_sym_9590 (S.w d) b 0 * aux_sym_9590 (S.w d) b 1 * aux_sym_3429 D (S.δ d) (aux_sym_9590 (S.w d) b)
      (if S.w d (aux_sym_9590 (S.w d) b 0) < S.w d (aux_sym_9590 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (aux_sym_9590 S.aux_sym_6643 b 0 * aux_sym_9590 S.aux_sym_6643 b 1 * aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b)
      (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then 1 / 7 else 0) ^ 4) := by
  have hsum : ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := lt_of_derivation_sum_lem S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  obtain ⟨h_step_35348, hl, h_step_45611, htA, h_step_21322, hyc⟩ := ne_zero_of_derivation_lem_24 hu S hN aux_sym_5944 hY hb hmax h3
  have hsne : ∀ i, aux_sym_9590 S.aux_sym_6643 b i ≠ 0 := ne_zero_of_valuation_lem_23 S.aux_sym_6643 u b hu.ne hb
  have h_step_6837 : aux_sym_9590 S.aux_sym_6643 b 0 + aux_sym_9590 S.aux_sym_6643 b 1 + aux_sym_9590 S.aux_sym_6643 b 2 + aux_sym_9590 S.aux_sym_6643 b 3 = 0 := by
    have := sum_eq_zero_of_valuation_lem S.aux_sym_6643 u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, -⟩ := lt_of_valuation_sum_lem S.aux_sym_6643 u b hsum hb h3
  have h_step_46113 := ValuationDerivationNs8.le_of_valuation_derivation_lem_264 D S.aux_sym_6643 S.δ0 u b Θ hb hsne hmax (by rw [t0, t1]) h_step_2177
  have hA : aux_sym_4 S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b) = aux_sym_4 S.aux_sym_6643 u := eq_of_valuation_lem_234 S.aux_sym_6643 u b hb
  have e0 : (aux_sym_9590 S.aux_sym_6643 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 = aux_sym_9590 S.aux_sym_6643 b 0 := by simp
      [Equiv.swap_apply_def]
  have e1 : (aux_sym_9590 S.aux_sym_6643 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 1 = aux_sym_9590 S.aux_sym_6643 b 1 := by simp
      [Equiv.swap_apply_def]
  rw [e0, e1]
  set s := aux_sym_9590 S.aux_sym_6643 b with aux_sym_4289
  have h_step_48525 : S.aux_sym_6643 (s 1) = aux_sym_4 S.aux_sym_6643 s := by rw [hA]; exact t1
  have aux_sym_1264 : S.aux_sym_6643 (s 2 + s 3) = S.aux_sym_6643 (s 3) :=
    ValuationDerivationNs8.eq_of_derivation_lem_371 S d (hsne 2) (hsne 3) h_step_2177 hlt
  obtain ⟨-, -, h_step_23845, -, h_step_8675, -, -⟩ := hN
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have h_step_36657 : Θ < 1 := h_step_8675
  obtain ⟨hx, hT, aux_sym_5952⟩ := ValuationDerivationNs8.le_of_valuation_derivation_lem_12 D S.aux_sym_6643 S.δ0 s Θ hsne h_step_48525 h_step_2177 aux_sym_1264 h_step_35348 h_step_36657 aux_sym_5848
  have hZc : S.aux_sym_6643 (aux_sym_364 D (aux_sym_648 s) 1) ≤ 1 :=
    ValuationDerivationNs8.le_of_valuation_derivation_lem_425 D S.aux_sym_6643 s Θ h_step_6837 hsne (ne_zero_of_derivation_lem_10 D s hl) (by rw [t0, t1]) h_step_2177 hx
      aux_sym_5848 (by
        rcases h_step_45611 with h | h
        · left; rw [← h]; exact aux_sym_5944.1
        · right; rw [← h]; exact aux_sym_5944.1)
  have hlt' := ValuationDerivationNs8.lt_of_derivation_lem_20 S d s Θ hsne hl h_step_15702 h_step_23845 hT aux_sym_5952 hZc htA h_step_21322 hyc (h_step_46113 hx)
  have h_step_24675 : aux_sym_3429 D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt'; exact not_lt_of_ge zero_le hlt'
  have hx' : s 0 * s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases h_step_24935 : aux_sym_3429 D (S.δ d) (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 - aux_sym_3429 D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 h_step_24935]
  · exact eq_of_derivation_lem_770 S d (s 0 * s 1) _ _ hx' h_step_24675
      (aux_lt_lem_586 ((Valuation.ne_zero_iff _).2 h_step_24935) ((Valuation.ne_zero_iff _).2 h_step_24675)
        (by rw [S.aux_sym_4058, S.aux_sym_4058]) hlt')

theorem lt_of_derivation_lem_100 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (S : aux_sym_348 2 K F D) {L Θ : Γ}
    (hN : auxDef_8484 u S L Θ) (aux_sym_5944 : auxDef_7717 u S Θ) (hY : auxDef_10785 u S Θ) (hM : ¬ AuxNs3684 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, aux_sym_648 u]) (hmax : aux_sym_7712 D S.aux_sym_6643 S.δ0 b = aux_sym_6666 D S.aux_sym_6643 S.δ0 u) (d : S.Dir)
    (h3 : ¬ S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 u) :
    S.w d (aux_sym_9590 (S.w d) b 0 * aux_sym_9590 (S.w d) b 1 * aux_sym_3429 D (S.δ d) (aux_sym_9590 (S.w d) b)
      (if S.w d (aux_sym_9590 (S.w d) b 0) < S.w d (aux_sym_9590 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (aux_sym_9590 S.aux_sym_6643 b 0 * aux_sym_9590 S.aux_sym_6643 b 1 * aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b)
      (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then 1 / 7 else 0) ^ 4) := by
  by_cases hs : aux_sym_9590 (S.w d) b = aux_sym_9590 S.aux_sym_6643 b
  · exact lt_of_derivation_lem_51 hu S hN aux_sym_5944 hY hb hmax d h3 hs
  · obtain ⟨h0, h1, -, -⟩ := lt_of_derivation_sum_lem S u b hu.eq hb hu.ne h3 d
    have h_step_8747 : ∀ i, b i ≠ 0 := by
      rcases List.mem_cons.1 hb with h | h
      · rw [h]; exact hu.ne
      · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact hu.ne _
    obtain ⟨h_step_2177, hlt, h_step_12413⟩ := lt_of_derivation_lem_29 S b h_step_8747 d h0 h1 hs
    exact lt_of_derivation_lem_11 hu S hN aux_sym_5944 hY hb hmax d h3 h_step_2177 hlt h_step_12413

end aux_sym_7101

theorem aux_sym_7101 : auxDef_13485 := by
  intro K F _ _ _ _ _ D u hu S L Θ hN aux_sym_5944 hY hM b hb hmax
  obtain ⟨i, aux_sym_8999, aux_sym_8526⟩ := aux_sym_7101.eq_of_derivation_lem_724 S u hu.ne hM
  have h_step_52698 : ∀ d : S.Dir, S.w d (aux_sym_9590 (S.w d) b 0 * aux_sym_9590 (S.w d) b 1 * aux_sym_3429 D (S.δ d) (aux_sym_9590 (S.w d) b)
      (if S.w d (aux_sym_9590 (S.w d) b 0) < S.w d (aux_sym_9590 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (aux_sym_9590 S.aux_sym_6643 b 0 * aux_sym_9590 S.aux_sym_6643 b 1 * aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b)
      (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then 1 / 7 else 0) ^ 4) := by
    intro d
    by_cases h3 : S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 3) = aux_sym_4 S.aux_sym_6643 u
    · by_cases hz : aux_sym_5578 D S.aux_sym_6643 u = aux_sym_6603 D S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b)
      · rcases aux_sym_7101.aux_sym_4362 hu S hN aux_sym_5944 hY hM hb hmax d h3 with hs | ⟨h_step_2177, hlt, hs⟩
        · by_cases hc : (S.w d (aux_sym_9590 S.aux_sym_6643 b 0) < S.w d (aux_sym_9590 S.aux_sym_6643 b 1) ↔ S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643
            (aux_sym_9590 S.aux_sym_6643 b 1))
          · by_cases ht : S.aux_sym_6643 (aux_sym_6470 D (aux_sym_9590 S.aux_sym_6643 b)) ≤ 1
            · exact aux_sym_7101.lt_of_derivation_lem_104 hu S hN aux_sym_5944 hY hM hb hmax d h3 hz hs hc ht
            · exact aux_sym_7101.lt_of_derivation_lem_129 hu S hN aux_sym_5944 hY hM hb hmax d h3 hz hs hc ht
          · exact aux_sym_7101.lt_of_derivation_lem_88 hu S hN aux_sym_5944 hY hM hb hmax d h3 hz hs hc
        · exact aux_sym_7101.lt_of_derivation_lem_6 hu S hN aux_sym_5944 hY hM hb hmax d h3 hz h_step_2177 hlt hs
      · exact aux_sym_7101.lt_of_derivation_lem_131 hu S hN aux_sym_5944 hY hM hb hmax d h3 hz
    · exact aux_sym_7101.lt_of_derivation_lem_100 hu S hN aux_sym_5944 hY hM hb hmax d h3
  set aux_sym_5432 := aux_sym_9590 S.aux_sym_6643 b 0 * aux_sym_9590 S.aux_sym_6643 b 1 * aux_sym_3429 D S.δ0 (aux_sym_9590 S.aux_sym_6643 b)
    (if S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 0) < S.aux_sym_6643 (aux_sym_9590 S.aux_sym_6643 b 1) then 1 / 7 else 0) ^ 4 with h_step_4308
  have hya : ∀ d, aux_sym_7712 D (S.w d) (S.δ d) b = S.w d (aux_sym_5432 / u i ^ 2) := by
    intro d
    rw [map_div₀, map_pow, ← aux_sym_8526 d, ← aux_sym_7101.eq_of_valuation_lem_234 (S.w d) u b hb, ← h_step_52698 d]
    rfl
  have h_step_52867 : aux_sym_7712 D S.aux_sym_6643 S.δ0 b = S.aux_sym_6643 (aux_sym_5432 / u i ^ 2) := by
    rw [map_div₀, map_pow, aux_sym_8999, ← aux_sym_7101.eq_of_valuation_lem_234 S.aux_sym_6643 u b hb]
    rfl
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hG : aux_sym_5432 / u i ^ 2 ≠ 0 := by
    intro h0
    have h1 : S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≤ S.aux_sym_6643 (aux_sym_5432 / u i ^ 2) := by rw [← h_step_52867, hmax]; exact hY.1
    have h2 : S.aux_sym_6643 2 ^ 4 * Θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 h_step_15702)) (pow_ne_zero _ hN.2.2.1)
    rw [h0, map_zero] at h1
    exact h2 (le_antisymm h1 zero_le)
  have hle : ∀ d, S.w d (aux_sym_5432 / u i ^ 2) ≤ S.aux_sym_6643 (aux_sym_5432 / u i ^ 2) := by
    intro d
    rw [← hya d, ← h_step_52867, hmax]
    refine le_trans ?_ (hY.2 d)
    unfold aux_sym_6666
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_left _ _
    · rw [List.mem_singleton.1 h]; exact le_max_right _ _
  intro d
  rw [hya d, aux_sym_7101.eq_of_derivation_lem_784 S hG hle d, ← h_step_52867, hmax]

end aux_sym_5167.AuxNs1603
