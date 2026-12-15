import Proofs.CoreArithmetic.CoreArithmeticNs862SumStruct104

noncomputable section

namespace Arithmetic2.CoreArithmeticNs862

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven
open Equiv

namespace CombinatoricsGraphNs710

theorem abs_eq_zero_lem_464 {a b : Γ} (hb : b ≠ 0) (h : matrixLinearDef_900 a < matrixLinearDef_900 b) : a < b := by
  by_cases ha : a = 0
  · subst ha; exact zero_lt_iff.2 hb
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
    unfold matrixLinearDef_900 at h
    simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
    rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
    exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem combinatorics_graph_eq_lem_3584 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : matrixLinearDef_900 a = matrixLinearDef_900 b) (h2 : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) :
    a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold matrixLinearDef_900 at h1
  unfold IsPolynomialRingsIffPred48 at h2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 h2
  have h : ofLex (Multiplicative.toAdd x) = ofLex (Multiplicative.toAdd y) := Prod.ext h1 h2
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem combinatorics_graph_eq_zero_lem_232 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 p K F D) (g : F) (h : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d g)) (d : S.Dir) : IsPolynomialRingsIffPred48 (S.w d g) = 0 := by
  have hsum := S.sum g
  rw [finsum_eq_sum_of_support_subset_of_finite _ (s := {d | IsPolynomialRingsIffPred48 (S.w d g) ≠ 0})
    (fun x hx => hx) (S.fin g)] at hsum
  by_contra hd
  exact hd ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).1 hsum d (by simpa using hd))

theorem mvpoly_poly_eq_lem_2480 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 p K F D) (d : S.Dir) {g e : F} (hg : g ≠ 0) (h : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 e) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g)) :
    S.w d (g + e) = S.w d g := by
  apply Valuation.map_eq_of_sub_lt
  rw [add_sub_cancel_left]
  apply abs_eq_zero_lem_464 ((Valuation.ne_zero_iff _).2 hg)
  rw [S.size, S.size]
  exact h

theorem combinatorics_graph_eq_lem_4976 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w (core_arithmetic_prop_lem_170 u) = core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h3 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [core_arithmetic_eq_lem_22340, core_arithmetic_prop_lem_170, h1, h3, Equiv.swap_apply_def]

theorem matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]; unfold matrixLinearDef_900
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem norm_eventually_lem_12 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]; unfold IsPolynomialRingsIffPred48
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem combinatorics_graph_lt_lem_342 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) (h : a < b) :
    matrixLinearDef_900 a < matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold matrixLinearDef_900
  unfold IsPolynomialRingsIffPred48 at h1
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · exact absurd h1 (ne_of_lt h)

theorem combinatorics_graph_lt_lem_94 {a : Γ} (ha : a ≠ 0) (ho : IsPolynomialRingsIffPred48 a = 0) (h : a < 1) : matrixLinearDef_900 a < 0 := by
  have h' := combinatorics_graph_lt_lem_342 ha one_ne_zero (by rw [ho, norm_eventually_lem_12]) h
  rwa [matrix_linear_eq_zero_lem_146] at h'

theorem combinatorics_graph_exists_lem_462 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hm : ¬ ConvexMeasureNs1152 u S) :
    ∃ i, S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∧ ∀ d, norm_le_lem (S.w d) u = S.w d (u i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.polynomial_rings_lt_lem_158 (u i))
  have hi' : S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u := hi.symm
  refine ⟨i, hi', fun d => le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup (f :=
    fun i => S.w d (u i)) (Finset.mem_univ i))⟩
  have hui : S.polynomial_rings_lt_lem_158 (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  by_cases hj : S.polynomial_rings_lt_lem_158 (u j) = norm_le_lem S.polynomial_rings_lt_lem_158 u
  · simp only [ConvexMeasureNs1152, not_exists, not_and, not_forall, not_not] at hm
    obtain ⟨c, hc⟩ := hm i j hi'
    set q := u j / u i with hq
    have polynomial_rings_eq_lem_774 : S.polynomial_rings_lt_lem_158 q = 1 := by
      rw [hq, map_div₀, hj, ← hi', div_self hui]
    have hc1 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1 := by
      rw [← polynomial_rings_eq_lem_774]; apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap, polynomial_rings_eq_lem_774]; exact hc
    have hdc : S.w d (algebraMap K F c) = 1 := by
      apply combinatorics_graph_eq_lem_3584 _ one_ne_zero
      · rw [S.size, hc1]
      · rw [S.const, norm_eventually_lem_12]
      · intro h0
        have := S.size d (algebraMap K F c)
        rw [h0, hc1, matrix_linear_eq_zero_lem_146] at this
        rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
        exact zero_ne_one hc1
    have h_diff_hyp_96 : S.w d q = 1 := by
      rw [← hdc]
      by_cases hqc : q - algebraMap K F c = 0
      · rw [sub_eq_zero.1 hqc]
      · apply Valuation.map_eq_of_sub_lt
        rw [Valuation.map_sub_swap]
        apply abs_eq_zero_lem_464 (by rw [hdc]; exact one_ne_zero)
        rw [S.size, S.size, hc1, matrix_linear_eq_zero_lem_146]
        have h0 := combinatorics_graph_lt_lem_342 ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
          (by rw [S.prop_fld_810, norm_eventually_lem_12]) hc
        rw [Valuation.map_sub_swap]
        rwa [matrix_linear_eq_zero_lem_146] at h0
    have : u j = q * u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
    rw [this, map_mul, h_diff_hyp_96, one_mul]
  · have hlt : S.polynomial_rings_lt_lem_158 (u j) < S.polynomial_rings_lt_lem_158 (u i) := by
      rw [hi']; exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (u i))
        (Finset.mem_univ j)) hj
    apply le_of_lt
    apply abs_eq_zero_lem_464 ((Valuation.ne_zero_iff _).2 (hu i))
    rw [S.size, S.size]
    exact combinatorics_graph_lt_lem_342 ((Valuation.ne_zero_iff _).2 (hu j)) hui (by rw [S.prop_fld_810, S.prop_fld_810]) hlt

theorem combinatorics_graph_le_lem_2172 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : matrixLinearDef_900 a = matrixLinearDef_900 b) (h : a ≤ b) :
    IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold matrixLinearDef_900 at h1
  unfold IsPolynomialRingsIffPred48
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h1 ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd h1 (ne_of_lt h)
  · exact neg_le_neg h

theorem combinatorics_graph_eq_lem_6184 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {G : F} (hG : G ≠ 0)
    (h : ∀ d, S.w d G ≤ S.polynomial_rings_lt_lem_158 G) (d : S.Dir) : S.w d G = S.polynomial_rings_lt_lem_158 G := by
  have coeff_ne_zero_of_val_lem : ∀ d, S.w d G ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hG
  have h0 : S.polynomial_rings_lt_lem_158 G ≠ 0 := (Valuation.ne_zero_iff _).2 hG
  have matrix_linear_eq_lem_1488 : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d G) := fun d => by
    have := combinatorics_graph_le_lem_2172 (coeff_ne_zero_of_val_lem d) h0 (S.size d G) (h d)
    rwa [S.prop_fld_810] at this
  exact combinatorics_graph_eq_lem_3584 (coeff_ne_zero_of_val_lem d) h0 (S.size d G) (by rw [combinatorics_graph_eq_zero_lem_232 S G matrix_linear_eq_lem_1488 d, S.prop_fld_810])

theorem combinatorics_graph_le_lem_2256 {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (h : ∀ i, ∃ j, a i = b j) : norm_le_lem w a ≤ norm_le_lem w b := by
  unfold norm_le_lem
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨j, hj⟩ := h i
  rw [hj]
  exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ j)

theorem combinatorics_graph_eq_lem_5246 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ τ : Perm (Fin 4)) : norm_le_lem w (u ∘ σ ∘ τ) = norm_le_lem w u := by
  apply le_antisymm
  · exact combinatorics_graph_le_lem_2256 w _ _ fun i => ⟨σ (τ i), rfl⟩
  · exact combinatorics_graph_le_lem_2256 w _ _ fun i => ⟨τ.symm (σ.symm i), by simp⟩

theorem combinatorics_graph_eq_lem_3200 {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) :
    norm_le_lem w (core_arithmetic_eq_lem_22340 w b) = norm_le_lem w u := by
  have hs : norm_le_lem w (core_arithmetic_eq_lem_22340 w b) = norm_le_lem w b := combinatorics_graph_eq_lem_5246 w b _ _
  rw [hs]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · rfl
  · apply le_antisymm
    · apply combinatorics_graph_le_lem_2256
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    · apply combinatorics_graph_le_lem_2256
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

theorem combinatorics_graph_eq_lem_470 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hm : ¬ ConvexMeasureNs1152 u S) {i j : Fin 4}
    (hi : S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hj : S.polynomial_rings_lt_lem_158 (u j) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (d : S.Dir) :
    S.w d (u j) = S.w d (u i) := by
  have hui : S.polynomial_rings_lt_lem_158 (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  simp only [ConvexMeasureNs1152, not_exists, not_and, not_forall, not_not] at hm
  obtain ⟨c, hc⟩ := hm i j hi
  set q := u j / u i with hq
  have polynomial_rings_eq_lem_774 : S.polynomial_rings_lt_lem_158 q = 1 := by
    rw [hq, map_div₀, hj, ← hi, div_self hui]
  have hc1 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1 := by
    rw [← polynomial_rings_eq_lem_774]; apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, polynomial_rings_eq_lem_774]; exact hc
  have hdc : S.w d (algebraMap K F c) = 1 := by
    apply combinatorics_graph_eq_lem_3584 _ one_ne_zero
    · rw [S.size, hc1]
    · rw [S.const, norm_eventually_lem_12]
    · intro h0
      have := S.size d (algebraMap K F c)
      rw [h0, hc1, matrix_linear_eq_zero_lem_146] at this
      rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
      exact zero_ne_one hc1
  have h_diff_hyp_96 : S.w d q = 1 := by
    rw [← hdc]
    by_cases hqc : q - algebraMap K F c = 0
    · rw [sub_eq_zero.1 hqc]
    · apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap]
      apply abs_eq_zero_lem_464 (by rw [hdc]; exact one_ne_zero)
      rw [S.size, S.size, hc1, matrix_linear_eq_zero_lem_146]
      have h0 := combinatorics_graph_lt_lem_342 ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
        (by rw [S.prop_fld_810, norm_eventually_lem_12]) hc
      rw [Valuation.map_sub_swap]
      rwa [matrix_linear_eq_zero_lem_146] at h0
  have : u j = q * u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
  rw [this, map_mul, h_diff_hyp_96, one_mul]

theorem combinatorics_graph_lt_lem_780 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) : S.w d x < S.w d y := by
  apply abs_eq_zero_lem_464 ((Valuation.ne_zero_iff _).2 hy)
  rw [S.size, S.size]
  exact combinatorics_graph_lt_lem_342 ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (by rw [S.prop_fld_810, S.prop_fld_810]) h

theorem combinatorics_graph_eq_lem_1372 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hxy : w (x + y) < N) (h : w y = N ∨ w x = N) :
    w x = N ∧ w y = N := by
  by_contra coeff_ne_zero_of_val_lem
  have hd : w x ≠ w y := by
    intro heq
    rcases h with h | h
    · exact coeff_ne_zero_of_val_lem ⟨heq.trans h, h⟩
    · exact coeff_ne_zero_of_val_lem ⟨h, heq.symm.trans h⟩
  have hm := (Valuation.map_add_of_distinct_val _ hd) ▸ hxy
  rcases h with h | h
  · exact (lt_of_le_of_lt (le_max_right _ _) hm).ne h
  · exact (lt_of_le_of_lt (le_max_left _ _) hm).ne h

theorem combinatorics_graph_prop_lem_582 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hY : IsWittSubspaceLePred160 u S Θ) (hM : ¬ ConvexMeasureNs1152 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (hmax : wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) (d : S.Dir)
        (h3 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u) :
    core_arithmetic_eq_lem_22340 (S.w d) b = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b ∨ (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) = S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) ∧
      S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) < S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) ∧
      core_arithmetic_eq_lem_22340 (S.w d) b = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b ∘ (Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))) := by
  have hnb : ∀ k, b k ≠ 0 := by
    intro k
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne k
    · rw [List.mem_singleton.1 h]; fin_cases k <;> simp [core_arithmetic_prop_lem_170, hu.ne]
  have matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0 + u 1) < norm_le_lem S.polynomial_rings_lt_lem_158 u := hN.2.2.2.2.2.1.2.1
  have h_eq_hyp_9622 : S.polynomial_rings_lt_lem_158 (b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∨ S.polynomial_rings_lt_lem_158 (b 2) = norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    unfold core_arithmetic_eq_lem_22340 at h3
    by_cases h1 : S.polynomial_rings_lt_lem_158 (b 1) < S.polynomial_rings_lt_lem_158 (b 0) <;> by_cases h2 : S.polynomial_rings_lt_lem_158 (b 3) < S.polynomial_rings_lt_lem_158 (b 2) <;>
      simp [h1, h2, Equiv.swap_apply_def] at h3 <;> tauto
  have key : S.polynomial_rings_lt_lem_158 (b 2) = S.polynomial_rings_lt_lem_158 (b 3) ∧ S.w d (b 2) = S.w d (b 3) := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h] at h_eq_hyp_9622 ⊢
      have hsum : u 2 + u 3 = -(u 0 + u 1) := by
        have := hu.eq
        rw [Fin.sum_univ_four] at this
        linear_combination this
      obtain ⟨h2, h3⟩ := combinatorics_graph_eq_lem_1372 S.polynomial_rings_lt_lem_158
        (by rw [hsum, Valuation.map_neg]; exact matrix_linear_le_lem_662) h_eq_hyp_9622
      exact ⟨h2.trans h3.symm, (combinatorics_graph_eq_lem_470 S u hu.ne hM h2 h3 d).symm⟩
    · rw [List.mem_singleton.1 h] at h_eq_hyp_9622 ⊢
      have h_le_hyp_3832 : S.polynomial_rings_lt_lem_158 (u 1) = norm_le_lem S.polynomial_rings_lt_lem_158 u ∨ S.polynomial_rings_lt_lem_158 (u 0) = norm_le_lem S.polynomial_rings_lt_lem_158 u := h_eq_hyp_9622
      obtain ⟨h0, h1⟩ := combinatorics_graph_eq_lem_1372 S.polynomial_rings_lt_lem_158 matrix_linear_le_lem_662 h_le_hyp_3832
      exact ⟨h0.trans h1.symm, (combinatorics_graph_eq_lem_470 S u hu.ne hM h0 h1 d).symm⟩
  have norm_le_lem_26 : ¬ S.polynomial_rings_lt_lem_158 (b 3) < S.polynomial_rings_lt_lem_158 (b 2) := by rw [key.1]; exact lt_irrefl _
  have has_deriv_eq_lem_62 : ¬ S.w d (b 3) < S.w d (b 2) := by rw [key.2]; exact lt_irrefl _
  by_cases hA : S.polynomial_rings_lt_lem_158 (b 1) < S.polynomial_rings_lt_lem_158 (b 0)
  · left
    unfold core_arithmetic_eq_lem_22340
    simp only [hA, combinatorics_graph_lt_lem_780 S d (hnb 1) (hnb 0) hA, norm_le_lem_26, has_deriv_eq_lem_62, ↓reduceIte]
  · by_cases hB : S.polynomial_rings_lt_lem_158 (b 0) < S.polynomial_rings_lt_lem_158 (b 1)
    · left
      unfold core_arithmetic_eq_lem_22340
      simp only [hA, lt_asymm (combinatorics_graph_lt_lem_780 S d (hnb 0) (hnb 1) hB), norm_le_lem_26, has_deriv_eq_lem_62, ↓reduceIte]
    · have h_exists_hyp_8 : S.polynomial_rings_lt_lem_158 (b 0) = S.polynomial_rings_lt_lem_158 (b 1) := le_antisymm (not_lt.1 hA) (not_lt.1 hB)
      by_cases h_sum_le_hyp_20 : S.w d (b 1) < S.w d (b 0)
      · right
        unfold core_arithmetic_eq_lem_22340
        simp only [hA, h_sum_le_hyp_20, norm_le_lem_26, has_deriv_eq_lem_62, ↓reduceIte, Equiv.Perm.coe_one, Function.comp_id,
          Function.comp_apply, id, and_true]
        exact h_exists_hyp_8
      · left
        unfold core_arithmetic_eq_lem_22340
        simp only [hA, h_sum_le_hyp_20, norm_le_lem_26, has_deriv_eq_lem_62, ↓reduceIte]

theorem combinatorics_graph_eq_lem_6046 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 p K F D) (d : S.Dir) (x Y IsPolynomialRingsExistsPred146 : F) (hx : x ≠ 0) (h_mem_hyp_2608 : IsPolynomialRingsExistsPred146 ≠ 0)
    (h : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (Y - IsPolynomialRingsExistsPred146)) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 IsPolynomialRingsExistsPred146)) : S.w d (x * Y ^ 4) = S.w d (x * IsPolynomialRingsExistsPred146 ^ 4) := by
  by_cases h0 : Y - IsPolynomialRingsExistsPred146 = 0
  · rw [sub_eq_zero.1 h0]
  have h_step_hyp_44998 : S.polynomial_rings_lt_lem_158 IsPolynomialRingsExistsPred146 ≠ 0 := (Valuation.ne_zero_iff _).2 h_mem_hyp_2608
  have hlt : S.polynomial_rings_lt_lem_158 (Y - IsPolynomialRingsExistsPred146) < S.polynomial_rings_lt_lem_158 IsPolynomialRingsExistsPred146 := abs_eq_zero_lem_464 h_step_hyp_44998 h
  have hY : S.polynomial_rings_lt_lem_158 Y = S.polynomial_rings_lt_lem_158 IsPolynomialRingsExistsPred146 := Valuation.map_eq_of_sub_lt _ hlt
  have h_mem_hyp_1032 : S.polynomial_rings_lt_lem_158 (Y ^ 3 + Y ^ 2 * IsPolynomialRingsExistsPred146 + Y * IsPolynomialRingsExistsPred146 ^ 2 + IsPolynomialRingsExistsPred146 ^ 3) ≤ S.polynomial_rings_lt_lem_158 IsPolynomialRingsExistsPred146 ^ 3 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_ <;>
      simp only [map_mul, map_pow, hY] <;>
      first
        | exact le_rfl
        | exact le_of_eq (pow_succ _ 2).symm
        | exact le_of_eq (pow_succ' _ 2).symm
  have he : x * Y ^ 4 =
      x * IsPolynomialRingsExistsPred146 ^ 4 + x * ((Y - IsPolynomialRingsExistsPred146) * (Y ^ 3 + Y ^ 2 * IsPolynomialRingsExistsPred146 + Y * IsPolynomialRingsExistsPred146 ^ 2 + IsPolynomialRingsExistsPred146 ^ 3)) := by
    ring
  rw [he]
  have hg : x * IsPolynomialRingsExistsPred146 ^ 4 ≠ 0 := mul_ne_zero hx (pow_ne_zero 4 h_mem_hyp_2608)
  by_cases he0 : x * ((Y - IsPolynomialRingsExistsPred146) * (Y ^ 3 + Y ^ 2 * IsPolynomialRingsExistsPred146 + Y * IsPolynomialRingsExistsPred146 ^ 2 + IsPolynomialRingsExistsPred146 ^ 3)) = 0
  · rw [he0, add_zero]
  apply mvpoly_poly_eq_lem_2480 S d hg
  apply combinatorics_graph_lt_lem_342 ((Valuation.ne_zero_iff _).2 he0) ((Valuation.ne_zero_iff _).2 hg)
    (by rw [S.prop_fld_810, S.prop_fld_810])
  rw [map_mul, map_mul, map_mul, map_pow]
  have hx0 : 0 < S.polynomial_rings_lt_lem_158 x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  apply mul_lt_mul_of_pos_left _ hx0
  calc S.polynomial_rings_lt_lem_158 (Y - IsPolynomialRingsExistsPred146) * S.polynomial_rings_lt_lem_158 (Y ^ 3 + Y ^ 2 * IsPolynomialRingsExistsPred146 + Y * IsPolynomialRingsExistsPred146 ^ 2 + IsPolynomialRingsExistsPred146 ^ 3)
        ≤ S.polynomial_rings_lt_lem_158 (Y - IsPolynomialRingsExistsPred146) * S.polynomial_rings_lt_lem_158 IsPolynomialRingsExistsPred146 ^ 3 := by gcongr
    _ < S.polynomial_rings_lt_lem_158 IsPolynomialRingsExistsPred146 * S.polynomial_rings_lt_lem_158 IsPolynomialRingsExistsPred146 ^ 3 := mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.2 h_step_hyp_44998) 3)
    _ = S.polynomial_rings_lt_lem_158 IsPolynomialRingsExistsPred146 ^ 4 := (pow_succ' _ 3).symm


theorem combinatorics_graph_eq_lem_300 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold matrixLinearDef_900
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem combinatorics_graph_eq_lem_606 {a : Γ} (ha : a ≠ 0) : matrixLinearDef_900 a⁻¹ = -matrixLinearDef_900 a := by
  have h := combinatorics_graph_eq_lem_300 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, matrix_linear_eq_zero_lem_146] at h
  linarith

theorem combinatorics_graph_ne_zero_lem_72 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a / b) = matrixLinearDef_900 a - matrixLinearDef_900 b := by
  rw [div_eq_mul_inv, combinatorics_graph_eq_lem_300 ha (inv_ne_zero hb), combinatorics_graph_eq_lem_606 hb]
  ring

theorem abs_eq_zero_lem_210 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [matrix_linear_eq_zero_lem_146]
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_300 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem combinatorics_graph_eq_zero_lem_118 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0) : IsPolynomialRingsIffPred48 (a * b) = 0 := by
  by_cases h0 : a = 0
  · rw [h0, zero_mul]; exact ha ▸ h0 ▸ rfl
  by_cases h1 : b = 0
  · rw [h1, mul_zero]; exact hb ▸ h1 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 h1
  rw [← WithZero.coe_mul]
  unfold IsPolynomialRingsIffPred48 at ha hb ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha hb ⊢
  show -((ofLex (Multiplicative.toAdd x)).2 + (ofLex (Multiplicative.toAdd y)).2) = 0
  linarith

theorem combinatorics_graph_eq_zero_lem_308 {a : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) : IsPolynomialRingsIffPred48 a⁻¹ = 0 := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero]; exact ha ▸ h0 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  rw [← WithZero.coe_inv]
  unfold IsPolynomialRingsIffPred48 at ha ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha ⊢
  show -(-(ofLex (Multiplicative.toAdd x)).2) = 0
  linarith

theorem combinatorics_graph_eq_zero_lem_390 {a b : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (hb : IsPolynomialRingsIffPred48 b = 0) : IsPolynomialRingsIffPred48 (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact combinatorics_graph_eq_zero_lem_118 ha (combinatorics_graph_eq_zero_lem_308 hb)

theorem abs_iff_lem_100 {a : Γ} (ha : IsPolynomialRingsIffPred48 a = 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = 0 := by
  induction n with
  | zero => simpa using norm_eventually_lem_12
  | succ n ih => rw [pow_succ]; exact combinatorics_graph_eq_zero_lem_118 ih ha

theorem combinatorics_graph_iff_lem_64 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h_abs_le_hyp_136 : IsPolynomialRingsIffPred48 a = 0) (h_eq_hyp_9796 : IsPolynomialRingsIffPred48 b = 0) :
    a ≤ b ↔ matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h | h
    · rw [h]
    · exact le_of_lt (combinatorics_graph_lt_lem_342 ha hb (h_abs_le_hyp_136.trans h_eq_hyp_9796.symm) h)
  · intro h
    by_contra h'
    have := combinatorics_graph_lt_lem_342 hb ha (h_eq_hyp_9796.trans h_abs_le_hyp_136.symm) (not_le.1 h')
    linarith

theorem combinatorics_graph_iff_lem_316 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h_abs_le_hyp_136 : IsPolynomialRingsIffPred48 a = 0) (h_eq_hyp_9796 : IsPolynomialRingsIffPred48 b = 0) :
    a < b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b := by
  rw [← not_le, ← not_le, combinatorics_graph_iff_lem_64 hb ha h_eq_hyp_9796 h_abs_le_hyp_136]

theorem combinatorics_graph_eq_lem_634 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (h_step_hyp_59176 δ0 : F → F) (φ c : F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hl : lam D a ≠ 0) (h2 : (2 : F) ≠ 0) :
    absDef_186 D h_step_hyp_59176 a c - absDef_186 D δ0 a c =
      (h_step_hyp_59176 (artinGaloisDef_970 D a) - δ0 (artinGaloisDef_970 D a) - φ * D (artinGaloisDef_970 D a)) -
      (h_step_hyp_59176 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) *
        (D (artinGaloisDef_970 D a) / lam D a) +
      c * artinGaloisDef_970 D a * ((h_step_hyp_59176 (a 0 / a 1) - δ0 (a 0 / a 1) - φ * D (a 0 / a 1)) / (a 0 / a 1) -
        (h_step_hyp_59176 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) * artinGaloisDef_970 D a) := by
  have hg : a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have hT : D (a 0 / a 1) = artinGaloisDef_970 D a * lam D a * (a 0 / a 1) := by
    unfold artinGaloisDef_970; rw [div_mul_cancel₀ _ hl]; unfold artinGaloisDef_26; field_simp
  have hL : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by
    unfold lam artinGaloisDef_26; field_simp
  unfold absDef_186 mvpolyPolyDef_1070 combinatoricsGraphDef_306 symbol
  rw [hT, hL]
  generalize D (artinGaloisDef_970 D a) = X at *
  generalize artinGaloisDef_970 D a = T at *
  generalize lam D a = l at *
  generalize a 0 / a 1 = g at *
  generalize a 1 / a 3 = h at *
  field_simp
  ring

theorem combinatorics_graph_le_lem_1058 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (h_step_hyp_59176 δ0 : F → F) (φ c : F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0)
    (h3 : a 3 ≠ 0) (h2 : (2 : F) ≠ 0) (he : ∀ g, w (h_step_hyp_59176 g - δ0 g - φ * D g) ≤ w 2 * w g)
    (hc : w c ≤ 1) (ht : w (artinGaloisDef_970 D a) ≤ 1) :
    w (absDef_186 D h_step_hyp_59176 a c - absDef_186 D δ0 a c) ≤ w 2 * max (w (artinGaloisDef_970 D a)) (w (D (artinGaloisDef_970 D a) / lam D a)) := by
  by_cases hl : lam D a = 0
  · have hT : artinGaloisDef_970 D a = 0 := by unfold artinGaloisDef_970; rw [hl, div_zero]
    have hd : absDef_186 D h_step_hyp_59176 a c - absDef_186 D δ0 a c = h_step_hyp_59176 0 - δ0 0 - φ * D 0 := by
      unfold absDef_186; rw [hT, hl]; simp
    rw [hd]
    refine le_trans (he 0) ?_
    rw [map_zero, mul_zero]
    exact zero_le
  rw [combinatorics_graph_eq_lem_634 D h_step_hyp_59176 δ0 φ c a h0 h1 h3 hl h2]
  have hE : ∀ g, g ≠ 0 → w ((h_step_hyp_59176 g - δ0 g - φ * D g) / g) ≤ w 2 := by
    intro g hg
    have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc w (h_step_hyp_59176 g - δ0 g - φ * D g) * (w g)⁻¹ ≤ w 2 * w g * (w g)⁻¹ :=
          mul_le_mul' (he g) le_rfl
      _ = w 2 := mul_inv_cancel_right₀ hw _
  have h_ideal_hyp_78 := hE _ (div_ne_zero h1 h3)
  have h_le_hyp_1616 := hE _ (div_ne_zero h0 h1)
  set M := max (w (artinGaloisDef_970 D a)) (w (D (artinGaloisDef_970 D a) / lam D a)) with hM
  have h_step_hyp_10942 : w (artinGaloisDef_970 D a) ≤ M := le_max_left _ _
  have h_le_hyp_2852 : w (D (artinGaloisDef_970 D a) / lam D a) ≤ M := le_max_right _ _
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact le_trans (he _) (mul_le_mul' le_rfl h_step_hyp_10942)
    · rw [map_mul]; exact mul_le_mul' h_ideal_hyp_78 h_le_hyp_2852
  · have core_arithmetic_prop_lem_2620 : w ((h_step_hyp_59176 (a 0 / a 1) - δ0 (a 0 / a 1) - φ * D (a 0 / a 1)) / (a 0 / a 1) -
        (h_step_hyp_59176 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) * artinGaloisDef_970 D a) ≤ w 2 := by
      apply Valuation.map_sub_le _ h_le_hyp_1616
      rw [map_mul]
      calc _ ≤ w 2 * 1 := mul_le_mul' h_ideal_hyp_78 ht
        _ = w 2 := mul_one _
    rw [map_mul, map_mul]
    calc w c * w (artinGaloisDef_970 D a) * _ ≤ 1 * M * w 2 := mul_le_mul' (mul_le_mul' hc h_step_hyp_10942) core_arithmetic_prop_lem_2620
      _ = w 2 * M := by rw [one_mul, mul_comm]

theorem combinatorics_graph_le_lem_3040 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (core_arithmetic_eq_lem_22340 w b 0) ≤ w (core_arithmetic_eq_lem_22340 w b 1) := by
  unfold core_arithmetic_eq_lem_22340
  split_ifs with h1 h2 <;> simp [Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1

theorem combinatorics_graph_eq_lem_4502 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w b 2 + core_arithmetic_eq_lem_22340 w b 3 = b 2 + b 3 := by
  unfold core_arithmetic_eq_lem_22340
  split_ifs <;> simp [Equiv.swap_apply_def] <;> ring

theorem combinatorics_graph_prop_lem_1150 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hY : IsWittSubspaceLePred160 u S Θ) (hM : ¬ ConvexMeasureNs1152 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (hmax : wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) (d : S.Dir)
        (h3 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hz : submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b))
    (ht : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) ≤ 1) (c : F) (hc : c = 0 ∨ c = 1 / 7) (coeff_ne_zero_of_val_lem : absDef_186 D (S.δ d)
        (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) c ≠ absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) c) :
    matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) c - absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) c)) <
      matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
               (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then 1 / 7 else 0))) := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [core_arithmetic_prop_lem_170, hu.ne]
  have hbs : S.polynomial_rings_lt_lem_158 (b 2 + b 3) = S.polynomial_rings_lt_lem_158 (u 0 + u 1) := by
    rcases List.mem_cons.1 hb with h | h
    · have h4 := hu.eq
      rw [Fin.sum_univ_four] at h4
      have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
      rw [h, this, Valuation.map_neg]
    · rw [List.mem_singleton.1 h]; simp [core_arithmetic_prop_lem_170]
  have h_eq_hyp_608 := combinatorics_graph_eq_lem_4502 S.polynomial_rings_lt_lem_158 b
  have matrix_linear_le_lem_662 := combinatorics_graph_le_lem_3040 S.polynomial_rings_lt_lem_158 b
  have h_mem_hyp_2742 : norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) = S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) := (combinatorics_graph_eq_lem_3200 S.polynomial_rings_lt_lem_158 u b hb).trans h3.symm
  obtain ⟨-, polynomial_rings_eq_of_mvpoly_poly_lem_560, h_le_hyp_1782, h_step_hyp_49376⟩ := hN.2.2.2.2.2.1
  have h_step_hyp_11352 : MatrixLinearNs2836 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact h_le_hyp_1782
    · rw [List.mem_singleton.1 h, combinatorics_graph_eq_lem_4976]; exact h_step_hyp_49376
  have h_le_hyp_1588 : S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ IsWittSubspaceLtPred50 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) := by
    have := hY.1; rw [← hmax] at this; exact this
  have h_step_hyp_45868 : polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) ≤ S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 := by rw [← hz]; exact IsConvexMeasureExistsPred82.1
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; simpa using this
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hθ := hN.2.2.1
  have h_eq_hyp_26 := hN.2.2.2.1
  have h_step_hyp_16452 := hN.2.2.2.2.1
  set a := core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b with h_step_hyp_7092
  have ha : ∀ i, a i ≠ 0 := fun i => hb' _
  obtain ⟨-, -, hc3, -, -⟩ := h_step_hyp_11352 h_mem_hyp_2742.symm
  have h13 : S.polynomial_rings_lt_lem_158 (a 1) ≤ S.polynomial_rings_lt_lem_158 (a 3) := by
    rw [← h_mem_hyp_2742]; exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ 1)
  have h_le_hyp_7634 : S.polynomial_rings_lt_lem_158 (a 2) = S.polynomial_rings_lt_lem_158 (a 3) := by
    have hs : S.polynomial_rings_lt_lem_158 (a 2 + a 3) < S.polynomial_rings_lt_lem_158 (a 3) := by rw [h_eq_hyp_608, hbs, h3]; exact polynomial_rings_eq_of_mvpoly_poly_lem_560
    have he : a 2 = (a 2 + a 3) - a 3 := by ring
    conv_lhs => rw [he]
    exact Valuation.map_sub_eq_of_lt_right _ hs
  have h_step_hyp_604 : S.polynomial_rings_lt_lem_158 (3 : F) = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]; exact Valuation.map_one_add_of_lt _ core_arithmetic_exists_lem_718
  have h_step_hyp_30972 : S.polynomial_rings_lt_lem_158 (7 : F) = 1 := by
    rw [show (7 : F) = 1 + 2 * 3 by norm_num]
    apply Valuation.map_one_add_of_lt
    rw [map_mul, h_step_hyp_604, mul_one]; exact core_arithmetic_exists_lem_718
  have h_step_hyp_22396 : S.polynomial_rings_lt_lem_158 c ≤ 1 := by
    rcases hc with h | h <;> rw [h]
    · simp
    · rw [map_div₀, map_one, h_step_hyp_30972, div_one]
  have he : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := hφ
  have hB := combinatorics_graph_le_lem_1058 D S.polynomial_rings_lt_lem_158 (S.δ d) S.δ0 φ c a (ha 0) (ha 1) (ha 3) h_ne_zero_hyp_556 he h_step_hyp_22396 ht
  set c' : F := if S.polynomial_rings_lt_lem_158 (a 0) < S.polynomial_rings_lt_lem_158 (a 1) then 1 / 7 else 1 with hc'
  have h_le_hyp_552 : S.polynomial_rings_lt_lem_158 c' ≤ 1 := by
    rw [hc']; split_ifs
    · rw [map_div₀, map_one, h_step_hyp_30972, div_one]
    · rw [map_one]
  have hQ : S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D a) / lam D a) ≤ max (S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D a c')) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a)) := by
    have hq : D (artinGaloisDef_970 D a) / lam D a = IsAbsPropPred2 D a c' - artinGaloisDef_970 D a - c' * artinGaloisDef_970 D a ^ 2 := by unfold IsAbsPropPred2; ring
    rw [hq]
    apply Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_max_left _ _) (le_max_right _ _))
    rw [map_mul, map_pow, pow_two]
    calc S.polynomial_rings_lt_lem_158 c' * (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a)) ≤ 1 * (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a) * 1) :=
          mul_le_mul' h_le_hyp_552 (mul_le_mul' le_rfl ht)
      _ = S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a) := by rw [one_mul, mul_one]
      _ ≤ _ := le_max_right _ _

  set c0 : F := if S.polynomial_rings_lt_lem_158 (a 0) < S.polynomial_rings_lt_lem_158 (a 1) then 1 / 7 else 0 with hc0
  have h_le_hyp_9290 : S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤
      S.polynomial_rings_lt_lem_158 (a 0) * S.polynomial_rings_lt_lem_158 (a 1) * S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 a c0) ^ 4 / S.polynomial_rings_lt_lem_158 (a 3) ^ 2 := by
    have := h_le_hyp_1588; unfold IsWittSubspaceLtPred50 at this; rw [h_mem_hyp_2742, map_mul, map_mul, map_pow] at this; exact this
  have h_ne_zero_hyp_836 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_hyp_556
  have hwa : ∀ i, S.polynomial_rings_lt_lem_158 (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (ha i)
  have h_ne_zero_hyp_882 : absDef_186 D S.δ0 a c0 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow (by norm_num), mul_zero, zero_div] at h_le_hyp_9290
    exact mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_836) (pow_ne_zero _ hθ) (le_antisymm h_le_hyp_9290 zero_le)
  have hwy : S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 a c0) ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_hyp_882
  have h_le_hyp_4462 := (combinatorics_graph_iff_lem_64 (by simp [h_ne_zero_hyp_836, hθ]) (by simp [hwa, hwy])
    (combinatorics_graph_eq_zero_lem_118 (abs_iff_lem_100 (S.prop_fld_810 _) _) (abs_iff_lem_100 h_eq_hyp_26 _))
    (combinatorics_graph_eq_zero_lem_390 (combinatorics_graph_eq_zero_lem_118 (combinatorics_graph_eq_zero_lem_118 (S.prop_fld_810 _) (S.prop_fld_810 _))
      (abs_iff_lem_100 (S.prop_fld_810 _) _)) (abs_iff_lem_100 (S.prop_fld_810 _) _))).1 h_le_hyp_9290
  rw [combinatorics_graph_eq_lem_300 (pow_ne_zero _ h_ne_zero_hyp_836) (pow_ne_zero _ hθ), abs_eq_zero_lem_210 h_ne_zero_hyp_836,
    abs_eq_zero_lem_210 hθ, combinatorics_graph_ne_zero_lem_72 (by simp [hwa, hwy]) (pow_ne_zero _ (hwa 3)),
    combinatorics_graph_eq_lem_300 (by simp [hwa]) (pow_ne_zero _ hwy), combinatorics_graph_eq_lem_300 (hwa 0) (hwa 1),
    abs_eq_zero_lem_210 hwy, abs_eq_zero_lem_210 (hwa 3)] at h_le_hyp_4462
  have polynomial_rings_eq_lem_2624 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < 0 := by
    have := (combinatorics_graph_iff_lem_316 h_ne_zero_hyp_836 one_ne_zero (S.prop_fld_810 _) norm_eventually_lem_12).1 core_arithmetic_exists_lem_718
    rwa [matrix_linear_eq_zero_lem_146] at this
  have h_ne_zero_hyp_728 : matrixLinearDef_900 Θ < 0 := combinatorics_graph_lt_lem_94 hθ h_eq_hyp_26 h_step_hyp_16452
  have h_abs_le_hyp_240 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 0)) ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 1)) :=
    (combinatorics_graph_iff_lem_64 (hwa 0) (hwa 1) (S.prop_fld_810 _) (S.prop_fld_810 _)).1 matrix_linear_le_lem_662
  have h_le_hyp_5386 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 1)) ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 3)) :=
    (combinatorics_graph_iff_lem_64 (hwa 1) (hwa 3) (S.prop_fld_810 _) (S.prop_fld_810 _)).1 h13
  have hK2 : S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D a c') < S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 a c0) := by
    by_cases h_step_hyp_21172 : IsAbsPropPred2 D a c' = 0
    · rw [h_step_hyp_21172, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwz : S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D a c') ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_hyp_21172
    have hZ' : S.polynomial_rings_lt_lem_158 (a 0) * S.polynomial_rings_lt_lem_158 (a 1) * S.polynomial_rings_lt_lem_158 (a 3) * S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D a c') ^ 4 / S.polynomial_rings_lt_lem_158 (a 3) ^ 3 ≤
        S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 := by
      have := h_step_hyp_45868; unfold polynomialRingsDef_754 at this
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, h_le_hyp_7634] at this
      exact this
    have h_exp_hyp_98 := (combinatorics_graph_iff_lem_64 (by simp [hwa, hwz])
      (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_836) (pow_ne_zero _ hθ))
      (combinatorics_graph_eq_zero_lem_390 (combinatorics_graph_eq_zero_lem_118 (combinatorics_graph_eq_zero_lem_118 (combinatorics_graph_eq_zero_lem_118 (S.prop_fld_810 _)
        (S.prop_fld_810 _)) (S.prop_fld_810 _)) (abs_iff_lem_100 (S.prop_fld_810 _) _)) (abs_iff_lem_100 (S.prop_fld_810 _) _))
      (combinatorics_graph_eq_zero_lem_118 (abs_iff_lem_100 (S.prop_fld_810 _) _)
        (abs_iff_lem_100 h_eq_hyp_26 _))).1 hZ'
    rw [combinatorics_graph_ne_zero_lem_72 (by simp [hwa, hwz]) (pow_ne_zero _ (hwa 3)),
      combinatorics_graph_eq_lem_300 (by simp [hwa]) (pow_ne_zero _ hwz),
      combinatorics_graph_eq_lem_300 (by simp [hwa]) (hwa 3), combinatorics_graph_eq_lem_300 (hwa 0) (hwa 1),
      abs_eq_zero_lem_210 hwz, abs_eq_zero_lem_210 (hwa 3),
      combinatorics_graph_eq_lem_300 (pow_ne_zero _ h_ne_zero_hyp_836) (pow_ne_zero _ hθ),
      abs_eq_zero_lem_210 h_ne_zero_hyp_836, abs_eq_zero_lem_210 hθ] at h_exp_hyp_98
    rw [combinatorics_graph_iff_lem_316 (mul_ne_zero h_ne_zero_hyp_836 hwz) hwy (combinatorics_graph_eq_zero_lem_118 (S.prop_fld_810 _) (S.prop_fld_810 _))
      (S.prop_fld_810 _), combinatorics_graph_eq_lem_300 h_ne_zero_hyp_836 hwz]
    push_cast at h_le_hyp_4462 h_exp_hyp_98
    nlinarith
  have hK1 : S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a) < S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 a c0) := by
    by_cases matrix_linear_exists_lem_1318 : artinGaloisDef_970 D a = 0
    · rw [matrix_linear_exists_lem_1318, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwt : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a) ≠ 0 := (Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318
    have val_fld_2864 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a)) ≤ 0 := by
      have := (combinatorics_graph_iff_lem_64 hwt one_ne_zero (S.prop_fld_810 _) norm_eventually_lem_12).1 ht
      rwa [matrix_linear_eq_zero_lem_146] at this
    rw [map_mul, map_div₀, map_pow, map_div₀] at hc3
    have hL : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 0) / S.polynomial_rings_lt_lem_158 (a 1) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a) ^ 7) =
        matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 0)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 1)) + 7 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a)) := by
      rw [combinatorics_graph_eq_lem_300 (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt),
        combinatorics_graph_ne_zero_lem_72 (hwa 0) (hwa 1), abs_eq_zero_lem_210 hwt]
      push_cast; ring
    have h_finrank_le_hyp_98 : IsPolynomialRingsIffPred48 (S.polynomial_rings_lt_lem_158 (a 0) / S.polynomial_rings_lt_lem_158 (a 1) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a) ^ 7) = 0 :=
      combinatorics_graph_eq_zero_lem_118 (combinatorics_graph_eq_zero_lem_390 (S.prop_fld_810 _) (S.prop_fld_810 _)) (abs_iff_lem_100 (S.prop_fld_810 _) _)
    have prop_fld_1452 : S.polynomial_rings_lt_lem_158 (a 0) / S.polynomial_rings_lt_lem_158 (a 1) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a) ^ 7 ≠ 0 :=
      mul_ne_zero (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt)
    have h_mem_hyp_3830 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 0)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 1)) + 7 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a)) ≤
        7 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) + 4 * matrixLinearDef_900 Θ - 3 * (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 1)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 3))) ∨
        matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 0)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 1)) + 7 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a)) ≤ 7 * matrixLinearDef_900 Θ := by
      rcases le_max_iff.1 hc3 with h | h
      · left
        have hx : S.polynomial_rings_lt_lem_158 (a 1) / S.polynomial_rings_lt_lem_158 (a 3) ≠ 0 := div_ne_zero (hwa 1) (hwa 3)
        have hr : S.polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4 / (S.polynomial_rings_lt_lem_158 (a 1) / S.polynomial_rings_lt_lem_158 (a 3)) ^ 3 ≠ 0 :=
          div_ne_zero (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_836) (pow_ne_zero _ hθ)) (pow_ne_zero _ hx)
        have hg := (combinatorics_graph_iff_lem_64 prop_fld_1452 hr h_finrank_le_hyp_98 (combinatorics_graph_eq_zero_lem_390 (combinatorics_graph_eq_zero_lem_118
          (abs_iff_lem_100 (S.prop_fld_810 _) _) (abs_iff_lem_100 h_eq_hyp_26 _))
          (abs_iff_lem_100 (combinatorics_graph_eq_zero_lem_390 (S.prop_fld_810 _) (S.prop_fld_810 _)) _))).1 h
        rw [hL, combinatorics_graph_ne_zero_lem_72 (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_836) (pow_ne_zero _ hθ))
          (pow_ne_zero _ hx), combinatorics_graph_eq_lem_300 (pow_ne_zero _ h_ne_zero_hyp_836) (pow_ne_zero _ hθ),
          abs_eq_zero_lem_210 h_ne_zero_hyp_836, abs_eq_zero_lem_210 hθ, abs_eq_zero_lem_210 hx,
          combinatorics_graph_ne_zero_lem_72 (hwa 1) (hwa 3)] at hg
        push_cast at hg
        linarith
      · right
        have hg := (combinatorics_graph_iff_lem_64 prop_fld_1452 (pow_ne_zero _ hθ) h_finrank_le_hyp_98 (abs_iff_lem_100 h_eq_hyp_26 _)).1 h
        rw [hL, abs_eq_zero_lem_210 hθ] at hg
        push_cast at hg
        linarith
    rw [combinatorics_graph_iff_lem_316 (mul_ne_zero h_ne_zero_hyp_836 hwt) hwy (combinatorics_graph_eq_zero_lem_118 (S.prop_fld_810 _) (S.prop_fld_810 _))
      (S.prop_fld_810 _), combinatorics_graph_eq_lem_300 h_ne_zero_hyp_836 hwt]
    push_cast at h_le_hyp_4462
    rcases h_mem_hyp_3830 with h | h <;> nlinarith
  have hlt : ∀ x, x ≤ max (S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D a c')) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a)) →
      S.polynomial_rings_lt_lem_158 2 * x < S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 a c0) := fun x hx => by
    rcases le_max_iff.1 hx with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK2
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK1
  have hdiff := lt_of_le_of_lt hB (hlt _ (max_le (le_max_right _ _) hQ))
  exact combinatorics_graph_lt_lem_342 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 coeff_ne_zero_of_val_lem)) hwy
    (by rw [S.prop_fld_810, S.prop_fld_810]) hdiff

theorem combinatorics_graph_ne_zero_lem_38 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) {b : Fin 4 → F} (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) :
    ∀ j, b j ≠ 0 := by
  rcases List.mem_cons.1 hb with h | h
  · rw [h]; exact hu.ne
  · rw [List.mem_singleton.1 h]
    intro j
    fin_cases j <;> simp [core_arithmetic_prop_lem_170, hu.ne]

theorem combinatorics_graph_prop_lem_1066 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hY : IsWittSubspaceLePred160 u S Θ) (hM : ¬ ConvexMeasureNs1152 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (hmax : wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) (d : S.Dir)
        (h3 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hz : submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b))
    (hs : core_arithmetic_eq_lem_22340 (S.w d) b = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
        (hc : (S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) ↔ S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b
        1)))
    (ht : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) ≤ 1) :
    S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 * core_arithmetic_eq_lem_22340 (S.w d) b 1 * absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b)
      (if S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0) < S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 * core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 * absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
      (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then 1 / 7 else 0) ^ 4) := by
  have hB : ∀ j, core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b j ≠ 0 := fun j => by unfold core_arithmetic_eq_lem_22340; exact combinatorics_graph_ne_zero_lem_38 hu hb _
  rw [hs]
  have hif : (if S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then (1 / 7 : F) else 0) =
      (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then (1 / 7 : F) else 0) := by
    exact if_congr hc rfl rfl
  rw [hif]
  have hc' : (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then (1 / 7 : F) else 0) = 0 ∨
      (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then (1 / 7 : F) else 0) = 1 / 7 := by
    split_ifs <;> simp
  by_cases h_step_hyp_11710 : absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
      (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then (1 / 7 : F) else 0) =
      absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then (1 / 7 : F) else 0)
  · rw [h_step_hyp_11710]
  have hD := combinatorics_graph_prop_lem_1150 hu S hN IsConvexMeasureExistsPred82 hY hM hb hmax d h3 hz ht _ hc' h_step_hyp_11710
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_mem_hyp_2608 : absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
      (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then (1 / 7 : F) else 0) ≠ 0 := by
    intro h0
    have h1 := hY.1
    rw [← hmax] at h1
    unfold wittSubspaceDef_750 IsWittSubspaceLtPred50 at h1
    rw [h0] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, map_zero,
      zero_div] at h1
    have h2 : S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 h_ne_zero_hyp_556)) (pow_ne_zero _ hN.2.2.1)
    exact h2 (le_antisymm h1 zero_le)
  exact combinatorics_graph_eq_lem_6046 S d _ _ _ (mul_ne_zero (hB 0) (hB 1)) h_mem_hyp_2608 hD

theorem combinatorics_graph_eq_lem_2126 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold matrixLinearDef_900
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem abs_ne_zero_lem_276 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [matrix_linear_eq_zero_lem_146]
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_2126 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem combinatorics_graph_eq_lem_458 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a / b) = matrixLinearDef_900 a - matrixLinearDef_900 b := by
  have h := combinatorics_graph_eq_lem_2126 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem combinatorics_graph_ne_zero_lem_456 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  by_contra h'
  exact absurd h (not_le.2 (abs_eq_zero_lem_464 ha (not_le.1 h')))

theorem combinatorics_graph_ne_zero_lem_64 {F : Type} [Field F] (w : Valuation F Γ) {u b : Fin 4 → F}
    (hu : ∀ i, u i ≠ 0) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (i : Fin 4) : core_arithmetic_eq_lem_22340 w b i ≠ 0 := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [core_arithmetic_prop_lem_170, hu]
  unfold core_arithmetic_eq_lem_22340
  simp only [Function.comp_apply]
  exact hb' _

theorem combinatorics_graph_le_lem_1600 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (core_arithmetic_eq_lem_22340 w b 0) ≤ w (core_arithmetic_eq_lem_22340 w b 1) := by
  unfold core_arithmetic_eq_lem_22340
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    simp [h1, h3, Equiv.swap_apply_def]
  all_goals first | exact le_of_lt h1 | exact not_lt.1 h1

theorem combinatorics_graph_eq_lem_3364 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) : w 7 = 1 := by
  have h3 : w 3 = 1 := by
    have h : (3 : F) = 1 + 2 := by norm_num
    rw [h]; exact Valuation.map_one_add_of_lt w h2
  have core_arithmetic_eq_lem_23628 : w 6 < 1 := by
    have h : (6 : F) = 2 * 3 := by norm_num
    rw [h, map_mul, h3, mul_one]; exact h2
  have h : (7 : F) = 1 + 6 := by norm_num
  rw [h]; exact Valuation.map_one_add_of_lt w core_arithmetic_eq_lem_23628


theorem combinatorics_graph_prop_lem_916 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hY : IsWittSubspaceLePred160 u S Θ) (hM : ¬ ConvexMeasureNs1152 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (hmax : wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) (d : S.Dir)
        (h3 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hz : submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b))
    (hs : core_arithmetic_eq_lem_22340 (S.w d) b = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
        (hc : ¬ (S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) ↔ S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158
        b 1))) :
    S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 * core_arithmetic_eq_lem_22340 (S.w d) b 1 * absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b)
      (if S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0) < S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 * core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 * absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
      (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then 1 / 7 else 0) ^ 4) := by
  have coeff_ne_zero_of_val_lem : ∀ i, core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b i ≠ 0 := combinatorics_graph_ne_zero_lem_64 S.polynomial_rings_lt_lem_158 hu.ne hb
  have core_arithmetic_eq_lem_15176 : ∀ i, S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem i)
  have h_le_hyp_10054 := combinatorics_graph_le_lem_1600 S.polynomial_rings_lt_lem_158 b
  have h_exists_hyp_8 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) = S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) := by
    by_contra h
    have hlt := lt_of_le_of_ne h_le_hyp_10054 h
    have h_step_hyp_24064 : S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) := by
      apply abs_eq_zero_lem_464 ((Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 1))
      rw [S.size, S.size]
      exact combinatorics_graph_lt_lem_342 (core_arithmetic_eq_lem_15176 0) (core_arithmetic_eq_lem_15176 1) (by rw [S.prop_fld_810, S.prop_fld_810]) hlt
    exact hc ⟨fun _ => hlt, fun _ => h_step_hyp_24064⟩
  have core_arithmetic_le_lem_1142 : ¬ S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) := by rw [h_exists_hyp_8]; exact lt_irrefl _
  have h_step_hyp_24064 : S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) := by
    by_contra h
    exact hc ⟨fun h' => absurd h' h, fun h' => absurd h' core_arithmetic_le_lem_1142⟩
  rw [hs, ite_eq_left h_step_hyp_24064, ite_eq_right core_arithmetic_le_lem_1142]
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) = norm_le_lem S.polynomial_rings_lt_lem_158 u := combinatorics_graph_eq_lem_3200 S.polynomial_rings_lt_lem_158 u b hb
  have h_log_le_hyp_782 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) := by rw [hnA]; exact h3
  have h_step_hyp_11352 : MatrixLinearNs2836 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) Θ := by
    have h_step_hyp_19804 := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact h_step_hyp_19804.2.2.1
    · rw [List.mem_singleton.1 h, combinatorics_graph_eq_lem_4976]; exact h_step_hyp_19804.2.2.2
  obtain ⟨hc1, -, hc3, h_eq_hyp_1426, -⟩ := h_step_hyp_11352 h_log_le_hyp_782
  have polynomial_rings_le_lem_1006 : S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤
      S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 * core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 * absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0 ^ 4) /
        norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) ^ 2 := by
    have h := hY.1
    rw [← hmax] at h
    unfold wittSubspaceDef_750 IsWittSubspaceLtPred50 at h
    rwa [ite_eq_right core_arithmetic_le_lem_1142] at h
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have h := S.small
    simpa using h
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_hyp_556
  have hΘ : Θ ≠ 0 := hN.2.2.1
  have h7 : S.polynomial_rings_lt_lem_158 7 = 1 := combinatorics_graph_eq_lem_3364 S.polynomial_rings_lt_lem_158 h2
  have h_mem_hyp_2608 : absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0 ≠ 0 := by
    intro h0
    have h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 * core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 * absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0 ^ 4) /
        norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) ^ 2 = 0 := by
      rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div]
    rw [h_deriv_hyp_28] at polynomial_rings_le_lem_1006
    exact mul_ne_zero (pow_ne_zero _ h_le_hyp_11598) (pow_ne_zero _ hΘ) (le_antisymm polynomial_rings_le_lem_1006 zero_le)
  have h_step_hyp_17756 : S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0) ≠ 0 := (Valuation.ne_zero_iff _).2 h_mem_hyp_2608
  have hr1 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 / core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) = 1 := by rw [map_div₀, h_exists_hyp_8, div_self (core_arithmetic_eq_lem_15176 1)]
  have hx0 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 / core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
  have h_step_hyp_46962 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < 0 := by
    have h := combinatorics_graph_lt_lem_342 h_le_hyp_11598 one_ne_zero (by rw [S.prop_fld_810, norm_eventually_lem_12]) h2
    rwa [matrix_linear_eq_zero_lem_146] at h
  have h_lt_hyp_180 : matrixLinearDef_900 Θ < 0 := combinatorics_graph_lt_lem_94 hΘ hN.2.2.2.1 hN.2.2.2.2.1
  have h_le_hyp_2580 : matrixLinearDef_900 Θ ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 / core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3)) := combinatorics_graph_ne_zero_lem_456 hΘ hc1
  have MatrixLinearNs618 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 / core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3)) =
      matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3)) := by
    rw [map_div₀, combinatorics_graph_eq_lem_458 (core_arithmetic_eq_lem_15176 1) (core_arithmetic_eq_lem_15176 3)]
  have IsMatrixLinearIffPred70 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1)) ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3)) := by
    apply combinatorics_graph_ne_zero_lem_456 (core_arithmetic_eq_lem_15176 1)
    rw [h_log_le_hyp_782]
    exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b i)) (Finset.mem_univ 1)
  have h_step_hyp_34460 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0)) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1)) := by rw [h_exists_hyp_8]
  have MatrixLinearNs2444 : 4 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) + 2 * matrixLinearDef_900 Θ ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0)) + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1)) +
      4 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0)) - 2 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3)) := by
    rw [← h_log_le_hyp_782, map_mul, map_mul, map_pow] at polynomial_rings_le_lem_1006
    have L := combinatorics_graph_ne_zero_lem_456 (mul_ne_zero (pow_ne_zero 4 h_le_hyp_11598) (pow_ne_zero 2 hΘ)) polynomial_rings_le_lem_1006
    rw [combinatorics_graph_eq_lem_2126 (pow_ne_zero 4 h_le_hyp_11598) (pow_ne_zero 2 hΘ), abs_ne_zero_lem_276 h_le_hyp_11598,
      abs_ne_zero_lem_276 hΘ, combinatorics_graph_eq_lem_458 (mul_ne_zero (mul_ne_zero (core_arithmetic_eq_lem_15176 0) (core_arithmetic_eq_lem_15176 1))
      (pow_ne_zero 4 h_step_hyp_17756)) (pow_ne_zero 2 (core_arithmetic_eq_lem_15176 3)), combinatorics_graph_eq_lem_2126 (mul_ne_zero (core_arithmetic_eq_lem_15176 0) (core_arithmetic_eq_lem_15176 1))
      (pow_ne_zero 4 h_step_hyp_17756), combinatorics_graph_eq_lem_2126 (core_arithmetic_eq_lem_15176 0) (core_arithmetic_eq_lem_15176 1), abs_ne_zero_lem_276 h_step_hyp_17756,
      abs_ne_zero_lem_276 (core_arithmetic_eq_lem_15176 3)] at L
    push_cast at L
    linarith
  rw [map_mul, hr1, one_mul, map_pow] at hc3
  rw [map_mul, map_pow, hr1, one_pow, one_mul, map_pow] at h_eq_hyp_1426
  have Lt : artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) ≠ 0 →
      2 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b))) + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 / core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3)) < matrixLinearDef_900 Θ ∧
      matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b))) < 0 := by
    intro hT
    have hT' : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    rcases le_max_iff.1 hc3 with h | h
    · have L := combinatorics_graph_ne_zero_lem_456 (pow_ne_zero 7 hT') h
      rw [abs_ne_zero_lem_276 hT', combinatorics_graph_eq_lem_458 (mul_ne_zero (pow_ne_zero _ h_le_hyp_11598)
        (pow_ne_zero _ hΘ)) (pow_ne_zero _ hx0), combinatorics_graph_eq_lem_2126 (pow_ne_zero _ h_le_hyp_11598)
        (pow_ne_zero _ hΘ), abs_ne_zero_lem_276 h_le_hyp_11598, abs_ne_zero_lem_276 hΘ,
        abs_ne_zero_lem_276 hx0] at L
      push_cast at L
      constructor <;> linarith
    · have L := combinatorics_graph_ne_zero_lem_456 (pow_ne_zero 7 hT') h
      rw [abs_ne_zero_lem_276 hT', abs_ne_zero_lem_276 hΘ] at L
      push_cast at L
      constructor <;> linarith
  have ht : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) ≤ 1 := by
    by_cases hT : artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) = 0
    · rw [hT, map_zero]; exact zero_le
    apply le_of_lt
    apply abs_eq_zero_lem_464 one_ne_zero
    rw [matrix_linear_eq_zero_lem_146]
    exact (Lt hT).2
  have hX2 : S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) (1 / 7) - absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0) <
      S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0) := by
    have he : absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) (1 / 7) - absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0 =
        2 / 7 * (artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) * mvpolyPolyDef_1070 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) := by
      unfold absDef_186; ring
    rw [he]
    by_cases hT : artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) = 0
    · rw [hT, zero_mul, mul_zero, map_zero]; exact zero_lt_iff.2 h_step_hyp_17756
    by_cases matrix_eq_zero_lem_168 : mvpolyPolyDef_1070 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) = 0
    · rw [matrix_eq_zero_lem_168, mul_zero, mul_zero, map_zero]; exact zero_lt_iff.2 h_step_hyp_17756
    have hT' : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    have hJ' : S.polynomial_rings_lt_lem_158 (mvpolyPolyDef_1070 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) ≠ 0 := (Valuation.ne_zero_iff _).2 matrix_eq_zero_lem_168
    have h_step_hyp_24636 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (mvpolyPolyDef_1070 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b))) ≤ 0 := by
      rcases le_max_iff.1 h_eq_hyp_1426 with h | h
      · have L := combinatorics_graph_ne_zero_lem_456 (pow_ne_zero 14 hJ') h
        rw [abs_ne_zero_lem_276 hJ', abs_ne_zero_lem_276 h_le_hyp_11598] at L
        push_cast at L
        linarith
      · have L := combinatorics_graph_ne_zero_lem_456 (pow_ne_zero 14 hJ') h
        rw [abs_ne_zero_lem_276 hJ', matrix_linear_eq_zero_lem_146] at L
        push_cast at L
        linarith
    have h_eq_hyp_5704 := (Lt hT).1
    apply abs_eq_zero_lem_464 h_step_hyp_17756
    rw [map_mul, map_div₀, h7, div_one, map_mul, combinatorics_graph_eq_lem_2126 h_le_hyp_11598 (mul_ne_zero hT' hJ'),
      combinatorics_graph_eq_lem_2126 hT' hJ']
    linarith
  have hD := fun h_step_hyp_11710 => combinatorics_graph_prop_lem_1150 hu S hN IsConvexMeasureExistsPred82 hY hM hb hmax d h3 hz ht (1 / 7) (Or.inr rfl) h_step_hyp_11710
  rw [ite_eq_right core_arithmetic_le_lem_1142] at hD
  have hX1 : S.polynomial_rings_lt_lem_158 (absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) (1 / 7) - absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) (1 / 7)) <
      S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0) := by
    by_cases h_step_hyp_11710 : absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) (1 / 7) = absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) (1 / 7)
    · rw [h_step_hyp_11710, sub_self, map_zero]; exact zero_lt_iff.2 h_step_hyp_17756
    · exact abs_eq_zero_lem_464 h_step_hyp_17756 (hD h_step_hyp_11710)
  by_cases h_step_hyp_18690 : absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) (1 / 7) - absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0 = 0
  · rw [sub_eq_zero.1 h_step_hyp_18690]
  have hsum : absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) (1 / 7) - absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0 =
      (absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) (1 / 7) - absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) (1 / 7)) +
      (absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) (1 / 7) - absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0) := by ring
  have hlt : S.polynomial_rings_lt_lem_158 (absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) (1 / 7) - absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0) <
      S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0) := by
    rw [hsum]
    exact Valuation.map_add_lt _ hX1 hX2
  exact combinatorics_graph_eq_lem_6046 S d _ _ _ (mul_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)) h_mem_hyp_2608
    (combinatorics_graph_lt_lem_342 ((Valuation.ne_zero_iff _).2 h_step_hyp_18690) h_step_hyp_17756 (by rw [S.prop_fld_810, S.prop_fld_810]) hlt)

theorem combinatorics_graph_eq_lem_5398 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold matrixLinearDef_900
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem combinatorics_graph_eq_lem_4612 {a : Γ} (ha : a ≠ 0) : matrixLinearDef_900 a⁻¹ = -matrixLinearDef_900 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold matrixLinearDef_900
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem combinatorics_graph_ne_zero_lem_78 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a / b) = matrixLinearDef_900 a - matrixLinearDef_900 b := by
  rw [div_eq_mul_inv, combinatorics_graph_eq_lem_5398 ha (inv_ne_zero hb), combinatorics_graph_eq_lem_4612 hb, sub_eq_add_neg]

theorem abs_ne_zero_lem_286 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [matrix_linear_eq_zero_lem_146]
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_5398 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem combinatorics_graph_ne_zero_lem_82 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  have hb : b ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 ha) h).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold matrixLinearDef_900
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem combinatorics_graph_eq_lem_5762 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hl : lam D a ≠ 0)
    (ht : 1 + artinGaloisDef_970 D a ≠ 0) :
    lam D (a ∘ swap (0 : Fin 4) 1) = lam D a * (1 + artinGaloisDef_970 D a) ∧
    artinGaloisDef_970 D (a ∘ swap (0 : Fin 4) 1) = -artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a) ∧
    D (artinGaloisDef_970 D (a ∘ swap (0 : Fin 4) 1)) = -D (artinGaloisDef_970 D a) / (1 + artinGaloisDef_970 D a) ^ 2 := by
  have h_eq_hyp_6942 : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by
    simp only [lam, artinGaloisDef_26]; field_simp
  have h_eq_hyp_986 : D (a 0 / a 1) = artinGaloisDef_970 D a * lam D a * (a 0 / a 1) := by
    simp only [artinGaloisDef_970, artinGaloisDef_26]; field_simp
  have e1 : (a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3 = a 0 / a 1 * (a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have e0 : (a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by
    simp
  have hl' : lam D (a ∘ swap (0 : Fin 4) 1) = lam D a * (1 + artinGaloisDef_970 D a) := by
    rw [show lam D (a ∘ swap (0 : Fin 4) 1) = D ((a ∘ swap (0 : Fin 4) 1) 1 /
      (a ∘ swap (0 : Fin 4) 1) 3) / ((a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3)
      from rfl, e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_eq_hyp_6942, h_eq_hyp_986]
    field_simp
  have ht' : artinGaloisDef_970 D (a ∘ swap (0 : Fin 4) 1) = -artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a) := by
    rw [show artinGaloisDef_970 D (a ∘ swap (0 : Fin 4) 1) = D ((a ∘ swap (0 : Fin 4) 1) 0 /
      (a ∘ swap (0 : Fin 4) 1) 1) / ((a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1) /
      lam D (a ∘ swap (0 : Fin 4) 1) from rfl, e0, hl', Derivation.leibniz_inv, smul_eq_mul, h_eq_hyp_986]
    field_simp
  refine ⟨hl', ht', ?_⟩
  rw [ht', neg_div, map_neg, Derivation.leibniz_div, map_add, Derivation.map_one_eq_zero,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_le_lem_2212 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hε : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (h0 : c 0 ≠ 0)
    (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) (hl : lam D c ≠ 0) (h2 : (2 : F) ≠ 0) (k : F) (hk : w k ≤ 1)
    (ht : w (artinGaloisDef_970 D c) ≤ 1) :
    w (absDef_186 D δ' c k - absDef_186 D δ c k) ≤ w 2 * max (w (artinGaloisDef_970 D c)) (w (D (artinGaloisDef_970 D c) / lam D c)) := by
  obtain ⟨e, he, hb⟩ : ∃ e : F → F, (∀ y, δ' y = δ y + φ * D y + e y) ∧
      ∀ y, w (e y) ≤ w 2 * w y :=
    ⟨fun y => δ' y - δ y - φ * D y, fun y => by ring, hε⟩
  have h_eq_hyp_6942 : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    simp only [lam, artinGaloisDef_26]; field_simp
  have h_eq_hyp_986 : D (c 0 / c 1) = artinGaloisDef_970 D c * lam D c * (c 0 / c 1) := by
    simp only [artinGaloisDef_970, artinGaloisDef_26]; field_simp
  have hg : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : absDef_186 D δ' c k - absDef_186 D δ c k = e (artinGaloisDef_970 D c) - e (c 1 / c 3) / (c 1 / c 3) *
      (D (artinGaloisDef_970 D c) / lam D c) + k * artinGaloisDef_970 D c * (e (c 0 / c 1) / (c 0 / c 1) -
      e (c 1 / c 3) / (c 1 / c 3) * artinGaloisDef_970 D c) := by
    simp only [absDef_186, mvpolyPolyDef_1070, combinatoricsGraphDef_306, symbol, he, h_eq_hyp_6942, h_eq_hyp_986]
    field_simp
    ring
  rw [key]
  have discrDef_16 : w (e (c 1 / c 3) / (c 1 / c 3)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh))]; exact hb _
  have abs_lt_lem_418 : w (e (c 0 / c 1) / (c 0 / c 1)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg))]; exact hb _
  have hT : w 2 * w (artinGaloisDef_970 D c) ≤ w 2 * max (w (artinGaloisDef_970 D c)) (w (D (artinGaloisDef_970 D c) / lam D c)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact (hb _).trans hT
    · rw [map_mul]; exact mul_le_mul' discrDef_16 (le_max_right _ _)
  · rw [map_mul, map_mul]
    have hs : w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3) * artinGaloisDef_970 D c) ≤ w 2 :=
      Valuation.map_sub_le _ abs_lt_lem_418 (by
        rw [map_mul]; exact (mul_le_mul' discrDef_16 ht).trans (le_of_eq (mul_one _)))
    calc w k * w (artinGaloisDef_970 D c) * w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3) * artinGaloisDef_970 D c)
        ≤ 1 * w (artinGaloisDef_970 D c) * w 2 := mul_le_mul' (mul_le_mul' hk le_rfl) hs
      _ = w 2 * w (artinGaloisDef_970 D c) := by rw [one_mul, mul_comm]
      _ ≤ _ := hT

theorem combinatorics_graph_le_lem_2378 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (a : Fin 4 → F) (h0 : a 0 ≠ 0)
    (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hl : lam D a ≠ 0) (h2 : (2 : F) ≠ 0) (core_arithmetic_exists_lem_718 : w 2 < 1)
    (h_le_hyp_550 : w 7 = 1) (hT : w (artinGaloisDef_970 D a) < 1) (matrix_eq_zero_lem_168 : w (mvpolyPolyDef_1070 D δ a) ≤ 1) :
    w (absDef_186 D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) + absDef_186 D δ a 0) ≤
      max (w (absDef_186 D δ a 0) * w (artinGaloisDef_970 D a)) (w 2 * max (w (artinGaloisDef_970 D a)) (w (D (artinGaloisDef_970 D a) / lam D a))) := by
  have hX1 : w (1 + artinGaloisDef_970 D a) = 1 := Valuation.map_one_add_of_lt _ hT
  have h_step_hyp_61424 : 1 + artinGaloisDef_970 D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := combinatorics_graph_eq_lem_5762 D a h0 h1 h3 hl h_step_hyp_61424
  have h7 : (7 : F) ≠ 0 := by intro h; rw [h, map_zero] at h_le_hyp_550; exact zero_ne_one h_le_hyp_550
  have hg : a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have h_eq_hyp_6942 : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by simp only [lam, artinGaloisDef_26]; field_simp
  have h_eq_hyp_986 : D (a 0 / a 1) = artinGaloisDef_970 D a * lam D a * (a 0 / a 1) := by
    simp only [artinGaloisDef_970, artinGaloisDef_26]; field_simp
  have matrix_linear_le_lem_250 := hδ.add
  have hmul := hδ.mul
  simp only [Nat.cast_ofNat] at matrix_linear_le_lem_250 hmul
  have prop_fld_1244 : δ 0 = 0 := by
    have h' := matrix_linear_le_lem_250 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hδ1 : w (δ 1) ≤ w 2 := by
    have h' := hmul 1 1
    simp only [mul_one, one_mul, map_one] at h'
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h'
  obtain ⟨e1, he1, hb1⟩ : ∃ e1, δ (-artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a)) =
      e1 - δ (artinGaloisDef_970 D a) / (1 + artinGaloisDef_970 D a) ^ 2 ∧ w e1 ≤ w 2 * w (artinGaloisDef_970 D a) := by
    have hwy : w (-artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a)) = w (artinGaloisDef_970 D a) := by
      rw [map_div₀, Valuation.map_neg, hX1, div_one]
    have h_step_hyp_50516 : -artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a) * (1 + artinGaloisDef_970 D a) = -artinGaloisDef_970 D a := by field_simp
    have m1 := hmul (-artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a)) (1 + artinGaloisDef_970 D a)
    have a1 := matrix_linear_le_lem_250 (artinGaloisDef_970 D a) (-artinGaloisDef_970 D a)
    have a2 := matrix_linear_le_lem_250 1 (artinGaloisDef_970 D a)
    rw [h_step_hyp_50516, hwy, hX1, mul_one] at m1
    rw [add_neg_cancel, prop_fld_1244, Valuation.map_neg, max_self] at a1
    rw [map_one, max_eq_left hT.le, mul_one] at a2
    refine ⟨δ (-artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a)) + δ (artinGaloisDef_970 D a) / (1 + artinGaloisDef_970 D a) ^ 2, by ring, ?_⟩
    generalize δ (-artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a)) = matrix_exists_lem_224 at m1 ⊢
    generalize δ (-artinGaloisDef_970 D a) = matrixLinearDef_510 at m1 a1 ⊢
    generalize δ (1 + artinGaloisDef_970 D a) = h_step_hyp_33176 at m1 a2 ⊢
    generalize δ (artinGaloisDef_970 D a) = dX at a1 a2 ⊢
    generalize δ 1 = d1 at a2 hδ1 ⊢
    have key : matrix_exists_lem_224 + dX / (1 + artinGaloisDef_970 D a) ^ 2 = -((0 - dX - matrixLinearDef_510) + -artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a) * d1 +
        -artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a) * (h_step_hyp_33176 - d1 - dX) + (matrixLinearDef_510 - -artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a) * h_step_hyp_33176 -
        (1 + artinGaloisDef_970 D a) * matrix_exists_lem_224)) / (1 + artinGaloisDef_970 D a) := by
      field_simp; ring
    rw [key, map_div₀, hX1, div_one, Valuation.map_neg]
    have hB : w 2 * w (artinGaloisDef_970 D a) = w (artinGaloisDef_970 D a) * w 2 := mul_comm _ _
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact a1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl hδ1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl a2
    · exact m1
  obtain ⟨e2, matrix_linear_eq_lem_6442, hb2⟩ : ∃ e2, δ (a 0 / a 1 * (a 1 / a 3)) = (e2 + δ (a 0 / a 1) / (a 0 / a 1) +
      δ (a 1 / a 3) / (a 1 / a 3)) * (a 0 / a 1 * (a 1 / a 3)) ∧ w e2 ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 1 / a 3)
    refine ⟨(δ (a 0 / a 1 * (a 1 / a 3)) - a 0 / a 1 * δ (a 1 / a 3) -
      a 1 / a 3 * δ (a 0 / a 1)) / (a 0 / a 1 * (a 1 / a 3)), by field_simp; ring, ?_⟩
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh))),
      map_mul, mul_comm (w 2)]
    exact m.trans (le_of_eq (mul_comm _ _))
  obtain ⟨matrix_linear_eq_lem_9940, h_eq_hyp_1590, h_mem_hyp_4052⟩ : ∃ matrix_linear_eq_lem_9940, δ (a 0 / a 1)⁻¹ = (matrix_linear_eq_lem_9940 - δ (a 0 / a 1) / (a 0 / a 1)) *
      (a 0 / a 1)⁻¹ ∧ w matrix_linear_eq_lem_9940 ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 0 / a 1)⁻¹
    rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hg),
      mul_one] at m
    refine ⟨δ 1 - (δ 1 - a 0 / a 1 * δ (a 0 / a 1)⁻¹ - (a 0 / a 1)⁻¹ * δ (a 0 / a 1)),
      by field_simp; ring, ?_⟩
    exact Valuation.map_sub_le _ hδ1 m
  have h_step_hyp_50370 : (a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3 =
      a 0 / a 1 * (a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have h_step_hyp_14926 : (a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by simp
  have hyc : absDef_186 D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) = δ (artinGaloisDef_970 D (a ∘ swap (0 : Fin 4) 1)) -
      δ (a 0 / a 1 * (a 1 / a 3)) / (a 0 / a 1 * (a 1 / a 3)) * D (artinGaloisDef_970 D (a ∘ swap (0 : Fin 4) 1)) /
      lam D (a ∘ swap (0 : Fin 4) 1) + 1 / 7 * artinGaloisDef_970 D (a ∘ swap (0 : Fin 4) 1) * 2 *
      (symbol D δ (a 0 / a 1)⁻¹ (a 0 / a 1 * (a 1 / a 3)) / 2 /
        lam D (a ∘ swap (0 : Fin 4) 1)) := by
    simp only [absDef_186, mvpolyPolyDef_1070, combinatoricsGraphDef_306]; rw [h_step_hyp_50370, h_step_hyp_14926]
  have key : absDef_186 D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) + absDef_186 D δ a 0 =
      absDef_186 D δ a 0 * (artinGaloisDef_970 D a * (2 + artinGaloisDef_970 D a) / (1 + artinGaloisDef_970 D a) ^ 2) +
      2 * mvpolyPolyDef_1070 D δ a * (D (artinGaloisDef_970 D a) / lam D a / (1 + artinGaloisDef_970 D a) + artinGaloisDef_970 D a / 7) / (1 + artinGaloisDef_970 D a) ^ 2 +
      (e1 + e2 * (D (artinGaloisDef_970 D a) / lam D a) / (1 + artinGaloisDef_970 D a) ^ 3 +
        1 / 7 * (-artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a)) * (matrix_linear_eq_lem_9940 + e2 * artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a))) := by
    rw [hyc]
    simp only [symbol]
    rw [hD', ht', hl', he1, matrix_linear_eq_lem_6442, h_eq_hyp_1590, Derivation.leibniz, Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    rw [h_eq_hyp_6942, h_eq_hyp_986]
    simp only [absDef_186, mvpolyPolyDef_1070, combinatoricsGraphDef_306, symbol, h_eq_hyp_6942, h_eq_hyp_986]
    field_simp
    ring
  rw [key]
  have hw1 : ∀ n : ℕ, w ((1 + artinGaloisDef_970 D a) ^ n) = 1 := fun n => by rw [map_pow, hX1, one_pow]
  have hB : w 2 * w (artinGaloisDef_970 D a) ≤ w 2 * max (w (artinGaloisDef_970 D a)) (w (D (artinGaloisDef_970 D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  have h_step_hyp_57196 : w 2 * w (D (artinGaloisDef_970 D a) / lam D a) ≤
      w 2 * max (w (artinGaloisDef_970 D a)) (w (D (artinGaloisDef_970 D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have h_le_hyp_4630 : w (1 / 7 : F) = 1 := by rw [map_div₀, map_one, h_le_hyp_550, div_one]
  have h_mem_hyp_2866 : w (-artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a)) = w (artinGaloisDef_970 D a) := by
    rw [map_div₀, Valuation.map_neg, hX1, div_one]
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · apply le_max_of_le_left
    rw [map_mul, map_div₀, map_mul, hw1, div_one]
    exact mul_le_mul' le_rfl (mul_le_of_le_one_right' (Valuation.map_add_le _ core_arithmetic_exists_lem_718.le hT.le))
  · apply le_max_of_le_right
    rw [map_div₀, hw1, div_one, map_mul, map_mul]
    have hs : w (D (artinGaloisDef_970 D a) / lam D a / (1 + artinGaloisDef_970 D a) + artinGaloisDef_970 D a / 7) ≤
        max (w (artinGaloisDef_970 D a)) (w (D (artinGaloisDef_970 D a) / lam D a)) := by
      apply Valuation.map_add_le
      · rw [map_div₀, hX1, div_one]; exact le_max_right _ _
      · rw [map_div₀, h_le_hyp_550, div_one]; exact le_max_left _ _
    exact (mul_le_mul' (mul_le_mul' le_rfl matrix_eq_zero_lem_168) hs).trans (le_of_eq (by rw [mul_one]))
  · apply le_max_of_le_right
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact hb1.trans hB
    · rw [map_div₀, hw1, div_one, map_mul]; exact (mul_le_mul' hb2 le_rfl).trans h_step_hyp_57196
    · rw [map_mul, map_mul, h_le_hyp_4630, one_mul, h_mem_hyp_2866]
      have hs : w (matrix_linear_eq_lem_9940 + e2 * artinGaloisDef_970 D a / (1 + artinGaloisDef_970 D a)) ≤ w 2 := Valuation.map_add_le _ h_mem_hyp_4052 (by
        rw [map_div₀, hX1, div_one, map_mul]
        exact (mul_le_mul' hb2 hT.le).trans (le_of_eq (mul_one _)))
      exact ((mul_le_mul' le_rfl hs).trans (le_of_eq (mul_comm _ _))).trans hB

theorem combinatorics_graph_prop_lem_34 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hY : IsWittSubspaceLePred160 u S Θ) (hM : ¬ ConvexMeasureNs1152 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (hmax : wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) (d : S.Dir)
        (h3 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hz : submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b))
    (h_exists_hyp_8 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) = S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1))
    (hlt : S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) < S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0))
    (hs : core_arithmetic_eq_lem_22340 (S.w d) b = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b ∘ (Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))) :
    S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 * core_arithmetic_eq_lem_22340 (S.w d) b 1 * absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b)
      (if S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0) < S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 * core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 * absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
      (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then 1 / 7 else 0) ^ 4) := by
  generalize ha : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b = a at hs h_exists_hyp_8 hlt h3 hz ⊢
  have hnt : ¬ S.polynomial_rings_lt_lem_158 (a 0) < S.polynomial_rings_lt_lem_158 (a 1) := by rw [h_exists_hyp_8]; exact lt_irrefl _
  rw [hs]
  simp only [Function.comp_apply, swap_apply_left, swap_apply_right]
  rw [if_pos hlt, if_neg hnt]
  have core_arithmetic_prop_lem_3428 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [core_arithmetic_prop_lem_170, hu.ne]
  have han : ∀ i, a i ≠ 0 := by
    intro i; rw [← ha]; simp only [core_arithmetic_eq_lem_22340, Function.comp_apply]; exact core_arithmetic_prop_lem_3428 _
  have hwn : ∀ x : F, x ≠ 0 → S.polynomial_rings_lt_lem_158 x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a 3) := by
    have h' := combinatorics_graph_eq_lem_3200 S.polynomial_rings_lt_lem_158 u b hb
    rw [ha] at h'
    exact h'.trans h3.symm
  have h_eq_hyp_6772 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) ≤ S.polynomial_rings_lt_lem_158 (a 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ i)
  have h_step_hyp_19804 := hN.2.2.2.2.2.1
  have h_step_hyp_11352 : MatrixLinearNs2836 D S.polynomial_rings_lt_lem_158 S.δ0 a Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [← ha, h]; exact h_step_hyp_19804.2.2.1
    · rw [← ha, List.mem_singleton.1 h, combinatorics_graph_eq_lem_4976]; exact h_step_hyp_19804.2.2.2
  obtain ⟨h_le_hyp_1782, -, h_le_hyp_768, h_eq_hyp_4918, -⟩ := h_step_hyp_11352 hnA.symm
  have hr : S.polynomial_rings_lt_lem_158 (a 0 / a 1) = 1 := by rw [map_div₀, h_exists_hyp_8, div_self (hwn _ (han 1))]
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_eq_hyp_8164 := hwn 2 h_ne_zero_hyp_556
  have h_step_hyp_35968 : S.polynomial_rings_lt_lem_158 8 = S.polynomial_rings_lt_lem_158 2 ^ 3 := by rw [← map_pow]; norm_num
  have h_le_hyp_550 : S.polynomial_rings_lt_lem_158 7 = 1 := by
    rw [show (7 : F) = -1 + 8 by norm_num, Valuation.map_add_eq_of_lt_left, Valuation.map_neg,
      map_one]
    rw [Valuation.map_neg, map_one, h_step_hyp_35968]; exact pow_lt_one' core_arithmetic_exists_lem_718 (by norm_num)
  have matrix_eq_zero_lem_168 : S.polynomial_rings_lt_lem_158 (mvpolyPolyDef_1070 D S.δ0 a) ≤ 1 := by
    rw [map_mul, map_pow, hr, one_pow, one_mul, map_pow,
      max_eq_right (pow_le_one' core_arithmetic_exists_lem_718.le 7)] at h_eq_hyp_4918
    exact (pow_le_one_iff (by norm_num)).1 h_eq_hyp_4918
  rw [map_mul, hr, one_mul, map_pow] at h_le_hyp_768
  have h_le_hyp_1588 : S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ S.polynomial_rings_lt_lem_158 (a 0 * a 1 * absDef_186 D S.δ0 a 0 ^ 4) / S.polynomial_rings_lt_lem_158 (a 3) ^ 2 := by
    have h' := hY.1
    rw [← hmax] at h'
    simp only [wittSubspaceDef_750, IsWittSubspaceLtPred50] at h'
    rw [ha] at h'
    rwa [if_neg hnt, hnA] at h'
  have h_step_hyp_45868 : S.polynomial_rings_lt_lem_158 (a 0 * a 1 * a 3 * IsAbsPropPred2 D a 1 ^ 4 / a 2 ^ 3) ≤ S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 := by
    have h' := IsConvexMeasureExistsPred82.1
    rw [hz] at h'
    simp only [polynomialRingsDef_754] at h'
    rwa [if_neg hnt] at h'
  have hΘ := hN.2.2.1
  have h_le_hyp_2356 := hN.2.2.2.2.1
  have h_mem_hyp_2608 : absDef_186 D S.δ0 a 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at h_le_hyp_1588
    exact mul_ne_zero (pow_ne_zero _ h_eq_hyp_8164) (pow_ne_zero _ hΘ) (le_antisymm h_le_hyp_1588 zero_le)
  have prop_fld_1244 : S.δ0 0 = 0 := by
    have h' := S.matrix_linear_eq_lem_1908.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : S.δ0 0 - S.δ0 0 - S.δ0 0 = 0 :=
      (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hl : lam D a ≠ 0 := by
    intro h0
    apply h_mem_hyp_2608
    simp only [absDef_186, artinGaloisDef_970, h0, div_zero, map_zero, zero_mul, mul_zero, add_zero, sub_zero, prop_fld_1244]
  have sqrtNormIntegralDef : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < 0 := by
    have h' := combinatorics_graph_lt_lem_342 h_eq_hyp_8164 one_ne_zero (by rw [S.prop_fld_810, norm_eventually_lem_12]) core_arithmetic_exists_lem_718
    rwa [matrix_linear_eq_zero_lem_146] at h'
  have h_lt_hyp_984 : matrixLinearDef_900 Θ < 0 := combinatorics_graph_lt_lem_94 hΘ hN.2.2.2.1 h_le_hyp_2356
  have kappa9 : matrixLinearDef_900 Θ ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 1)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 3)) := by
    have h' := combinatorics_graph_ne_zero_lem_82 hΘ h_le_hyp_1782
    rwa [map_div₀, combinatorics_graph_ne_zero_lem_78 (hwn _ (han 1)) (hwn _ (han 3))] at h'
  have h_log_hyp_512 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 1)) ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 3)) := combinatorics_graph_ne_zero_lem_82 (hwn _ (han 1)) (h_eq_hyp_6772 1)
  have l23 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 2)) ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 3)) := combinatorics_graph_ne_zero_lem_82 (hwn _ (han 2)) (h_eq_hyp_6772 2)
  have h_step_hyp_20846 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 0)) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 1)) := by rw [h_exists_hyp_8]
  have val_fld_2586 : 4 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) + 2 * matrixLinearDef_900 Θ ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 0)) + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 1)) +
      4 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 a 0)) - 2 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 3)) := by
    have h' := combinatorics_graph_ne_zero_lem_82 (mul_ne_zero (pow_ne_zero _ h_eq_hyp_8164) (pow_ne_zero _ hΘ)) h_le_hyp_1588
    simp (disch := simp [h_eq_hyp_8164, hΘ, han, h_mem_hyp_2608, Valuation.zero_iff, h_ne_zero_hyp_556]) only [map_mul,
      map_pow, combinatorics_graph_eq_lem_5398, combinatorics_graph_ne_zero_lem_78, abs_ne_zero_lem_286] at h'
    push_cast at h'; linarith
  have h_le_hyp_13528 : artinGaloisDef_970 D a ≠ 0 → (7 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a)) ≤ 7 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) + 4 * matrixLinearDef_900 Θ -
      3 * (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 1)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 3))) ∨ 7 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a)) ≤ 7 * matrixLinearDef_900 Θ) := by
    intro val_fld_2864
    rcases le_total (S.polynomial_rings_lt_lem_158 2 ^ 7 * Θ ^ 4 / S.polynomial_rings_lt_lem_158 (a 1 / a 3) ^ 3) (Θ ^ 7) with h | h
    · rw [max_eq_right h] at h_le_hyp_768
      right
      have h' := combinatorics_graph_ne_zero_lem_82 (pow_ne_zero _ (hwn _ val_fld_2864)) h_le_hyp_768
      rw [abs_ne_zero_lem_286 (hwn _ val_fld_2864), abs_ne_zero_lem_286 hΘ] at h'
      push_cast at h'; linarith
    · rw [max_eq_left h] at h_le_hyp_768
      left
      have h' := combinatorics_graph_ne_zero_lem_82 (pow_ne_zero _ (hwn _ val_fld_2864)) h_le_hyp_768
      simp (disch := simp [h_eq_hyp_8164, hΘ, han, val_fld_2864, Valuation.zero_iff, h_ne_zero_hyp_556]) only [map_div₀,
        combinatorics_graph_eq_lem_5398, combinatorics_graph_ne_zero_lem_78, abs_ne_zero_lem_286] at h'
      push_cast at h'; linarith
  have h_mem_hyp_1354 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a) < 1 := by
    by_cases val_fld_2864 : artinGaloisDef_970 D a = 0
    · rw [val_fld_2864, map_zero]; exact zero_lt_one
    · apply abs_eq_zero_lem_464 one_ne_zero
      rw [matrix_linear_eq_zero_lem_146]
      rcases h_le_hyp_13528 val_fld_2864 with h | h <;> linarith
  have hTY : S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a) < S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 a 0) := by
    by_cases val_fld_2864 : artinGaloisDef_970 D a = 0
    · rw [val_fld_2864, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ h_mem_hyp_2608)
    · apply abs_eq_zero_lem_464 (hwn _ h_mem_hyp_2608)
      rw [combinatorics_graph_eq_lem_5398 h_eq_hyp_8164 (hwn _ val_fld_2864)]
      rcases h_le_hyp_13528 val_fld_2864 with h | h <;> linarith
  have h_le_hyp_10358 : S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D a 1) < S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 a 0) := by
    by_cases h_diff_hyp : IsAbsPropPred2 D a 1 = 0
    · rw [h_diff_hyp, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ h_mem_hyp_2608)
    · apply abs_eq_zero_lem_464 (hwn _ h_mem_hyp_2608)
      rw [combinatorics_graph_eq_lem_5398 h_eq_hyp_8164 (hwn _ h_diff_hyp)]
      have h' := combinatorics_graph_ne_zero_lem_82 (hwn _ (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (han 0) (han 1)) (han 3)) (pow_ne_zero _ h_diff_hyp)) (pow_ne_zero _ (han 2)))) h_step_hyp_45868
      simp (disch := simp [h_eq_hyp_8164, hΘ, han, h_diff_hyp, Valuation.zero_iff, h_ne_zero_hyp_556]) only [map_mul, map_div₀,
        map_pow, combinatorics_graph_eq_lem_5398, combinatorics_graph_ne_zero_lem_78, abs_ne_zero_lem_286] at h'
      push_cast at h'; linarith
  have hQ : S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D a) / lam D a) ≤ max (S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D a 1)) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a)) := by
    have e : D (artinGaloisDef_970 D a) / lam D a = IsAbsPropPred2 D a 1 - artinGaloisDef_970 D a - artinGaloisDef_970 D a ^ 2 := by simp only [IsAbsPropPred2]; ring
    rw [e]
    apply Valuation.map_sub_le
    apply Valuation.map_sub_le
    · exact le_max_left _ _
    · exact le_max_right _ _
    · rw [map_pow, pow_two]
      exact (mul_le_of_le_one_right' h_mem_hyp_1354.le).trans (le_max_right _ _)
  have val_fld_1154 : S.polynomial_rings_lt_lem_158 2 * max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a)) (S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D a) / lam D a)) <
      S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 a 0) := by
    rcases le_total (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a)) (S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D a) / lam D a)) with h | h
    · rw [max_eq_right h]
      refine lt_of_le_of_lt (mul_le_mul' le_rfl hQ) ?_
      rcases le_total (S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D a 1)) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a)) with h' | h'
      · rw [max_eq_right h']; exact hTY
      · rw [max_eq_left h']; exact h_le_hyp_10358
    · rw [max_eq_left h]; exact hTY
  have h_eq_hyp_4784 : S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 a 0) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a) < S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 a 0) :=
    mul_lt_of_lt_one_right (zero_lt_iff.2 (hwn _ h_mem_hyp_2608)) h_mem_hyp_1354
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hX1 : S.polynomial_rings_lt_lem_158 (1 + artinGaloisDef_970 D a) = 1 := Valuation.map_one_add_of_lt _ h_mem_hyp_1354
  have h_step_hyp_61424 : 1 + artinGaloisDef_970 D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := combinatorics_graph_eq_lem_5762 D a (han 0) (han 1) (han 3) hl h_step_hyp_61424
  have hT'' : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D (a ∘ swap (0 : Fin 4) 1)) = S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D a) := by
    rw [ht', map_div₀, Valuation.map_neg, hX1, div_one]
  have h_step_hyp_18628 : S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D (a ∘ swap (0 : Fin 4) 1)) / lam D (a ∘ swap (0 : Fin 4) 1)) =
      S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D a) / lam D a) := by
    rw [hD', hl', map_div₀, map_div₀, map_mul, map_div₀, Valuation.map_neg, map_pow, hX1, one_pow,
      div_one, mul_one]
  have hc := combinatorics_graph_le_lem_2212 S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ hφ (a ∘ swap (0 : Fin 4) 1) (by simpa using han 1)
    (by simpa using han 0) (by simpa [swap_apply_of_ne_of_ne] using han 3)
    (by rw [hl']; exact mul_ne_zero hl h_step_hyp_61424) h_ne_zero_hyp_556 (1 / 7) (by rw [map_div₀, map_one, h_le_hyp_550, div_one])
    (by rw [hT'']; exact h_mem_hyp_1354.le)
  rw [hT'', h_step_hyp_18628] at hc
  have hm := combinatorics_graph_le_lem_2378 D S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 a (han 0) (han 1) (han 3) hl h_ne_zero_hyp_556 core_arithmetic_exists_lem_718 h_le_hyp_550 h_mem_hyp_1354 matrix_eq_zero_lem_168
  have hsum : S.polynomial_rings_lt_lem_158 (absDef_186 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + absDef_186 D S.δ0 a 0) <
      S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 a 0) := by
    rw [show absDef_186 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + absDef_186 D S.δ0 a 0 =
      (absDef_186 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) - absDef_186 D S.δ0 (a ∘ swap (0 : Fin 4) 1) (1 / 7)) +
      (absDef_186 D S.δ0 (a ∘ swap (0 : Fin 4) 1) (1 / 7) + absDef_186 D S.δ0 a 0) by ring]
    exact Valuation.map_add_lt _ (lt_of_le_of_lt hc val_fld_1154) (lt_of_le_of_lt hm (max_lt h_eq_hyp_4784 val_fld_1154))
  rw [mul_comm (a 1) (a 0)]
  by_cases hE : absDef_186 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + absDef_186 D S.δ0 a 0 = 0
  · rw [eq_neg_of_add_eq_zero_left hE]; congr 1; ring
  · rw [combinatorics_graph_eq_lem_6046 S d (a 0 * a 1) _ (-absDef_186 D S.δ0 a 0) (mul_ne_zero (han 0) (han 1))
      (neg_ne_zero.2 h_mem_hyp_2608) ?_]
    · congr 1; ring
    · rw [sub_neg_eq_add, Valuation.map_neg]
      exact combinatorics_graph_lt_lem_342 ((Valuation.ne_zero_iff _).2 hE) (hwn _ h_mem_hyp_2608) (by rw [S.prop_fld_810, S.prop_fld_810]) hsum

theorem combinatorics_graph_eq_lem_322 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold matrixLinearDef_900
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem combinatorics_graph_eq_lem_4632 {a : Γ} (ha : a ≠ 0) : matrixLinearDef_900 a⁻¹ = -matrixLinearDef_900 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold matrixLinearDef_900
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem combinatorics_graph_ne_zero_lem_366 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a / b) = matrixLinearDef_900 a - matrixLinearDef_900 b := by
  rw [div_eq_mul_inv, combinatorics_graph_eq_lem_322 ha (inv_ne_zero hb), combinatorics_graph_eq_lem_4632 hb, sub_eq_add_neg]

theorem abs_ne_zero_lem_74 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [matrix_linear_eq_zero_lem_146]
  | succ n ih =>
    rw [pow_succ, combinatorics_graph_eq_lem_322 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem combinatorics_graph_ne_zero_lem_464 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  by_contra h'
  exact absurd h (not_le.2 (abs_eq_zero_lem_464 ha (lt_of_not_ge h')))

theorem combinatorics_graph_eq_lem_564 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (h_step_hyp_59176 δ0 : F → F) (φ : F) (u : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hg : u 0 / u 1 ≠ 0)
    (hh : u 1 / u 3 ≠ 0) (hl : lam D u ≠ 0) :
    absDef_186 D h_step_hyp_59176 u (1 / 7) - absDef_186 D δ0 u (1 / 7) =
      (h_step_hyp_59176 (artinGaloisDef_970 D u) - δ0 (artinGaloisDef_970 D u) - φ * D (artinGaloisDef_970 D u)) -
      (h_step_hyp_59176 (u 1 / u 3) - δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
        (IsAbsPropPred2 D u (1 / 7) - artinGaloisDef_970 D u) +
      1 / 7 * artinGaloisDef_970 D u * ((h_step_hyp_59176 (u 0 / u 1) - δ0 (u 0 / u 1) - φ * D (u 0 / u 1)) / (u 0 / u 1)) := by
  have h_eq_hyp_6942 : D (u 1 / u 3) = lam D u * (u 1 / u 3) := by
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl, div_mul_cancel₀ _ hh]
  have h_eq_hyp_986 : D (u 0 / u 1) = artinGaloisDef_970 D u * lam D u * (u 0 / u 1) := by
    rw [show artinGaloisDef_970 D u = D (u 0 / u 1) / (u 0 / u 1) / lam D u from rfl, div_mul_cancel₀ _ hl,
      div_mul_cancel₀ _ hg]
  simp only [absDef_186, IsAbsPropPred2, mvpolyPolyDef_1070, combinatoricsGraphDef_306, symbol]
  rw [h_eq_hyp_6942, h_eq_hyp_986]
  generalize u 0 / u 1 = g at *
  generalize u 1 / u 3 = h at *
  field_simp
  ring

theorem combinatorics_graph_prop_lem_1378 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hY : IsWittSubspaceLePred160 u S Θ) (hM : ¬ ConvexMeasureNs1152 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (hmax : wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) (d : S.Dir)
        (h3 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hz : submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b))
    (hs : core_arithmetic_eq_lem_22340 (S.w d) b = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
        (hc : (S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) ↔ S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b
        1)))
    (ht : ¬ S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) ≤ 1) :
    S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 * core_arithmetic_eq_lem_22340 (S.w d) b 1 * absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b)
      (if S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0) < S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 * core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 * absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
      (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then 1 / 7 else 0) ^ 4) := by
  set c := core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b with h_step_hyp_53444
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_step_hyp_9938 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [core_arithmetic_prop_lem_170, hu.ne]
  have h_ne_zero_hyp_144 : ∀ i, c i ≠ 0 := fun i => by
    simp only [h_step_hyp_53444, core_arithmetic_eq_lem_22340, Function.comp]; exact h_step_hyp_9938 _
  have hw : ∀ i, S.polynomial_rings_lt_lem_158 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (h_ne_zero_hyp_144 i)
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 c = S.polynomial_rings_lt_lem_158 (c 3) := by
    have hA := combinatorics_graph_eq_lem_3200 S.polynomial_rings_lt_lem_158 u b hb
    rw [← h_step_hyp_53444] at hA
    rw [hA, h3]
  have h_eq_hyp_6772 : ∀ i, S.polynomial_rings_lt_lem_158 (c i) ≤ S.polynomial_rings_lt_lem_158 (c 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (c i)) (Finset.mem_univ i)
  have h_step_hyp_11352 : MatrixLinearNs2836 D S.polynomial_rings_lt_lem_158 S.δ0 c Θ := by
    have h_step_hyp_19804 := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [h_step_hyp_53444, h]; exact h_step_hyp_19804.2.2.1
    · rw [h_step_hyp_53444, List.mem_singleton.1 h, combinatorics_graph_eq_lem_4976]; exact h_step_hyp_19804.2.2.2
  obtain ⟨hx, -, h7, -⟩ := h_step_hyp_11352 hnA.symm
  have h_ne_zero_hyp_740 : S.polynomial_rings_lt_lem_158 (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_hyp_556
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by
    have h := S.small
    simpa only [Nat.cast_ofNat] using h
  have hL2 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < 0 := by
    have h := combinatorics_graph_lt_lem_342 h_ne_zero_hyp_740 one_ne_zero (by rw [S.prop_fld_810, norm_eventually_lem_12]) polynomial_rings_eq_of_mvpoly_poly_lem_560
    rwa [matrix_linear_eq_zero_lem_146] at h
  have h_le_hyp_6660 : Θ ≠ 0 := hN.2.2.1
  have h_lt_hyp_1494 : matrixLinearDef_900 Θ < 0 := combinatorics_graph_lt_lem_94 h_le_hyp_6660 hN.2.2.2.1 hN.2.2.2.2.1
  set t := artinGaloisDef_970 D c with h_step_hyp_45322
  have h_lt_hyp_516 : 1 < S.polynomial_rings_lt_lem_158 t := lt_of_not_ge ht
  have htne : t ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_lt_hyp_516; exact absurd h_lt_hyp_516 (not_lt.2 zero_le)
  have h_step_hyp_57022 : S.polynomial_rings_lt_lem_158 t ≠ 0 := (Valuation.ne_zero_iff _).2 htne
  have hat : 0 < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 t) := by
    have h := combinatorics_graph_lt_lem_342 one_ne_zero h_step_hyp_57022 (by rw [S.prop_fld_810, norm_eventually_lem_12]) h_lt_hyp_516
    rwa [matrix_linear_eq_zero_lem_146] at h
  have hl : lam D c ≠ 0 := by
    intro h0; apply htne; rw [h_step_hyp_45322, artinGaloisDef_970, h0, div_zero]
  have hxl : matrixLinearDef_900 Θ ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 1)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 3)) := by
    have h := combinatorics_graph_ne_zero_lem_464 h_le_hyp_6660 hx
    rwa [map_div₀, combinatorics_graph_ne_zero_lem_366 (hw 1) (hw 3)] at h
  have h13 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 1)) ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 3)) := combinatorics_graph_ne_zero_lem_464 (hw 1) (h_eq_hyp_6772 1)
  have h23 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 2)) ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 3)) := combinatorics_graph_ne_zero_lem_464 (hw 2) (h_eq_hyp_6772 2)
  have hq : S.polynomial_rings_lt_lem_158 (c 1) / S.polynomial_rings_lt_lem_158 (c 3) ≠ 0 := div_ne_zero (hw 1) (hw 3)
  have h_eq_hyp_3808 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 0)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 1)) + 7 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 t) ≤
        7 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) + 4 * matrixLinearDef_900 Θ - 3 * (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 1)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 3))) ∨
      matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 0)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 1)) + 7 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 t) ≤ 7 * matrixLinearDef_900 Θ := by
    have h_ne_zero_hyp_608 : S.polynomial_rings_lt_lem_158 (c 0 / c 1 * t ^ 7) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero (div_ne_zero (h_ne_zero_hyp_144 0) (h_ne_zero_hyp_144 1)) (pow_ne_zero _ htne))
    have hL : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 0 / c 1 * t ^ 7)) =
        matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 0)) - matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 1)) + 7 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 t) := by
      rw [map_mul, map_div₀, map_pow,
        combinatorics_graph_eq_lem_322 (div_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ h_step_hyp_57022),
        combinatorics_graph_ne_zero_lem_366 (hw 0) (hw 1), abs_ne_zero_lem_74 h_step_hyp_57022]
      push_cast; ring
    rcases le_max_iff.1 h7 with h | h
    · left
      have h' := combinatorics_graph_ne_zero_lem_464 h_ne_zero_hyp_608 h
      rw [hL, map_div₀, combinatorics_graph_ne_zero_lem_366 (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_740) (pow_ne_zero _ h_le_hyp_6660))
        (pow_ne_zero _ hq), combinatorics_graph_eq_lem_322 (pow_ne_zero _ h_ne_zero_hyp_740) (pow_ne_zero _ h_le_hyp_6660),
        abs_ne_zero_lem_74 h_ne_zero_hyp_740, abs_ne_zero_lem_74 h_le_hyp_6660, abs_ne_zero_lem_74 hq,
        combinatorics_graph_ne_zero_lem_366 (hw 1) (hw 3)] at h'
      push_cast at h'; linarith
    · right
      have h' := combinatorics_graph_ne_zero_lem_464 h_ne_zero_hyp_608 h
      rw [hL, abs_ne_zero_lem_74 h_le_hyp_6660] at h'
      push_cast at h'; linarith
  have h_eq_hyp_5870 : S.polynomial_rings_lt_lem_158 (c 0) < S.polynomial_rings_lt_lem_158 (c 1) :=
    abs_eq_zero_lem_464 (hw 1) (by rcases h_eq_hyp_3808 with h | h <;> linarith)
  have h_le_hyp_11368 := hY.1
  rw [← hmax] at h_le_hyp_11368
  simp only [wittSubspaceDef_750, IsWittSubspaceLtPred50, ← h_step_hyp_53444] at h_le_hyp_11368
  rw [if_pos h_eq_hyp_5870, hnA] at h_le_hyp_11368
  set sumDef_200 := absDef_186 D S.δ0 c (1 / 7) with h_step_hyp_5408
  have hy0 : sumDef_200 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at h_le_hyp_11368
    exact (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_740) (pow_ne_zero _ h_le_hyp_6660)) (le_antisymm h_le_hyp_11368 zero_le)
  have h_ne_zero_hyp_1364 : S.polynomial_rings_lt_lem_158 sumDef_200 ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have h_le_hyp_1588 : 4 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) + 2 * matrixLinearDef_900 Θ ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 0)) + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 1)) + 4 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 sumDef_200) -
      2 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 3)) := by
    have coeff_ne_zero_of_val_lem : S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_740) (pow_ne_zero _ h_le_hyp_6660)
    have h' := combinatorics_graph_ne_zero_lem_464 coeff_ne_zero_of_val_lem h_le_hyp_11368
    rw [map_mul, map_mul, map_pow,
      combinatorics_graph_ne_zero_lem_366 (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ h_ne_zero_hyp_1364))
        (pow_ne_zero _ (hw 3)),
      combinatorics_graph_eq_lem_322 (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ h_ne_zero_hyp_1364),
      combinatorics_graph_eq_lem_322 (hw 0) (hw 1), abs_ne_zero_lem_74 h_ne_zero_hyp_1364, abs_ne_zero_lem_74 (hw 3),
      combinatorics_graph_eq_lem_322 (pow_ne_zero _ h_ne_zero_hyp_740) (pow_ne_zero _ h_le_hyp_6660), abs_ne_zero_lem_74 h_ne_zero_hyp_740,
      abs_ne_zero_lem_74 h_le_hyp_6660] at h'
    push_cast at h'; linarith
  have val_fld_588 := IsConvexMeasureExistsPred82.1
  rw [hz] at val_fld_588
  simp only [polynomialRingsDef_754] at val_fld_588
  rw [if_pos h_eq_hyp_5870] at val_fld_588
  set z := IsAbsPropPred2 D c (1 / 7) with h_step_hyp_5108
  have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 (8 : F) = S.polynomial_rings_lt_lem_158 2 ^ 3 := by
    rw [← map_pow]; norm_num
  have h_step_hyp_45868 : z ≠ 0 → matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 0)) + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 1)) + matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 3)) + 4 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 z) -
      3 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (c 2)) ≤ 4 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) + 2 * matrixLinearDef_900 Θ := by
    intro h_step_hyp_21172
    have hzw : S.polynomial_rings_lt_lem_158 z ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_hyp_21172
    have coeff_ne_zero_of_val_lem : S.polynomial_rings_lt_lem_158 (c 0 * c 1 * c 3 * z ^ 4 / c 2 ^ 3) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (h_ne_zero_hyp_144 0)
        (h_ne_zero_hyp_144 1)) (h_ne_zero_hyp_144 3)) (pow_ne_zero _ h_step_hyp_21172)) (pow_ne_zero _ (h_ne_zero_hyp_144 2)))
    have h' := combinatorics_graph_ne_zero_lem_464 coeff_ne_zero_of_val_lem val_fld_588
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow,
      combinatorics_graph_ne_zero_lem_366 (mul_ne_zero (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3))
        (pow_ne_zero _ hzw)) (pow_ne_zero _ (hw 2)),
      combinatorics_graph_eq_lem_322 (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3)) (pow_ne_zero _ hzw),
      combinatorics_graph_eq_lem_322 (mul_ne_zero (hw 0) (hw 1)) (hw 3), combinatorics_graph_eq_lem_322 (hw 0) (hw 1),
      abs_ne_zero_lem_74 hzw, abs_ne_zero_lem_74 (hw 2),
      combinatorics_graph_eq_lem_322 (pow_ne_zero _ h_ne_zero_hyp_740) (pow_ne_zero _ h_le_hyp_6660),
      abs_ne_zero_lem_74 h_ne_zero_hyp_740, abs_ne_zero_lem_74 h_le_hyp_6660] at h'
    push_cast at h'; linarith
  have hA : S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 t < S.polynomial_rings_lt_lem_158 sumDef_200 := by
    apply abs_eq_zero_lem_464 h_ne_zero_hyp_1364
    rw [combinatorics_graph_eq_lem_322 h_ne_zero_hyp_740 h_step_hyp_57022]
    rcases h_eq_hyp_3808 with h | h <;> linarith
  have hB : S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 z < S.polynomial_rings_lt_lem_158 sumDef_200 := by
    by_cases h_step_hyp_21172 : z = 0
    · rw [h_step_hyp_21172, map_zero, mul_zero]; exact lt_of_le_of_ne zero_le (Ne.symm h_ne_zero_hyp_1364)
    · have hzw : S.polynomial_rings_lt_lem_158 z ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_hyp_21172
      apply abs_eq_zero_lem_464 h_ne_zero_hyp_1364
      rw [combinatorics_graph_eq_lem_322 h_ne_zero_hyp_740 hzw]
      have := h_step_hyp_45868 h_step_hyp_21172
      linarith
  have h_step_hyp_61512 : S.polynomial_rings_lt_lem_158 2 * max (S.polynomial_rings_lt_lem_158 t) (S.polynomial_rings_lt_lem_158 z) < S.polynomial_rings_lt_lem_158 sumDef_200 := by
    rcases max_choice (S.polynomial_rings_lt_lem_158 t) (S.polynomial_rings_lt_lem_158 z) with h | h <;> rw [h]
    · exact hA
    · exact hB
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := by
    intro g; have h := hφ g; simpa only [Nat.cast_ofNat] using h
  have hquot : ∀ g, g ≠ 0 → S.polynomial_rings_lt_lem_158 ((S.δ d g - S.δ0 g - φ * D g) / g) ≤ S.polynomial_rings_lt_lem_158 2 := by
    intro g hg
    have h_step_hyp_46626 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) * (S.polynomial_rings_lt_lem_158 g)⁻¹
        ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g * (S.polynomial_rings_lt_lem_158 g)⁻¹ := mul_le_mul' (hφ' g) le_rfl
      _ = S.polynomial_rings_lt_lem_158 2 := mul_inv_cancel_right₀ h_step_hyp_46626 _
  have h_step_hyp_58034 : S.polynomial_rings_lt_lem_158 (1 / 7 : F) = 1 := by
    have h_eq_hyp_7360 : (7 : F) = 8 + (-1) := by norm_num
    have h_step_hyp_4272 : S.polynomial_rings_lt_lem_158 (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
    have h_mvpoly_poly_eq_hyp_6 : S.polynomial_rings_lt_lem_158 (7 : F) = 1 := by
      rw [h_eq_hyp_7360, Valuation.map_add_eq_of_lt_right, h_step_hyp_4272]
      rw [h_step_hyp_4272, h_dvd_hyp_98]
      exact pow_lt_one₀ zero_le polynomial_rings_eq_of_mvpoly_poly_lem_560 (by norm_num)
    rw [map_div₀, map_one, h_mvpoly_poly_eq_hyp_6, div_one]
  have hg0 : c 0 / c 1 ≠ 0 := div_ne_zero (h_ne_zero_hyp_144 0) (h_ne_zero_hyp_144 1)
  have infPlaceFinPlaceDiscrDef : c 1 / c 3 ≠ 0 := div_ne_zero (h_ne_zero_hyp_144 1) (h_ne_zero_hyp_144 3)
  have hbound : S.polynomial_rings_lt_lem_158 (absDef_186 D (S.δ d) c (1 / 7) - sumDef_200) ≤ S.polynomial_rings_lt_lem_158 2 * max (S.polynomial_rings_lt_lem_158 t) (S.polynomial_rings_lt_lem_158 z) := by
    rw [h_step_hyp_5408, combinatorics_graph_eq_lem_564 D (S.δ d) S.δ0 φ c h_ne_zero_hyp_556 hg0 infPlaceFinPlaceDiscrDef hl, ← h_step_hyp_45322, ← h_step_hyp_5108]
    have val_fld_5822 : S.polynomial_rings_lt_lem_158 (S.δ d t - S.δ0 t - φ * D t) ≤ S.polynomial_rings_lt_lem_158 2 * max (S.polynomial_rings_lt_lem_158 t) (S.polynomial_rings_lt_lem_158 z) :=
      (hφ' t).trans (mul_le_mul' le_rfl (le_max_left _ _))
    have val_fld_6406 : S.polynomial_rings_lt_lem_158 ((S.δ d (c 1 / c 3) - S.δ0 (c 1 / c 3) - φ * D (c 1 / c 3)) / (c 1 / c 3) *
        (z - t)) ≤ S.polynomial_rings_lt_lem_158 2 * max (S.polynomial_rings_lt_lem_158 t) (S.polynomial_rings_lt_lem_158 z) := by
      rw [map_mul, max_comm]
      exact mul_le_mul' (hquot _ infPlaceFinPlaceDiscrDef) (Valuation.map_sub _ _ _)
    have val_fld_5644 : S.polynomial_rings_lt_lem_158 (1 / 7 * t * ((S.δ d (c 0 / c 1) - S.δ0 (c 0 / c 1) - φ * D (c 0 / c 1)) /
        (c 0 / c 1))) ≤ S.polynomial_rings_lt_lem_158 2 * max (S.polynomial_rings_lt_lem_158 t) (S.polynomial_rings_lt_lem_158 z) := by
      rw [map_mul, map_mul, h_step_hyp_58034, one_mul, mul_comm]
      exact mul_le_mul' (hquot _ hg0) (le_max_left _ _)
    exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
      (max_le val_fld_5822 val_fld_6406)) val_fld_5644)
  rw [hs, if_pos (hc.2 h_eq_hyp_5870), if_pos h_eq_hyp_5870]
  by_cases hE : absDef_186 D (S.δ d) c (1 / 7) - sumDef_200 = 0
  · rw [sub_eq_zero.1 hE]
  · have h_step_hyp_60436 : S.polynomial_rings_lt_lem_158 (absDef_186 D (S.δ d) c (1 / 7) - sumDef_200) ≠ 0 := (Valuation.ne_zero_iff _).2 hE
    have key : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (absDef_186 D (S.δ d) c (1 / 7) - sumDef_200)) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 sumDef_200) :=
      combinatorics_graph_lt_lem_342 h_step_hyp_60436 h_ne_zero_hyp_1364 (by rw [S.prop_fld_810, S.prop_fld_810]) (hbound.trans_lt h_step_hyp_61512)
    have hd := mvpoly_poly_eq_lem_2480 S d hy0 key
    rw [add_sub_cancel] at hd
    rw [← h_step_hyp_5408]
    simp only [map_mul, map_pow, hd]

theorem combinatorics_graph_eq_lem_4790 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b : F) (hb : b ≠ 0) : D (a / b) = (D a * b - a * D b) / b ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_2956 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((core_arithmetic_eq_lem_22340 w v 0 = v 0 ∧ core_arithmetic_eq_lem_22340 w v 1 = v 1) ∨ (core_arithmetic_eq_lem_22340 w v 0 = v 1 ∧ core_arithmetic_eq_lem_22340 w v 1 = v 0)) ∧
    ((core_arithmetic_eq_lem_22340 w v 2 = v 2 ∧ core_arithmetic_eq_lem_22340 w v 3 = v 3) ∨ (core_arithmetic_eq_lem_22340 w v 2 = v 3 ∧ core_arithmetic_eq_lem_22340 w v 3 = v 2)) := by
  unfold core_arithmetic_eq_lem_22340
  split_ifs <;> simp [Equiv.swap_apply_def]

theorem combinatorics_graph_eq_lem_5024 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h0 : v 0 ≠ 0) (h1 : v 1 ≠ 0) (h3 : v 3 ≠ 0) (hl : D (v 1 / v 3) ≠ 0) :
    v 0 * v 1 * v 3 * lam D v ^ 3 * IsAbsPropPred2 D v 1 =
      -(v 0 * (D (v 1) * D (D (v 3)) - D (D (v 1)) * D (v 3))
        - v 1 * (D (v 0) * D (D (v 3)) - D (D (v 0)) * D (v 3))
        + v 3 * (D (v 0) * D (D (v 1)) - D (D (v 0)) * D (v 1))) := by
  have hq : D (v 1) * v 3 - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hl; rw [combinatorics_graph_eq_lem_4790 D _ _ h3, h, zero_div]
  have val_fld_4140 : lam D v = (D (v 1) * v 3 - v 1 * D (v 3)) / (v 1 * v 3) := by
    unfold lam artinGaloisDef_26; rw [combinatorics_graph_eq_lem_4790 D _ _ h3]; field_simp
  have hM : v 0 * (D (v 1) * v 3 - v 1 * D (v 3)) ≠ 0 := mul_ne_zero h0 hq
  have htA : artinGaloisDef_970 D v = (D (v 0) * v 1 - v 0 * D (v 1)) * v 3 /
      (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) := by
    unfold artinGaloisDef_970; rw [val_fld_4140]; unfold artinGaloisDef_26; rw [combinatorics_graph_eq_lem_4790 D _ _ h1]; field_simp
  have h_step_hyp_34164 : D (artinGaloisDef_970 D v) = (D ((D (v 0) * v 1 - v 0 * D (v 1)) * v 3) *
      (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) - (D (v 0) * v 1 - v 0 * D (v 1)) * v 3 *
      D (v 0 * (D (v 1) * v 3 - v 1 * D (v 3)))) / (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) ^ 2 := by
    rw [htA, combinatorics_graph_eq_lem_4790 D _ _ hM]
  have hq' : v 3 * D (v 1) - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hq; linear_combination h
  unfold IsAbsPropPred2
  rw [h_step_hyp_34164, htA, val_fld_4140]
  simp only [Derivation.leibniz, map_sub, smul_eq_mul]
  field_simp [hq']
  ring

theorem combinatorics_graph_eq_lem_3672 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (hs : v 0 + v 1 + v 2 + v 3 = 0) (coeff_ne_zero_of_val_lem : ∀ i, v i ≠ 0)
    (hl : D (v 1 / v 3) ≠ 0) :
    v 0 * v 1 * v 3 * IsAbsPropPred2 D v 1 ^ 4 / v 2 ^ 3 =
      core_arithmetic_prop_lem_170 v 0 * core_arithmetic_prop_lem_170 v 1 * core_arithmetic_prop_lem_170 v 3 * IsAbsPropPred2 D (core_arithmetic_prop_lem_170 v) 1 ^ 4 / core_arithmetic_prop_lem_170 v 2 ^ 3 := by
  have a0 : core_arithmetic_prop_lem_170 v 0 = v 2 := rfl
  have a1 : core_arithmetic_prop_lem_170 v 1 = v 3 := rfl
  have a2 : core_arithmetic_prop_lem_170 v 2 = v 0 := rfl
  have a3 : core_arithmetic_prop_lem_170 v 3 = v 1 := rfl
  have hq : D (v 1) * v 3 - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hl; rw [combinatorics_graph_eq_lem_4790 D _ _ (coeff_ne_zero_of_val_lem 3), h, zero_div]
  have hl' : D (core_arithmetic_prop_lem_170 v 1 / core_arithmetic_prop_lem_170 v 3) ≠ 0 := by
    rw [a1, a3, combinatorics_graph_eq_lem_4790 D _ _ (coeff_ne_zero_of_val_lem 1)]
    refine div_ne_zero ?_ (pow_ne_zero _ (coeff_ne_zero_of_val_lem 1))
    intro h; apply hq; linear_combination -h
  have val_fld_4140 : lam D v ≠ 0 := by
    unfold lam artinGaloisDef_26; exact div_ne_zero hl (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
  have h_norm_lt_hyp_6 : lam D (core_arithmetic_prop_lem_170 v) = -lam D v := by
    unfold lam artinGaloisDef_26
    rw [a1, a3, combinatorics_graph_eq_lem_4790 D _ _ (coeff_ne_zero_of_val_lem 1), combinatorics_graph_eq_lem_4790 D _ _ (coeff_ne_zero_of_val_lem 3)]
    field_simp
    ring
  have e1 := combinatorics_graph_eq_lem_5024 D v (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3) hl
  have e2 := combinatorics_graph_eq_lem_5024 D (core_arithmetic_prop_lem_170 v) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 1) hl'
  rw [a0, a1, a3] at e2
  have matrix_linear_eq_lem_4296 : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hs
  have val_fld_5152 : D (v 2) = -(D (v 0) + D (v 1) + D (v 3)) := by
    rw [matrix_linear_eq_lem_4296]; simp only [map_neg, map_add]
  have h_step_hyp_7178 : D (D (v 2)) = -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) := by
    rw [val_fld_5152]; simp only [map_neg, map_add]
  rw [h_step_hyp_7178, val_fld_5152] at e2
  have matrix_linear_eq_lem_13028 : IsAbsPropPred2 D v 1 = -(v 0 * (D (v 1) * D (D (v 3)) - D (D (v 1)) * D (v 3))
        - v 1 * (D (v 0) * D (D (v 3)) - D (D (v 0)) * D (v 3))
        + v 3 * (D (v 0) * D (D (v 1)) - D (D (v 0)) * D (v 1))) /
      (v 0 * v 1 * v 3 * lam D v ^ 3) := by
    rw [← e1]; field_simp [coeff_ne_zero_of_val_lem 0, coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3, val_fld_4140]
  have hz2 : IsAbsPropPred2 D (core_arithmetic_prop_lem_170 v) 1 = -(v 2 * (D (v 3) * D (D (v 1)) - D (D (v 3)) * D (v 1))
        - v 3 * (-(D (v 0) + D (v 1) + D (v 3)) * D (D (v 1))
          - -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) * D (v 1))
        + v 1 * (-(D (v 0) + D (v 1) + D (v 3)) * D (D (v 3))
          - -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) * D (v 3))) /
      (v 2 * v 3 * v 1 * lam D (core_arithmetic_prop_lem_170 v) ^ 3) := by
    rw [← e2, h_norm_lt_hyp_6]; field_simp [coeff_ne_zero_of_val_lem 2, coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3, val_fld_4140]
  rw [matrix_linear_eq_lem_13028, hz2, a0, a1, a2, a3, h_norm_lt_hyp_6]
  rw [matrix_linear_eq_lem_4296]
  have h2' : -(v 0 + v 1 + v 3) ≠ 0 := matrix_linear_eq_lem_4296 ▸ coeff_ne_zero_of_val_lem 2
  field_simp [coeff_ne_zero_of_val_lem 0, coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3, val_fld_4140, h2']
  ring

theorem combinatorics_graph_prop_lem_1416 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hY : IsWittSubspaceLePred160 u S Θ) (hM : ¬ ConvexMeasureNs1152 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (hmax : wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) (d : S.Dir)
        (h3 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (hz : ¬ submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) :
    S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 * core_arithmetic_eq_lem_22340 (S.w d) b 1 * absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b)
      (if S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0) < S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 * core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 * absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
      (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then 1 / 7 else 0) ^ 4) := by
  exfalso
  have hO := hN.2.2.2.2.2.1
  have coeff_ne_zero_of_val_lem := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have h := hu.eq; simpa [Fin.sum_univ_four] using h
  have h_step_hyp_55124 : S.polynomial_rings_lt_lem_158 (b 2 + b 3) < norm_le_lem S.polynomial_rings_lt_lem_158 u := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
      exact hO.2.1
    · rw [List.mem_singleton.1 h]; exact hO.2.1
  have h_exists_hyp_8 : S.polynomial_rings_lt_lem_158 (b 2) = S.polynomial_rings_lt_lem_158 (b 3) := by
    by_contra h23
    have matrix_linear_le_lem_250 := Valuation.map_add_of_distinct_val S.polynomial_rings_lt_lem_158 h23
    rw [matrix_linear_le_lem_250] at h_step_hyp_55124
    rcases (combinatorics_graph_eq_lem_2956 S.polynomial_rings_lt_lem_158 b).2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at h3 <;> rw [← h3] at h_step_hyp_55124
    · exact absurd (le_max_right _ _) (not_le.2 h_step_hyp_55124)
    · exact absurd (le_max_left _ _) (not_le.2 h_step_hyp_55124)
  rcases List.mem_cons.1 hb with hbu | hbu
  · subst hbu
    unfold submoduleDef_176 at hz
    rw [ite_eq_left_of_eq_true _ _ (eq_true h_exists_hyp_8)] at hz
    exact hz rfl
  · rw [List.mem_singleton.1 hbu] at hz h_exists_hyp_8
    have matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (u 0) = S.polynomial_rings_lt_lem_158 (u 1) := h_exists_hyp_8
    unfold submoduleDef_176 at hz
    rw [combinatorics_graph_eq_lem_4976] at hz
    split_ifs at hz with h23
    · apply hz
      set s := core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u with h_step_hyp_2560
      have h_eq_hyp_608 := combinatorics_graph_eq_lem_2956 S.polynomial_rings_lt_lem_158 u
      rw [← h_step_hyp_2560] at h_eq_hyp_608
      have hs0 : ¬ S.polynomial_rings_lt_lem_158 (s 0) < S.polynomial_rings_lt_lem_158 (s 1) := by
        rcases h_eq_hyp_608.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, matrix_linear_le_lem_662] <;> exact lt_irrefl _
      have det_eq_lem_132 : ¬ S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 s 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 s 1) := by
        show ¬ S.polynomial_rings_lt_lem_158 (s 2) < S.polynomial_rings_lt_lem_158 (s 3)
        rcases h_eq_hyp_608.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, h23] <;> exact lt_irrefl _
      have hss : s 0 + s 1 + s 2 + s 3 = 0 := by
        rcases h_eq_hyp_608.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h_eq_hyp_608.2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          rw [h0, h1, h2, h3] <;> linear_combination hsum
      have hsn : ∀ i, s i ≠ 0 := by
        intro i
        rw [h_step_hyp_2560]
        simp only [core_arithmetic_eq_lem_22340, Function.comp_apply]
        exact coeff_ne_zero_of_val_lem _
      have hl : D (s 1 / s 3) ≠ 0 := by
        intro h0
        have h_step_hyp_21172 : lam D s = 0 := by unfold lam artinGaloisDef_26; rw [h0, zero_div]
        apply hN.1
        rw [← hO.1, ← h_step_hyp_2560, h_step_hyp_21172, map_zero]
      unfold polynomialRingsDef_754
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs0), ite_eq_right_of_eq_false _ _ (eq_false det_eq_lem_132)]
      exact congrArg S.polynomial_rings_lt_lem_158 (combinatorics_graph_eq_lem_3672 D s hss hsn hl)
    · exact hz rfl

theorem sum_eq_zero_lem_146 {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hu : ∑ i, u i = 0) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) : ∑ i, core_arithmetic_eq_lem_22340 w b i = 0 := by
  have polynomial_rings_eq_lem_496 : b 0 + b 1 + b 2 + b 3 = 0 := by
    rw [Fin.sum_univ_four] at hu
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; simp only [core_arithmetic_prop_lem_170]
      simp; linear_combination hu
  unfold core_arithmetic_eq_lem_22340
  rw [Fin.sum_univ_four]
  split_ifs <;> simp [Equiv.swap_apply_def] <;> linear_combination polynomial_rings_eq_lem_496

theorem combinatorics_graph_le_lem_2894 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (core_arithmetic_eq_lem_22340 w b 0) ≤ w (core_arithmetic_eq_lem_22340 w b 1) ∧ w (core_arithmetic_eq_lem_22340 w b 2) ≤ w (core_arithmetic_eq_lem_22340 w b 3) := by
  unfold core_arithmetic_eq_lem_22340
  split_ifs with h1 h2 h2 <;> simp [Equiv.swap_apply_def] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1 | exact le_of_lt h2 | exact not_lt.1 h2

theorem combinatorics_graph_le_lem_494 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) :
    w (a i) ≤ norm_le_lem w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

theorem combinatorics_graph_lt_of_sum_lem {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hu : ∑ i, u i = 0) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (h3 : ¬ w (core_arithmetic_eq_lem_22340 w b 3) = norm_le_lem w u) :
    w (core_arithmetic_eq_lem_22340 w b 0) = norm_le_lem w u ∧ w (core_arithmetic_eq_lem_22340 w b 1) = norm_le_lem w u ∧ w (core_arithmetic_eq_lem_22340 w b 2) < norm_le_lem w u ∧
      w (core_arithmetic_eq_lem_22340 w b 3) < norm_le_lem w u := by
  set s := core_arithmetic_eq_lem_22340 w b with hs
  have hA : norm_le_lem w s = norm_le_lem w u := combinatorics_graph_eq_lem_3200 w u b hb
  have hle : ∀ i, w (s i) ≤ norm_le_lem w u := fun i => hA ▸ combinatorics_graph_le_lem_494 w s i
  obtain ⟨matrix_linear_le_lem_662, h23⟩ := combinatorics_graph_le_lem_2894 w b
  rw [← hs] at matrix_linear_le_lem_662 h23
  have h_eq_hyp_3280 : w (s 3) < norm_le_lem w u := lt_of_le_of_ne (hle 3) h3
  have h_eq_hyp_4868 : w (s 2) < norm_le_lem w u := lt_of_le_of_lt h23 h_eq_hyp_3280
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (s i))
  have hi' : w (s i) = norm_le_lem w u := by rw [← hA]; exact hi.symm
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := sum_eq_zero_lem_146 w u b hu hb
    rwa [Fin.sum_univ_four] at this
  have h1 : w (s 1) = norm_le_lem w u := by
    fin_cases i
    · exact le_antisymm (hle 1) (hi' ▸ matrix_linear_le_lem_662)
    · exact hi'
    · exact absurd hi' (ne_of_lt h_eq_hyp_4868)
    · exact absurd hi' (ne_of_lt h_eq_hyp_3280)
  have h0 : w (s 0) = norm_le_lem w u := by
    by_contra h0
    have h_deriv_hyp_28 : w (s 0) < norm_le_lem w u := lt_of_le_of_ne (hle 0) h0
    have he : s 1 = -(s 0 + s 2 + s 3) := by linear_combination hsum
    have : w (s 1) < norm_le_lem w u := by
      rw [he, Valuation.map_neg]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h_deriv_hyp_28 h_eq_hyp_4868)) h_eq_hyp_3280)
    exact ne_of_lt this h1
  exact ⟨h0, h1, h_eq_hyp_4868, h_eq_hyp_3280⟩

theorem combinatorics_graph_eq_of_sum_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (u b : Fin 4 → F) (hu : ∑ i, u i = 0) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u])
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (h3 : ¬ S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (d : S.Dir) :
    S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) = S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) := by
  set s := core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b with hs
  obtain ⟨h0, h1, h2, h_eq_hyp_9622⟩ := combinatorics_graph_lt_of_sum_lem S.polynomial_rings_lt_lem_158 u b hu hb h3
  rw [← hs] at h0 h1 h2 h_eq_hyp_9622
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := sum_eq_zero_lem_146 S.polynomial_rings_lt_lem_158 u b hu hb
    rwa [Fin.sum_univ_four] at this
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 u ≠ 0 := by
    intro h
    have := combinatorics_graph_le_lem_494 S.polynomial_rings_lt_lem_158 u 0
    rw [h] at this
    exact coeff_ne_zero_of_val_lem 0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hs1 : s 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact hnA h1.symm
  have hlt : S.polynomial_rings_lt_lem_158 (-(s 2 + s 3)) < S.polynomial_rings_lt_lem_158 (-s 1) := by
    rw [Valuation.map_neg, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h2 h_eq_hyp_9622)
  have he : s 0 = -s 1 + -(s 2 + s 3) := by linear_combination hsum
  rw [he]
  by_cases hz : -(s 2 + s 3) = 0
  · rw [hz, add_zero, Valuation.map_neg]
  · rw [mvpoly_poly_eq_lem_2480 S d (neg_ne_zero.2 hs1)
      (combinatorics_graph_lt_lem_342 ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hs1)) (by rw [S.prop_fld_810, S.prop_fld_810]) hlt), Valuation.map_neg]

theorem combinatorics_graph_lt_of_sum_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (u b : Fin 4 → F) (hu : ∑ i, u i = 0) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u])
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (h3 : ¬ S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (d : S.Dir) :
    core_arithmetic_eq_lem_22340 (S.w d) b 0 = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 ∧ core_arithmetic_eq_lem_22340 (S.w d) b 1 = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 ∧
      ¬ S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0) < S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 1) ∧
      ¬ S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) := by
  obtain ⟨h0, h1, -, -⟩ := combinatorics_graph_lt_of_sum_lem S.polynomial_rings_lt_lem_158 u b hu hb h3
  have ht := combinatorics_graph_eq_of_sum_lem_10 S u b hu hb coeff_ne_zero_of_val_lem h3 d
  have hb01 : S.polynomial_rings_lt_lem_158 (b 0) = S.polynomial_rings_lt_lem_158 (b 1) := by
    unfold core_arithmetic_eq_lem_22340 at h0 h1
    split_ifs at h0 h1 <;> simp [Equiv.swap_apply_def] at h0 h1 <;> rw [h0, h1]
  have supp_coeff_le_of_mvpoly_poly_lem_80 : S.w d (b 0) = S.w d (b 1) := by
    unfold core_arithmetic_eq_lem_22340 at ht
    have hn : ¬ S.polynomial_rings_lt_lem_158 (b 1) < S.polynomial_rings_lt_lem_158 (b 0) := by rw [hb01]; exact lt_irrefl _
    simp only [hn, ite_false] at ht
    split_ifs at ht <;> simpa [Equiv.swap_apply_def] using ht
  have core_arithmetic_le_lem_1142 : ¬ S.polynomial_rings_lt_lem_158 (b 1) < S.polynomial_rings_lt_lem_158 (b 0) := by rw [hb01]; exact lt_irrefl _
  have hnd : ¬ S.w d (b 1) < S.w d (b 0) := by rw [supp_coeff_le_of_mvpoly_poly_lem_80]; exact lt_irrefl _
  unfold core_arithmetic_eq_lem_22340
  simp only [core_arithmetic_le_lem_1142, hnd, ite_false]
  split_ifs <;> simp [Equiv.swap_apply_def, hb01, supp_coeff_le_of_mvpoly_poly_lem_80]

theorem combinatorics_graph_eq_lem_154 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hs : s 0 + s 1 + s 2 + s 3 = 0) (coeff_ne_zero_of_val_lem : ∀ i, s i ≠ 0)
    (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0) :
    s 0 * s 1 * s 3 * lam D s ^ 3 * IsAbsPropPred2 D s 1 =
      s 2 * s 3 * s 1 * lam D (core_arithmetic_prop_lem_170 s) ^ 3 * IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) 1 := by
  have h0 : s 0 = -(s 1 + s 2 + s 3) := by linear_combination hs
  have hD0 : D (s 0) = -(D (s 1) + D (s 2) + D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have h_step_hyp_27794 : D (D (s 0)) = -(D (D (s 1)) + D (D (s 2)) + D (D (s 3))) := by
    rw [hD0, map_neg, map_add, map_add]
  have hs0 := coeff_ne_zero_of_val_lem 0
  have hs1 := coeff_ne_zero_of_val_lem 1
  have det_eq_lem_132 := coeff_ne_zero_of_val_lem 2
  have h_le_hyp_13608 := coeff_ne_zero_of_val_lem 3
  have hl' : s 1 * D (s 3) - s 3 * D (s 1) ≠ 0 := by
    intro h; apply hl; linear_combination -h
  simp only [IsAbsPropPred2, artinGaloisDef_970, lam, artinGaloisDef_26, core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv,
    smul_eq_mul, map_sub, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  rw [h_step_hyp_27794, hD0, h0]
  ring

theorem combinatorics_graph_eq_lem_1890 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0) (hl : lam D s ≠ 0) :
    absDef_186 D δ' s 0 - absDef_186 D δ s 0 = (δ' (artinGaloisDef_970 D s) - δ (artinGaloisDef_970 D s) - φ * D (artinGaloisDef_970 D s)) -
      (δ' (s 1 / s 3) - δ (s 1 / s 3) - φ * D (s 1 / s 3)) / (s 1 / s 3) * D (artinGaloisDef_970 D s) /
        lam D s := by
  have hL : lam D s = D (s 1 / s 3) / (s 1 / s 3) := rfl
  have hh : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have hD : D (s 1 / s 3) ≠ 0 := by
    intro h; apply hl; rw [hL, h, zero_div]
  simp only [absDef_186, zero_mul, add_zero]
  rw [hL]
  field_simp
  ring

theorem combinatorics_graph_le_lem_1944 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0)
    (hl : lam D s ≠ 0) :
    S.polynomial_rings_lt_lem_158 (absDef_186 D (S.δ d) s 0 - absDef_186 D S.δ0 s 0) ≤
      S.polynomial_rings_lt_lem_158 2 * max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s)) (S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D s) / lam D s)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  rw [combinatorics_graph_eq_lem_1890 D S.δ0 (S.δ d) φ s h1 h3 hl]
  have hh : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have e1 := hφ (artinGaloisDef_970 D s)
  have e2 := hφ (s 1 / s 3)
  have h2 : S.polynomial_rings_lt_lem_158 ((S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ * D (s 1 / s 3)) / (s 1 / s 3) *
      D (artinGaloisDef_970 D s) / lam D s) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D s) / lam D s) := by
    rw [mul_div_assoc, map_mul, map_div₀ _ _ (s 1 / s 3)]
    have hw : S.polynomial_rings_lt_lem_158 (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 hh
    have : S.polynomial_rings_lt_lem_158 (S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ * D (s 1 / s 3)) / S.polynomial_rings_lt_lem_158 (s 1 / s 3)
        ≤ S.polynomial_rings_lt_lem_158 2 := by
      rw [div_le_iff₀ (zero_lt_iff.2 hw)]
      have : ((2 : ℕ) : F) = 2 := by norm_num
      simpa [this] using e2
    exact mul_le_mul_left this _
  have h_eq_hyp_8490 : S.polynomial_rings_lt_lem_158 (S.δ d (artinGaloisDef_970 D s) - S.δ0 (artinGaloisDef_970 D s) - φ * D (artinGaloisDef_970 D s)) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s) := by
    have : ((2 : ℕ) : F) = 2 := by norm_num
    simpa [this] using e1
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · exact le_trans h_eq_hyp_8490 (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans h2 (mul_le_mul_right (le_max_right _ _) _)

theorem combinatorics_graph_eq_lem_3234 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hs : s 0 + s 1 + s 2 + s 3 = 0) (coeff_ne_zero_of_val_lem : ∀ i, s i ≠ 0)
    (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0) :
    s 0 * artinGaloisDef_970 D s = s 2 * artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s) + (s 2 + s 3) := by
  have h0 : s 0 = -(s 1 + s 2 + s 3) := by linear_combination hs
  have hD0 : D (s 0) = -(D (s 1) + D (s 2) + D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have hs0 : s 1 + s 2 + s 3 ≠ 0 := by
    intro h; apply coeff_ne_zero_of_val_lem 0; rw [h0, h, neg_zero]
  have hs1 := coeff_ne_zero_of_val_lem 1
  have det_eq_lem_132 := coeff_ne_zero_of_val_lem 2
  have h_le_hyp_13608 := coeff_ne_zero_of_val_lem 3
  simp only [artinGaloisDef_970, lam, artinGaloisDef_26, core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one,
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

theorem combinatorics_graph_eq_lem_4766 {F : Type} [Field F] (w : Valuation F Γ) (s : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 s) = norm_le_lem w s := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [core_arithmetic_prop_lem_170] <;> exact combinatorics_graph_le_lem_494 w s _
  · refine Finset.sup_le fun i _ => ?_
    have h := combinatorics_graph_le_lem_494 w (core_arithmetic_prop_lem_170 s)
    fin_cases i
    · simpa [core_arithmetic_prop_lem_170] using h 2
    · simpa [core_arithmetic_prop_lem_170] using h 3
    · simpa [core_arithmetic_prop_lem_170] using h 0
    · simpa [core_arithmetic_prop_lem_170] using h 1

theorem combinatorics_graph_le_lem_1602 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (coeff_ne_zero_of_val_lem : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h0 : w (s 0) = norm_le_lem w s) (h1 : w (s 1) = norm_le_lem w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (hH : MatrixLinearNs2836 D w δ (core_arithmetic_prop_lem_170 s) Θ) :
    w (artinGaloisDef_970 D s) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem i)
  obtain ⟨-, hY, hT, -, -⟩ := hH (by rw [combinatorics_graph_eq_lem_4766]; exact h1)
  have hY' : w ((s 2 + s 3) / s 1) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := hY
  have hT' : w (s 2 / s 3) * w (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hY hT
  set X := w (s 3 / s 1) with h_mem_hyp_2866
  set R := w (s 2 / s 3) with h_step_hyp_33862
  set T := w (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) with h_step_hyp_26526
  set Y := w ((s 2 + s 3) / s 1) with h_tot_deg_le_hyp_96
  set M := max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) with hM
  have h_step_hyp_61424 : X ≠ 0 := by rw [h_mem_hyp_2866, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1 : X ≤ 1 := by
    rw [h_mem_hyp_2866, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1 : R ≤ 1 := by
    rw [h_step_hyp_33862, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have coreArithmeticDef_2274 := combinatorics_graph_eq_lem_3234 D s hs coeff_ne_zero_of_val_lem hl
  have e : artinGaloisDef_970 D s = s 2 / s 3 * (s 3 / s 1) * artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s) * (s 1 / s 0) +
      (s 2 + s 3) / s 1 * (s 1 / s 0) := by
    have := coeff_ne_zero_of_val_lem 0; have := coeff_ne_zero_of_val_lem 1; have := coeff_ne_zero_of_val_lem 3
    field_simp
    linear_combination coreArithmeticDef_2274
  have h_step_hyp_48100 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  have hle : w (artinGaloisDef_970 D s) ≤ max (R * X * T) Y := by
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max (le_of_eq ?_) (le_of_eq ?_)) <;>
      simp only [map_mul, h_step_hyp_48100, mul_one] <;> rfl
  have hP : (R * X * T) ^ 7 ≤ M := by
    have e2 : (R * X * T) ^ 7 = R ^ 6 * (X ^ 7 * (R * T ^ 7)) := by
      rw [mul_pow, mul_pow, pow_succ R 6]
      rw [mul_assoc, mul_assoc, mul_left_comm (X ^ 7), ← mul_assoc R]
    rw [e2]
    refine le_trans (mul_le_of_le_one_left' (pow_le_one' hR1 6)) ?_
    rcases le_max_iff.1 hT' with h | h
    · refine le_trans (mul_le_mul_right h _) ?_
      have matrix_linear_eq_lem_9940 : X ^ 7 * (w 2 ^ 7 * Θ ^ 4 / X ^ 3) = w 2 ^ 7 * Θ ^ 4 * X ^ 4 := by
        rw [show X ^ 7 = X ^ 4 * X ^ 3 by rw [← pow_add], mul_comm, mul_comm (X ^ 4),
          ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 h_step_hyp_61424)]
      rw [matrix_linear_eq_lem_9940]
      exact le_trans (mul_le_of_le_one_right' (pow_le_one' hX1 4)) (le_max_left _ _)
    · refine le_trans (mul_le_mul_right h _) ?_
      exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)
  calc w (artinGaloisDef_970 D s) ^ 7 ≤ (max (R * X * T) Y) ^ 7 := pow_le_pow_left' hle 7
    _ ≤ M := by
      rcases le_total (R * X * T) Y with h | h
      · rw [max_eq_right h]; exact hY'
      · rw [max_eq_left h]; exact hP

theorem combinatorics_graph_lt_lem_682 {a m Θ : Γ} (h : a ^ 7 ≤ m) (hm : m ^ 4 < Θ ^ 14) : a ^ 4 < Θ ^ 2 := by
  apply lt_of_pow_lt_pow_left₀ 7 zero_le
  rw [← pow_mul, ← pow_mul]
  calc a ^ (4 * 7) = (a ^ 7) ^ 4 := by rw [← pow_mul, mul_comm]
    _ ≤ m ^ 4 := pow_le_pow_left' h 4
    _ < Θ ^ (2 * 7) := hm

theorem combinatorics_graph_lt_lem_664 {c x : Γ} (hc : c < 1) (hx : x ≠ 0) : c * x < x := by
  have h := mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hx)
  rwa [one_mul] at h

theorem combinatorics_graph_lt_lem_252 {t Θ : Γ} (hΘ : Θ ≠ 0) (h_le_hyp_10286 : Θ < 1) (ht : t < 1) :
    (max (t ^ 7 * Θ ^ 4) (Θ ^ 7)) ^ 4 < Θ ^ 14 := by
  have h_step_hyp_27294 : Θ ^ 14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t ^ 7 * Θ ^ 4) (Θ ^ 7) with h | h
  · rw [max_eq_right h, ← pow_mul, show 7 * 4 = 14 + 14 by norm_num, pow_add]
    exact combinatorics_graph_lt_lem_664 (pow_lt_one₀ zero_le h_le_hyp_10286 (by norm_num)) h_step_hyp_27294
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 4 * 4 = 2 + 14 by norm_num, pow_add, ← mul_assoc]
    apply combinatorics_graph_lt_lem_664 _ h_step_hyp_27294
    have h1 : t ^ (7 * 4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2 : Θ ^ 2 ≤ 1 := pow_le_one₀ zero_le (le_of_lt h_le_hyp_10286)
    calc t ^ (7 * 4) * Θ ^ 2 ≤ t ^ (7 * 4) := mul_le_of_le_one_right' h2
      _ < 1 := h1

theorem combinatorics_graph_lt_lem_734 {t Θ : Γ} (hΘ : Θ ≠ 0) (h_le_hyp_10286 : Θ < 1) (ht : t < 1) :
    (max (t ^ 14 * Θ ^ 8) (Θ ^ 14)) ^ 4 < Θ ^ 14 := by
  have h_step_hyp_27294 : Θ ^ 14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t ^ 14 * Θ ^ 8) (Θ ^ 14) with h | h
  · rw [max_eq_right h, ← pow_mul, show 14 * 4 = 42 + 14 by norm_num, pow_add]
    exact combinatorics_graph_lt_lem_664 (pow_lt_one₀ zero_le h_le_hyp_10286 (by norm_num)) h_step_hyp_27294
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 8 * 4 = 18 + 14 by norm_num, pow_add, ← mul_assoc]
    apply combinatorics_graph_lt_lem_664 _ h_step_hyp_27294
    have h1 : t ^ (14 * 4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2 : Θ ^ 18 ≤ 1 := pow_le_one₀ zero_le (le_of_lt h_le_hyp_10286)
    calc t ^ (14 * 4) * Θ ^ 18 ≤ t ^ (14 * 4) := mul_le_of_le_one_right' h2
      _ < 1 := h1

theorem combinatorics_graph_eq_lem_2278 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0) : lam D (core_arithmetic_prop_lem_170 s) = -lam D s := by
  have polynomial_rings_lt_lem_106 : core_arithmetic_prop_lem_170 s 1 = s 3 := rfl
  have polynomial_rings_eq_lem_5864 : core_arithmetic_prop_lem_170 s 3 = s 1 := rfl
  simp only [lam, artinGaloisDef_26]
  rw [polynomial_rings_lt_lem_106, polynomial_rings_eq_lem_5864]
  simp only [Derivation.leibniz_div, smul_eq_mul]
  generalize s 1 = a at *
  generalize s 3 = c at *
  generalize D a = A
  generalize D c = C
  field_simp
  ring

theorem combinatorics_graph_lt_lem_108 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) : w 7 = 1 := by
  have h_dvd_hyp_98 : w 8 < w (-1) := by
    rw [Valuation.map_neg, map_one, show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have := Valuation.map_add_eq_of_lt_left w h_dvd_hyp_98
  rwa [show (-1 + 8 : F) = 7 by norm_num, Valuation.map_neg, map_one] at this

theorem combinatorics_graph_lt_lem_398 {R X Z Θ t : Γ} (hR1 : R ≤ 1) (hX1 : X ≤ 1)
    (hz : R * X ^ 2 * Z ^ 4 ≤ t ^ 4 * Θ ^ 2) (ht : t < 1) (hΘ : Θ ≠ 0) :
    (R * X * Z) ^ 4 < Θ ^ 2 := by
  calc (R * X * Z) ^ 4 = R ^ 3 * X ^ 2 * (R * X ^ 2 * Z ^ 4) := by
        rw [mul_pow, mul_pow, pow_succ R 3, show X ^ 4 = X ^ 2 * X ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ R * X ^ 2 * Z ^ 4 := mul_le_of_le_one_left'
        (mul_le_one' (pow_le_one' hR1 3) (pow_le_one' hX1 2))
    _ ≤ t ^ 4 * Θ ^ 2 := hz
    _ < Θ ^ 2 := combinatorics_graph_lt_lem_664 (pow_lt_one₀ zero_le ht (by norm_num)) (pow_ne_zero _ hΘ)

theorem combinatorics_graph_lt_lem_16 {R X T Θ t : Γ} (hR1 : R ≤ 1) (hX1 : X ≤ 1) (h_step_hyp_61424 : X ≠ 0)
    (hT : R * T ^ 7 ≤ max (t ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7)) (ht : t < 1) (hΘ : Θ ≠ 0)
    (h_le_hyp_10286 : Θ < 1) : (R * X * T ^ 2) ^ 4 < Θ ^ 2 := by
  refine combinatorics_graph_lt_lem_682 ?_ (combinatorics_graph_lt_lem_734 hΘ h_le_hyp_10286 ht)
  calc (R * X * T ^ 2) ^ 7 = R ^ 5 * (X ^ 7 * (R * T ^ 7) ^ 2) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul,
          show R ^ 7 = R ^ 5 * R ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ X ^ 7 * (R * T ^ 7) ^ 2 := mul_le_of_le_one_left' (pow_le_one' hR1 5)
    _ ≤ max (t ^ 14 * Θ ^ 8) (Θ ^ 14) := by
        rcases le_max_iff.1 hT with h | h
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          have matrix_linear_eq_lem_662 : X ^ 7 * (t ^ 7 * Θ ^ 4 / X ^ 3) ^ 2 = X * (t ^ 14 * Θ ^ 8) := by
            rw [div_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
              show X ^ 7 = X * X ^ (3 * 2) by rw [← pow_succ'], mul_assoc,
              mul_div_cancel₀ _ (pow_ne_zero _ h_step_hyp_61424)]
          rw [matrix_linear_eq_lem_662]
          exact le_trans (mul_le_of_le_one_left' hX1) (le_max_left _ _)
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          rw [← pow_mul]
          exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)

theorem combinatorics_graph_prop_lem_294 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (coeff_ne_zero_of_val_lem : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h0 : w (s 0) = norm_le_lem w s) (h1 : w (s 1) = norm_le_lem w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (hH : MatrixLinearNs2836 D w δ (core_arithmetic_prop_lem_170 s) Θ) (hΘ : Θ ≠ 0) (h_le_hyp_10286 : Θ < 1)
    (h2 : w 2 < 1) (hz : polynomialRingsDef_754 D w (core_arithmetic_prop_lem_170 s) ≤ w 2 ^ 4 * Θ ^ 2) :
    w (IsAbsPropPred2 D s 1) ^ 4 < Θ ^ 2 := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem i)
  have hs0 := coeff_ne_zero_of_val_lem 0
  have hs1 := coeff_ne_zero_of_val_lem 1
  have det_eq_lem_132 := coeff_ne_zero_of_val_lem 2
  have h_le_hyp_13608 := coeff_ne_zero_of_val_lem 3
  obtain ⟨-, -, hT, -, -⟩ := hH (by rw [combinatorics_graph_eq_lem_4766]; exact h1)
  have hT' : w (s 2 / s 3) * w (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hT
  set c : F := if w (s 2) < w (s 3) then 1 / 7 else 1 with hc
  have hz' : w (s 2 / s 3) * w (s 3 / s 1) ^ 2 * w (IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) c) ^ 4 ≤ w 2 ^ 4 * Θ ^ 2 := by
    have e : s 2 * s 3 * s 1 * IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) c ^ 4 / s 0 ^ 3 =
        s 2 / s 3 * (s 3 / s 1) ^ 2 * IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) c ^ 4 * (s 1 / s 0) ^ 3 := by
      field_simp
    have h_step_hyp_48100 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
    have hz2 : polynomialRingsDef_754 D w (core_arithmetic_prop_lem_170 s) = w (s 2 * s 3 * s 1 * IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) c ^ 4 / s 0 ^ 3) := rfl
    rw [hz2, e, map_mul, map_pow w (s 1 / s 0), h_step_hyp_48100, one_pow, mul_one, map_mul, map_mul,
      map_pow, map_pow] at hz
    exact hz
  have h_ne_zero_hyp_608 : lam D s ≠ 0 := by
    intro h_deriv_hyp_28
    apply hl
    have : D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := h_deriv_hyp_28
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 h_le_hyp_13608)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero h_le_hyp_13608))
    · simpa [smul_eq_mul] using h''
  have hwr := combinatorics_graph_eq_lem_154 D s hs coeff_ne_zero_of_val_lem hl
  rw [combinatorics_graph_eq_lem_2278 D s hs1 h_le_hyp_13608] at hwr
  have e2 : IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) 1 = IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) c + (1 - c) * artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s) ^ 2 := by
    simp only [IsAbsPropPred2]; ring
  have hk : s 0 * IsAbsPropPred2 D s 1 + s 2 * IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) 1 = 0 := by
    have core_arithmetic_exists_lem_758 : (s 1 * s 3 * lam D s ^ 3) * (s 0 * IsAbsPropPred2 D s 1 + s 2 * IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 core_arithmetic_exists_lem_758 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 h_le_hyp_13608) (pow_ne_zero _ h_ne_zero_hyp_608))
    · exact h
  have matrix_linear_eq_lem_9940 : IsAbsPropPred2 D s 1 = -(s 2 / s 3 * (s 3 / s 1) * (s 1 / s 0)) *
      (IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) c + (1 - c) * artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s) ^ 2) := by
    rw [← e2, show s 2 / s 3 * (s 3 / s 1) * (s 1 / s 0) = s 2 / s 0 by field_simp]
    field_simp
    linear_combination hk
  have h_step_hyp_48100 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  set X := w (s 3 / s 1) with h_mem_hyp_2866
  set R := w (s 2 / s 3) with h_step_hyp_33862
  set T := w (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) with h_step_hyp_26526
  set Z := w (IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) c) with h_diff_on_diff_hyp_30
  have h_step_hyp_61424 : X ≠ 0 := by rw [h_mem_hyp_2866, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1 : X ≤ 1 := by
    rw [h_mem_hyp_2866, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1 : R ≤ 1 := by
    rw [h_step_hyp_33862, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have hc1 : w (1 - c) ≤ 1 := by
    rw [hc]
    split_ifs
    · have h7 := combinatorics_graph_lt_lem_108 w h2
      have h_eq_hyp_3808 : (7 : F) ≠ 0 := by
        intro h; rw [h, map_zero] at h7; exact zero_ne_one h7
      refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_eq (map_one w)) (le_of_eq ?_))
      rw [map_div₀, map_one, h7, div_one]
    · rw [sub_self, map_zero]; exact zero_le
  have hle : w (IsAbsPropPred2 D s 1) ≤ max (R * X * Z) (R * X * T ^ 2) := by
    rw [matrix_linear_eq_lem_9940, map_mul, Valuation.map_neg, map_mul, map_mul, h_step_hyp_48100, mul_one]
    refine le_trans (mul_le_mul_right (Valuation.map_add _ _ _) _) ?_
    rcases le_total (w (IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) c)) (w ((1 - c) * artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s) ^ 2)) with h | h
    · rw [max_eq_right h]
      refine le_trans ?_ (le_max_right _ _)
      rw [map_mul, map_pow]
      exact mul_le_mul_right (mul_le_of_le_one_left' hc1) _
    · rw [max_eq_left h]; exact le_max_left _ _
  have h_step_hyp_35968 : w 8 < 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hA : (R * X * Z) ^ 4 < Θ ^ 2 := combinatorics_graph_lt_lem_398 hR1 hX1 hz' h2 hΘ
  have hB : (R * X * T ^ 2) ^ 4 < Θ ^ 2 := combinatorics_graph_lt_lem_16 hR1 hX1 h_step_hyp_61424 hT' h2 hΘ h_le_hyp_10286
  calc w (IsAbsPropPred2 D s 1) ^ 4 ≤ (max (R * X * Z) (R * X * T ^ 2)) ^ 4 := pow_le_pow_left' hle 4
    _ < Θ ^ 2 := by
      rcases le_total (R * X * Z) (R * X * T ^ 2) with h | h
      · rw [max_eq_right h]; exact hB
      · rw [max_eq_left h]; exact hA

theorem combinatorics_graph_ne_zero_lem_268 {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (i : Fin 4) : core_arithmetic_eq_lem_22340 w b i ≠ 0 := by
  have hb' : ∀ j, b j ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact coeff_ne_zero_of_val_lem
    · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact coeff_ne_zero_of_val_lem _
  unfold core_arithmetic_eq_lem_22340
  exact hb' _

theorem combinatorics_graph_ne_zero_lem_46 {F : Type} (s : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 s) = s := by
  funext i; fin_cases i <;> rfl

theorem combinatorics_graph_ne_zero_lem_136 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hl : lam D s ≠ 0) : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0 := by
  intro h; apply hl
  simp only [lam, artinGaloisDef_26, Derivation.leibniz_div, smul_eq_mul, h, mul_zero, zero_div]

theorem abs_ne_zero_lem_132 {a b c : Γ} (ha : a ^ 4 < c) (hb : b ^ 4 < c) : (max a b) ^ 4 < c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem combinatorics_graph_lt_lem_600 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (Θ : Γ) (coeff_ne_zero_of_val_lem : ∀ i, s i ≠ 0)
    (h0 : w (s 0) = norm_le_lem w s) (h1 : w (s 1) = norm_le_lem w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (h2 : w 2 < 1) (hΘ : Θ ≠ 0) (hz : polynomialRingsDef_754 D w s ≤ w 2 ^ 4 * Θ ^ 2) :
    w (IsAbsPropPred2 D s 1) ^ 4 < Θ ^ 2 := by
  have hs0 := coeff_ne_zero_of_val_lem 0
  have hs1 := coeff_ne_zero_of_val_lem 1
  have det_eq_lem_132 := coeff_ne_zero_of_val_lem 2
  have h_le_hyp_13608 := coeff_ne_zero_of_val_lem 3
  have hc : ¬ w (s 0) < w (s 1) := by rw [h0, h1]; exact lt_irrefl _
  have hz2 : polynomialRingsDef_754 D w s = w (s 0 * s 1 * s 3 * IsAbsPropPred2 D s 1 ^ 4 / s 2 ^ 3) := by
    simp only [polynomialRingsDef_754, hc, ite_false]
  have e : IsAbsPropPred2 D s 1 ^ 4 = s 0 * s 1 * s 3 * IsAbsPropPred2 D s 1 ^ 4 / s 2 ^ 3 *
      (s 2 ^ 3 / (s 0 * s 1 * s 3)) := by
    field_simp
  have h_le_hyp_11598 : w (s 2) ≤ w (s 0) := by rw [h0, ← h1]; exact le_trans h23 h3
  have h21 : w (s 2) ≤ w (s 1) := le_trans h23 h3
  have hq : w (s 2 ^ 3 / (s 0 * s 1 * s 3)) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
      (mul_ne_zero (mul_ne_zero hs0 hs1) h_le_hyp_13608))), map_pow, map_mul, map_mul]
    calc w (s 2) ^ 3 = w (s 2) * w (s 2) * w (s 2) := by rw [pow_succ, pow_two]
      _ ≤ w (s 0) * w (s 1) * w (s 3) := mul_le_mul' (mul_le_mul' h_le_hyp_11598 h21) h23
  have h_step_hyp_35968 : w 8 < 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  calc w (IsAbsPropPred2 D s 1) ^ 4 = w (IsAbsPropPred2 D s 1 ^ 4) := (map_pow _ _ _).symm
    _ = w (s 0 * s 1 * s 3 * IsAbsPropPred2 D s 1 ^ 4 / s 2 ^ 3) * w (s 2 ^ 3 / (s 0 * s 1 * s 3)) := by
        conv_lhs => rw [e]
        rw [map_mul]
    _ ≤ w (s 0 * s 1 * s 3 * IsAbsPropPred2 D s 1 ^ 4 / s 2 ^ 3) := mul_le_of_le_one_right' hq
    _ ≤ w 2 ^ 4 * Θ ^ 2 := by rw [← hz2]; exact hz
    _ < Θ ^ 2 := combinatorics_graph_lt_lem_664 (pow_lt_one₀ zero_le h2 (by norm_num)) (pow_ne_zero _ hΘ)

theorem combinatorics_graph_prop_lem_494 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ} (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hY : IsWittSubspaceLePred160 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (hmax : wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u)
    (d : S.Dir) (h3 : ¬ S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (hs : core_arithmetic_eq_lem_22340 (S.w d) b = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) :
    S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 * core_arithmetic_eq_lem_22340 (S.w d) b 1 * absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b)
      (if S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0) < S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 * core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 * absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
      (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then 1 / 7 else 0) ^ 4) := by
  have hsum : ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := combinatorics_graph_lt_of_sum_lem_12 S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  have hsne : ∀ i, core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b i ≠ 0 := combinatorics_graph_ne_zero_lem_268 S.polynomial_rings_lt_lem_158 u b hu.ne hb
  have h_le_hyp_1842 : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 + core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 + core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 2 + core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3 = 0 := by
    have := sum_eq_zero_lem_146 S.polynomial_rings_lt_lem_158 u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, matrix_linear_le_lem_2088⟩ := combinatorics_graph_lt_of_sum_lem S.polynomial_rings_lt_lem_158 u b hsum hb h3
  have hA : norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) = norm_le_lem S.polynomial_rings_lt_lem_158 u := combinatorics_graph_eq_lem_3200 S.polynomial_rings_lt_lem_158 u b hb
  obtain ⟨-, h23⟩ := combinatorics_graph_le_lem_2894 S.polynomial_rings_lt_lem_158 b
  have h_step_hyp_24928 : u ∈ [u, core_arithmetic_prop_lem_170 u] := by simp
  have h_analytic_hyp_18 : MatrixLinearNs2836 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) Θ ∧ lam D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) ≠ 0 ∧
      (submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) ∨
        submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b))) := by
    obtain ⟨h_le_hyp_4022, -, -, -, -, ⟨val_fld_4140, -, h_le_hyp_1782, h_step_hyp_49376⟩, -⟩ := hN
    have h_ne_zero_hyp_608 : lam D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at val_fld_4140; exact h_le_hyp_4022 val_fld_4140.symm
    have h_step_hyp_57242 : submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u) ∨
        submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)) := by
      unfold submoduleDef_176; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨h_step_hyp_49376, h_ne_zero_hyp_608, h_step_hyp_57242⟩
    · rw [List.mem_singleton.1 h, combinatorics_graph_eq_lem_4976, combinatorics_graph_ne_zero_lem_46,
        combinatorics_graph_eq_lem_2278 D _ (combinatorics_graph_ne_zero_lem_268 S.polynomial_rings_lt_lem_158 u u hu.ne h_step_hyp_24928 1)
          (combinatorics_graph_ne_zero_lem_268 S.polynomial_rings_lt_lem_158 u u hu.ne h_step_hyp_24928 3)]
      exact ⟨h_le_hyp_1782, neg_ne_zero.2 h_ne_zero_hyp_608, h_step_hyp_57242.symm⟩
  set s := core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b with artin_galois_eq_lem_3870
  have h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 (s 0) = norm_le_lem S.polynomial_rings_lt_lem_158 s := by rw [hA]; exact t0
  have h_eq_hyp_8490 : S.polynomial_rings_lt_lem_158 (s 1) = norm_le_lem S.polynomial_rings_lt_lem_158 s := by rw [hA]; exact t1
  have h31 : S.polynomial_rings_lt_lem_158 (s 3) ≤ S.polynomial_rings_lt_lem_158 (s 1) := by rw [t1]; exact le_of_lt matrix_linear_le_lem_2088
  obtain ⟨-, -, h_le_hyp_6660, -, h_le_hyp_2356, -, -⟩ := hN
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have h_le_hyp_10286 : Θ < 1 := h_le_hyp_2356
  have hl := combinatorics_graph_ne_zero_lem_136 D s h_analytic_hyp_18.2.1
  have htA : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s) ^ 4 < Θ ^ 2 := combinatorics_graph_lt_lem_682
    (combinatorics_graph_le_lem_1602 D S.polynomial_rings_lt_lem_158 S.δ0 s Θ h_le_hyp_1842 hsne hl h_deriv_hyp_28 h_eq_hyp_8490 h23 h31 h_analytic_hyp_18.1)
    (combinatorics_graph_lt_lem_252 h_le_hyp_6660 h_le_hyp_10286 core_arithmetic_exists_lem_718)
  have deriv_card_coeff_prop_lem : S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D s 1) ^ 4 < Θ ^ 2 := by
    rcases h_analytic_hyp_18.2.2 with h | h
    · exact combinatorics_graph_lt_lem_600 D S.polynomial_rings_lt_lem_158 s Θ hsne h_deriv_hyp_28 h_eq_hyp_8490 h23 h31 core_arithmetic_exists_lem_718 h_le_hyp_6660 (by rw [← h]; exact IsConvexMeasureExistsPred82.1)
    · exact combinatorics_graph_prop_lem_294 D S.polynomial_rings_lt_lem_158 S.δ0 s Θ h_le_hyp_1842 hsne hl h_deriv_hyp_28 h_eq_hyp_8490 h23 h31 h_analytic_hyp_18.1 h_le_hyp_6660 h_le_hyp_10286 core_arithmetic_exists_lem_718
        (by rw [← h]; exact IsConvexMeasureExistsPred82.1)
  have h_step_hyp_52056 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le h_le_hyp_10286 (by norm_num))))
  have coreArithmeticDef_430 : D (artinGaloisDef_970 D s) / lam D s = IsAbsPropPred2 D s 1 - artinGaloisDef_970 D s - artinGaloisDef_970 D s ^ 2 := by simp only [IsAbsPropPred2]; ring
  have h_step_hyp_24056 : S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D s) / lam D s) ^ 4 < Θ ^ 2 := by
    rw [coreArithmeticDef_430]
    have hsq : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s ^ 2) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' h_step_hyp_52056
    have hle : S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D s 1 - artinGaloisDef_970 D s - artinGaloisDef_970 D s ^ 2) ≤ max (S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D s 1)) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (abs_ne_zero_lem_132 deriv_card_coeff_prop_lem htA)
  have hM : (max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s)) (S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D s) / lam D s))) ^ 4 < Θ ^ 2 :=
    abs_ne_zero_lem_132 htA h_step_hyp_24056
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 s ≠ 0 := by
    rw [← h_deriv_hyp_28]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc : S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 s 0) ^ 4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e : wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 s 0) ^ 4 := by
      show S.polynomial_rings_lt_lem_158 (s 0 * s 1 * absDef_186 D S.δ0 s (if S.polynomial_rings_lt_lem_158 (s 0) < S.polynomial_rings_lt_lem_158 (s 1) then 1 / 7 else 0) ^ 4) /
        norm_le_lem S.polynomial_rings_lt_lem_158 s ^ 2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, h_deriv_hyp_28, h_eq_hyp_8490, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  have h_ne_zero_hyp_1936 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_hyp_556
  have hlt : S.polynomial_rings_lt_lem_158 2 * max (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s)) (S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D s) / lam D s)) <
      S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 s 0) := by
    apply lt_of_pow_lt_pow_left₀ 4 zero_le
    rw [mul_pow]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hM (zero_lt_iff.2 (pow_ne_zero 4 h_ne_zero_hyp_1936))) hyc
  have matrix_linear_mem_of_ideal_lem_42 := combinatorics_graph_le_lem_1944 S d s (hsne 1) (hsne 3) h_analytic_hyp_18.2.1
  have h_ne_zero_hyp_882 : absDef_186 D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt; exact not_lt_of_ge zero_le hlt
  have hx : s 0 * s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases h_norm_lt_hyp_44 : absDef_186 D (S.δ d) s 0 - absDef_186 D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 h_norm_lt_hyp_44]
  · exact combinatorics_graph_eq_lem_6046 S d (s 0 * s 1) (absDef_186 D (S.δ d) s 0) (absDef_186 D S.δ0 s 0) hx h_ne_zero_hyp_882
      (combinatorics_graph_lt_lem_342 ((Valuation.ne_zero_iff _).2 h_norm_lt_hyp_44) ((Valuation.ne_zero_iff _).2 h_ne_zero_hyp_882)
        (by rw [S.prop_fld_810, S.prop_fld_810]) (lt_of_le_of_lt matrix_linear_mem_of_ideal_lem_42 hlt))

theorem combinatorics_graph_lt_lem_588 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    core_arithmetic_eq_lem_22340 w b 2 = (if w (b 3) < w (b 2) then b 3 else b 2) ∧
      core_arithmetic_eq_lem_22340 w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold core_arithmetic_eq_lem_22340; split_ifs <;> simp [Equiv.swap_apply_def]

theorem combinatorics_graph_lt_lem_138 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, b i ≠ 0) (d : S.Dir)
    (h0 : core_arithmetic_eq_lem_22340 (S.w d) b 0 = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) (h1 : core_arithmetic_eq_lem_22340 (S.w d) b 1 = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1)
    (hs : core_arithmetic_eq_lem_22340 (S.w d) b ≠ core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) :
    S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 2) = S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) ∧
      S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) < S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 2) ∧
      core_arithmetic_eq_lem_22340 (S.w d) b = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)) := by
  have hlt : ∀ {i j : Fin 4}, S.polynomial_rings_lt_lem_158 (b i) < S.polynomial_rings_lt_lem_158 (b j) → S.w d (b i) < S.w d (b j) := by
    intro i j h
    apply abs_eq_zero_lem_464 ((Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem j))
    rw [S.size, S.size]
    exact combinatorics_graph_lt_lem_342 ((Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem i)) ((Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem j))
      (by rw [S.prop_fld_810, S.prop_fld_810]) h
  obtain ⟨d2, d3⟩ := combinatorics_graph_lt_lem_588 (S.w d) b
  obtain ⟨c2, matrix_linear_eq_lem_12938⟩ := combinatorics_graph_lt_lem_588 S.polynomial_rings_lt_lem_158 b
  have key : ¬ S.polynomial_rings_lt_lem_158 (b 3) < S.polynomial_rings_lt_lem_158 (b 2) ∧ S.w d (b 3) < S.w d (b 2) := by
    by_contra hc
    apply hs
    have h_sum_mem_hyp_66 : core_arithmetic_eq_lem_22340 (S.w d) b 2 = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 2 ∧ core_arithmetic_eq_lem_22340 (S.w d) b 3 = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3 := by
      rw [d2, d3, c2, matrix_linear_eq_lem_12938]
      by_cases hc0 : S.polynomial_rings_lt_lem_158 (b 3) < S.polynomial_rings_lt_lem_158 (b 2)
      · simp [hc0, hlt hc0]
      · have hcd : ¬ S.w d (b 3) < S.w d (b 2) := fun h => hc ⟨hc0, h⟩
        simp [hc0, hcd]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h_sum_mem_hyp_66.1
    · exact h_sum_mem_hyp_66.2
  obtain ⟨hc0, hcd⟩ := key
  have h_exists_hyp_8 : S.polynomial_rings_lt_lem_158 (b 2) = S.polynomial_rings_lt_lem_158 (b 3) := by
    rcases lt_or_eq_of_le (not_lt.1 hc0) with h | h
    · exact absurd (hlt h) (not_lt.2 (le_of_lt hcd))
    · exact h
  rw [c2, matrix_linear_eq_lem_12938]
  simp only [hc0, ite_false]
  refine ⟨h_exists_hyp_8, hcd, ?_⟩
  funext i
  fin_cases i
  · simpa [Equiv.swap_apply_def] using h0
  · simpa [Equiv.swap_apply_def] using h1
  · simp [d2, matrix_linear_eq_lem_12938, hc0, hcd]
  · simp [d3, c2, hc0, hcd]

theorem combinatorics_graph_prop_lem_822 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ} (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hY : IsWittSubspaceLePred160 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (hmax : wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u)
    (h3 : ¬ S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u) :
    MatrixLinearNs2836 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) Θ ∧ lam D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) ≠ 0 ∧
      (submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) ∨ submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b))) ∧
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) ^ 4 < Θ ^ 2 ∧
      S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) / lam D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) ^ 4 < Θ ^ 2 ∧
      S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) 0) ^ 4 := by
  have hsum : ∑ i, u i = 0 := hu.eq
  have hsne : ∀ i, core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b i ≠ 0 := combinatorics_graph_ne_zero_lem_268 S.polynomial_rings_lt_lem_158 u b hu.ne hb
  have h_le_hyp_1842 : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 + core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 + core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 2 + core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3 = 0 := by
    have := sum_eq_zero_lem_146 S.polynomial_rings_lt_lem_158 u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, matrix_linear_le_lem_2088⟩ := combinatorics_graph_lt_of_sum_lem S.polynomial_rings_lt_lem_158 u b hsum hb h3
  have hc0 : ¬ S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) := by rw [t0, t1]; exact lt_irrefl _
  have hA : norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) = norm_le_lem S.polynomial_rings_lt_lem_158 u := combinatorics_graph_eq_lem_3200 S.polynomial_rings_lt_lem_158 u b hb
  obtain ⟨-, h23⟩ := combinatorics_graph_le_lem_2894 S.polynomial_rings_lt_lem_158 b
  have h_step_hyp_24928 : u ∈ [u, core_arithmetic_prop_lem_170 u] := by simp
  have h_analytic_hyp_18 : MatrixLinearNs2836 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) Θ ∧ lam D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) ≠ 0 ∧
      (submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) ∨
        submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b))) := by
    obtain ⟨h_le_hyp_4022, -, -, -, -, ⟨val_fld_4140, -, h_le_hyp_1782, h_step_hyp_49376⟩, -⟩ := hN
    have h_ne_zero_hyp_608 : lam D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at val_fld_4140; exact h_le_hyp_4022 val_fld_4140.symm
    have h_step_hyp_57242 : submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u) ∨
        submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 u)) := by
      unfold submoduleDef_176; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨h_step_hyp_49376, h_ne_zero_hyp_608, h_step_hyp_57242⟩
    · rw [List.mem_singleton.1 h, combinatorics_graph_eq_lem_4976, combinatorics_graph_ne_zero_lem_46,
        combinatorics_graph_eq_lem_2278 D _ (combinatorics_graph_ne_zero_lem_268 S.polynomial_rings_lt_lem_158 u u hu.ne h_step_hyp_24928 1)
          (combinatorics_graph_ne_zero_lem_268 S.polynomial_rings_lt_lem_158 u u hu.ne h_step_hyp_24928 3)]
      exact ⟨h_le_hyp_1782, neg_ne_zero.2 h_ne_zero_hyp_608, h_step_hyp_57242.symm⟩
  refine ⟨h_analytic_hyp_18.1, h_analytic_hyp_18.2.1, h_analytic_hyp_18.2.2, ?_⟩
  set s := core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b with artin_galois_eq_lem_3870
  have h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 (s 0) = norm_le_lem S.polynomial_rings_lt_lem_158 s := by rw [hA]; exact t0
  have h_eq_hyp_8490 : S.polynomial_rings_lt_lem_158 (s 1) = norm_le_lem S.polynomial_rings_lt_lem_158 s := by rw [hA]; exact t1
  have h31 : S.polynomial_rings_lt_lem_158 (s 3) ≤ S.polynomial_rings_lt_lem_158 (s 1) := by rw [t1]; exact le_of_lt matrix_linear_le_lem_2088
  obtain ⟨-, -, h_le_hyp_6660, -, h_le_hyp_2356, -, -⟩ := hN
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have h_le_hyp_10286 : Θ < 1 := h_le_hyp_2356
  have hl := combinatorics_graph_ne_zero_lem_136 D s h_analytic_hyp_18.2.1
  have htA : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s) ^ 4 < Θ ^ 2 := combinatorics_graph_lt_lem_682
    (combinatorics_graph_le_lem_1602 D S.polynomial_rings_lt_lem_158 S.δ0 s Θ h_le_hyp_1842 hsne hl h_deriv_hyp_28 h_eq_hyp_8490 h23 h31 h_analytic_hyp_18.1)
    (combinatorics_graph_lt_lem_252 h_le_hyp_6660 h_le_hyp_10286 core_arithmetic_exists_lem_718)
  have deriv_card_coeff_prop_lem : S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D s 1) ^ 4 < Θ ^ 2 := by
    rcases h_analytic_hyp_18.2.2 with h | h
    · exact combinatorics_graph_lt_lem_600 D S.polynomial_rings_lt_lem_158 s Θ hsne h_deriv_hyp_28 h_eq_hyp_8490 h23 h31 core_arithmetic_exists_lem_718 h_le_hyp_6660 (by rw [← h]; exact IsConvexMeasureExistsPred82.1)
    · exact combinatorics_graph_prop_lem_294 D S.polynomial_rings_lt_lem_158 S.δ0 s Θ h_le_hyp_1842 hsne hl h_deriv_hyp_28 h_eq_hyp_8490 h23 h31 h_analytic_hyp_18.1 h_le_hyp_6660 h_le_hyp_10286 core_arithmetic_exists_lem_718
        (by rw [← h]; exact IsConvexMeasureExistsPred82.1)
  have h_step_hyp_52056 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le h_le_hyp_10286 (by norm_num))))
  have coreArithmeticDef_430 : D (artinGaloisDef_970 D s) / lam D s = IsAbsPropPred2 D s 1 - artinGaloisDef_970 D s - artinGaloisDef_970 D s ^ 2 := by simp only [IsAbsPropPred2]; ring
  have h_step_hyp_24056 : S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D s) / lam D s) ^ 4 < Θ ^ 2 := by
    rw [coreArithmeticDef_430]
    have hsq : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s ^ 2) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' h_step_hyp_52056
    have hle : S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D s 1 - artinGaloisDef_970 D s - artinGaloisDef_970 D s ^ 2) ≤ max (S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D s 1)) (S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (abs_ne_zero_lem_132 deriv_card_coeff_prop_lem htA)
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 s ≠ 0 := by
    rw [← h_deriv_hyp_28]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc : S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 s 0) ^ 4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e : wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 s 0) ^ 4 := by
      show S.polynomial_rings_lt_lem_158 (s 0 * s 1 * absDef_186 D S.δ0 s (if S.polynomial_rings_lt_lem_158 (s 0) < S.polynomial_rings_lt_lem_158 (s 1) then 1 / 7 else 0) ^ 4) /
        norm_le_lem S.polynomial_rings_lt_lem_158 s ^ 2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, h_deriv_hyp_28, h_eq_hyp_8490, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  exact ⟨htA, h_step_hyp_24056, hyc⟩

namespace CombinatoricsGraphNs700

theorem combinatorics_graph_le_lem_114 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (coeff_ne_zero_of_val_lem : ∀ i, s i ≠ 0)
    (h1 : w (s 1) = norm_le_lem w s) (h23 : w (s 2) = w (s 3)) (matrix_linear_le_lem_250 : w (s 2 + s 3) = w (s 3))
    (hH : MatrixLinearNs2836 D w δ (core_arithmetic_prop_lem_170 s) Θ) (h_le_hyp_10286 : Θ < 1) (h2 : w 2 < 1) :
    w (s 3 / s 1) = Θ ∧ w (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) < 1 ∧ w (mvpolyPolyDef_1070 D δ (core_arithmetic_prop_lem_170 s)) ≤ 1 := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem i)
  obtain ⟨-, -, hT, matrix_eq_zero_lem_168, hE⟩ := hH (by rw [combinatorics_graph_eq_lem_4766]; exact h1)
  have hc : ¬ w (core_arithmetic_prop_lem_170 s 0 + core_arithmetic_prop_lem_170 s 1) < w (core_arithmetic_prop_lem_170 s 1) := by
    change ¬ w (s 2 + s 3) < w (s 3)
    rw [matrix_linear_le_lem_250]; exact lt_irrefl _
  rw [if_neg hc] at hE
  change w (s 3 / s 1) = Θ at hE
  have hT' : w (s 2 / s 3) * w (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  have hJ' : w ((s 2 / s 3) ^ 2 * mvpolyPolyDef_1070 D δ (core_arithmetic_prop_lem_170 s) ^ 14) ≤ max (w 2 ^ 7) (w (s 2 / s 3) ^ 2) :=
    matrix_eq_zero_lem_168
  clear hT matrix_eq_zero_lem_168
  have hR : w (s 2 / s 3) = 1 := by rw [map_div₀, h23, div_self (hw 3)]
  have h_le_hyp_6660 : Θ ≠ 0 := by
    rw [← hE, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have h_eq_hyp_3496 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le' h2 (by norm_num)
  refine ⟨hE, ?_, ?_⟩
  · rw [hR, one_mul, hE] at hT'
    have e : w 2 ^ 7 * Θ ^ 4 / Θ ^ 3 = w 2 ^ 7 * Θ := by
      rw [mul_div_assoc, pow_succ Θ 3, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_le_hyp_6660)]
    rw [e] at hT'
    have hm : max (w 2 ^ 7 * Θ) (Θ ^ 7) < 1 := by
      refine max_lt ?_ (pow_lt_one₀ zero_le' h_le_hyp_10286 (by norm_num))
      calc w 2 ^ 7 * Θ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl h_le_hyp_10286.le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := h_eq_hyp_3496
    by_contra h
    push_neg at h
    exact absurd (lt_of_le_of_lt hT' hm) (not_lt.2 (one_le_pow₀ h))
  · rw [map_mul, map_pow, map_pow, hR, one_pow, one_mul, max_eq_right h_eq_hyp_3496.le] at hJ'
    by_contra h
    push_neg at h
    exact absurd hJ' (not_le.2 (one_lt_pow₀ h (by norm_num)))

theorem combinatorics_graph_eq_lem_3056 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (h_exists_hyp_8 : S.polynomial_rings_lt_lem_158 g = S.polynomial_rings_lt_lem_158 h) (hlt : S.w d h < S.w d g) : S.polynomial_rings_lt_lem_158 (g + h) = S.polynomial_rings_lt_lem_158 h := by
  by_contra coeff_ne_zero_of_val_lem
  have hle : S.polynomial_rings_lt_lem_158 (g + h) ≤ S.polynomial_rings_lt_lem_158 h := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq h_exists_hyp_8) le_rfl)
  have h_eq_hyp_2556 : S.polynomial_rings_lt_lem_158 (g + h) < S.polynomial_rings_lt_lem_158 (-h) := by
    rw [Valuation.map_neg]; exact lt_of_le_of_ne hle coeff_ne_zero_of_val_lem
  have he : g = -h + (g + h) := by ring
  by_cases hz : g + h = 0
  · have hg' : g = -h := by linear_combination hz
    rw [hg', Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt
  · rw [he, mvpoly_poly_eq_lem_2480 S d (neg_ne_zero.2 hh)
      (combinatorics_graph_lt_lem_342 ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hh)) (by rw [S.prop_fld_810, S.prop_fld_810]) h_eq_hyp_2556), Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt

theorem combinatorics_graph_le_lem_3174 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (coeff_ne_zero_of_val_lem : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (matrix_linear_le_lem_662 : w (s 0) = w (s 1)) (h23 : w (s 2) = w (s 3)) (hx : w (s 3 / s 1) = Θ)
    (h2 : w 2 < 1)
    (hz : polynomialRingsDef_754 D w s ≤ w 2 ^ 4 * Θ ^ 2 ∨ polynomialRingsDef_754 D w (core_arithmetic_prop_lem_170 s) ≤ w 2 ^ 4 * Θ ^ 2) :
    w (IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) 1) ≤ 1 := by
  have hs0 := coeff_ne_zero_of_val_lem 0
  have hs1 := coeff_ne_zero_of_val_lem 1
  have det_eq_lem_132 := coeff_ne_zero_of_val_lem 2
  have h_le_hyp_13608 := coeff_ne_zero_of_val_lem 3
  have h_ne_zero_hyp_608 : lam D s ≠ 0 := by
    intro h_deriv_hyp_28
    apply hl
    have : D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := h_deriv_hyp_28
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 h_le_hyp_13608)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero h_le_hyp_13608))
    · simpa [smul_eq_mul] using h''
  have hwr := combinatorics_graph_eq_lem_154 D s hs coeff_ne_zero_of_val_lem hl
  rw [combinatorics_graph_eq_lem_2278 D s hs1 h_le_hyp_13608] at hwr
  have hk : s 0 * IsAbsPropPred2 D s 1 + s 2 * IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) 1 = 0 := by
    have core_arithmetic_exists_lem_758 : (s 1 * s 3 * lam D s ^ 3) * (s 0 * IsAbsPropPred2 D s 1 + s 2 * IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 core_arithmetic_exists_lem_758 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 h_le_hyp_13608) (pow_ne_zero _ h_ne_zero_hyp_608))
    · exact h
  set e := IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) 1 with he
  have hzs : IsAbsPropPred2 D s 1 = -(s 2 * e) / s 0 := by
    field_simp; linear_combination hk
  have hc : ¬ w (s 0) < w (s 1) := by rw [matrix_linear_le_lem_662]; exact lt_irrefl _
  have hca : ¬ w (core_arithmetic_prop_lem_170 s 0) < w (core_arithmetic_prop_lem_170 s 1) := by
    show ¬ w (s 2) < w (s 3); rw [h23]; exact lt_irrefl _
  have hA : polynomialRingsDef_754 D w (core_arithmetic_prop_lem_170 s) = w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) := by
    unfold polynomialRingsDef_754; simp only [hca, ite_false]; rfl
  have hS : polynomialRingsDef_754 D w s = w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) := by
    unfold polynomialRingsDef_754; simp only [hc, ite_false]; rw [hzs]; congr 1; field_simp
  have hE : s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3 =
      s 2 / s 3 * (s 3 / s 1) ^ 2 * (s 1 / s 0) ^ 3 * e ^ 4 := by
    field_simp
  have h_step_hyp_48100 : w (s 1 / s 0) = 1 := by
    rw [map_div₀, matrix_linear_le_lem_662, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have h32 : w (s 2 / s 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff _).2 h_le_hyp_13608)]
  have core_arithmetic_eq_lem_15176 : w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) = Θ ^ 2 * w e ^ 4 := by
    rw [hE, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hx, h_step_hyp_48100, h32, one_pow,
      one_mul, mul_one]
  have hΘ : Θ ≠ 0 := by rw [← hx]; exact (Valuation.ne_zero_iff _).2 (div_ne_zero h_le_hyp_13608 hs1)
  have hb : Θ ^ 2 * w e ^ 4 ≤ Θ ^ 2 * w 2 ^ 4 := by
    rw [mul_comm (Θ ^ 2) (w 2 ^ 4), ← core_arithmetic_eq_lem_15176]
    rcases hz with h | h
    · rwa [hS] at h
    · rwa [hA] at h
  have h4 : w e ^ 4 ≤ w 2 ^ 4 := by
    have := mul_le_mul_left hb (Θ ^ 2)⁻¹
    rwa [mul_comm (Θ ^ 2) (w e ^ 4), mul_comm (Θ ^ 2) (w 2 ^ 4), mul_assoc, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hΘ), mul_one, mul_one] at this
  have h1 : w e ≤ w 2 := le_of_pow_le_pow_left₀ (by norm_num) zero_le h4
  exact h1.trans h2.le

theorem combinatorics_graph_le_lem_1978 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u b : Fin 4 → F) (Θ : Γ) (hb : b ∈ [u, core_arithmetic_prop_lem_170 u])
    (coeff_ne_zero_of_val_lem : ∀ i, core_arithmetic_eq_lem_22340 w b i ≠ 0) (hmax : wittSubspaceDef_750 D w δ b = polynomialRingsDef_766 D w δ u)
    (matrix_linear_le_lem_662 : w (core_arithmetic_eq_lem_22340 w b 0) = w (core_arithmetic_eq_lem_22340 w b 1)) (h23 : w (core_arithmetic_eq_lem_22340 w b 2) = w (core_arithmetic_eq_lem_22340 w b 3))
    (hx : w (core_arithmetic_eq_lem_22340 w b 3 / core_arithmetic_eq_lem_22340 w b 1) = Θ) :
    Θ ^ 2 * w (absDef_186 D δ (core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w b)) 0) ^ 4 ≤ w (absDef_186 D δ (core_arithmetic_eq_lem_22340 w b) 0) ^ 4 := by
  have hab : wittSubspaceDef_750 D w δ (core_arithmetic_prop_lem_170 b) ≤ wittSubspaceDef_750 D w δ b := by
    rw [hmax]
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_right _ _
    · rw [List.mem_singleton.1 h, combinatorics_graph_ne_zero_lem_46]; exact le_max_left _ _
  set s := core_arithmetic_eq_lem_22340 w b with hs
  have hc0 : ¬ w (s 0) < w (s 1) := by rw [matrix_linear_le_lem_662]; exact lt_irrefl _
  have norm_le_lem_26 : ¬ w (s 2) < w (s 3) := by rw [h23]; exact lt_irrefl _
  have e1 : wittSubspaceDef_750 D w δ b = w (s 0 * s 1 * absDef_186 D δ s 0 ^ 4) / norm_le_lem w s ^ 2 := by
    show w (s 0 * s 1 * absDef_186 D δ s (if w (s 0) < w (s 1) then 1 / 7 else 0) ^ 4) / norm_le_lem w s ^ 2 = _
    simp only [hc0, ite_false]
  have e2 : wittSubspaceDef_750 D w δ (core_arithmetic_prop_lem_170 b) = w (s 2 * s 3 * absDef_186 D δ (core_arithmetic_prop_lem_170 s) 0 ^ 4) / norm_le_lem w s ^ 2 := by
    show IsWittSubspaceLtPred50 D w δ (core_arithmetic_eq_lem_22340 w (core_arithmetic_prop_lem_170 b)) = _
    rw [combinatorics_graph_eq_lem_4976, ← hs, ← combinatorics_graph_eq_lem_4766 w s]
    show w (s 2 * s 3 * absDef_186 D δ (core_arithmetic_prop_lem_170 s) (if w (s 2) < w (s 3) then 1 / 7 else 0) ^ 4) /
      norm_le_lem w (core_arithmetic_prop_lem_170 s) ^ 2 = _
    simp only [norm_le_lem_26, ite_false]
  have hnA : norm_le_lem w s ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have h := combinatorics_graph_le_lem_494 w s 0
    rw [h0] at h
    exact (Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 0) (le_antisymm h zero_le)
  rw [e1, e2] at hab
  have hab' : w (s 2 * s 3 * absDef_186 D δ (core_arithmetic_prop_lem_170 s) 0 ^ 4) ≤ w (s 0 * s 1 * absDef_186 D δ s 0 ^ 4) := by
    have := mul_le_mul_left hab (norm_le_lem w s ^ 2)
    rwa [div_mul_cancel₀ _ hnA, div_mul_cancel₀ _ hnA] at this
  have h3 : w (s 3) = Θ * w (s 1) := by
    rw [← hx, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 1))]
  have h_ne_zero_hyp_1472 : w (s 0) * w (s 1) ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 0)) ((Valuation.ne_zero_iff _).2 (coeff_ne_zero_of_val_lem 1))
  simp only [map_mul, map_pow] at hab'
  rw [h23, h3, ← matrix_linear_le_lem_662] at hab'
  have key : (w (s 0) * w (s 0)) * (Θ ^ 2 * w (absDef_186 D δ (core_arithmetic_prop_lem_170 s) 0) ^ 4) ≤
      (w (s 0) * w (s 0)) * w (absDef_186 D δ s 0) ^ 4 := by
    calc (w (s 0) * w (s 0)) * (Θ ^ 2 * w (absDef_186 D δ (core_arithmetic_prop_lem_170 s) 0) ^ 4)
        = Θ * w (s 0) * (Θ * w (s 0)) * w (absDef_186 D δ (core_arithmetic_prop_lem_170 s) 0) ^ 4 := by
          rw [pow_two]; ac_rfl
      _ ≤ w (s 0) * w (s 0) * w (absDef_186 D δ s 0) ^ 4 := hab'
  rw [matrix_linear_le_lem_662] at h_ne_zero_hyp_1472 key
  have := mul_le_mul_right key (w (s 1) * w (s 1))⁻¹
  rwa [inv_mul_cancel_left₀ h_ne_zero_hyp_1472, inv_mul_cancel_left₀ h_ne_zero_hyp_1472] at this

theorem combinatorics_graph_eq_lem_1048 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, s i ≠ 0) (hl : lam D s ≠ 0)
    (k : F) (hk : k * (1 + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) = 1) :
    lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = lam D s * (1 + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) ∧
    artinGaloisDef_970 D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = k * artinGaloisDef_970 D s ∧
    D (artinGaloisDef_970 D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)))) / lam D (s ∘ (Equiv.swap (2 : Fin 4) 3
        : Perm (Fin 4))) =
      k ^ 2 * (D (artinGaloisDef_970 D s) / lam D s) - k ^ 3 * artinGaloisDef_970 D s * (D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) / lam D s) := by
  have e0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have e1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  have matrix_linear_eq_lem_9940 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
  have hom : ∀ a b : F, a ≠ 0 → b ≠ 0 → artinGaloisDef_26 D (a / b) = D a / a - D b / b := by
    intro a b ha hb
    unfold artinGaloisDef_26
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  have hL : lam D s = D (s 1) / s 1 - D (s 3) / s 3 := hom _ _ h1 h3
  have hL' : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
      D (s 1) / s 1 - D (s 2) / s 2 := by
    unfold lam
    simp only [Function.comp_apply, e1, matrix_linear_eq_lem_9940]
    exact hom _ _ h1 h2
  have h_le_hyp_5712 : lam D (core_arithmetic_prop_lem_170 s) = -lam D s := by
    unfold lam
    show artinGaloisDef_26 D (s 3 / s 1) = -artinGaloisDef_26 D (s 1 / s 3)
    rw [hom _ _ h3 h1, hom _ _ h1 h3]
    ring
  have hT : artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s) * lam D s = -(D (s 2) / s 2 - D (s 3) / s 3) := by
    unfold artinGaloisDef_970
    rw [h_le_hyp_5712]
    show artinGaloisDef_26 D (s 2 / s 3) / -lam D s * lam D s = _
    rw [hom _ _ h2 h3]
    field_simp
  have h_norm_lt_hyp_6 : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
      lam D s * (1 + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) := by
    rw [mul_add, mul_one, mul_comm (lam D s), hT, hL', hL]
    ring
  have hu : 1 + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact zero_ne_one hk
  have h_step_hyp_40180 : k = (1 + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s))⁻¹ := eq_inv_of_mul_eq_one_left hk
  have h_step_hyp_22192 : artinGaloisDef_970 D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = k * artinGaloisDef_970 D s := by
    have : artinGaloisDef_970 D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
        artinGaloisDef_26 D (s 0 / s 1) / lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) := by
      unfold artinGaloisDef_970
      simp only [Function.comp_apply, e0, e1]
    rw [this, h_norm_lt_hyp_6, h_step_hyp_40180]
    unfold artinGaloisDef_970
    field_simp
  have h_eq_hyp_7178 : D k = -(k ^ 2 * D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s))) := by
    have h := congrArg D hk
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul, smul_eq_mul] at h
    have : D k = -(k * D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s))) * k := by
      calc D k = D k * (k * (1 + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s))) := by rw [hk, mul_one]
        _ = -(k * D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s))) * k := by linear_combination k * h
    rw [this]
    ring
  refine ⟨h_norm_lt_hyp_6, h_step_hyp_22192, ?_⟩
  rw [h_step_hyp_22192, h_norm_lt_hyp_6, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_eq_hyp_7178]
  set T := artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)
  have hk' : k * (1 + T) = 1 := hk
  field_simp
  linear_combination (D (artinGaloisDef_970 D s) * k ^ 2 - k ^ 3 * artinGaloisDef_970 D s * D T - k * (1 + k) * D (artinGaloisDef_970 D s) +
    k ^ 2 * (1 + k) * artinGaloisDef_970 D s * D T) * hk'

theorem combinatorics_graph_eq_lem_4748 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, s i ≠ 0) : lam D (core_arithmetic_prop_lem_170 s) = -lam D s := by
  have h1 := coeff_ne_zero_of_val_lem 1
  have h3 := coeff_ne_zero_of_val_lem 3
  show D (s 3 / s 1) / (s 3 / s 1) = -(D (s 1 / s 3) / (s 1 / s 3))
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_eq_lem_5648 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (s : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, s i ≠ 0) (hl : lam D s ≠ 0) (h2 : (2 : F) ≠ 0)
    (k : F) (hk : k * (1 + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) = 1) :
    absDef_186 D δ (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 =
      k * absDef_186 D δ s 0 - k ^ 2 * artinGaloisDef_970 D s * absDef_186 D δ (core_arithmetic_prop_lem_170 s) 0 +
      k ^ 2 * (2 * mvpolyPolyDef_1070 D δ (core_arithmetic_prop_lem_170 s)) *
        (D (artinGaloisDef_970 D s) / lam D s - k * artinGaloisDef_970 D s * (D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) / lam D s)) +
      (artinGaloisDef_970 D s * (δ k + k ^ 2 * δ (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s))) +
        (δ (k * artinGaloisDef_970 D s) - k * δ (artinGaloisDef_970 D s) - artinGaloisDef_970 D s * δ k) -
        (δ (s 1 / s 2) / (s 1 / s 2) - δ (s 1 / s 3) / (s 1 / s 3) + δ (s 2 / s 3) / (s 2 / s 3)) *
          (k ^ 2 * (D (artinGaloisDef_970 D s) / lam D s) - k ^ 3 * artinGaloisDef_970 D s * (D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) / lam D s)) +
        (δ (s 3 / s 1) / (s 3 / s 1) + δ (s 1 / s 3) / (s 1 / s 3)) *
          (k ^ 2 * artinGaloisDef_970 D s * (D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) / lam D s) + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s) *
            (k ^ 2 * (D (artinGaloisDef_970 D s) / lam D s) - k ^ 3 * artinGaloisDef_970 D s * (D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) / lam D s))))
                := by
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2' := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  obtain ⟨-, h_step_hyp_22192, hP⟩ := combinatorics_graph_eq_lem_1048 D s coeff_ne_zero_of_val_lem hl k hk
  have e1 : (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 1 = s 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have matrix_linear_eq_lem_9940 : (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 3 = s 2 := by
    simp [Equiv.swap_apply_right]
  have h_le_hyp_5712 : lam D (core_arithmetic_prop_lem_170 s) = -lam D s := combinatorics_graph_eq_lem_4748 D s coeff_ne_zero_of_val_lem
  have h_step_hyp_21364 : lam D (core_arithmetic_prop_lem_170 s) ≠ 0 := by rw [h_le_hyp_5712]; exact neg_ne_zero.2 hl
  have hh : D (s 3 / s 1) = s 3 / s 1 * lam D (core_arithmetic_prop_lem_170 s) := by
    rw [show lam D (core_arithmetic_prop_lem_170 s) = D (s 3 / s 1) / (s 3 / s 1) from rfl]
    field_simp
  have hT : D (s 2 / s 3) = s 2 / s 3 * (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s) * lam D (core_arithmetic_prop_lem_170 s)) := by
    rw [show artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s) = D (s 2 / s 3) / (s 2 / s 3) / lam D (core_arithmetic_prop_lem_170 s) from rfl]
    field_simp
  have hj : 2 * mvpolyPolyDef_1070 D δ (core_arithmetic_prop_lem_170 s) = δ (s 2 / s 3) / (s 2 / s 3) -
      δ (s 3 / s 1) / (s 3 / s 1) * artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s) := by
    rw [show mvpolyPolyDef_1070 D δ (core_arithmetic_prop_lem_170 s) = (δ (s 2 / s 3) * D (s 3 / s 1) - δ (s 3 / s 1) * D (s 2 / s 3)) /
      (s 2 / s 3 * (s 3 / s 1)) / 2 / lam D (core_arithmetic_prop_lem_170 s) from rfl, hT, hh]
    field_simp
  have artin_galois_eq_lem_3756 : absDef_186 D δ (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 =
      δ (k * artinGaloisDef_970 D s) - δ (s 1 / s 2) / (s 1 / s 2) *
        (k ^ 2 * (D (artinGaloisDef_970 D s) / lam D s) - k ^ 3 * artinGaloisDef_970 D s * (D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) / lam D s)) := by
    simp only [absDef_186, zero_mul, add_zero]
    rw [mul_div_assoc, hP, h_step_hyp_22192, e1, matrix_linear_eq_lem_9940]
  have hya : absDef_186 D δ (core_arithmetic_prop_lem_170 s) 0 = δ (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) -
      δ (s 3 / s 1) / (s 3 / s 1) * D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) / lam D (core_arithmetic_prop_lem_170 s) := by
    simp only [absDef_186, zero_mul, add_zero]
    rfl
  have core_arithmetic_eq_lem_9086 : absDef_186 D δ s 0 = δ (artinGaloisDef_970 D s) -
      δ (s 1 / s 3) / (s 1 / s 3) * D (artinGaloisDef_970 D s) / lam D s := by
    simp only [absDef_186, zero_mul, add_zero]
  rw [artin_galois_eq_lem_3756, hya, hj, core_arithmetic_eq_lem_9086, h_le_hyp_5712]
  linear_combination (-(δ (s 1 / s 3) / (s 1 / s 3)) *
    (k * (D (artinGaloisDef_970 D s) / lam D s) - k ^ 2 * artinGaloisDef_970 D s * (D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) / lam D s))) * hk

theorem combinatorics_graph_le_lem_2076 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ)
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

theorem combinatorics_graph_le_lem_2198 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ)
    {T k : F} (hT : w T < 1) (hk : k * (1 + T) = 1) : w (δ k + k ^ 2 * δ T) ≤ w 2 := by
  have h_step_hyp_60864 : w ((2 : ℕ) : F) = w 2 := by norm_num
  have h_ideal_le_hyp_20 : w (1 + T) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have hwk : w k = 1 := by
    have := congrArg w hk
    rwa [Valuation.map_mul, h_ideal_le_hyp_20, mul_one, Valuation.map_one] at this
  have val_fld_2826 : w (δ 1 - k * δ (1 + T) - (1 + T) * δ k) ≤ w 2 := by
    have := hδ.mul k (1 + T)
    rwa [hk, hwk, h_ideal_le_hyp_20, mul_one, mul_one, h_step_hyp_60864] at this
  have val_fld_1674 : w (δ (1 + T) - δ 1 - δ T) ≤ w 2 := by
    have := hδ.add 1 T
    rwa [Valuation.map_one, max_eq_left hT.le, mul_one, h_step_hyp_60864] at this
  have core_arithmetic_eq_lem_3242 : w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    rw [mul_one, Valuation.map_one, mul_one, mul_one, one_mul, h_step_hyp_60864] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have key : δ k + k ^ 2 * δ T = k * δ 1 - k ^ 2 * δ 1 - k ^ 2 * (δ (1 + T) - δ 1 - δ T) -
      k * (δ 1 - k * δ (1 + T) - (1 + T) * δ k) := by
    linear_combination (-δ k) * hk
  rw [key]
  have core_arithmetic_eq_lem_1694 : w (k ^ 2) = 1 := by rw [Valuation.map_pow, hwk, one_pow]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
  · rw [Valuation.map_mul, hwk, one_mul]; exact core_arithmetic_eq_lem_3242
  · rw [Valuation.map_mul, core_arithmetic_eq_lem_1694, one_mul]; exact core_arithmetic_eq_lem_3242
  · rw [Valuation.map_mul, core_arithmetic_eq_lem_1694, one_mul]; exact val_fld_1674
  · rw [Valuation.map_mul, hwk, one_mul]; exact val_fld_2826

theorem combinatorics_graph_lt_lem_422 {a b c e Θ : Γ} (ha : a ^ 4 < Θ ^ 2) (hb : b ^ 4 < Θ ^ 2)
    (he : e ≠ 0) (hc : e ^ 4 * Θ ^ 2 ≤ c ^ 4) : e * max a b < c := by
  apply lt_of_pow_lt_pow_left₀ 4 zero_le
  rw [mul_pow]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (abs_ne_zero_lem_132 ha hb)
    (zero_lt_iff.2 (pow_ne_zero 4 he))) hc

theorem combinatorics_graph_prop_lem_1598 {F : Type} [Field F] (w : Valuation F Γ)
    (Y Y' h_step_hyp_15448 k t T abelianHeightsDef_204 J MatrixLinearNs1438 q CoreArithmeticNs3744 E2 PolynomialRingsNs606 CoreArithmeticNs2568 : F) (Θ : Γ) (h_le_hyp_11598 : w 2 ≠ 0)
    (hT : w T < 1) (hk : k * (1 + T) = 1) (matrix_eq_zero_lem_168 : w J ≤ 1) (hq : w q ≤ 1)
    (ht : w t ^ 4 < Θ ^ 2) (hQ : w MatrixLinearNs1438 ^ 4 < Θ ^ 2)
    (hY : w 2 ^ 4 * Θ ^ 2 ≤ w Y ^ 4) (h_step_hyp_52078 : Θ ^ 2 * w abelianHeightsDef_204 ^ 4 ≤ w Y ^ 4)
    (val_fld_2826 : w CoreArithmeticNs3744 ≤ w 2) (val_fld_1674 : w E2 ≤ w 2 * (w k * w t)) (val_fld_2138 : w PolynomialRingsNs606 ≤ w 2)
    (val_fld_2596 : w CoreArithmeticNs2568 ≤ w 2)
    (matrix_linear_mem_of_ideal_lem_42 : w (Y' - h_step_hyp_15448) ≤ w 2 * max (w (k * t)) (w (k ^ 2 * MatrixLinearNs1438 - k ^ 3 * t * q)))
    (hF : h_step_hyp_15448 = k * Y - k ^ 2 * t * abelianHeightsDef_204 + k ^ 2 * (2 * J) * (MatrixLinearNs1438 - k * t * q) +
      (t * CoreArithmeticNs3744 + E2 - PolynomialRingsNs606 * (k ^ 2 * MatrixLinearNs1438 - k ^ 3 * t * q) +
        CoreArithmeticNs2568 * (k ^ 2 * t * q + T * (k ^ 2 * MatrixLinearNs1438 - k ^ 3 * t * q)))) :
    w (Y' - Y) < w Y := by
  have hB : w 2 * max (w t) (w MatrixLinearNs1438) < w Y := combinatorics_graph_lt_lem_422 ht hQ h_le_hyp_11598 hY
  have h_mem_hyp_2608 : w Y ≠ 0 := by
    intro h; rw [h] at hB; exact not_lt_of_ge zero_le hB
  have hwk : w k = 1 := by
    have h := congrArg w hk
    rwa [map_mul, Valuation.map_one_add_of_lt w hT, mul_one, map_one] at h
  have h_le_hyp_4090 : w t ≤ max (w t) (w MatrixLinearNs1438) := le_max_left _ _
  have h_le_hyp_2852 : w MatrixLinearNs1438 ≤ max (w t) (w MatrixLinearNs1438) := le_max_right _ _
  have polynomial_rings_le_lem_1402 : w (t * q) ≤ max (w t) (w MatrixLinearNs1438) := by
    rw [map_mul]; exact le_trans (mul_le_of_le_one_right' hq) h_le_hyp_4090
  have hP : w (k ^ 2 * MatrixLinearNs1438 - k ^ 3 * t * q) ≤ max (w t) (w MatrixLinearNs1438) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [map_mul, map_pow, hwk, one_pow, one_mul]; exact h_le_hyp_2852
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact polynomial_rings_le_lem_1402
  have hP2 : w (MatrixLinearNs1438 - k * t * q) ≤ max (w t) (w MatrixLinearNs1438) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le h_le_hyp_2852 ?_)
    rw [mul_assoc, map_mul, hwk, one_mul]; exact polynomial_rings_le_lem_1402
  have hle : ∀ x : F, w x ≤ w 2 * max (w t) (w MatrixLinearNs1438) → w x < w Y :=
    fun x hx => lt_of_le_of_lt hx hB
  have e : Y' - Y = (Y' - h_step_hyp_15448) + ((k - 1) * Y - k ^ 2 * t * abelianHeightsDef_204 +
      k ^ 2 * (2 * J) * (MatrixLinearNs1438 - k * t * q) + (t * CoreArithmeticNs3744 + E2 - PolynomialRingsNs606 * (k ^ 2 * MatrixLinearNs1438 - k ^ 3 * t * q) +
        CoreArithmeticNs2568 * (k ^ 2 * t * q + T * (k ^ 2 * MatrixLinearNs1438 - k ^ 3 * t * q)))) := by
    rw [hF]; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_sub_lt _ ?_ ?_) ?_) (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ ?_ ?_) ?_) ?_))
  · apply hle
    refine le_trans matrix_linear_mem_of_ideal_lem_42 (mul_le_mul' le_rfl (max_le ?_ hP))
    rw [map_mul, hwk, one_mul]; exact h_le_hyp_4090
  · have schemes_curves_mem_lem_272 : k - 1 = -(k * T) := by linear_combination hk
    rw [schemes_curves_mem_lem_272, map_mul, Valuation.map_neg, map_mul, hwk, one_mul]
    exact combinatorics_graph_lt_lem_664 hT h_mem_hyp_2608
  · rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul]
    by_cases hya : w abelianHeightsDef_204 = 0
    · rw [hya, mul_zero]; exact zero_lt_iff.2 h_mem_hyp_2608
    · apply lt_of_pow_lt_pow_left₀ 4 zero_le
      rw [mul_pow]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ht (zero_lt_iff.2 (pow_ne_zero 4 hya))) h_step_hyp_52078
  · apply hle
    have e2 : w (k ^ 2 * (2 * J) * (MatrixLinearNs1438 - k * t * q)) = w 2 * w J * w (MatrixLinearNs1438 - k * t * q) := by
      rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul, map_mul]
    rw [e2]
    calc w 2 * w J * w (MatrixLinearNs1438 - k * t * q) ≤ w 2 * 1 * max (w t) (w MatrixLinearNs1438) :=
          mul_le_mul' (mul_le_mul' le_rfl matrix_eq_zero_lem_168) hP2
      _ = w 2 * max (w t) (w MatrixLinearNs1438) := by rw [mul_one]
  · apply hle
    rw [map_mul]
    calc w t * w CoreArithmeticNs3744 ≤ max (w t) (w MatrixLinearNs1438) * w 2 := mul_le_mul' h_le_hyp_4090 val_fld_2826
      _ = w 2 * max (w t) (w MatrixLinearNs1438) := mul_comm _ _
  · apply hle
    rw [hwk, one_mul] at val_fld_1674
    exact le_trans val_fld_1674 (mul_le_mul' le_rfl h_le_hyp_4090)
  · apply hle
    rw [map_mul]; exact mul_le_mul' val_fld_2138 hP
  · apply hle
    rw [map_mul]; refine mul_le_mul' val_fld_2596 ?_
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact polynomial_rings_le_lem_1402
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' (le_of_lt hT)) hP

theorem combinatorics_graph_prop_lem_208 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (s : Fin 4 → F) (Θ : Γ) (coeff_ne_zero_of_val_lem : ∀ i, s i ≠ 0)
    (hl : lam D s ≠ 0) (h2 : (2 : F) ≠ 0) (hΘ : Θ ≠ 0)
    (hT : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) < 1) (matrix_eq_zero_lem_168 : S.polynomial_rings_lt_lem_158 (mvpolyPolyDef_1070 D S.δ0 (core_arithmetic_prop_lem_170 s)) ≤ 1)
    (hZc : S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) 1) ≤ 1)
    (htA : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D s) ^ 4 < Θ ^ 2) (h_step_hyp_24056 : S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D s) / lam D s) ^ 4 < Θ ^ 2)
    (hY : S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 s 0) ^ 4)
    (h_step_hyp_52078 : Θ ^ 2 * S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 (core_arithmetic_prop_lem_170 s) 0) ^ 4 ≤ S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 s 0) ^ 4) :
    S.polynomial_rings_lt_lem_158 (absDef_186 D (S.δ d)
        (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 - absDef_186 D S.δ0 s 0) < S.polynomial_rings_lt_lem_158 (absDef_186 D S.δ0 s 0)
        := by
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have val_fld_5822 : 1 + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s) ≠ 0 := by
    intro h
    have h' := congrArg S.polynomial_rings_lt_lem_158 h
    rw [Valuation.map_one_add_of_lt _ hT, map_zero] at h'
    exact one_ne_zero h'
  have hk : (1 + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s))⁻¹ * (1 + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) = 1 := inv_mul_cancel₀ val_fld_5822
  obtain ⟨eL, measurableDef_2, coreArithmeticDef_430⟩ := combinatorics_graph_eq_lem_1048 D s coeff_ne_zero_of_val_lem hl _ hk
  have hF := combinatorics_graph_eq_lem_5648 D S.δ0 s coeff_ne_zero_of_val_lem hl h2 _ hk
  have hl' : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) ≠ 0 := by
    rw [eL]; exact mul_ne_zero hl val_fld_5822
  have matrix_linear_mem_of_ideal_lem_42 := combinatorics_graph_le_lem_1944 S d (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)))
    (by simpa [Equiv.swap_apply_def] using coeff_ne_zero_of_val_lem 1) (by simpa [Equiv.swap_apply_def] using coeff_ne_zero_of_val_lem 2) hl'
  rw [coreArithmeticDef_430, measurableDef_2] at matrix_linear_mem_of_ideal_lem_42
  have hq : S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) / lam D s) ≤ 1 := by
    have e : D (artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s)) / lam D s =
        -(IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) 1 - artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s) - 1 * artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s) ^ 2) := by
      simp only [IsAbsPropPred2, combinatorics_graph_eq_lem_2278 D s (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3), div_neg]; ring
    rw [e, Valuation.map_neg]
    refine le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le hZc hT.le)) ?_)
    rw [one_mul, map_pow]; exact pow_le_one₀ zero_le hT.le
  have val_fld_2826 := combinatorics_graph_le_lem_2198 S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 hT hk
  have val_fld_1674 := S.matrix_linear_eq_lem_1908.mul (1 + artinGaloisDef_970 D (core_arithmetic_prop_lem_170 s))⁻¹ (artinGaloisDef_970 D s)
  rw [Nat.cast_ofNat] at val_fld_1674
  have h13 : s 1 / s 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have h23 : s 2 / s 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
  obtain ⟨val_fld_2596, -⟩ := combinatorics_graph_le_lem_2076 S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 h13 h23
  obtain ⟨-, val_fld_2138⟩ := combinatorics_graph_le_lem_2076 S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 h13 h23
  rw [inv_div] at val_fld_2596
  have h_eq_hyp_8098 : s 1 / s 3 / (s 2 / s 3) = s 1 / s 2 := by
    rw [div_div_div_cancel_right₀ (coeff_ne_zero_of_val_lem 3)]
  rw [h_eq_hyp_8098] at val_fld_2138
  exact combinatorics_graph_prop_lem_1598 S.polynomial_rings_lt_lem_158 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Θ h_le_hyp_11598 hT hk matrix_eq_zero_lem_168 hq htA h_step_hyp_24056 hY h_step_hyp_52078
    val_fld_2826 val_fld_1674 val_fld_2138 val_fld_2596 matrix_linear_mem_of_ideal_lem_42 hF

end CombinatoricsGraphNs700

theorem combinatorics_graph_prop_lem_80 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ} (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hY : IsWittSubspaceLePred160 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, core_arithmetic_prop_lem_170 u])
    (hmax : wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) (d : S.Dir)
    (h3 : ¬ S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u)
    (h_exists_hyp_8 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 2) = S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3))
    (hlt : S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) < S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 2))
    (hs : core_arithmetic_eq_lem_22340 (S.w d) b = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) :
    S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 * core_arithmetic_eq_lem_22340 (S.w d) b 1 * absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b)
      (if S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0) < S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 * core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 * absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
      (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then 1 / 7 else 0) ^ 4) := by
  have hsum : ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := combinatorics_graph_lt_of_sum_lem_12 S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  obtain ⟨h_analytic_hyp_18, hl, h_eq_hyp_7932, htA, h_step_hyp_24056, hyc⟩ := combinatorics_graph_prop_lem_822 hu S hN IsConvexMeasureExistsPred82 hY hb hmax h3
  have hsne : ∀ i, core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b i ≠ 0 := combinatorics_graph_ne_zero_lem_268 S.polynomial_rings_lt_lem_158 u b hu.ne hb
  have h_le_hyp_1842 : core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 + core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 + core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 2 + core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3 = 0 := by
    have := sum_eq_zero_lem_146 S.polynomial_rings_lt_lem_158 u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, -⟩ := combinatorics_graph_lt_of_sum_lem S.polynomial_rings_lt_lem_158 u b hsum hb h3
  have h_step_hyp_52078 := CombinatoricsGraphNs700.combinatorics_graph_le_lem_1978 D S.polynomial_rings_lt_lem_158 S.δ0 u b Θ hb hsne hmax (by rw [t0, t1]) h_exists_hyp_8
  have hA : norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b) = norm_le_lem S.polynomial_rings_lt_lem_158 u := combinatorics_graph_eq_lem_3200 S.polynomial_rings_lt_lem_158 u b hb
  have e0 : (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 := by simp
      [Equiv.swap_apply_def]
  have e1 : (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 1 = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 := by simp
      [Equiv.swap_apply_def]
  rw [e0, e1]
  set s := core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b with artin_galois_eq_lem_3870
  have h_eq_hyp_8490 : S.polynomial_rings_lt_lem_158 (s 1) = norm_le_lem S.polynomial_rings_lt_lem_158 s := by rw [hA]; exact t1
  have matrix_linear_le_lem_250 : S.polynomial_rings_lt_lem_158 (s 2 + s 3) = S.polynomial_rings_lt_lem_158 (s 3) :=
    CombinatoricsGraphNs700.combinatorics_graph_eq_lem_3056 S d (hsne 2) (hsne 3) h_exists_hyp_8 hlt
  obtain ⟨-, -, h_le_hyp_6660, -, h_le_hyp_2356, -, -⟩ := hN
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have h_le_hyp_10286 : Θ < 1 := h_le_hyp_2356
  obtain ⟨hx, hT, matrix_eq_zero_lem_168⟩ := CombinatoricsGraphNs700.combinatorics_graph_le_lem_114 D S.polynomial_rings_lt_lem_158 S.δ0 s Θ hsne h_eq_hyp_8490 h_exists_hyp_8 matrix_linear_le_lem_250 h_analytic_hyp_18 h_le_hyp_10286 core_arithmetic_exists_lem_718
  have hZc : S.polynomial_rings_lt_lem_158 (IsAbsPropPred2 D (core_arithmetic_prop_lem_170 s) 1) ≤ 1 :=
    CombinatoricsGraphNs700.combinatorics_graph_le_lem_3174 D S.polynomial_rings_lt_lem_158 s Θ h_le_hyp_1842 hsne (combinatorics_graph_ne_zero_lem_136 D s hl) (by rw [t0, t1]) h_exists_hyp_8 hx
      core_arithmetic_exists_lem_718 (by
        rcases h_eq_hyp_7932 with h | h
        · left; rw [← h]; exact IsConvexMeasureExistsPred82.1
        · right; rw [← h]; exact IsConvexMeasureExistsPred82.1)
  have hlt' := CombinatoricsGraphNs700.combinatorics_graph_prop_lem_208 S d s Θ hsne hl h_ne_zero_hyp_556 h_le_hyp_6660 hT matrix_eq_zero_lem_168 hZc htA h_step_hyp_24056 hyc (h_step_hyp_52078 hx)
  have h_ne_zero_hyp_882 : absDef_186 D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt'; exact not_lt_of_ge zero_le hlt'
  have hx' : s 0 * s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases h_norm_lt_hyp_44 : absDef_186 D (S.δ d) (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 - absDef_186 D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 h_norm_lt_hyp_44]
  · exact combinatorics_graph_eq_lem_6046 S d (s 0 * s 1) _ _ hx' h_ne_zero_hyp_882
      (combinatorics_graph_lt_lem_342 ((Valuation.ne_zero_iff _).2 h_norm_lt_hyp_44) ((Valuation.ne_zero_iff _).2 h_ne_zero_hyp_882)
        (by rw [S.prop_fld_810, S.prop_fld_810]) hlt')

theorem combinatorics_graph_prop_lem_1006 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u) (S : CoreArithmeticNs212 2 K F D) {L Θ : Γ}
    (hN : IsCoreArithmeticNeZeroPred28 u S L Θ) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred266 u S Θ) (hY : IsWittSubspaceLePred160 u S Θ) (hM : ¬ ConvexMeasureNs1152 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, core_arithmetic_prop_lem_170 u]) (hmax : wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = polynomialRingsDef_766 D S.polynomial_rings_lt_lem_158 S.δ0 u) (d : S.Dir)
    (h3 : ¬ S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u) :
    S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 * core_arithmetic_eq_lem_22340 (S.w d) b 1 * absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b)
      (if S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0) < S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 * core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 * absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
      (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then 1 / 7 else 0) ^ 4) := by
  by_cases hs : core_arithmetic_eq_lem_22340 (S.w d) b = core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b
  · exact combinatorics_graph_prop_lem_494 hu S hN IsConvexMeasureExistsPred82 hY hb hmax d h3 hs
  · obtain ⟨h0, h1, -, -⟩ := combinatorics_graph_lt_of_sum_lem_12 S u b hu.eq hb hu.ne h3 d
    have h_step_hyp_9938 : ∀ i, b i ≠ 0 := by
      rcases List.mem_cons.1 hb with h | h
      · rw [h]; exact hu.ne
      · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact hu.ne _
    obtain ⟨h_exists_hyp_8, hlt, h_step_hyp_14074⟩ := combinatorics_graph_lt_lem_138 S b h_step_hyp_9938 d h0 h1 hs
    exact combinatorics_graph_prop_lem_80 hu S hN IsConvexMeasureExistsPred82 hY hb hmax d h3 h_exists_hyp_8 hlt h_step_hyp_14074

end CombinatoricsGraphNs710

theorem CombinatoricsGraphNs710 : IsCoreArithmeticMemPred58 := by
  intro K F _ _ _ _ _ D u hu S L Θ hN IsConvexMeasureExistsPred82 hY hM b hb hmax
  obtain ⟨i, matrix_linear_eq_zero_lem_1390, coreArithmeticDef_2274⟩ := CombinatoricsGraphNs710.combinatorics_graph_exists_lem_462 S u hu.ne hM
  have h_eq_hyp_9212 : ∀ d : S.Dir, S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0 * core_arithmetic_eq_lem_22340 (S.w d) b 1 * absDef_186 D (S.δ d) (core_arithmetic_eq_lem_22340 (S.w d) b)
      (if S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 0) < S.w d (core_arithmetic_eq_lem_22340 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 * core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 * absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
      (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then 1 / 7 else 0) ^ 4) := by
    intro d
    by_cases h3 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 3) = norm_le_lem S.polynomial_rings_lt_lem_158 u
    · by_cases hz : submoduleDef_176 D S.polynomial_rings_lt_lem_158 u = polynomialRingsDef_754 D S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
      · rcases CombinatoricsGraphNs710.combinatorics_graph_prop_lem_582 hu S hN IsConvexMeasureExistsPred82 hY hM hb hmax d h3 with hs | ⟨h_exists_hyp_8, hlt, hs⟩
        · by_cases hc : (S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.w d (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) ↔ S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158
            (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1))
          · by_cases ht : S.polynomial_rings_lt_lem_158 (artinGaloisDef_970 D (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)) ≤ 1
            · exact CombinatoricsGraphNs710.combinatorics_graph_prop_lem_1066 hu S hN IsConvexMeasureExistsPred82 hY hM hb hmax d h3 hz hs hc ht
            · exact CombinatoricsGraphNs710.combinatorics_graph_prop_lem_1378 hu S hN IsConvexMeasureExistsPred82 hY hM hb hmax d h3 hz hs hc ht
          · exact CombinatoricsGraphNs710.combinatorics_graph_prop_lem_916 hu S hN IsConvexMeasureExistsPred82 hY hM hb hmax d h3 hz hs hc
        · exact CombinatoricsGraphNs710.combinatorics_graph_prop_lem_34 hu S hN IsConvexMeasureExistsPred82 hY hM hb hmax d h3 hz h_exists_hyp_8 hlt hs
      · exact CombinatoricsGraphNs710.combinatorics_graph_prop_lem_1416 hu S hN IsConvexMeasureExistsPred82 hY hM hb hmax d h3 hz
    · exact CombinatoricsGraphNs710.combinatorics_graph_prop_lem_1006 hu S hN IsConvexMeasureExistsPred82 hY hM hb hmax d h3
  set PolynomialRingsNs1206 := core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0 * core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1 * absDef_186 D S.δ0 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b)
    (if S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 0) < S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_22340 S.polynomial_rings_lt_lem_158 b 1) then 1 / 7 else 0) ^ 4 with h_step_hyp_4904
  have hya : ∀ d, wittSubspaceDef_750 D (S.w d) (S.δ d) b = S.w d (PolynomialRingsNs1206 / u i ^ 2) := by
    intro d
    rw [map_div₀, map_pow, ← coreArithmeticDef_2274 d, ← CombinatoricsGraphNs710.combinatorics_graph_eq_lem_3200 (S.w d) u b hb, ← h_eq_hyp_9212 d]
    rfl
  have h_ne_zero_hyp_1962 : wittSubspaceDef_750 D S.polynomial_rings_lt_lem_158 S.δ0 b = S.polynomial_rings_lt_lem_158 (PolynomialRingsNs1206 / u i ^ 2) := by
    rw [map_div₀, map_pow, matrix_linear_eq_zero_lem_1390, ← CombinatoricsGraphNs710.combinatorics_graph_eq_lem_3200 S.polynomial_rings_lt_lem_158 u b hb]
    rfl
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hG : PolynomialRingsNs1206 / u i ^ 2 ≠ 0 := by
    intro h0
    have h1 : S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≤ S.polynomial_rings_lt_lem_158 (PolynomialRingsNs1206 / u i ^ 2) := by rw [← h_ne_zero_hyp_1962, hmax]; exact hY.1
    have h2 : S.polynomial_rings_lt_lem_158 2 ^ 4 * Θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 h_ne_zero_hyp_556)) (pow_ne_zero _ hN.2.2.1)
    rw [h0, map_zero] at h1
    exact h2 (le_antisymm h1 zero_le)
  have hle : ∀ d, S.w d (PolynomialRingsNs1206 / u i ^ 2) ≤ S.polynomial_rings_lt_lem_158 (PolynomialRingsNs1206 / u i ^ 2) := by
    intro d
    rw [← hya d, ← h_ne_zero_hyp_1962, hmax]
    refine le_trans ?_ (hY.2 d)
    unfold polynomialRingsDef_766
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_left _ _
    · rw [List.mem_singleton.1 h]; exact le_max_right _ _
  intro d
  rw [hya d, CombinatoricsGraphNs710.combinatorics_graph_eq_lem_6184 S hG hle d, ← h_ne_zero_hyp_1962, hmax]

end Arithmetic2.CoreArithmeticNs862
