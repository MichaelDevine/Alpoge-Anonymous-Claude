import Proofs.CombinatoricsGraph.CoreArithmeticNs2938PolySuppCoeff

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2090
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780 Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2938

def artinGaloisDef_1108 (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)
theorem matrix_eq_lem_940 (x y : ℝ) (k j : ℤ) : artinGaloisDef_1108 x k * artinGaloisDef_1108 y j = artinGaloisDef_1108 (x + y) (k + j) := by
  unfold artinGaloisDef_1108; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl
theorem matrix_linear_eq_lem_8980 (x : ℝ) (k : ℤ) : (artinGaloisDef_1108 x k)⁻¹ = artinGaloisDef_1108 (-x) (-k) := by
  unfold artinGaloisDef_1108; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl
theorem core_arithmetic_eq_lem_6016 (x : ℝ) (k : ℤ) : matrixLinearDef_900 (artinGaloisDef_1108 x k) = x := by simp [matrixLinearDef_900, artinGaloisDef_1108]
theorem core_arithmetic_exists_lem_624 (x : ℝ) (k : ℤ) : IsPolynomialRingsIffPred48 (artinGaloisDef_1108 x k) = -k := by simp [IsPolynomialRingsIffPred48, artinGaloisDef_1108]
theorem core_arithmetic_exists_lem_298 (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = artinGaloisDef_1108 x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [artinGaloisDef_1108]⟩
theorem core_arithmetic_eq_zero_lem_596 : (1 : Γ) = artinGaloisDef_1108 0 0 := rfl
theorem matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 (1 : Γ) = 0 := by rw [core_arithmetic_eq_zero_lem_596, core_arithmetic_eq_lem_6016]
theorem norm_eventually_lem_12 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by rw [core_arithmetic_eq_zero_lem_596, core_arithmetic_exists_lem_624]; rfl
theorem artin_galois_le_lem_1172 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  obtain ⟨x, k, rfl⟩ := core_arithmetic_exists_lem_298 a ha; obtain ⟨y, j, rfl⟩ := core_arithmetic_exists_lem_298 b hb
  rw [matrix_eq_lem_940, core_arithmetic_eq_lem_6016, core_arithmetic_eq_lem_6016, core_arithmetic_eq_lem_6016]
theorem artin_galois_ne_zero_lem_252 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, k, rfl⟩ := core_arithmetic_exists_lem_298 a ha; obtain ⟨y, j, rfl⟩ := core_arithmetic_exists_lem_298 b hb
  rw [matrix_eq_lem_940, core_arithmetic_exists_lem_624, core_arithmetic_exists_lem_624, core_arithmetic_exists_lem_624]; ring
theorem log_le_lem_40 {a : Γ} (ha : a ≠ 0) : matrixLinearDef_900 a⁻¹ = -matrixLinearDef_900 a := by
  obtain ⟨x, k, rfl⟩ := core_arithmetic_exists_lem_298 a ha; rw [matrix_linear_eq_lem_8980, core_arithmetic_eq_lem_6016, core_arithmetic_eq_lem_6016]
theorem polynomial_rings_eq_lem_1778 {a : Γ} (ha : a ≠ 0) : IsPolynomialRingsIffPred48 a⁻¹ = -IsPolynomialRingsIffPred48 a := by
  obtain ⟨x, k, rfl⟩ := core_arithmetic_exists_lem_298 a ha; rw [matrix_linear_eq_lem_8980, core_arithmetic_exists_lem_624, core_arithmetic_exists_lem_624]
theorem card_eq_lem_550 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [matrix_linear_eq_zero_lem_146]
  | succ n ih => rw [pow_succ, artin_galois_le_lem_1172 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem abs_ne_zero_lem_230 {a : Γ} (ha : a ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero => simp [norm_eventually_lem_12]
  | succ n ih => rw [pow_succ, artin_galois_ne_zero_lem_252 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem prod_mem_lem_284 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : matrixLinearDef_900 a = matrixLinearDef_900 b) (h2 : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) : a = b :=
  le_antisymm ((artin_galois_le_of_val_lem ha hb).2 (Or.inr ⟨h1, h2.ge⟩)) ((artin_galois_le_of_val_lem hb ha).2 (Or.inr ⟨h1.symm, h2.le⟩))
theorem abs_ne_zero_lem_216 {a : Γ} (ha : a ≠ 0) (h : a ≤ 1) : matrixLinearDef_900 a ≤ 0 := by
  rcases (artin_galois_le_of_val_lem ha one_ne_zero).1 h with h | ⟨h, -⟩
  · rw [matrix_linear_eq_zero_lem_146] at h; exact h.le
  · rw [matrix_linear_eq_zero_lem_146] at h; exact h.le
theorem polynomial_rings_le_lem_1120 {a : Γ} (ha : a ≠ 0) (h : matrixLinearDef_900 a < 0) : a < 1 :=
  lt_of_le_of_ne ((artin_galois_le_of_val_lem ha one_ne_zero).2 (Or.inl (by rwa [matrix_linear_eq_zero_lem_146])))
    fun e => by rw [e, matrix_linear_eq_zero_lem_146] at h; exact lt_irrefl _ h
theorem core_arithmetic_ne_zero_lem_728 {a : Γ} (ha : a ≠ 0) (h : 0 < matrixLinearDef_900 a) : 1 < a :=
  lt_of_le_of_ne ((artin_galois_le_of_val_lem one_ne_zero ha).2 (Or.inl (by rwa [matrix_linear_eq_zero_lem_146])))
    fun e => by rw [← e, matrix_linear_eq_zero_lem_146] at h; exact lt_irrefl _ h
theorem abs_ne_zero_lem_118 {a : Γ} (ha : a ≠ 0) (h1 : matrixLinearDef_900 a ≤ 0) (h2 : 0 ≤ IsPolynomialRingsIffPred48 a) : a ≤ 1 := by
  refine (artin_galois_le_of_val_lem ha one_ne_zero).2 ?_
  rcases h1.lt_or_eq with h | h
  · exact Or.inl (by rwa [matrix_linear_eq_zero_lem_146])
  · exact Or.inr ⟨by rw [h, matrix_linear_eq_zero_lem_146], by rw [norm_eventually_lem_12]; exact h2⟩
theorem abs_ne_zero_lem_66 {a : Γ} (ha : a ≠ 0) (h0 : matrixLinearDef_900 a = 0) (h : a ≤ 1) : 0 ≤ IsPolynomialRingsIffPred48 a := by
  rcases (artin_galois_le_of_val_lem ha one_ne_zero).1 h with h | ⟨-, h⟩
  · rw [matrix_linear_eq_zero_lem_146, h0] at h; exact absurd h (lt_irrefl _)
  · rwa [norm_eventually_lem_12] at h
theorem core_arithmetic_le_lem_6664 {a : Γ} (ha : a ≠ 0) (h0 : matrixLinearDef_900 a = 0) (h : IsPolynomialRingsIffPred48 a ≤ 0) : 1 ≤ a :=
  (artin_galois_le_of_val_lem one_ne_zero ha).2 (Or.inr ⟨by rw [matrix_linear_eq_zero_lem_146, h0], by rwa [norm_eventually_lem_12]⟩)

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem poly_eq_lem_326 {t : F} {w : Valuation F Γ} (hw : w ∈ PolynomialRingsNs106 K t) : w t = 1 := by
  simpa using hw.2 Polynomial.X

def val_exists_lem (S : CoreArithmeticNs212 2 K F D) (g t : F) (k : ℕ) : ℝ := matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) - k * max 0 (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 t))
def convex_measure_prop_of_zmod_lem_244 (S : CoreArithmeticNs212 2 K F D) (g t : F) (k : ℕ) (d : S.Dir) : ℤ :=
  IsPolynomialRingsIffPred48 (S.w d g) - k * (if 0 < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 t) then IsPolynomialRingsIffPred48 (S.w d t) else 0)

theorem flat (S : CoreArithmeticNs212 2 K F D) {t : F} (ht : t ≠ 0) (hns : ¬ (S.polynomial_rings_lt_lem_158 t = 1 ∧ ∀ c : K, ¬ S.polynomial_rings_lt_lem_158 (t - ι c) < 1))
    (h0 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 t) = 0) (d : S.Dir) : S.w d t = 1 := by
  have e1 : S.polynomial_rings_lt_lem_158 t = 1 := prod_mem_lem_284 ((Valuation.ne_zero_iff _).2 ht) one_ne_zero (by rw [h0, matrix_linear_eq_zero_lem_146])
    (by rw [S.prop_fld_810, norm_eventually_lem_12])
  push_neg at hns
  obtain ⟨c, hc⟩ := hns e1
  have hc1 : S.polynomial_rings_lt_lem_158 (ι c) = 1 := by
    have := S.polynomial_rings_lt_lem_158.map_sub_eq_of_lt_left (x := t) (y := t - ι c) (by rw [e1]; exact hc)
    rwa [sub_sub_cancel, e1] at this
  have c0 : ι c ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact zero_ne_one hc1
  have core_arithmetic_eq_lem_3242 : S.w d (ι c) = 1 := prod_mem_lem_284 ((Valuation.ne_zero_iff _).2 c0) one_ne_zero
    (by rw [S.size, hc1, matrix_linear_eq_zero_lem_146]) (by rw [S.const, norm_eventually_lem_12])
  have := (S.w d).map_add_eq_of_lt_right (x := t - ι c) (y := ι c) (by rw [core_arithmetic_eq_lem_3242]; exact core_arithmetic_lt_lem_446 (S := S) d hc)
  rwa [sub_add_cancel, core_arithmetic_eq_lem_3242] at this

variable {base : Set F} {sum_eq_lem_2612 : (F → F) → Set F}

theorem core_arithmetic_lt_lem_652 (C : Complex 2 K F D base sum_eq_lem_2612) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (matrix_linear_exists_lem_1318 : t ≠ 0)
    (hT : g ∈ sum_eq_lem_2612 ((C.S z).δ d) ∧ t ∈ sum_eq_lem_2612 ((C.S z).δ d) ∧ t⁻¹ ∈ sum_eq_lem_2612 ((C.S z).δ d))
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t) = 0 → ∀ d, IsPolynomialRingsIffPred48 ((C.S z).w d t) = 0) :
    ∃ len : ℝ, 0 < len ∧ val_exists_lem (C.S z') g t k = val_exists_lem (C.S z) g t k - len * convex_measure_prop_of_zmod_lem_244 (C.S z) g t k d := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have measurableDef_2 := (hl t hT.2.1).2.1
  have matrixLinearDef_166 := (hl t⁻¹ hT.2.2).2.2
  simp only [] at eg measurableDef_2 matrixLinearDef_166
  rw [(C.S z').size, (C.S z).size] at eg measurableDef_2
  have t0 : ∀ (S : CoreArithmeticNs212 2 K F D) (d : S.Dir), S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318
  refine ⟨len, hlen, ?_⟩
  unfold val_exists_lem convex_measure_prop_of_zmod_lem_244
  rcases lt_trichotomy (matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t)) 0 with h | h | h
  · have h1 : (C.S z).w d t ≤ 1 := (polynomial_rings_le_lem_1120 (t0 _ _) (by rw [(C.S z).size]; exact h)).le
    have h2 := abs_ne_zero_lem_216 (t0 _ _) ((hl t hT.2.1).2.2.1 h1)
    rw [(C.S z').size] at h2
    rw [max_eq_left h.le, max_eq_left h2, if_neg (not_lt.2 h.le), eg]; push_cast; ring
  · have h2 : matrixLinearDef_900 ((C.S z').polynomial_rings_lt_lem_158 t) = 0 := by rw [measurableDef_2, h, matrix_linear_exists_of_mvpoly_poly_lem_80 h d]; simp
    rw [h, h2, if_neg (lt_irrefl _), eg]; push_cast;  ring
  · have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (core_arithmetic_ne_zero_lem_728 (t0 _ _) (by rw [(C.S z).size]; exact h))).le
    have h2 := abs_ne_zero_lem_216 ((Valuation.ne_zero_iff _).2 (inv_ne_zero matrix_linear_exists_lem_1318)) (matrixLinearDef_166.1 h1)
    rw [map_inv₀, log_le_lem_40 (t0 _ _), (C.S z').size] at h2
    rw [max_eq_right h.le, max_eq_right (by linarith), if_pos h, eg, measurableDef_2]; push_cast; ring

theorem matrix_linear_prop_of_val_lem_12 (C : Complex 2 K F D base sum_eq_lem_2612) {z : C.V} {g t : F} (k : ℕ) (hg0 : g ≠ 0) (matrix_linear_exists_lem_1318 : t ≠ 0)
    (hmax : ∀ z', val_exists_lem (C.S z') g t k ≤ val_exists_lem (C.S z) g t k)
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ z : C.V, ¬ IsAbsMemPred56 C t z → matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t) = 0 → ∀ d, IsPolynomialRingsIffPred48 ((C.S z).w d t) = 0)
    (hz : ¬ IsAbsMemPred56 C t z) (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ sum_eq_lem_2612 δ ∧ t ∈ sum_eq_lem_2612 δ ∧ t⁻¹ ∈ sum_eq_lem_2612 δ)
    (hgl : g ∈ CoreArithmeticNs912 K t k) : ∀ d, convex_measure_prop_of_zmod_lem_244 (C.S z) g t k d = 0 := by
  have mvpolyPolySuppDef_90 : ∀ d, (C.S z).w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hg0
  have mkPlacedTensor : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318
  have nonneg : ∀ d, 0 ≤ convex_measure_prop_of_zmod_lem_244 (C.S z) g t k d := by
    intro d
    rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨len, hlen, e⟩ := core_arithmetic_lt_lem_652 C he k hg0 matrix_linear_exists_lem_1318 (hT _) (matrix_linear_exists_of_mvpoly_poly_lem_80 z hz)
      have := hmax z'
      rw [e] at this
      have : (0 : ℝ) ≤ convex_measure_prop_of_zmod_lem_244 (C.S z) g t k d := by
        by_contra h; push_neg at h; nlinarith
      exact_mod_cast this
    · have matrix_linear_mem_lem_2394 := (hR' g (hR g hb.1).1).2.2
      have core_arithmetic_prop_lem_698 := (hR' t (hR t hb.2).1).2.2
      have sum_mem_lem_736 := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, polynomial_rings_eq_lem_1778 (mkPlacedTensor d)] at sum_mem_lem_736
      have : IsPolynomialRingsIffPred48 ((C.S z).w d t) = 0 := by omega
      unfold convex_measure_prop_of_zmod_lem_244; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact matrix_linear_mem_lem_2394
    · have hP : Place K u := ⟨hu1, hu2⟩
      have complexAnalyticDef_138 := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨measurableDef_2, core_arithmetic_eq_lem_1284⟩ := hu t (hT _).2.1
      obtain ⟨-, hi1⟩ := hu t⁻¹ (hT _).2.2
      have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
      unfold convex_measure_prop_of_zmod_lem_244; rw [eg]
      rcases lt_trichotomy (matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t)) 0 with h | h | h
      · rw [if_neg (not_lt.2 h.le)]
        have := core_arithmetic_eq_lem_1284 (polynomial_rings_le_lem_1120 (mkPlacedTensor d) (by rw [(C.S z).size]; exact h)).le
        rw [max_eq_left this, one_pow] at complexAnalyticDef_138
        simpa using abs_ne_zero_lem_66 (un g hg0) (hu1 g) complexAnalyticDef_138
      · rw [if_neg (by rw [h]; exact lt_irrefl _)]
        have := core_arithmetic_eq_lem_1284 (abs_ne_zero_lem_118 (mkPlacedTensor d) (by rw [(C.S z).size, h]) (by rw [matrix_linear_exists_of_mvpoly_poly_lem_80 z hz h d]))
        rw [max_eq_left this, one_pow] at complexAnalyticDef_138
        simpa using abs_ne_zero_lem_66 (un g hg0) (hu1 g) complexAnalyticDef_138
      · rw [if_pos h, measurableDef_2]
        have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
          rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (core_arithmetic_ne_zero_lem_728 (mkPlacedTensor d) (by rw [(C.S z).size]; exact h))).le
        have := abs_ne_zero_lem_66 (un _ (inv_ne_zero matrix_linear_exists_lem_1318)) (hu1 _) (hi1 h1)
        rw [map_inv₀, polynomial_rings_eq_lem_1778 (un t matrix_linear_exists_lem_1318)] at this
        have h_le_hyp_3626 : 1 ≤ u t := core_arithmetic_le_lem_6664 (un t matrix_linear_exists_lem_1318) (hu1 t) (by omega)
        rw [max_eq_right h_le_hyp_3626] at complexAnalyticDef_138
        rcases (artin_galois_le_of_val_lem (un g hg0) (pow_ne_zero _ (un t matrix_linear_exists_lem_1318))).1 complexAnalyticDef_138 with h' | ⟨-, h'⟩
        · rw [hu1, card_eq_lem_550 (un t matrix_linear_exists_lem_1318), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rw [abs_ne_zero_lem_230 (un t matrix_linear_exists_lem_1318)] at h'; omega
  have fg := (C.S z).fin g
  have scheme_eq_lem_284 := (C.S z).fin t
  have fin : (Function.support fun d => convex_measure_prop_of_zmod_lem_244 (C.S z) g t k d).Finite := by
    refine (fg.union scheme_eq_lem_284).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [convex_measure_prop_of_zmod_lem_244, h.1, h.2])
  have sum : ∑ᶠ d, convex_measure_prop_of_zmod_lem_244 (C.S z) g t k d = 0 := by
    unfold convex_measure_prop_of_zmod_lem_244
    by_cases h : 0 < matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (scheme_eq_lem_284.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => IsPolynomialRingsIffPred48 ((C.S z).w d t)) (k : ℤ), (C.S z).sum g, (C.S z).sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact (C.S z).sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

theorem matrix_linear_prop_of_diff_lem_2 [IsUltrametricDist K] [IsAlgClosed K] (C : Complex 2 K F D base sum_eq_lem_2612) (core : Core C)
    (hN : ∀ x, FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (hD : D t ≠ 0) (h1 : (1 : F) ∈ base)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ sum_eq_lem_2612 δ ∧ t ∈ sum_eq_lem_2612 δ ∧ t⁻¹ ∈ sum_eq_lem_2612 δ) (hgl : g ∈ CoreArithmeticNs912 K t k)
    (hle : ∀ x, IsAbsMemPred56 C t x → matrixLinearDef_900 ((C.S x).polynomial_rings_lt_lem_158 g) ≤ 0) : ∀ z, val_exists_lem (C.S z) g t k ≤ 0 := by
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ z : C.V, ¬ IsAbsMemPred56 C t z → matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t) = 0 → ∀ d, IsPolynomialRingsIffPred48 ((C.S z).w d t) = 0 :=
    fun z hz h0 d => by
      rw [flat (C.S z) matrix_linear_exists_lem_1318 (fun ⟨a, b⟩ => hz (witt_subspace_prop_lem_326 _ (hN z) a b)) h0 d, norm_eventually_lem_12]
  have hV : ∀ x, IsAbsMemPred56 C t x → val_exists_lem (C.S x) g t k ≤ 0 := fun x hx => by
    unfold val_exists_lem; rw [poly_eq_lem_326 hx, matrix_linear_eq_zero_lem_146, max_self, mul_zero, sub_zero]; exact hle x hx
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => val_exists_lem (C.S z) g t k
  suffices val_exists_lem (C.S z) g t k ≤ 0 from fun y => (hz y).trans this
  by_contra hpos
  push_neg at hpos
  obtain ⟨x, hx⟩ := combinatorics_graph_exists_lem_354 C core hN h1 hb.2 (fun δ => (hT δ).2.1) hD
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      val_exists_lem (C.S y) g t k = val_exists_lem (C.S z) g t k := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail y y' _ h_step_hyp_19990 ih =>
      obtain ⟨d, d', he⟩ := h_step_hyp_19990
      have ny : ¬ IsAbsMemPred56 C t y := fun h => by have := hV y h; linarith
      have hmax : ∀ z', val_exists_lem (C.S z') g t k ≤ val_exists_lem (C.S y) g t k := fun z' => ih ▸ hz z'
      obtain ⟨len, -, e⟩ := core_arithmetic_lt_lem_652 C he k hg0 matrix_linear_exists_lem_1318 (hT _) (matrix_linear_exists_of_mvpoly_poly_lem_80 y ny)
      rw [e, matrix_linear_prop_of_val_lem_12 C k hg0 matrix_linear_exists_lem_1318 hmax matrix_linear_exists_of_mvpoly_poly_lem_80 ny hb hT hgl d, ih]; simp
  have := key x (combinatorics_graph_exists_lem_290 C _ _)
  have := hV x hx
  linarith

end Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2090
