import Proofs.CoreArithmetic.CoreArithmeticNs2090ArtinGalois1108

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780.ConvexMeasureNs670
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780 Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2938 Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2090

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem abelian_heights_le_lem_6 (S : CoreArithmeticNs212 2 K F D) (hN : FinPlaceDetStruct K S.polynomial_rings_lt_lem_158) {c : K} (hc : ‖c‖ ≤ 1) (d : S.Dir) :
    S.w d (ι c) ≤ 1 := by
  have : S.polynomial_rings_lt_lem_158 (ι c) ≤ 1 := by
    have := (hN c 1).2 (by rw [norm_one]; exact hc); rwa [map_one, Valuation.map_one] at this
  exact combinatorics_graph_le_lem_3192 d this (S.const d c)

theorem coeff_val_iff_lem (S : CoreArithmeticNs212 2 K F D) {c : K} {d : S.Dir} (h : S.w d (ι c) < 1) (d' : S.Dir) :
    S.w d' (ι c) < 1 := by
  by_cases c0 : ι c = 0
  · rw [c0, Valuation.map_zero]; exact zero_lt_one
  have n : ∀ d, S.w d (ι c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 c0
  have l : matrixLinearDef_900 (S.w d (ι c)) < 0 := by
    rcases (abs_ne_zero_lem_216 (n d) h.le).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (prod_mem_lem_284 (n d) one_ne_zero (by rw [h', matrix_linear_eq_zero_lem_146]) (by rw [S.const, norm_eventually_lem_12])) h.ne
  rw [S.size] at l
  exact polynomial_rings_le_lem_1120 (n d') (by rw [S.size]; exact l)

theorem norm_le_lem_1114 (S : CoreArithmeticNs212 2 K F D) (hN : FinPlaceDetStruct K S.polynomial_rings_lt_lem_158) {c : K} {d : S.Dir} (h : S.w d (ι c) ≤ 1) :
    ‖c‖ ≤ 1 := by
  by_cases c0 : ι c = 0
  · rw [(map_eq_zero_iff _ (algebraMap K F).injective).1 c0, norm_zero]; exact zero_le_one
  have n := (Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158).2 c0
  have l := abs_ne_zero_lem_216 ((Valuation.ne_zero_iff _).2 c0) h
  rw [S.size] at l
  have : S.polynomial_rings_lt_lem_158 (ι c) ≤ 1 := abs_ne_zero_lem_118 n l (by rw [S.prop_fld_810])
  have := (hN c 1).1 (by rwa [map_one, Valuation.map_one])
  rwa [norm_one] at this

section
variable {base : Set F} {sum_eq_lem_2612 : (F → F) → Set F} (C : Complex 2 K F D base sum_eq_lem_2612)

theorem core_arithmetic_le_lem_6148 {t g : F} (k : ℕ) (matrix_linear_exists_lem_1318 : t ≠ 0) (hg0 : g ≠ 0) (hb : g ∈ base ∧ t ∈ base)
    (hT : ∀ δ, g ∈ sum_eq_lem_2612 δ ∧ t ∈ sum_eq_lem_2612 δ ∧ t⁻¹ ∈ sum_eq_lem_2612 δ) (hgl : g ∈ CoreArithmeticNs912 K t k)
    (hmax : ∀ z, val_exists_lem (C.S z) g t k ≤ 0) {x : C.V} (hx : IsAbsMemPred56 C t x) (hle : (C.S x).polynomial_rings_lt_lem_158 g ≤ 1)
    (d : (C.S x).Dir) : (C.S x).w d g ≤ max 1 ((C.S x).w d t) ^ k := by
  have mvpolyPolySuppDef_90 : ∀ (S : CoreArithmeticNs212 2 K F D) d, S.w d g ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 hg0
  have mkPlacedTensor : ∀ (S : CoreArithmeticNs212 2 K F D) d, S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318
  have core_arithmetic_ne_zero_lem_778 : matrixLinearDef_900 ((C.S x).w d t) = 0 := by rw [(C.S x).size, poly_eq_lem_326 hx, matrix_linear_eq_zero_lem_146]
  have matrix_linear_eventually_lem_94 : matrixLinearDef_900 ((C.S x).w d g) ≤ 0 := by
    rw [(C.S x).size]; exact abs_ne_zero_lem_216 ((Valuation.ne_zero_iff _).2 hg0) hle
  rcases matrix_linear_eventually_lem_94.lt_or_eq with hl | hl
  · exact (polynomial_rings_le_lem_1120 (mvpolyPolySuppDef_90 _ d) hl).le.trans (one_le_pow₀ (le_max_left _ _))
  have Q : (0 ≤ IsPolynomialRingsIffPred48 ((C.S x).w d t) → 0 ≤ IsPolynomialRingsIffPred48 ((C.S x).w d g)) ∧
      (IsPolynomialRingsIffPred48 ((C.S x).w d t) < 0 → k * IsPolynomialRingsIffPred48 ((C.S x).w d t) ≤ IsPolynomialRingsIffPred48 ((C.S x).w d g)) := by
    rcases C.kinds x d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨-, len, hlen, hl'⟩ := C.edge _ _ he
      have eg := (hl' g (hT _).1).2.1
      have measurableDef_2 := (hl' t (hT _).2.1).2.1
      simp only [] at eg measurableDef_2
      rw [(C.S z').size] at eg measurableDef_2
      have hm := hmax z'
      unfold val_exists_lem at hm
      rw [eg, measurableDef_2, hl, core_arithmetic_ne_zero_lem_778] at hm
      constructor
      · intro h
        have : max 0 (0 - len * (IsPolynomialRingsIffPred48 ((C.S x).w d t) : ℝ)) = 0 :=
          max_eq_left (by have h0 : (0 : ℝ) ≤ IsPolynomialRingsIffPred48 ((C.S x).w d t) := (by exact_mod_cast h); nlinarith)
        rw [this] at hm
        have : (0 : ℝ) ≤ IsPolynomialRingsIffPred48 ((C.S x).w d g) := by by_contra b; push_neg at b; nlinarith
        exact_mod_cast this
      · intro h
        have h' : (IsPolynomialRingsIffPred48 ((C.S x).w d t) : ℝ) < 0 := by exact_mod_cast h
        have : max 0 (0 - len * (IsPolynomialRingsIffPred48 ((C.S x).w d t) : ℝ)) = 0 - len * IsPolynomialRingsIffPred48 ((C.S x).w d t) :=
          max_eq_right (by nlinarith)
        rw [this] at hm
        have : (k : ℝ) * IsPolynomialRingsIffPred48 ((C.S x).w d t) ≤ IsPolynomialRingsIffPred48 ((C.S x).w d g) := by
          by_contra b; push_neg at b; nlinarith
        exact_mod_cast this
    · have matrix_linear_mem_lem_2394 := (hR' g (hR g hb.1).1).2.2
      have core_arithmetic_prop_lem_698 := (hR' t (hR t hb.2).1).2.2
      have sum_mem_lem_736 := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, polynomial_rings_eq_lem_1778 (mkPlacedTensor _ d)] at sum_mem_lem_736
      exact ⟨fun _ => matrix_linear_mem_lem_2394, fun h => by omega⟩
    · have hP : Place K u := ⟨hu1, hu2⟩
      have complexAnalyticDef_138 := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨measurableDef_2, -⟩ := hu t (hT _).2.1
      have un : ∀ y : F, y ≠ 0 → u y ≠ 0 := fun y hy => (Valuation.ne_zero_iff _).2 hy
      rw [eg, measurableDef_2]
      constructor
      · intro h
        have : u t ≤ 1 := abs_ne_zero_lem_118 (un t matrix_linear_exists_lem_1318) (by rw [hu1]) h
        rw [max_eq_left this, one_pow] at complexAnalyticDef_138
        exact abs_ne_zero_lem_66 (un g hg0) (hu1 g) complexAnalyticDef_138
      · intro h
        have h_le_hyp_3626 : 1 ≤ u t := core_arithmetic_le_lem_6664 (un t matrix_linear_exists_lem_1318) (hu1 t) h.le
        rw [max_eq_right h_le_hyp_3626] at complexAnalyticDef_138
        rcases (artin_galois_le_of_val_lem (un g hg0) (pow_ne_zero _ (un t matrix_linear_exists_lem_1318))).1 complexAnalyticDef_138 with h' | ⟨-, h'⟩
        · rw [hu1, card_eq_lem_550 (un t matrix_linear_exists_lem_1318), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rwa [abs_ne_zero_lem_230 (un t matrix_linear_exists_lem_1318)] at h'
  rcases le_or_gt 0 (IsPolynomialRingsIffPred48 ((C.S x).w d t)) with h | h
  · have : (C.S x).w d t ≤ 1 := abs_ne_zero_lem_118 (mkPlacedTensor _ d) core_arithmetic_ne_zero_lem_778.le h
    rw [max_eq_left this, one_pow]
    exact abs_ne_zero_lem_118 (mvpolyPolySuppDef_90 _ d) hl.le (Q.1 h)
  · have h_le_hyp_3626 : 1 ≤ (C.S x).w d t := core_arithmetic_le_lem_6664 (mkPlacedTensor _ d) core_arithmetic_ne_zero_lem_778 h.le
    rw [max_eq_right h_le_hyp_3626]
    refine (artin_galois_le_of_val_lem (mvpolyPolySuppDef_90 _ d) (pow_ne_zero _ (mkPlacedTensor _ d))).2 (Or.inr ⟨?_, ?_⟩)
    · rw [card_eq_lem_550 (mkPlacedTensor _ d), core_arithmetic_ne_zero_lem_778, hl, mul_zero]
    · rw [abs_ne_zero_lem_230 (mkPlacedTensor _ d)]; exact Q.2 h
end

theorem core_arithmetic_prop_lem_882 {α : Type*} {r : α → α → Prop} {P : α → Prop} (h : ∀ a b, r a b → P a → P b) {a b : α}
    (hab : Relation.TransGen r a b) (ha : P a) : P b := by
  induction hab with
  | single hs => exact h _ _ hs ha
  | tail _ hs ih => exact h _ _ hs ih

section steps
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {sum_eq_lem_2612 : (F → F) → Set F} (C : Complex 2 K F D base sum_eq_lem_2612)

theorem core_arithmetic_le_lem_4130 {v : Valuation F Γ} {t : F} (matrix_linear_exists_lem_1318 : t ≠ 0) (h : v t⁻¹ ≤ 1) : 1 ≤ v t :=
  calc (1 : Γ) = v (t * t⁻¹) := by rw [mul_inv_cancel₀ matrix_linear_exists_lem_1318, Valuation.map_one]
    _ = v t * v t⁻¹ := Valuation.map_mul _ _ _
    _ ≤ v t * 1 := mul_le_mul_right h _
    _ = v t := mul_one _

theorem inv_le_one' {v : Valuation F Γ} {t : F} (matrix_linear_exists_lem_1318 : t ≠ 0) (h : 1 ≤ v t) : v t⁻¹ ≤ 1 := by
  by_contra b
  rw [not_le] at b
  have : (1 : Γ) < v t * v t⁻¹ := lt_of_lt_of_le b (le_mul_of_one_le_left' h)
  rw [← Valuation.map_mul, mul_inv_cancel₀ matrix_linear_exists_lem_1318, Valuation.map_one] at this
  exact lt_irrefl _ this

theorem core_arithmetic_eq_lem_486 (hN : ∀ x, FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158) {t m : F} (matrix_linear_exists_lem_1318 : t ≠ 0) (h_tendsto_hyp_58 : ∀ δ, t ∈ sum_eq_lem_2612 δ ∧ t⁻¹ ∈ sum_eq_lem_2612 δ)
    (hm : m = 1 ∨ m = t) {e1 e2 : Σ x, (C.S x).Dir} (hs : CoreArithmeticNs24 C t e1 e2)
    (h : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t)) :
    (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) := by
  cases hs with
  | edge he =>
    obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
    have c1 := (hl t (h_tendsto_hyp_58 _).1).2.2
    have c2 := (hl t⁻¹ (h_tendsto_hyp_58 _).2).2.2
    rcases hm with rfl | rfl
    · rw [Valuation.map_one] at h ⊢
      have : (C.S e1.1).w e1.2 t ≤ 1 := by
        have := le_max_right 1 ((C.S e1.1).w e1.2 t); rwa [← h] at this
      exact (max_eq_left (c1.1 this)).symm
    · have : 1 ≤ (C.S e1.1).w e1.2 m := by
        have := le_max_left 1 ((C.S e1.1).w e1.2 m); rwa [← h] at this
      exact (max_eq_right (core_arithmetic_le_lem_4130 matrix_linear_exists_lem_1318 (c2.1 (inv_le_one' matrix_linear_exists_lem_1318 this)))).symm
  | coreArithmeticDef_2112 d d' hz =>
    dsimp only at h ⊢
    rename_i z
    have hns : ¬ ((C.S z).polynomial_rings_lt_lem_158 t = 1 ∧ ∀ c : K, ¬ (C.S z).polynomial_rings_lt_lem_158 (t - ι c) < 1) := fun ⟨a, b⟩ =>
      hz (witt_subspace_prop_lem_326 _ (hN z) a b)
    rcases core_arithmetic_eq_lem_140 (C.S z) hns with hl | hg
    · rw [max_eq_left (hl d)] at h; rw [max_eq_left (hl d')]
      rcases hm with rfl | rfl
      · exact Valuation.map_one _
      · have convexMeasureDef_642 : matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 m) = 0 := by rw [← (C.S z).size d, h, matrix_linear_eq_zero_lem_146]
        exact flat (C.S z) matrix_linear_exists_lem_1318 hns convexMeasureDef_642 d'
    · rw [max_eq_right (hg d).le] at h; rw [max_eq_right (hg d').le]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one] at h; exact absurd h (hg d).ne
      · rfl

theorem core_arithmetic_eq_lem_4638 {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    matrixLinearDef_900 (v (g / m ^ k)) = matrixLinearDef_900 (v g) - k * matrixLinearDef_900 (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, artin_galois_le_lem_1172 hg (inv_ne_zero (pow_ne_zero _ hm)),
    log_le_lem_40 (pow_ne_zero _ hm), card_eq_lem_550 hm]; ring

theorem core_arithmetic_eq_lem_14312 {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    IsPolynomialRingsIffPred48 (v (g / m ^ k)) = IsPolynomialRingsIffPred48 (v g) - k * IsPolynomialRingsIffPred48 (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, artin_galois_ne_zero_lem_252 hg (inv_ne_zero (pow_ne_zero _ hm)),
    polynomial_rings_eq_lem_1778 (pow_ne_zero _ hm), abs_ne_zero_lem_230 hm]; ring

theorem combinatoricsGraphDef (hN : ∀ x, FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158) {t g m : F} (k : ℕ) (matrix_linear_exists_lem_1318 : t ≠ 0) (hg0 : g ≠ 0)
    (hm : m = 1 ∨ m = t) {z : C.V} (hz : ¬ IsAbsMemPred56 C t z) {d : (C.S z).Dir}
    (h : (C.S z).w d m = max 1 ((C.S z).w d t)) :
    matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (g / m ^ k)) = val_exists_lem (C.S z) g t k ∧ ∀ d'', IsPolynomialRingsIffPred48 ((C.S z).w d'' (g / m ^ k)) = convex_measure_prop_of_zmod_lem_244 (C.S z) g t k d'' := by
  have hns : ¬ ((C.S z).polynomial_rings_lt_lem_158 t = 1 ∧ ∀ c : K, ¬ (C.S z).polynomial_rings_lt_lem_158 (t - ι c) < 1) := fun ⟨a, b⟩ =>
    hz (witt_subspace_prop_lem_326 _ (hN z) a b)
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, matrix_linear_exists_lem_1318]
  have normDef_18 : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
  unfold val_exists_lem convex_measure_prop_of_zmod_lem_244
  rcases lt_trichotomy (matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t)) 0 with hl | hl | hl
  ·
    have mvpoly_poly_val_lt_lem_4 : (C.S z).w d t < 1 := polynomial_rings_le_lem_1120 (normDef_18 _ matrix_linear_exists_lem_1318) (by rw [(C.S z).size]; exact hl)
    have e1 : m = 1 := by
      rcases hm with rfl | rfl
      · rfl
      · rw [max_eq_left mvpoly_poly_val_lt_lem_4.le] at h; exact absurd h mvpoly_poly_val_lt_lem_4.ne
    subst e1
    simp only [one_pow, div_one, max_eq_left hl.le, mul_zero, sub_zero, if_neg (not_lt.2 hl.le), implies_true,
      and_self]
  · have fl := flat (C.S z) matrix_linear_exists_lem_1318 hns hl
    have abelianHeightsDef_260 : (C.S z).polynomial_rings_lt_lem_158 t = 1 := prod_mem_lem_284 (normDef_18 _ matrix_linear_exists_lem_1318) one_ne_zero (by rw [hl, matrix_linear_eq_zero_lem_146]) (by rw [(C.S z).prop_fld_810, norm_eventually_lem_12])
    refine ⟨?_, fun d'' => ?_⟩
    · rw [core_arithmetic_eq_lem_4638 k (normDef_18 _ hg0) (normDef_18 _ m0), hl, max_self, mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, matrix_linear_eq_zero_lem_146, mul_zero, sub_zero]
      · rw [abelianHeightsDef_260, matrix_linear_eq_zero_lem_146, mul_zero, sub_zero]
    · rw [core_arithmetic_eq_lem_14312 k (normDef_18 _ hg0) (normDef_18 _ m0), if_neg (by rw [hl]; exact lt_irrefl _), mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, norm_eventually_lem_12, mul_zero, sub_zero]
      · rw [fl d'', norm_eventually_lem_12, mul_zero, sub_zero]
  ·
    have combinatorics_graph_eq_lem_2382 : 1 < (C.S z).w d t := core_arithmetic_ne_zero_lem_728 (normDef_18 _ matrix_linear_exists_lem_1318) (by rw [(C.S z).size]; exact hl)
    have e1 : m = t := by
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, max_eq_right combinatorics_graph_eq_lem_2382.le] at h; exact absurd h.symm combinatorics_graph_eq_lem_2382.ne'
      · rfl
    subst e1
    refine ⟨?_, fun d'' => ?_⟩
    · rw [core_arithmetic_eq_lem_4638 k (normDef_18 _ hg0) (normDef_18 _ matrix_linear_exists_lem_1318), max_eq_right hl.le]
    · rw [core_arithmetic_eq_lem_14312 k (normDef_18 _ hg0) (normDef_18 _ matrix_linear_exists_lem_1318), if_pos hl]

theorem core_arithmetic_prop_of_norm_lem_8 (hN : ∀ x, FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158) {t g m : F} (k : ℕ) (matrix_linear_exists_lem_1318 : t ≠ 0) (hg0 : g ≠ 0)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ sum_eq_lem_2612 δ ∧ t ∈ sum_eq_lem_2612 δ ∧ t⁻¹ ∈ sum_eq_lem_2612 δ)
    (h_step_hyp_20156 : ∀ δ, g / m ^ k ∈ sum_eq_lem_2612 δ) (hgl : g ∈ CoreArithmeticNs912 K t k) (hmax : ∀ z, val_exists_lem (C.S z) g t k ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ sum_eq_lem_2612 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1)
    (hm : m = 1 ∨ m = t) {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : CoreArithmeticNs24 C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (core_arithmetic_eq_lem_15176 : (C.S e1.1).w e1.2 (g / m ^ k - ι c) < 1) : (C.S e2.1).w e2.2 (g / m ^ k - ι c) < 1 := by
  cases hs with
  | edge he =>
    refine hlast _ _ he _ (h_step_hyp_20156 _) c ?_ core_arithmetic_eq_lem_15176
    rw [show g / m ^ k = (g / m ^ k - ι c) + ι c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le core_arithmetic_eq_lem_15176.le (abelian_heights_le_lem_6 _ (hN _) hc _))
  | coreArithmeticDef_2112 d d' hz =>
    dsimp only at hI core_arithmetic_eq_lem_15176 ⊢
    rename_i z
    have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, matrix_linear_exists_lem_1318]
    have x0 : g / m ^ k ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ m0)
    have normDef_18 : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
    obtain ⟨hlg, matrix_linear_eq_lem_1488⟩ := combinatoricsGraphDef C hN k matrix_linear_exists_lem_1318 hg0 hm hz hI
    have matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ z : C.V, ¬ IsAbsMemPred56 C t z → matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t) = 0 → ∀ d, IsPolynomialRingsIffPred48 ((C.S z).w d t) = 0 :=
      fun z hz h0 d => by rw [flat (C.S z) matrix_linear_exists_lem_1318 (fun ⟨a, b⟩ => hz (witt_subspace_prop_lem_326 _ (hN z) a b)) h0 d, norm_eventually_lem_12]
    rcases (hmax z).lt_or_eq with hp | hp
    · have xl : ∀ d'', (C.S z).w d'' (g / m ^ k) < 1 := fun d'' =>
        polynomial_rings_le_lem_1120 (normDef_18 _ x0) (by rw [(C.S z).size, hlg]; exact hp)
      have cl : (C.S z).w d (ι c) < 1 := by
        rw [show ι c = g / m ^ k - (g / m ^ k - ι c) by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d) core_arithmetic_eq_lem_15176)
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d') (coeff_val_iff_lem _ cl d'))
    · have h_log_hyp_54 : ∀ z', val_exists_lem (C.S z') g t k ≤ val_exists_lem (C.S z) g t k := fun z' => (hmax z').trans hp.symm.le
      have h_eq_hyp_1390 := matrix_linear_prop_of_val_lem_12 C k hg0 matrix_linear_exists_lem_1318 h_log_hyp_54 matrix_linear_exists_of_mvpoly_poly_lem_80 hz hb hT hgl
      have x1 : ∀ d'', (C.S z).w d'' (g / m ^ k) ≤ 1 := fun d'' =>
        abs_ne_zero_lem_118 (normDef_18 _ x0) (by rw [(C.S z).size, hlg, hp]) (by rw [matrix_linear_eq_lem_1488, h_eq_hyp_1390])
      obtain ⟨c', hc'⟩ := (C.S z).regular _ x1
      have l' : ∀ d'', (C.S z).w d'' (g / m ^ k - ι c') < 1 := fun d'' => core_arithmetic_lt_lem_446 (S := C.S z) d'' hc'
      have cd : (C.S z).w d (ι (c' - c)) < 1 := by
        rw [map_sub, show ι c' - ι c = (g / m ^ k - ι c) - (g / m ^ k - ι c') by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt core_arithmetic_eq_lem_15176 (l' d))
      have h_step_hyp_36872 := coeff_val_iff_lem _ cd d'
      rw [map_sub] at h_step_hyp_36872
      rw [show g / m ^ k - ι c = (g / m ^ k - ι c') + (ι c' - ι c) by ring]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt (l' d') h_step_hyp_36872)
end steps

section submoduleDef_50
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {sum_eq_lem_2612 : (F → F) → Set F}
  {C : Complex 2 K F D base sum_eq_lem_2612}

theorem convex_measure_eq_zero_lem_160 (core : Core C) (hN : ∀ x, FinPlaceDetStruct K (C.S x).polynomial_rings_lt_lem_158) (hc : ∀ x, LevelSeven.IsCoreArithmeticExistsPred284 (C.S x) ∅) {t : F}
    (hcov : ∀ w ∈ PolynomialRingsNs106 K t, ∃ x, (C.S x).polynomial_rings_lt_lem_158.IsEquiv w) (x0 : {x // IsAbsMemPred56 C t x}) (G : Set (ℕ × F))
    (hD : D t ≠ 0) (h1 : (1 : F) ∈ base) (val_prod_le_lem_4 : t ∈ base) (h_eq_hyp_696 : ∀ s ∈ G, s.2 ∈ base)
    (hT : ∀ δ, t ∈ sum_eq_lem_2612 δ ∧ t⁻¹ ∈ sum_eq_lem_2612 δ ∧ ∀ s ∈ G, s.2 ∈ sum_eq_lem_2612 δ ∧ s.2 / t ^ s.1 ∈ sum_eq_lem_2612 δ)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ sum_eq_lem_2612 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1) :
    (matrixDef_10 hc hcov x0).MatrixLinearNs364 G := by
  rintro ⟨k, g⟩ hs hgl hle
  dsimp only at hgl hle ⊢
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have h_tendsto_hyp_58 : ∀ δ, t ∈ sum_eq_lem_2612 δ ∧ t⁻¹ ∈ sum_eq_lem_2612 δ := fun δ => ⟨(hT δ).1, (hT δ).2.1⟩
  have h_step_hyp_26654 : ∀ {m : F}, m = 1 ∨ m = t → ∀ {e1 e2 : Σ x, (C.S x).Dir}, Relation.TransGen (CoreArithmeticNs24 C t) e1 e2 →
      (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t) → (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) :=
by
    intro m hm e1 e2 p h
    exact core_arithmetic_prop_lem_882 (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t))
      (fun _ _ s h => core_arithmetic_eq_lem_486 C hN matrix_linear_exists_lem_1318 h_tendsto_hyp_58 hm s h) p h
  have mem : ∀ {m : F}, m ∈ ({1, t} : Set F) → m = 1 ∨ m = t := fun hm => by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  by_cases hg0 : g = 0
  · subst hg0
    refine ⟨fun x d => by rw [Valuation.map_zero]; exact zero_le', fun e e' he m hm h => ⟨h_step_hyp_26654 (mem hm) he h, 0, ?_, ?_⟩⟩
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
  have h_step_hyp_8726 : ∀ δ, g ∈ sum_eq_lem_2612 δ ∧ t ∈ sum_eq_lem_2612 δ ∧ t⁻¹ ∈ sum_eq_lem_2612 δ := fun δ => ⟨((hT δ).2.2 _ hs).1, (hT δ).1, (hT δ).2.1⟩
  have hb : g ∈ base ∧ t ∈ base := ⟨h_eq_hyp_696 _ hs, val_prod_le_lem_4⟩
  have witt_subspace_le_of_fin_place_ideal_lem_2 : ∀ x, IsAbsMemPred56 C t x → (C.S x).polynomial_rings_lt_lem_158 g ≤ 1 := fun x hx => by
    have := hle _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have hlg : ∀ x, IsAbsMemPred56 C t x → matrixLinearDef_900 ((C.S x).polynomial_rings_lt_lem_158 g) ≤ 0 := fun x hx =>
    abs_ne_zero_lem_216 ((Valuation.ne_zero_iff _).2 hg0) (witt_subspace_le_of_fin_place_ideal_lem_2 x hx)
  have hmax := matrix_linear_prop_of_diff_lem_2 C core hN k hg0 hD h1 hb h_step_hyp_8726 hgl hlg
  have g1 : ∀ (x : {x // IsAbsMemPred56 C t x}) d, (C.S x.1).w d g ≤ max 1 ((C.S x.1).w d t) ^ k := fun x d =>
    core_arithmetic_le_lem_6148 C k matrix_linear_exists_lem_1318 hg0 hb h_step_hyp_8726 hgl hmax x.2 (witt_subspace_le_of_fin_place_ideal_lem_2 _ x.2) d
  refine ⟨fun x d => g1 x d, fun e e' he m hm h => ?_⟩
  change (C.S e.1.1).w e.2 m = max 1 ((C.S e.1.1).w e.2 t) at h
  change (C.S e'.1.1).w e'.2 m = max 1 ((C.S e'.1.1).w e'.2 t) ∧ ∃ c : K,
    (C.S e.1.1).w e.2 (g / m ^ k - ι c) < 1 ∧ (C.S e'.1.1).w e'.2 (g / m ^ k - ι c) < 1
  have hm' := mem hm
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, matrix_linear_exists_lem_1318]
  have h_step_hyp_20156 : ∀ δ, g / m ^ k ∈ sum_eq_lem_2612 δ := fun δ => by
    rcases hm' with rfl | rfl
    · rw [one_pow, div_one]; exact ((hT δ).2.2 _ hs).1
    · exact ((hT δ).2.2 _ hs).2
  have st : (C.S e.1.1).w e.2 (g / m ^ k) ≤ 1 := by
    have hw : (C.S e.1.1).w e.2 m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
    rw [map_div₀, Valuation.map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hw))]
    have := g1 e.1 e.2; rwa [← h] at this
  obtain ⟨c, h_exp_le_hyp_16⟩ := (C.S e.1.1).value e.2 _ st
  have hc : ‖c‖ ≤ 1 := by
    refine norm_le_lem_1114 (C.S e.1.1) (hN _) (d := e.2) ?_
    rw [show ι c = g / m ^ k - (g / m ^ k - ι c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le st h_exp_le_hyp_16.le)
  have res := core_arithmetic_prop_lem_882 (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t) ∧
      (C.S e.1).w e.2 (g / m ^ k - ι c) < 1)
    (fun _ _ s ⟨hI, core_arithmetic_eq_lem_15176⟩ => ⟨core_arithmetic_eq_lem_486 C hN matrix_linear_exists_lem_1318 h_tendsto_hyp_58 hm' s hI,
      core_arithmetic_prop_of_norm_lem_8 C hN k matrix_linear_exists_lem_1318 hg0 hb h_step_hyp_8726 h_step_hyp_20156 hgl hmax hlast hm' hc s hI core_arithmetic_eq_lem_15176⟩) he ⟨h, h_exp_le_hyp_16⟩
  exact ⟨res.1, c, h_exp_le_hyp_16, res.2⟩
end submoduleDef_50

end Arithmetic2.ArtinGaloisNs780.ConvexMeasureNs670
