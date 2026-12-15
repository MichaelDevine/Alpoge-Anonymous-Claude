import Proofs.CoreArithmetic.CoreArithmeticNs2090ArtinGalois1108

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs1250
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780 Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2938 Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs2090

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem core_arithmetic_le_lem_1328 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  rcases (artin_galois_le_of_val_lem ha hb).1 h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem abs_ne_zero_lem_144 {a b : Γ} (ha : a ≠ 0) (h : b = 0 ∨ matrixLinearDef_900 b < matrixLinearDef_900 a) : b < a := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.2 ha
  · by_cases hb : b = 0
    · rw [hb]; exact zero_lt_iff.2 ha
    exact lt_of_le_of_ne ((artin_galois_le_of_val_lem hb ha).2 (Or.inl h)) fun e => by rw [e] at h; exact lt_irrefl _ h

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (S : CoreArithmeticNs212 2 K F D) {g h : F} (hg : g ≠ 0) (hh : S.polynomial_rings_lt_lem_158 h = 0 ∨ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 h) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g)) :
    S.polynomial_rings_lt_lem_158 (g + h) = S.polynomial_rings_lt_lem_158 g ∧ ∀ d, S.w d (g + h) = S.w d g := by
  have l := abs_ne_zero_lem_144 ((Valuation.ne_zero_iff _).2 hg) hh
  exact ⟨S.polynomial_rings_lt_lem_158.map_add_eq_of_lt_left l, fun d => (S.w d).map_add_eq_of_lt_left (core_arithmetic_lt_lem_164 (S := S) d l)⟩

variable {base : Set F} {sum_eq_lem_2612 : (F → F) → Set F}

theorem core_arithmetic_lt_lem_166 (C : Complex 2 K F D base sum_eq_lem_2612) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (matrix_linear_exists_lem_1318 : t ≠ 0)
    (hT : g ∈ sum_eq_lem_2612 ((C.S z).δ d) ∧ t ∈ sum_eq_lem_2612 ((C.S z).δ d)) (h0 : matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t) = 0) :
    ∃ len : ℝ, 0 < len ∧ val_exists_lem (C.S z') g t k =
      val_exists_lem (C.S z) g t k - len * (IsPolynomialRingsIffPred48 ((C.S z).w d g) - k * min 0 (IsPolynomialRingsIffPred48 ((C.S z).w d t)) : ℤ) := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have measurableDef_2 := (hl t hT.2).2.1
  rw [(C.S z').size, (C.S z).size] at eg measurableDef_2
  refine ⟨len, hlen, ?_⟩
  unfold val_exists_lem
  rw [eg, measurableDef_2, h0, max_self]
  rcases le_total 0 (IsPolynomialRingsIffPred48 ((C.S z).w d t)) with h | h
  · rw [min_eq_left h, max_eq_left (by nlinarith [show (0 : ℝ) ≤ IsPolynomialRingsIffPred48 ((C.S z).w d t) by exact_mod_cast h])]
    push_cast; ring
  · rw [min_eq_right h, max_eq_right (by nlinarith [show (IsPolynomialRingsIffPred48 ((C.S z).w d t) : ℝ) ≤ 0 by exact_mod_cast h])]
    push_cast; ring

theorem core_arithmetic_prop_lem_3104 (C : Complex 2 K F D base sum_eq_lem_2612) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (matrix_linear_exists_lem_1318 : t ≠ 0) (val_prod_le_lem_4 : t ∈ base) (hT : g ∈ sum_eq_lem_2612 ((C.S z).δ d) ∧ t ∈ sum_eq_lem_2612 ((C.S z).δ d) ∧ t⁻¹ ∈ sum_eq_lem_2612 ((C.S z).δ d))
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t) = 0 → ∀ d, IsPolynomialRingsIffPred48 ((C.S z).w d t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → val_exists_lem (C.S z') g t k ≤ val_exists_lem (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, Place K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    0 ≤ convex_measure_prop_of_zmod_lem_244 (C.S z) g t k d := by
  have mkPlacedTensor : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := core_arithmetic_lt_lem_652 C he k hg0 matrix_linear_exists_lem_1318 hT matrix_linear_exists_of_mvpoly_poly_lem_80
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ convex_measure_prop_of_zmod_lem_244 (C.S z) g t k d := by
      by_contra h; push_neg at h; nlinarith
    exact_mod_cast this
  · have matrix_linear_mem_lem_2394 := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have core_arithmetic_prop_lem_698 := (hR' t (hR t val_prod_le_lem_4).1).2.2
    have sum_mem_lem_736 := (hR' t⁻¹ (hR t val_prod_le_lem_4).2).2.2
    rw [map_inv₀, polynomial_rings_eq_lem_1778 (mkPlacedTensor d)] at sum_mem_lem_736
    have : IsPolynomialRingsIffPred48 ((C.S z).w d t) = 0 := by omega
    unfold convex_measure_prop_of_zmod_lem_244; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact matrix_linear_mem_lem_2394
  · have hP : Place K u := ⟨hu1, hu2⟩
    have complexAnalyticDef_138 := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨measurableDef_2, core_arithmetic_eq_lem_1284⟩ := hu t hT.2.1
    obtain ⟨-, hi1⟩ := hu t⁻¹ hT.2.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    unfold convex_measure_prop_of_zmod_lem_244; rw [eg]
    rcases lt_trichotomy (matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t)) 0 with h | h | h
    · rw [if_neg (not_lt.2 h.le)]
      have := core_arithmetic_eq_lem_1284 (polynomial_rings_le_lem_1120 (mkPlacedTensor d) (by rw [(C.S z).size]; exact h)).le
      rw [max_eq_left this, one_pow] at complexAnalyticDef_138
      simpa using abs_ne_zero_lem_66 (un g hg0) (hu1 g) complexAnalyticDef_138
    · rw [if_neg (by rw [h]; exact lt_irrefl _)]
      have := core_arithmetic_eq_lem_1284 (abs_ne_zero_lem_118 (mkPlacedTensor d) (by rw [(C.S z).size, h]) (by rw [matrix_linear_exists_of_mvpoly_poly_lem_80 h d]))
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

theorem core_arithmetic_prop_lem_632 (C : Complex 2 K F D base sum_eq_lem_2612) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (matrix_linear_exists_lem_1318 : t ≠ 0) (val_prod_le_lem_4 : t ∈ base) (hT : g ∈ sum_eq_lem_2612 ((C.S z).δ d) ∧ t ∈ sum_eq_lem_2612 ((C.S z).δ d))
    (h0 : matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → val_exists_lem (C.S z') g t k ≤ val_exists_lem (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, Place K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    k * min 0 (IsPolynomialRingsIffPred48 ((C.S z).w d t)) ≤ IsPolynomialRingsIffPred48 ((C.S z).w d g) := by
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := core_arithmetic_lt_lem_166 C he k hg0 matrix_linear_exists_lem_1318 hT h0
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ ((IsPolynomialRingsIffPred48 ((C.S z).w d g) - k * min 0 (IsPolynomialRingsIffPred48 ((C.S z).w d t)) : ℤ) : ℝ) := by
      by_contra h; push_neg at h; nlinarith
    have h2 : 0 ≤ IsPolynomialRingsIffPred48 ((C.S z).w d g) - k * min 0 (IsPolynomialRingsIffPred48 ((C.S z).w d t)) := by exact_mod_cast this
    omega
  · have matrix_linear_mem_lem_2394 := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have core_arithmetic_prop_lem_698 := (hR' t (hR t val_prod_le_lem_4).1).2.2
    have : min 0 (IsPolynomialRingsIffPred48 ((C.S z).w d t)) = 0 := min_eq_left core_arithmetic_prop_lem_698
    rw [this, mul_zero]; exact matrix_linear_mem_lem_2394
  · have hP : Place K u := ⟨hu1, hu2⟩
    have complexAnalyticDef_138 := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨measurableDef_2, -⟩ := hu t hT.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    rw [eg, measurableDef_2]
    rcases le_total 0 (IsPolynomialRingsIffPred48 (u t)) with h | h
    · rw [min_eq_left h, mul_zero]
      rw [max_eq_left (abs_ne_zero_lem_118 (un t matrix_linear_exists_lem_1318) (by rw [hu1]) h), one_pow] at complexAnalyticDef_138
      exact abs_ne_zero_lem_66 (un g hg0) (hu1 g) complexAnalyticDef_138
    · rw [min_eq_right h]
      rw [max_eq_right (core_arithmetic_le_lem_6664 (un t matrix_linear_exists_lem_1318) (hu1 t) h)] at complexAnalyticDef_138
      rcases (artin_galois_le_of_val_lem (un g hg0) (pow_ne_zero _ (un t matrix_linear_exists_lem_1318))).1 complexAnalyticDef_138 with h' | ⟨-, h'⟩
      · rw [hu1, card_eq_lem_550 (un t matrix_linear_exists_lem_1318), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
      · rw [abs_ne_zero_lem_230 (un t matrix_linear_exists_lem_1318)] at h'; exact h'

theorem core_arithmetic_eq_zero_lem_206 (S : CoreArithmeticNs212 2 K F D) {g t : F} (k : ℕ) (nonneg : ∀ d, 0 ≤ convex_measure_prop_of_zmod_lem_244 S g t k d) : ∀ d, convex_measure_prop_of_zmod_lem_244 S g t k d = 0 := by
  have fg := S.fin g
  have scheme_eq_lem_284 := S.fin t
  have fin : (Function.support fun d => convex_measure_prop_of_zmod_lem_244 S g t k d).Finite := by
    refine (fg.union scheme_eq_lem_284).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [convex_measure_prop_of_zmod_lem_244, h.1, h.2])
  have sum : ∑ᶠ d, convex_measure_prop_of_zmod_lem_244 S g t k d = 0 := by
    unfold convex_measure_prop_of_zmod_lem_244
    by_cases h : 0 < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (scheme_eq_lem_284.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => IsPolynomialRingsIffPred48 (S.w d t)) (k : ℤ), S.sum g, S.sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact S.sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

section lin_indep_exists_lem
variable (C : Complex 2 K F D base sum_eq_lem_2612) (IsCoreArithmeticEqPred2136 : (F → F) → F) (t : F) (k : ℕ) (θ : ℝ)

def coreArithmeticDef_1362 (z : C.V) : ℝ := if IsCoreArithmeticEqPred2136 (C.S z).δ0 = 0 then θ else val_exists_lem (C.S z) (IsCoreArithmeticEqPred2136 (C.S z).δ0) t k

structure ConvexMeasureNs1988 : Prop where
  tm : ∀ δ, IsCoreArithmeticEqPred2136 δ ∈ sum_eq_lem_2612 δ ∧ t ∈ sum_eq_lem_2612 δ ∧ t⁻¹ ∈ sum_eq_lem_2612 δ
  polynomial_rings_eq_lem_3886 : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) → IsCoreArithmeticEqPred2136 δ ∈ R
  pl : ∀ (δ : F → F) (u : Valuation F Γ), Place K u → (∀ x, u (δ x) ≤ u x) → u (IsCoreArithmeticEqPred2136 δ) ≤ max 1 (u t) ^ k
  cl : ∀ z (d : (C.S z).Dir), (C.S z).polynomial_rings_lt_lem_158 (IsCoreArithmeticEqPred2136 ((C.S z).δ d) - IsCoreArithmeticEqPred2136 (C.S z).δ0) = 0 ∨
    matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 (IsCoreArithmeticEqPred2136 ((C.S z).δ d) - IsCoreArithmeticEqPred2136 (C.S z).δ0)) ≤ θ + k * max 0 (matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t))
end lin_indep_exists_lem

variable {C : Complex 2 K F D base sum_eq_lem_2612} {IsCoreArithmeticEqPred2136 : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem core_arithmetic_eq_lem_24780 (hF : ConvexMeasureNs1988 C IsCoreArithmeticEqPred2136 t k θ) {z : C.V} (h0 : IsCoreArithmeticEqPred2136 (C.S z).δ0 ≠ 0)
    (hM : θ < val_exists_lem (C.S z) (IsCoreArithmeticEqPred2136 (C.S z).δ0) t k) (d : (C.S z).Dir) :
    (C.S z).polynomial_rings_lt_lem_158 (IsCoreArithmeticEqPred2136 ((C.S z).δ d)) = (C.S z).polynomial_rings_lt_lem_158 (IsCoreArithmeticEqPred2136 (C.S z).δ0) ∧
      ∀ d', (C.S z).w d' (IsCoreArithmeticEqPred2136 ((C.S z).δ d)) = (C.S z).w d' (IsCoreArithmeticEqPred2136 (C.S z).δ0) := by
  have := matrix_linear_prop_of_mvpoly_poly_lem_2 (C.S z) h0 (h := IsCoreArithmeticEqPred2136 ((C.S z).δ d) - IsCoreArithmeticEqPred2136 (C.S z).δ0) (by
    rcases hF.cl z d with h | h
    · exact Or.inl h
    · right; unfold val_exists_lem at hM; linarith)
  rwa [add_sub_cancel] at this

theorem core_arithmetic_le_lem_2032 (hF : ConvexMeasureNs1988 C IsCoreArithmeticEqPred2136 t k θ) (z : C.V) (d : (C.S z).Dir) (hd : IsCoreArithmeticEqPred2136 ((C.S z).δ d) ≠ 0) :
    val_exists_lem (C.S z) (IsCoreArithmeticEqPred2136 ((C.S z).δ d)) t k ≤ max (coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z) θ := by
  have e : IsCoreArithmeticEqPred2136 ((C.S z).δ d) = IsCoreArithmeticEqPred2136 (C.S z).δ0 + (IsCoreArithmeticEqPred2136 ((C.S z).δ d) - IsCoreArithmeticEqPred2136 (C.S z).δ0) := by ring
  have nd : (C.S z).polynomial_rings_lt_lem_158 (IsCoreArithmeticEqPred2136 ((C.S z).δ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 hd
  have SurjStruct4 := (C.S z).polynomial_rings_lt_lem_158.map_add (IsCoreArithmeticEqPred2136 (C.S z).δ0) (IsCoreArithmeticEqPred2136 ((C.S z).δ d) - IsCoreArithmeticEqPred2136 (C.S z).δ0)
  rw [← e] at SurjStruct4
  unfold coreArithmeticDef_1362 val_exists_lem
  rcases max_cases ((C.S z).polynomial_rings_lt_lem_158 (IsCoreArithmeticEqPred2136 (C.S z).δ0)) ((C.S z).polynomial_rings_lt_lem_158 (IsCoreArithmeticEqPred2136 ((C.S z).δ d) - IsCoreArithmeticEqPred2136 (C.S z).δ0)) with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm] at SurjStruct4
    by_cases h0 : IsCoreArithmeticEqPred2136 (C.S z).δ0 = 0
    · rw [h0, map_zero] at SurjStruct4; exact absurd (le_antisymm SurjStruct4 zero_le') nd
    · rw [if_neg h0]
      have := core_arithmetic_le_lem_1328 nd ((Valuation.ne_zero_iff _).2 h0) SurjStruct4
      exact le_max_of_le_left (by linarith)
  · rw [hm] at SurjStruct4
    have matrix_linear_eq_zero_lem_434 : (C.S z).polynomial_rings_lt_lem_158 (IsCoreArithmeticEqPred2136 ((C.S z).δ d) - IsCoreArithmeticEqPred2136 (C.S z).δ0) ≠ 0 := fun e0 => by
      rw [e0] at SurjStruct4; exact nd (le_antisymm SurjStruct4 zero_le')
    have l1 := core_arithmetic_le_lem_1328 nd matrix_linear_eq_zero_lem_434 SurjStruct4
    rcases hF.cl z d with h | h
    · exact absurd h matrix_linear_eq_zero_lem_434
    · exact le_max_of_le_right (by linarith)

theorem core_arithmetic_eq_zero_lem_320 (hF : ConvexMeasureNs1988 C IsCoreArithmeticEqPred2136 t k θ) {z : C.V} (matrix_linear_exists_lem_1318 : t ≠ 0) (val_prod_le_lem_4 : t ∈ base)
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t) = 0 → ∀ d, IsPolynomialRingsIffPred48 ((C.S z).w d t) = 0)
    (hM : θ < coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z) (hmax : ∀ z', coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z' ≤ coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z) :
    (∀ d, convex_measure_prop_of_zmod_lem_244 (C.S z) (IsCoreArithmeticEqPred2136 (C.S z).δ0) t k d = 0) ∧
      ∀ z' d d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z' = coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z := by
  have h0 : IsCoreArithmeticEqPred2136 (C.S z).δ0 ≠ 0 := fun h => by unfold coreArithmeticDef_1362 at hM; rw [if_pos h] at hM; exact lt_irrefl _ hM
  have core_arithmetic_le_lem_5014 : coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z = val_exists_lem (C.S z) (IsCoreArithmeticEqPred2136 (C.S z).δ0) t k := by unfold coreArithmeticDef_1362; rw [if_neg h0]
  rw [core_arithmetic_le_lem_5014] at hM hmax
  have cd := core_arithmetic_eq_lem_24780 hF h0 hM
  have nd : ∀ d, IsCoreArithmeticEqPred2136 ((C.S z).δ d) ≠ 0 := fun d h => by
    have := (cd d).1; rw [h, map_zero] at this; exact h0 ((Valuation.zero_iff _).1 this.symm)
  have pd : ∀ d, val_exists_lem (C.S z) (IsCoreArithmeticEqPred2136 ((C.S z).δ d)) t k = val_exists_lem (C.S z) (IsCoreArithmeticEqPred2136 (C.S z).δ0) t k := fun d => by
    unfold val_exists_lem; rw [(cd d).1]
  have log_eventually_lem_8 : ∀ d z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → val_exists_lem (C.S z') (IsCoreArithmeticEqPred2136 ((C.S z).δ d)) t k ≤ val_exists_lem (C.S z) (IsCoreArithmeticEqPred2136 ((C.S z).δ d)) t k := by
    intro d z' d' he
    have h_step_hyp_21206 : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
    rw [pd d, h_step_hyp_21206]
    refine (core_arithmetic_le_lem_2032 hF z' d' (h_step_hyp_21206 ▸ nd d)).trans (max_le (hmax z') hM.le)
  have nonneg : ∀ d, 0 ≤ convex_measure_prop_of_zmod_lem_244 (C.S z) (IsCoreArithmeticEqPred2136 (C.S z).δ0) t k d := fun d => by
    have := core_arithmetic_prop_lem_3104 C d k (nd d) matrix_linear_exists_lem_1318 val_prod_le_lem_4 (hF.tm _) matrix_linear_exists_of_mvpoly_poly_lem_80 (log_eventually_lem_8 d)
      (fun R hR hR' => hF.polynomial_rings_eq_lem_3886 R hR _ hR') (fun u hu hu' => hF.pl _ u hu hu')
    unfold convex_measure_prop_of_zmod_lem_244 at this ⊢; rwa [(cd d).2 d] at this
  have zero := core_arithmetic_eq_zero_lem_206 (C.S z) k nonneg
  refine ⟨zero, fun z' d d' he => le_antisymm (core_arithmetic_le_lem_5014 ▸ hmax z') ?_⟩
  have h_step_hyp_21206 : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
  obtain ⟨len, -, e⟩ := core_arithmetic_lt_lem_652 C he k (nd d) matrix_linear_exists_lem_1318 (hF.tm _) matrix_linear_exists_of_mvpoly_poly_lem_80
  have h_step_hyp_21172 : convex_measure_prop_of_zmod_lem_244 (C.S z) (IsCoreArithmeticEqPred2136 ((C.S z).δ d)) t k d = 0 := by
    have := zero d; unfold convex_measure_prop_of_zmod_lem_244 at this ⊢; rwa [(cd d).2 d]
  rw [h_step_hyp_21172, Int.cast_zero, mul_zero, sub_zero, pd d] at e
  have := core_arithmetic_le_lem_2032 hF z' d' (h_step_hyp_21206 ▸ nd d)
  rw [← h_step_hyp_21206, e] at this
  rw [core_arithmetic_le_lem_5014]
  rcases le_max_iff.1 this with h | h
  · exact h
  · exact absurd h (not_le.2 hM)

theorem core_arithmetic_exists_lem_378 (hF : ConvexMeasureNs1988 C IsCoreArithmeticEqPred2136 t k θ) (matrix_linear_exists_lem_1318 : t ≠ 0) (val_prod_le_lem_4 : t ∈ base)
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ z : C.V, ¬ IsAbsMemPred56 C t z → matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t) = 0 → ∀ d, IsPolynomialRingsIffPred48 ((C.S z).w d t) = 0) {z : C.V}
    (hM : θ < coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z) (hmax : ∀ z', coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z' ≤ coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z) {x0 : C.V} (hx0 : IsAbsMemPred56 C t x0) :
    ∃ x, IsAbsMemPred56 C t x ∧ coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ x = coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z := by
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      (∃ x, IsAbsMemPred56 C t x ∧ coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ x = coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z) ∨ coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ y = coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z := by
    intro y hy
    induction hy with
    | refl => exact Or.inr rfl
    | @tail y y' _ h_step_hyp_19990 ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases core_arithmetic_eq_lem_15176 : IsAbsMemPred56 C t y
        · exact Or.inl ⟨y, core_arithmetic_eq_lem_15176, h⟩
        · obtain ⟨d, d', he⟩ := h_step_hyp_19990
          right
          have := (core_arithmetic_eq_zero_lem_320 hF matrix_linear_exists_lem_1318 val_prod_le_lem_4 (matrix_linear_exists_of_mvpoly_poly_lem_80 y core_arithmetic_eq_lem_15176) (by rw [h]; exact hM) (fun z' => by rw [h]; exact hmax z')).2 y' d d' he
          rw [this, h]
  rcases key x0 (combinatorics_graph_exists_lem_290 C _ _) with h | h
  · exact h
  · exact ⟨x0, hx0, h⟩

theorem core_arithmetic_le_lem_1288 {t : F} {w : Valuation F Γ} (hw : w ∈ PolynomialRingsNs106 K t) (c : K) : 1 ≤ w (t - ι c) := by
  have e := hw.2 (Polynomial.X - Polynomial.C c)
  have h1 : (1 : ℕ) ∈ (Polynomial.X - Polynomial.C c).support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
      if_neg one_ne_zero, sub_zero]; exact one_ne_zero
  have := Finset.le_sup (f := fun n => w (ι ((Polynomial.X - Polynomial.C c).coeff n))) h1
  rw [← e] at this
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero,
    map_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  exact this

theorem both (S : CoreArithmeticNs212 2 K F D) {A B : F} {M : ℝ} (hA : A ≠ 0) (h_mem_hyp_2498 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 A) = M) (hM : 0 < M)
    (hB : B = 0 ∨ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 B) ≤ M) (hs : S.polynomial_rings_lt_lem_158 (A + B) ≤ 1) : B ≠ 0 ∧ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 B) = M := by
  have norm_le_lem : S.polynomial_rings_lt_lem_158 A ≠ 0 := (Valuation.ne_zero_iff _).2 hA
  by_contra hc
  have lt : S.polynomial_rings_lt_lem_158 B = 0 ∨ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 B) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 A) := by
    by_cases matrix_linear_eq_lem_4104 : B = 0
    · exact Or.inl (by rw [matrix_linear_eq_lem_4104, map_zero])
    · right; rcases hB with h | h
      · exact absurd h matrix_linear_eq_lem_4104
      · rw [h_mem_hyp_2498]; exact lt_of_le_of_ne h fun e => hc ⟨matrix_linear_eq_lem_4104, e⟩
  have := (matrix_linear_prop_of_mvpoly_poly_lem_2 S hA lt).1
  rw [this] at hs
  have := abs_ne_zero_lem_216 norm_le_lem hs
  linarith

theorem wittMvpolyPolyDef_78 {h_step_hyp_36182 : (F → F) → F} (hF : ConvexMeasureNs1988 C IsCoreArithmeticEqPred2136 t 3 θ) (hF' : ConvexMeasureNs1988 C h_step_hyp_36182 t 3 θ) (hθ : θ < 0) (matrix_linear_exists_lem_1318 : t ≠ 0)
    (val_prod_le_lem_4 : t ∈ base) {x : C.V} (hx : IsAbsMemPred56 C t x) {M : ℝ} (hM : 0 < M)
    (hY : ∀ z, coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t 3 θ z ≤ M) (hY' : ∀ z, coreArithmeticDef_1362 C h_step_hyp_36182 t 3 θ z ≤ M)
    (hat : coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t 3 θ x = M ∨ coreArithmeticDef_1362 C h_step_hyp_36182 t 3 θ x = M)
    (hs : (C.S x).polynomial_rings_lt_lem_158 (t ^ 7 * IsCoreArithmeticEqPred2136 (C.S x).δ0 + h_step_hyp_36182 (C.S x).δ0) ≤ 1) : False := by
  set S := C.S x with hS
  have t1 : S.polynomial_rings_lt_lem_158 t = 1 := poly_eq_lem_326 hx
  have convexMeasureDef_642 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 t) = 0 := by rw [t1, matrix_linear_eq_zero_lem_146]
  have mkPlacedTensor : ∀ d, S.w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 matrix_linear_exists_lem_1318
  have h_step_hyp_50204 : ∀ g : F, val_exists_lem S g t 3 = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) := fun g => by unfold val_exists_lem; rw [convexMeasureDef_642, max_self, mul_zero, sub_zero]
  have artinGaloisDef_1418 : ∀ (G : (F → F) → F), G S.δ0 ≠ 0 → coreArithmeticDef_1362 C G t 3 θ x = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (G S.δ0)) := fun G h => by
    unfold coreArithmeticDef_1362; rw [if_neg h, h_step_hyp_50204]
  have linear_recurrence_eq_lem_96 : ∀ (G : (F → F) → F), G S.δ0 = 0 ∨ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (G S.δ0)) ≤ coreArithmeticDef_1362 C G t 3 θ x := fun G => by
    by_cases h : G S.δ0 = 0
    · exact Or.inl h
    · exact Or.inr (artinGaloisDef_1418 G h).ge
  have matrix_linear_eq_lem_1684 : ∀ g : F, S.polynomial_rings_lt_lem_158 (t ^ 7 * g) = S.polynomial_rings_lt_lem_158 g := fun g => by rw [map_mul, map_pow, t1, one_pow, one_mul]
  obtain ⟨IsPolynomialRingsExistsPred146, SchemesCurvesAlgebraNs, h_step_hyp_26196, h_step_hyp_40302⟩ : IsCoreArithmeticEqPred2136 S.δ0 ≠ 0 ∧ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (IsCoreArithmeticEqPred2136 S.δ0)) = M ∧ h_step_hyp_36182 S.δ0 ≠ 0 ∧ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (h_step_hyp_36182 S.δ0)) = M := by
    rcases hat with h | h
    · have h0 : IsCoreArithmeticEqPred2136 S.δ0 ≠ 0 := fun e => by unfold coreArithmeticDef_1362 at h; rw [if_pos e] at h; linarith
      have hm : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (IsCoreArithmeticEqPred2136 S.δ0)) = M := by rw [← artinGaloisDef_1418 _ h0]; exact h
      have := both S (A := t ^ 7 * IsCoreArithmeticEqPred2136 S.δ0) (B := h_step_hyp_36182 S.δ0) (mul_ne_zero (pow_ne_zero _ matrix_linear_exists_lem_1318) h0) (by rw [matrix_linear_eq_lem_1684, hm]) hM
        (by rcases linear_recurrence_eq_lem_96 h_step_hyp_36182 with e | e; exact Or.inl e; exact Or.inr (e.trans (hY' x))) hs
      exact ⟨h0, hm, this⟩
    · have h0 : h_step_hyp_36182 S.δ0 ≠ 0 := fun e => by unfold coreArithmeticDef_1362 at h; rw [if_pos e] at h; linarith
      have hm : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (h_step_hyp_36182 S.δ0)) = M := by rw [← artinGaloisDef_1418 _ h0]; exact h
      have := both S (A := h_step_hyp_36182 S.δ0) (B := t ^ 7 * IsCoreArithmeticEqPred2136 S.δ0) h0 hm hM
        (by rcases linear_recurrence_eq_lem_96 IsCoreArithmeticEqPred2136 with e | e
            · exact Or.inl (by rw [e, mul_zero])
            · exact Or.inr (by rw [matrix_linear_eq_lem_1684]; exact e.trans (hY x))) (by rwa [add_comm])
      have IsPolynomialRingsExistsPred146 : IsCoreArithmeticEqPred2136 S.δ0 ≠ 0 := fun e => this.1 (by rw [e, mul_zero])
      exact ⟨IsPolynomialRingsExistsPred146, by rw [← matrix_linear_eq_lem_1684]; exact this.2, h0, hm⟩
  have absDef_262 : ∀ (G : (F → F) → F), ConvexMeasureNs1988 C G t 3 θ → G S.δ0 ≠ 0 → matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (G S.δ0)) = M →
      (∀ z, coreArithmeticDef_1362 C G t 3 θ z ≤ M) → ∀ d, 3 * min 0 (IsPolynomialRingsIffPred48 (S.w d t)) ≤ IsPolynomialRingsIffPred48 (S.w d (G S.δ0)) := by
    intro G hG matrixLinearDef_936 polynomialRingsDef_390 h_finrank_le_hyp_18 d
    have hM' : θ < val_exists_lem S (G S.δ0) t 3 := by rw [h_step_hyp_50204, polynomialRingsDef_390]; linarith
    have cd := core_arithmetic_eq_lem_24780 hG matrixLinearDef_936 hM'
    have nd : G (S.δ d) ≠ 0 := fun h => by
      have := (cd d).1; rw [h, map_zero] at this; exact matrixLinearDef_936 ((Valuation.zero_iff _).1 this.symm)
    have := core_arithmetic_prop_lem_632 C d 3 nd matrix_linear_exists_lem_1318 val_prod_le_lem_4 ⟨(hG.tm _).1, (hG.tm _).2.1⟩ convexMeasureDef_642 (fun z' d' he => by
        have h_step_hyp_21206 : S.δ d = (C.S z').δ d' := (C.edge _ _ he).1
        rw [h_step_hyp_21206]
        refine (core_arithmetic_le_lem_2032 hG z' d' (h_step_hyp_21206 ▸ nd)).trans (max_le (h_finrank_le_hyp_18 z') ?_) |>.trans (le_of_eq ?_)
        · linarith
        · rw [← h_step_hyp_21206, h_step_hyp_50204, (cd d).1, polynomialRingsDef_390])
      (fun R hR hR' => hG.polynomial_rings_eq_lem_3886 R hR _ hR') (fun u hu hu' => hG.pl _ u hu hu')
    rwa [(cd d).2 d] at this
  have h_card_subset_hyp := absDef_262 IsCoreArithmeticEqPred2136 hF IsPolynomialRingsExistsPred146 SchemesCurvesAlgebraNs hY
  have h_eq_hyp_828 := absDef_262 h_step_hyp_36182 hF' h_step_hyp_26196 h_step_hyp_40302 hY'
  have core_arithmetic_eq_lem_14846 : ∀ d, IsPolynomialRingsIffPred48 (S.w d (h_step_hyp_36182 S.δ0)) = 7 * IsPolynomialRingsIffPred48 (S.w d t) + IsPolynomialRingsIffPred48 (S.w d (IsCoreArithmeticEqPred2136 S.δ0)) := by
    intro d
    have a0 : S.w d (t ^ 7 * IsCoreArithmeticEqPred2136 S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero (pow_ne_zero _ matrix_linear_exists_lem_1318) IsPolynomialRingsExistsPred146)
    have matrix_linear_eq_lem_4104 : S.w d (h_step_hyp_36182 S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_hyp_26196
    have matrixLinearDef_1582 : IsPolynomialRingsIffPred48 (S.w d (t ^ 7 * IsCoreArithmeticEqPred2136 S.δ0)) = 7 * IsPolynomialRingsIffPred48 (S.w d t) + IsPolynomialRingsIffPred48 (S.w d (IsCoreArithmeticEqPred2136 S.δ0)) := by
      rw [map_mul, map_pow, artin_galois_ne_zero_lem_252 (pow_ne_zero _ (mkPlacedTensor d)) ((Valuation.ne_zero_iff _).2 IsPolynomialRingsExistsPred146), abs_ne_zero_lem_230 (mkPlacedTensor d)]; push_cast; ring
    rw [← matrixLinearDef_1582]
    by_contra coeff_ne_zero_of_val_lem
    have la : matrixLinearDef_900 (S.w d (t ^ 7 * IsCoreArithmeticEqPred2136 S.δ0)) = M := by rw [S.size, matrix_linear_eq_lem_1684, SchemesCurvesAlgebraNs]
    have lb : matrixLinearDef_900 (S.w d (h_step_hyp_36182 S.δ0)) = M := by rw [S.size, h_step_hyp_40302]
    have artin_galois_eq_lem_3870 : matrixLinearDef_900 (S.w d (t ^ 7 * IsCoreArithmeticEqPred2136 S.δ0 + h_step_hyp_36182 S.δ0)) ≤ 0 := by
      rw [S.size]
      by_cases z0 : t ^ 7 * IsCoreArithmeticEqPred2136 S.δ0 + h_step_hyp_36182 S.δ0 = 0
      · rw [z0, map_zero]; simp [matrixLinearDef_900]
      · exact abs_ne_zero_lem_216 ((Valuation.ne_zero_iff _).2 z0) hs
    rcases lt_or_gt_of_ne (show S.w d (t ^ 7 * IsCoreArithmeticEqPred2136 S.δ0) ≠ S.w d (h_step_hyp_36182 S.δ0) from fun e => coeff_ne_zero_of_val_lem (by rw [e])) with h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, lb] at artin_galois_eq_lem_3870; linarith
    · rw [(S.w d).map_add_eq_of_lt_left h, la] at artin_galois_eq_lem_3870; linarith
  have some : ∃ d, IsPolynomialRingsIffPred48 (S.w d t) ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨c, hc⟩ := S.regular t fun d => abs_ne_zero_lem_118 (mkPlacedTensor d) (by rw [S.size, convexMeasureDef_642]) (by rw [h d])
    exact not_lt.2 (core_arithmetic_le_lem_1288 hx c) hc
  have nonneg : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d (h_step_hyp_36182 S.δ0)) - 5 * IsPolynomialRingsIffPred48 (S.w d t) := fun d => by
    have := h_card_subset_hyp d; have := h_eq_hyp_828 d; have := core_arithmetic_eq_lem_14846 d
    rcases le_total 0 (IsPolynomialRingsIffPred48 (S.w d t)) with h | h
    · rw [min_eq_left h] at *; omega
    · rw [min_eq_right h] at *; omega
  have artinGaloisDef_670 := S.fin (h_step_hyp_36182 S.δ0)
  have scheme_eq_lem_284 := S.fin t
  have fin : (Function.support fun d => IsPolynomialRingsIffPred48 (S.w d (h_step_hyp_36182 S.δ0)) - 5 * IsPolynomialRingsIffPred48 (S.w d t)).Finite := by
    refine (artinGaloisDef_670.union scheme_eq_lem_284).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [h.1, h.2])
  have sum : ∑ᶠ d, (IsPolynomialRingsIffPred48 (S.w d (h_step_hyp_36182 S.δ0)) - 5 * IsPolynomialRingsIffPred48 (S.w d t)) = 0 := by
    rw [finsum_sub_distrib artinGaloisDef_670 (scheme_eq_lem_284.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
      ← mul_finsum (fun d => IsPolynomialRingsIffPred48 (S.w d t)) (5 : ℤ), S.sum, S.sum]; simp
  obtain ⟨d, hd⟩ := some
  have := single_le_finsum d fin nonneg
  rw [sum] at this
  have := h_card_subset_hyp d; have := h_eq_hyp_828 d; have := core_arithmetic_eq_lem_14846 d
  rcases le_total 0 (IsPolynomialRingsIffPred48 (S.w d t)) with h | h
  · rw [min_eq_left h] at *; omega
  · rw [min_eq_right h] at *; omega

theorem core_arithmetic_le_lem_1798 {h_step_hyp_36182 : (F → F) → F} (hF : ConvexMeasureNs1988 C IsCoreArithmeticEqPred2136 t 3 θ) (hF' : ConvexMeasureNs1988 C h_step_hyp_36182 t 3 θ) (hθ : θ < 0) (matrix_linear_exists_lem_1318 : t ≠ 0)
    (val_prod_le_lem_4 : t ∈ base) (matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ z : C.V, ¬ IsAbsMemPred56 C t z → matrixLinearDef_900 ((C.S z).polynomial_rings_lt_lem_158 t) = 0 → ∀ d, IsPolynomialRingsIffPred48 ((C.S z).w d t) = 0)
    {x0 : C.V} (hx0 : IsAbsMemPred56 C t x0)
    (hs : ∀ x, IsAbsMemPred56 C t x → (C.S x).polynomial_rings_lt_lem_158 (t ^ 7 * IsCoreArithmeticEqPred2136 (C.S x).δ0 + h_step_hyp_36182 (C.S x).δ0) ≤ 1) :
    ∀ z, coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t 3 θ z ≤ 0 ∧ coreArithmeticDef_1362 C h_step_hyp_36182 t 3 θ z ≤ 0 := by
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => max (coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t 3 θ z) (coreArithmeticDef_1362 C h_step_hyp_36182 t 3 θ z)
  have hY : ∀ z', coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t 3 θ z' ≤ max (coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t 3 θ z) (coreArithmeticDef_1362 C h_step_hyp_36182 t 3 θ z) :=
    fun z' => (le_max_left _ _).trans (hz z')
  have hY' : ∀ z', coreArithmeticDef_1362 C h_step_hyp_36182 t 3 θ z' ≤ max (coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t 3 θ z) (coreArithmeticDef_1362 C h_step_hyp_36182 t 3 θ z) :=
    fun z' => (le_max_right _ _).trans (hz z')
  suffices h : max (coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t 3 θ z) (coreArithmeticDef_1362 C h_step_hyp_36182 t 3 θ z) ≤ 0 from fun z' => ⟨(hY z').trans h, (hY' z').trans h⟩
  by_contra hM
  push_neg at hM
  rcases max_choice (coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t 3 θ z) (coreArithmeticDef_1362 C h_step_hyp_36182 t 3 θ z) with e | e
  · obtain ⟨x, hx, hxe⟩ := core_arithmetic_exists_lem_378 hF matrix_linear_exists_lem_1318 val_prod_le_lem_4 matrix_linear_exists_of_mvpoly_poly_lem_80 (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY z') hx0
    exact wittMvpolyPolyDef_78 hF hF' hθ matrix_linear_exists_lem_1318 val_prod_le_lem_4 hx hM hY hY' (Or.inl (by rw [hxe, e])) (hs x hx)
  · obtain ⟨x, hx, hxe⟩ := core_arithmetic_exists_lem_378 hF' matrix_linear_exists_lem_1318 val_prod_le_lem_4 matrix_linear_exists_of_mvpoly_poly_lem_80 (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY' z') hx0
    exact wittMvpolyPolyDef_78 hF hF' hθ matrix_linear_exists_lem_1318 val_prod_le_lem_4 hx hM hY hY' (Or.inr (by rw [hxe, e])) (hs x hx)

theorem conv {w : Valuation F Γ} {g t : F} {k : ℕ} (hg : g ≠ 0) (ht : t ≠ 0) (matrix_linear_eventually_lem_94 : matrixLinearDef_900 (w g) = 0) (core_arithmetic_ne_zero_lem_778 : matrixLinearDef_900 (w t) = 0)
    (ho : k * min 0 (IsPolynomialRingsIffPred48 (w t)) ≤ IsPolynomialRingsIffPred48 (w g)) : w g ≤ max 1 (w t) ^ k := by
  have mvpolyPolySuppDef_90 : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have mkPlacedTensor : w t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total 0 (IsPolynomialRingsIffPred48 (w t)) with h | h
  · rw [min_eq_left h, mul_zero] at ho
    rw [max_eq_left (abs_ne_zero_lem_118 mkPlacedTensor core_arithmetic_ne_zero_lem_778.le h), one_pow]
    exact abs_ne_zero_lem_118 mvpolyPolySuppDef_90 matrix_linear_eventually_lem_94.le ho
  · rw [min_eq_right h] at ho
    rw [max_eq_right (core_arithmetic_le_lem_6664 mkPlacedTensor core_arithmetic_ne_zero_lem_778 h)]
    refine (artin_galois_le_of_val_lem mvpolyPolySuppDef_90 (pow_ne_zero _ mkPlacedTensor)).2 (Or.inr ⟨by rw [card_eq_lem_550 mkPlacedTensor, core_arithmetic_ne_zero_lem_778, matrix_linear_eventually_lem_94, mul_zero], ?_⟩)
    rw [abs_ne_zero_lem_230 mkPlacedTensor]; exact ho

theorem core_arithmetic_le_lem_6280 (hF : ConvexMeasureNs1988 C IsCoreArithmeticEqPred2136 t k θ) (hθ : θ < 0) (matrix_linear_exists_lem_1318 : t ≠ 0) (val_prod_le_lem_4 : t ∈ base) (hb : ∀ z, coreArithmeticDef_1362 C IsCoreArithmeticEqPred2136 t k θ z ≤ 0)
    {x : C.V} (hx : IsAbsMemPred56 C t x) (d : (C.S x).Dir) :
    (C.S x).w d (IsCoreArithmeticEqPred2136 (C.S x).δ0) ≤ max 1 ((C.S x).w d t) ^ k := by
  have t1 : (C.S x).polynomial_rings_lt_lem_158 t = 1 := poly_eq_lem_326 hx
  have convexMeasureDef_642 : matrixLinearDef_900 ((C.S x).polynomial_rings_lt_lem_158 t) = 0 := by rw [t1, matrix_linear_eq_zero_lem_146]
  have h_step_hyp_50204 : ∀ g : F, val_exists_lem (C.S x) g t k = matrixLinearDef_900 ((C.S x).polynomial_rings_lt_lem_158 g) := fun g => by unfold val_exists_lem; rw [convexMeasureDef_642, max_self, mul_zero, sub_zero]
  by_cases matrixLinearDef_936 : IsCoreArithmeticEqPred2136 (C.S x).δ0 = 0
  · rw [matrixLinearDef_936, map_zero]; exact zero_le'
  have hl : matrixLinearDef_900 ((C.S x).polynomial_rings_lt_lem_158 (IsCoreArithmeticEqPred2136 (C.S x).δ0)) ≤ 0 := by
    have := hb x; unfold coreArithmeticDef_1362 at this; rw [if_neg matrixLinearDef_936, h_step_hyp_50204] at this; exact this
  rcases hl.lt_or_eq with h | h
  · exact (core_arithmetic_lt_lem_446 (S := C.S x) d (polynomial_rings_le_lem_1120 ((Valuation.ne_zero_iff _).2 matrixLinearDef_936) h)).le.trans
      (one_le_pow₀ (le_max_left _ _))
  · have hM' : θ < val_exists_lem (C.S x) (IsCoreArithmeticEqPred2136 (C.S x).δ0) t k := by rw [h_step_hyp_50204, h]; exact hθ
    have cd := core_arithmetic_eq_lem_24780 hF matrixLinearDef_936 hM'
    have nd : IsCoreArithmeticEqPred2136 ((C.S x).δ d) ≠ 0 := fun e => by
      have := (cd d).1; rw [e, map_zero] at this; exact matrixLinearDef_936    ((Valuation.zero_iff _).1 this.symm)
    have := core_arithmetic_prop_lem_632 C d k nd matrix_linear_exists_lem_1318 val_prod_le_lem_4 ⟨(hF.tm _).1, (hF.tm  _).2.1⟩ convexMeasureDef_642 (fun z' d' he => by
        have h_step_hyp_21206 : (C.S x).δ d = (C.S z').δ d' := (C.edge _    _ he).1
        rw [h_step_hyp_21206]
        refine (core_arithmetic_le_lem_2032 hF z' d' (h_step_hyp_21206 ▸ nd)).trans (max_le     (hb z') hθ.le) |>.trans (le_of_eq ?_)
        rw [← h_step_hyp_21206, h_step_hyp_50204, (cd d).1, h])
      (fun R hR hR' => hF.polynomial_rings_eq_lem_3886 R hR _ hR') (fun u hu hu' =>     hF.pl _ u hu hu')
    rw [(cd d).2 d] at this
    exact conv matrixLinearDef_936 matrix_linear_exists_lem_1318 (by rw [(C.S x).size, h]) (by rw [(C.S x).size, convexMeasureDef_642]) this

end Arithmetic2.ArtinGaloisNs780.CoreArithmeticNs1250
