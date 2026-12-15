import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CoreArithmeticNs410

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F)

theorem val_iff_lem_150 {x y : F} {A : Γ} (e : x = y) (h : w y ≤ A) : w x ≤ A := e ▸ h

theorem matrix_linear_le_lem_1358 {x y : F} {A B : Γ} (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem core_arithmetic_le_lem_3564 {x y : F} (h2 : (2 : F) ≠ 0) (hx : w x ≤ w 2) (hy : w y ≤ w 2) :
    w (x * y / 2) ≤ w 2 := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 h2), map_mul]
  exact mul_le_mul' hx hy

theorem polynomialRingsDef_1212 (hF : CombinatoricsGraphStruct30 w δ q) {h : F} (hh : h ≠ 0) : w (q h / h ^ 2) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 hh)), map_pow]
  exact hF.bound h

theorem core_arithmetic_le_lem_6410 (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b)) :
    w (δ 1) ≤ w 2 := by
  have := hmul 1 1
  simp only [mul_one, one_mul, map_one] at this
  exact val_iff_lem_150 w (by ring) ((Valuation.map_neg w _).trans_le this)

theorem core_arithmetic_le_lem_4344 (hF : CombinatoricsGraphStruct30 w δ q) : w (q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2) ≤ w 2 := by
  have := hF.mul 1 1
  simp only [mul_one, one_mul, one_pow, map_one] at this
  exact this

theorem polynomial_rings_eq_lem_334 (h2 : (2 : F) ≠ 0)
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : CombinatoricsGraphStruct30 w δ q) {g h g' : F} (hg : g ≠ 0) (hh : h ≠ 0) (hg' : g' ≠ 0) :
    w (sum_eq_lem_32 D δ q (g * g') h - sum_eq_lem_32 D δ q g h - sum_eq_lem_32 D δ q g' h) ≤
      w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2 := by
  set S := max (size D w δ g h) (size D w δ g' h) with hS
  have hs1 : max (w (combinatoricsGraphDef_306 D δ g h)) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h))) ≤ S := le_max_left _ _
  have det_eq_lem_132 : max (w (combinatoricsGraphDef_306 D δ g' h)) (max (w (artinGaloisDef_26 D g')) (w (artinGaloisDef_26 D h))) ≤ S := le_max_right _ _
  have matrix_eq_zero_lem_168 : w (combinatoricsGraphDef_306 D δ g h) ≤ S := (le_max_left _ _).trans hs1
  have hJ' : w (combinatoricsGraphDef_306 D δ g' h) ≤ S := (le_max_left _ _).trans det_eq_lem_132
  have ha : w (artinGaloisDef_26 D g) ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hs1
  have ha' : w (artinGaloisDef_26 D g') ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans det_eq_lem_132
  have hb : w (artinGaloisDef_26 D h) ≤ S := ((le_max_right _ _).trans (le_max_right _ _)).trans hs1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (δ (g * g') - g * δ g' - g' * δ g) / (g * g') := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (q (g * g') - g ^ 2 * q g' - g' ^ 2 * q g -
      ((δ (g * g') - g * δ g' - g' * δ g) / 2) ^ 2) / (g * g') ^ 2 := ⟨_, rfl⟩
  have key : sum_eq_lem_32 D δ q (g * g') h - sum_eq_lem_32 D δ q g h - sum_eq_lem_32 D δ q g' h =
      2 * (combinatoricsGraphDef_306 D δ g h * combinatoricsGraphDef_306 D δ g' h) + ε * ε / 2 * (artinGaloisDef_26 D h * artinGaloisDef_26 D h) +
      ε * ((combinatoricsGraphDef_306 D δ g h + combinatoricsGraphDef_306 D δ g' h) * artinGaloisDef_26 D h) + R * (artinGaloisDef_26 D h * artinGaloisDef_26 D h) +
      2 * (q h / h ^ 2 * (artinGaloisDef_26 D g * artinGaloisDef_26 D g')) := by
    subst hε hR
    simp only [sum_eq_lem_32, combinatoricsGraphDef_306, symbol, artinGaloisDef_26, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  have prop_fld_734 : w ε ≤ w 2 := by
    rw [hε, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hg hg')), map_mul]
    exact hmul g g'
  have hR1 : w R ≤ w 2 := by
    rw [hR, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 (mul_ne_zero hg hg'))),
      map_pow, map_mul]
    exact hF.mul g g'
  rw [key, sq S]
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
  · exact matrix_linear_le_lem_1358 w le_rfl (matrix_linear_le_lem_1358 w matrix_eq_zero_lem_168 hJ')
  · exact matrix_linear_le_lem_1358 w (core_arithmetic_le_lem_3564 w h2 prop_fld_734 prop_fld_734) (matrix_linear_le_lem_1358 w hb hb)
  · exact matrix_linear_le_lem_1358 w prop_fld_734 (matrix_linear_le_lem_1358 w (w.map_add_le matrix_eq_zero_lem_168 hJ') hb)
  · exact matrix_linear_le_lem_1358 w hR1 (matrix_linear_le_lem_1358 w hb hb)
  · simpa only [one_mul] using matrix_linear_le_lem_1358 w le_rfl (matrix_linear_le_lem_1358 w (polynomialRingsDef_1212 w δ q hF hh) (matrix_linear_le_lem_1358 w ha ha'))

theorem core_arithmetic_le_lem_4998 (h2 : (2 : F) ≠ 0)
    (matrix_linear_le_lem_250 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b))
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : CombinatoricsGraphStruct30 w δ q) {h : F} (hh : h ≠ 0) :
    w (sum_eq_lem_32 D δ q (-1) h - artinGaloisDef_26 D h ^ 2) ≤ w 2 * w (artinGaloisDef_26 D h) ^ 2 := by
  have core_arithmetic_exists_lem_828 : δ 0 = 0 := by
    have := matrix_linear_le_lem_250 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at this
    have h0 := (Valuation.zero_iff w).1 (le_antisymm this zero_le)
    linear_combination -h0
  have polynomial_rings_eq_lem_1442 : q 0 = 0 := by
    have := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have core_arithmetic_eq_lem_3242 := core_arithmetic_le_lem_6410 w δ hmul
  have hdm : w (δ (-1)) ≤ w 2 := by
    have := matrix_linear_le_lem_250 1 (-1)
    simp only [add_neg_cancel, core_arithmetic_exists_lem_828, Valuation.map_neg, map_one, max_self, mul_one] at this
    exact val_iff_lem_150 w (by ring : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1)
      (w.map_sub_le ((Valuation.map_neg w _).trans_le this) core_arithmetic_eq_lem_3242)
  have hA1 := hF.add 1 (-1)
  simp only [add_neg_cancel, core_arithmetic_exists_lem_828, polynomial_rings_eq_lem_1442, Valuation.map_neg, map_one, max_self, one_pow, mul_one,
    one_mul] at hA1
  have hE : w ((δ (-1) / 2) ^ 2 + q (-1) - 1) ≤ w 2 :=
    val_iff_lem_150 w (by field_simp; ring : (δ (-1) / 2) ^ 2 + q (-1) - 1 =
      -(0 - q 1    - q (-1) - -1 - ((0 - δ 1 - δ (-1)) / 2) ^ 2) +
        (q 1 -     q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2) - δ 1 * δ (-1) / 2)
      (w.map_sub_le (w.map_add_le ((Valuation.map_neg w _).trans_le hA1) (core_arithmetic_le_lem_4344 w δ q hF))
        (core_arithmetic_le_lem_3564 w h2 core_arithmetic_eq_lem_3242 hdm))
  have key : sum_eq_lem_32 D δ q (-1) h - artinGaloisDef_26 D h ^ 2 =
      ((δ (-1) / 2) ^ 2 + q (-1) - 1) * artinGaloisDef_26 D h ^ 2 := by
    simp only [sum_eq_lem_32, combinatoricsGraphDef_306, symbol, artinGaloisDef_26, map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    ring
  rw [key, map_mul, map_pow]
  exact mul_le_mul' hE le_rfl

theorem core_arithmetic_le_lem_3572 (hF : CombinatoricsGraphStruct30 w δ q) {h : F} (hh : h ≠ 0) :
    w (sum_eq_lem_32 D δ q h h - artinGaloisDef_26 D h ^ 2) ≤ w 2 * w (artinGaloisDef_26 D h) ^ 2 := by
  have key : sum_eq_lem_32 D δ q h h - artinGaloisDef_26 D h ^ 2 = 2 * (q h / h ^ 2) * artinGaloisDef_26 D h ^ 2 := by
    simp only [sum_eq_lem_32, combinatoricsGraphDef_306, symbol, artinGaloisDef_26]
    field_simp
    ring
  rw [key, map_mul, map_mul, map_pow]
  exact mul_le_mul' (mul_le_of_le_one_right' (polynomialRingsDef_1212 w δ q hF hh)) le_rfl

theorem core_arithmetic_le_lem_4448 (h2 : (2 : F) ≠ 0)
    (matrix_linear_le_lem_250 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b))
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : CombinatoricsGraphStruct30 w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) (h_step_hyp_26740 : w h ≤ 1)
    (hH : w (1 + h) = 1) :
    w ((1 + h) ^ 2 * sum_eq_lem_32 D δ q g (1 + h) - h ^ 2 * sum_eq_lem_32 D δ q g h -
      h * artinGaloisDef_26 D g * (artinGaloisDef_26 D h - artinGaloisDef_26 D g)) ≤
      w 2 * max (w (combinatoricsGraphDef_306 D δ g (1 + h))) (w (artinGaloisDef_26 D g)) * w (artinGaloisDef_26 D g) := by
  have h_ne_zero_hyp_280 : (1 + h) ≠ 0 := by
    intro e; rw [e, map_zero] at hH; exact zero_ne_one hH
  have core_arithmetic_eq_lem_3242 := core_arithmetic_le_lem_6410 w δ hmul
  have hmax : max (w 1) (w h) = 1 := by rw [map_one]; exact max_eq_left h_step_hyp_26740
  have he : w (δ (1 + h) - δ 1 - δ h) ≤ w 2 := by
    have := matrix_linear_le_lem_250 1 h; rwa [hmax, mul_one] at this
  have hA := hF.add 1 h
  rw [hmax, one_pow, mul_one, one_mul] at hA
  obtain ⟨e, h_step_hyp_55846⟩ : ∃ e, e = δ (1 + h) - δ 1 - δ h := ⟨_, rfl⟩
  obtain ⟨A, h_step_hyp_56000⟩ : ∃ A, A = q (1 + h) - q 1 - q h - h - ((δ (1 + h) - δ 1 - δ h) / 2) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨B, h_step_hyp_36818⟩ : ∃ B, B = q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2 := ⟨_, rfl⟩
  have key : (1 + h) ^ 2 * sum_eq_lem_32 D δ q g (1 + h) - h ^ 2 * sum_eq_lem_32 D δ q g h -
      h * artinGaloisDef_26 D g * (artinGaloisDef_26 D h - artinGaloisDef_26 D g) =
      -((1 + h) * combinatoricsGraphDef_306 D δ g (1 + h) * (δ 1 + e) * artinGaloisDef_26 D g) +
        (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) * artinGaloisDef_26 D g ^ 2 := by
    subst h_step_hyp_55846 h_step_hyp_56000 h_step_hyp_36818
    simp only [sum_eq_lem_32, combinatoricsGraphDef_306, symbol, artinGaloisDef_26, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hde : w (δ 1 + e) ≤ w 2 := w.map_add_le core_arithmetic_eq_lem_3242 (h_step_hyp_55846 ▸ he)
  have h2h : w (2 * h) ≤ w 2 := by rw [map_mul]; exact mul_le_of_le_one_right' h_step_hyp_26740
  have hc : w (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) ≤ w 2 :=
    w.map_sub_le (w.map_add_le (w.map_sub_le (h_step_hyp_56000 ▸ hA) (h_step_hyp_36818 ▸ core_arithmetic_le_lem_4344 w δ q hF)) h2h)
      (core_arithmetic_le_lem_3564 w h2 core_arithmetic_eq_lem_3242 hde)
  rw [key]
  refine w.map_add_le ((Valuation.map_neg w _).trans_le ?_) ?_
  · calc _ ≤ 1 * max (w (combinatoricsGraphDef_306 D δ g (1 + h))) (w (artinGaloisDef_26 D g)) * w 2 * w (artinGaloisDef_26 D g) :=
          matrix_linear_le_lem_1358 w (matrix_linear_le_lem_1358 w (matrix_linear_le_lem_1358 w hH.le (le_max_left _ _)) hde) le_rfl
      _ = _ := by rw [one_mul, mul_comm (max _ _) (w 2)]
  · calc _ = w (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) * (w (artinGaloisDef_26 D g) * w (artinGaloisDef_26 D g)) := by
          rw [map_mul, map_pow, sq]
      _ ≤ w 2 * (max (w (combinatoricsGraphDef_306 D δ g (1 + h))) (w (artinGaloisDef_26 D g)) * w (artinGaloisDef_26 D g)) :=
          mul_le_mul' hc (mul_le_mul' (le_max_right _ _) le_rfl)
      _ = _ := (mul_assoc _ _ _).symm

end CoreArithmeticNs410

theorem CoreArithmeticNs410 : CoreArithmeticNs134 := by
  intro K F _ _ _ _ _ D u _ w δ q _ hA hF g h g' hg hh hg'
  have h_ne_zero_hyp_740 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero (α := K))
    rwa [map_ofNat] at this
  have matrix_linear_le_lem_250 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b) := fun a b => by
    have := hA.add a b; rwa [Nat.cast_ofNat] at this
  have hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := fun a b => by
    have := hA.mul a b; rwa [Nat.cast_ofNat] at this
  exact ⟨CoreArithmeticNs410.polynomial_rings_eq_lem_334 D w δ q h_ne_zero_hyp_740 hmul hF hg hh hg',
    CoreArithmeticNs410.core_arithmetic_le_lem_4998 D w δ q h_ne_zero_hyp_740 matrix_linear_le_lem_250 hmul hF hh, CoreArithmeticNs410.core_arithmetic_le_lem_3572 D w δ q hF hh,
    fun h_step_hyp_26740 hH => CoreArithmeticNs410.core_arithmetic_le_lem_4448 D w δ q h_ne_zero_hyp_740 matrix_linear_le_lem_250 hmul hF hg hh h_step_hyp_26740 hH⟩

end Arithmetic2.LevelSeven
