import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace ArtinGaloisNs2444

def MatrixLinearNs2444 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  2 * (a 1 / a 3) ^ 4 * lam D a ^ 2

def polynomial_rings_exists_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  2 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a

def core_arithmetic_eq_lem_246 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / (a 0 * a 1)) * (a 0 / a 1) ^ 8 * (a 1 / a 3) ^ 4

def Q {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  MatrixLinearNs2444 D a * (polynomial_rings_exists_lem_10 D δ a ^ 2 + polynomial_rings_exists_lem_10 D δ a) + core_arithmetic_eq_lem_246 D a / 2

theorem artin_galois_eq_lem_6132 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [matrixLinearDef_900]

theorem artin_galois_eq_lem_6106 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [IsPolynomialRingsIffPred48]

theorem artin_galois_eq_lem_8536 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y) (ho : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) :
    x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [artin_galois_eq_lem_6132, artin_galois_eq_lem_6132] at hl
  rw [artin_galois_eq_lem_6106, artin_galois_eq_lem_6106, neg_inj] at ho
  have h : ofLex (Multiplicative.toAdd a) = ofLex (Multiplicative.toAdd b) := Prod.ext hl ho
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem artin_galois_eq_lem_6912 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [← WithZero.coe_mul, artin_galois_eq_lem_6132, artin_galois_eq_lem_6132, artin_galois_eq_lem_6132, artin_galois_eq_lem_6106, artin_galois_eq_lem_6106,
    artin_galois_eq_lem_6106, toAdd_mul]
  exact ⟨rfl, neg_add _ _⟩

theorem artin_galois_iff_lem_426 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y < IsPolynomialRingsIffPred48 x) := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [WithZero.coe_lt_coe, artin_galois_eq_lem_6132, artin_galois_eq_lem_6132, artin_galois_eq_lem_6106, artin_galois_eq_lem_6106, neg_lt_neg_iff,
    ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff

theorem artin_galois_iff_lem_404 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) :
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y) ∧
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y < IsPolynomialRingsIffPred48 x))) ∧
    (∀ d g (Y : Γ), IsPolynomialRingsIffPred48 Y = 0 → (S.polynomial_rings_lt_lem_158 g < Y → S.w d g < Y) ∧ (Y < S.polynomial_rings_lt_lem_158 g → Y < S.w d g)) ∧
    (∀ g, g ≠ 0 → (∀ d, S.w d g ≤ S.polynomial_rings_lt_lem_158 g) →
      ∃ c : K, S.polynomial_rings_lt_lem_158 (algebraMap K F c) = S.polynomial_rings_lt_lem_158 g ∧ S.polynomial_rings_lt_lem_158 (g - algebraMap K F c) < S.polynomial_rings_lt_lem_158 g) ∧
    ∀ d g h, g ≠ 0 → h ≠ 0 → S.polynomial_rings_lt_lem_158 (symbol D (S.δ d) g h - symbol D S.δ0 g h) ≤
      S.polynomial_rings_lt_lem_158 2 * max (S.polynomial_rings_lt_lem_158 (D g / g)) (S.polynomial_rings_lt_lem_158 (D h / h)) := by
  refine ⟨artin_galois_eq_lem_6912, artin_galois_iff_lem_426, ?_, ?_, ?_⟩
  · intro d g Y hY
    by_cases hg : g = 0
    · subst hg
      simp only [map_zero]
      exact ⟨id, fun h => absurd h (not_lt_zero)⟩
    have h0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hl := S.size d g
    have ho := S.prop_fld_810 g
    by_cases h_mem_hyp_2608 : Y = 0
    · subst h_mem_hyp_2608
      exact ⟨fun h => absurd h (not_lt_zero), fun _ => zero_lt_iff.2 hd⟩
    constructor
    · intro h
      rw [artin_galois_iff_lem_426 _ _ h0 h_mem_hyp_2608, ho, hY] at h
      rw [artin_galois_iff_lem_426 _ _ hd h_mem_hyp_2608, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
    · intro h
      rw [artin_galois_iff_lem_426 _ _ h_mem_hyp_2608 h0, ho, hY] at h
      rw [artin_galois_iff_lem_426 _ _ h_mem_hyp_2608 hd, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
  · intro g hg hle
    obtain ⟨c0, hc0⟩ := S.scale g
    have h0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have h_ne_zero_hyp_1602 : algebraMap K F c0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hc0
      exact h0 hc0
    have h_eq_hyp_8946 : ∀ d, S.w d (algebraMap K F c0) = S.polynomial_rings_lt_lem_158 g := by
      intro d
      refine artin_galois_eq_lem_8536 _ _ ((Valuation.ne_zero_iff _).2 h_ne_zero_hyp_1602) h0 ?_ ?_
      · rw [S.size, hc0]
      · rw [S.const, S.prop_fld_810]
    have hreg : ∀ d, S.w d (g / algebraMap K F c0) ≤ 1 := by
      intro d
      rw [map_div₀, h_eq_hyp_8946]
      calc S.w d g / S.polynomial_rings_lt_lem_158 g ≤ S.polynomial_rings_lt_lem_158 g / S.polynomial_rings_lt_lem_158 g := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_left (hle d) _
        _ = 1 := div_self h0
    obtain ⟨c1, hc1⟩ := S.regular _ hreg
    have hq : S.polynomial_rings_lt_lem_158 (g / algebraMap K F c0) = 1 := by
      rw [map_div₀, ← hc0, div_self h0]
    have h_step_hyp_60126 : S.polynomial_rings_lt_lem_158 (algebraMap K F c1) = 1 := by
      rw [← hq]
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [Valuation.map_sub_swap, hq]
      exact hc1
    refine ⟨c0 * c1, ?_, ?_⟩
    · rw [map_mul, map_mul, h_step_hyp_60126, mul_one, hc0]
    · have he : g - algebraMap K F (c0 * c1) =
          algebraMap K F c0 * (g / algebraMap K F c0 - algebraMap K F c1) := by
        rw [map_mul]
        field_simp
      rw [he, map_mul, ← hc0]
      calc S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (g / algebraMap K F c0 - algebraMap K F c1) < S.polynomial_rings_lt_lem_158 g * 1 :=
            mul_lt_mul_of_pos_left hc1 (zero_lt_iff.2 h0)
        _ = S.polynomial_rings_lt_lem_158 g := mul_one _
  · intro d g h hg hh
    obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : S.polynomial_rings_lt_lem_158 ((2 : ℕ) : F) = S.polynomial_rings_lt_lem_158 2 := by norm_num
    have key : symbol D (S.δ d) g h - symbol D S.δ0 g h =
        (S.δ d g - S.δ0 g - φ * D g) / g * (D h / h) -
          (S.δ d h - S.δ0 h - φ * D h) / h * (D g / g) := by
      unfold symbol
      field_simp
      ring
    have IsMvpolyPolyCardExistsPred10 : ∀ x : F, x ≠ 0 → S.polynomial_rings_lt_lem_158 ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.polynomial_rings_lt_lem_158 2 := by
      intro x hx
      have hx0 : S.polynomial_rings_lt_lem_158 x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
      rw [map_div₀, div_eq_mul_inv]
      calc S.polynomial_rings_lt_lem_158 (S.δ d x - S.δ0 x - φ * D x) * (S.polynomial_rings_lt_lem_158 x)⁻¹ ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 x * (S.polynomial_rings_lt_lem_158 x)⁻¹ := by
            refine mul_le_mul_left ?_ _
            rw [← h2]
            exact hφ x
        _ = S.polynomial_rings_lt_lem_158 2 := mul_inv_cancel_right₀ hx0 _
    rw [key]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul_left (IsMvpolyPolyCardExistsPred10 g hg) _).trans (mul_le_mul_right (le_max_right _ _) _)
    · rw [map_mul]
      exact (mul_le_mul_left (IsMvpolyPolyCardExistsPred10 h hh) _).trans (mul_le_mul_right (le_max_left _ _) _)

theorem artin_galois_eq_lem_9206
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y)
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (x / y) = matrixLinearDef_900 x - matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x / y) = IsPolynomialRingsIffPred48 x - IsPolynomialRingsIffPred48 y := by
  obtain ⟨h1, h2⟩ := hmul (x / y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h1 h2
  constructor <;> linarith

theorem artin_galois_eq_zero_lem_640
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y) :
    matrixLinearDef_900 1 = 0 ∧ IsPolynomialRingsIffPred48 1 = 0 := by
  obtain ⟨h1, h2⟩ := hmul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h1 h2
  constructor <;> linarith

theorem artin_galois_eq_lem_7006
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y)
    {x : Γ} (hx : x ≠ 0) (n : ℕ) : matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x ∧ IsPolynomialRingsIffPred48 (x ^ n) = n * IsPolynomialRingsIffPred48 x := by
  induction n with
  | zero => simpa using artin_galois_eq_zero_lem_640 hmul
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hmul (x ^ n) x (pow_ne_zero n hx) hx
    rw [pow_succ, h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem artin_galois_lt_lem_12
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y < IsPolynomialRingsIffPred48 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : matrixLinearDef_900 x < matrixLinearDef_900 y) : x < y :=
  (hlt x y hx hy).2 (Or.inl h)

theorem artin_galois_le_lem_144
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y < IsPolynomialRingsIffPred48 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  by_contra h'
  exact absurd h (not_le.2 (artin_galois_lt_lem_12 hlt hy hx (not_le.mp h')))

theorem artin_galois_lt_lem_302
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y < IsPolynomialRingsIffPred48 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) (h : x < y) : matrixLinearDef_900 x < matrixLinearDef_900 y := by
  rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
  · exact h'
  · omega

theorem artin_galois_eq_lem_1016
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y < IsPolynomialRingsIffPred48 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y) (ho : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega

theorem artin_galois_eq_lem_5932
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y < IsPolynomialRingsIffPred48 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (max x y) = max (matrixLinearDef_900 x) (matrixLinearDef_900 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (artin_galois_le_lem_144 hlt hx hy h)]
  · rw [max_eq_left h, max_eq_left (artin_galois_le_lem_144 hlt hy hx h)]

theorem abs_eq_zero_lem_280 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem artin_galois_eq_lem_2712 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (f 0) (f 1)) (max (f 2) (f 3)) := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [h]
  simp [Finset.sup_insert, max_assoc]

theorem artin_galois_eq_lem_10436 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) (h : IsCoreArithmeticEqPred v a < 1) : matrix_linear_eq_of_mvpoly_poly_lem_4 v a = IsCoreArithmeticEqPred v a ∧ IsCoreArithmeticEqPred v (core_arithmetic_prop_lem_170 a) = 1 := by
  have abs_sum_le_lem_246 : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have hnA : norm_le_lem v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    artin_galois_eq_lem_2712 fun i => v (a i)
  have h23 : max (v (a 2)) (v (a 3)) ≠ 0 := hm _ _ (abs_sum_le_lem_246 2) (abs_sum_le_lem_246 3)
  have h_lt_hyp_516 : max (v (a 0)) (v (a 1)) < max (v (a 2)) (v (a 3)) := by
    by_contra hc
    have he : norm_le_lem v a = max (v (a 0)) (v (a 1)) := by
      rw [hnA]; exact max_eq_left (not_lt.mp hc)
    have matrix_linear_le_lem_662 : max (v (a 0)) (v (a 1)) ≠ 0 := hm _ _ (abs_sum_le_lem_246 0) (abs_sum_le_lem_246 1)
    have h1 : IsCoreArithmeticEqPred v a = 1 := by unfold IsCoreArithmeticEqPred; rw [he]; exact div_self matrix_linear_le_lem_662
    rw [h1] at h; exact lt_irrefl _ h
  constructor
  · unfold matrix_linear_eq_of_mvpoly_poly_lem_4 IsCoreArithmeticEqPred; rw [min_eq_left (le_of_lt h_lt_hyp_516)]
  · have h_abs_le_hyp_118 : norm_le_lem v (core_arithmetic_prop_lem_170 a) = max (max (v (a 2)) (v (a 3))) (max (v (a 0)) (v (a 1))) :=
      artin_galois_eq_lem_2712 fun i => v (core_arithmetic_prop_lem_170 a i)
    unfold IsCoreArithmeticEqPred
    rw [h_abs_le_hyp_118, max_eq_left (le_of_lt h_lt_hyp_516)]
    exact div_self h23

theorem artin_galois_prop_lem_2994
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y < IsPolynomialRingsIffPred48 x)))
    {F : Type} [Field F] (v polynomial_rings_lt_lem_158 : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : artinGaloisDef_44 a ≠ 0) (M N : ℝ) (hM : M = max (matrixLinearDef_900 (polynomial_rings_lt_lem_158 (a 0))) (matrixLinearDef_900 (polynomial_rings_lt_lem_158 (a 1))))
    (hN : N = max M (max (matrixLinearDef_900 (polynomial_rings_lt_lem_158 (a 2))) (matrixLinearDef_900 (polynomial_rings_lt_lem_158 (a 3)))))
    (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = matrixLinearDef_900 (polynomial_rings_lt_lem_158 g)) :
    norm_le_lem v a ≠ 0 ∧ matrixLinearDef_900 (norm_le_lem v a) = N ∧ IsCoreArithmeticEqPred v a ≠ 0 ∧ matrixLinearDef_900 (IsCoreArithmeticEqPred v a) = M - N ∧ absDef v a ≠ 0 ∧
      matrixLinearDef_900 (absDef v a) = matrixLinearDef_900 (polynomial_rings_lt_lem_158 (artinGaloisDef_44 a)) - 8 * N := by
  have abs_sum_le_lem_246 : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have matrix_linear_le_lem_662 := hm _ _ (abs_sum_le_lem_246 0) (abs_sum_le_lem_246 1)
  have h23 := hm _ _ (abs_sum_le_lem_246 2) (abs_sum_le_lem_246 3)
  have hnA : norm_le_lem v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    artin_galois_eq_lem_2712 fun i => v (a i)
  have core_arithmetic_le_lem_1142 : norm_le_lem v a ≠ 0 := by rw [hnA]; exact hm _ _ matrix_linear_le_lem_662 h23
  have h_log_le_hyp_124 : matrixLinearDef_900 (max (v (a 0)) (v (a 1))) = M := by
    rw [artin_galois_eq_lem_5932 hlt (abs_sum_le_lem_246 0) (abs_sum_le_lem_246 1), core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, hM]
  have h_log_ne_zero_hyp : matrixLinearDef_900 (norm_le_lem v a) = N := by
    rw [hnA, artin_galois_eq_lem_5932 hlt matrix_linear_le_lem_662 h23, h_log_le_hyp_124, artin_galois_eq_lem_5932 hlt (abs_sum_le_lem_246 2) (abs_sum_le_lem_246 3), core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, hN]
  have polynomial_rings_eq_lem_496 : v (artinGaloisDef_44 a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have hp0 : norm_le_lem v a ^ 8 ≠ 0 := pow_ne_zero 8 core_arithmetic_le_lem_1142
  refine ⟨core_arithmetic_le_lem_1142, h_log_ne_zero_hyp, div_ne_zero matrix_linear_le_lem_662 core_arithmetic_le_lem_1142, ?_, div_ne_zero polynomial_rings_eq_lem_496 hp0, ?_⟩
  · unfold IsCoreArithmeticEqPred; rw [(artin_galois_eq_lem_9206 hmul matrix_linear_le_lem_662 core_arithmetic_le_lem_1142).1, h_log_le_hyp_124, h_log_ne_zero_hyp]
  · unfold absDef; rw [(artin_galois_eq_lem_9206 hmul polynomial_rings_eq_lem_496 hp0).1, core_arithmetic_eq_lem_15176, (artin_galois_eq_lem_7006 hmul core_arithmetic_le_lem_1142 8).1, h_log_ne_zero_hyp]; norm_num

theorem artin_galois_eq_zero_lem_386
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y)
    {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : artinGaloisDef_44 a ≠ 0) (h0 : ∀ g, IsPolynomialRingsIffPred48 (v g) = 0) : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred v a) = 0 ∧ IsPolynomialRingsIffPred48 (absDef v a) = 0 := by
  have abs_sum_le_lem_246 : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have matrix_linear_le_lem_662 := hm _ _ (abs_sum_le_lem_246 0) (abs_sum_le_lem_246 1)
  have hnA : norm_le_lem v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    artin_galois_eq_lem_2712 fun i => v (a i)
  have core_arithmetic_le_lem_1142 : norm_le_lem v a ≠ 0 := by rw [hnA]; exact hm _ _ matrix_linear_le_lem_662 (hm _ _ (abs_sum_le_lem_246 2) (abs_sum_le_lem_246 3))
  have polynomial_rings_eq_lem_496 : v (artinGaloisDef_44 a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have h_step_hyp_46306 : IsPolynomialRingsIffPred48 (max (v (a 0)) (v (a 1))) = 0 := abs_eq_zero_lem_280 (h0 _) (h0 _)
  have h_lt_hyp_1008 : IsPolynomialRingsIffPred48 (norm_le_lem v a) = 0 := by
    rw [hnA]; exact abs_eq_zero_lem_280 h_step_hyp_46306 (abs_eq_zero_lem_280 (h0 _) (h0 _))
  constructor
  · unfold IsCoreArithmeticEqPred; rw [(artin_galois_eq_lem_9206 hmul matrix_linear_le_lem_662 core_arithmetic_le_lem_1142).2, h_step_hyp_46306, h_lt_hyp_1008]; rfl
  · unfold absDef
    rw [(artin_galois_eq_lem_9206 hmul polynomial_rings_eq_lem_496 (pow_ne_zero 8 core_arithmetic_le_lem_1142)).2, h0, (artin_galois_eq_lem_7006 hmul core_arithmetic_le_lem_1142 8).2, h_lt_hyp_1008]; rfl

theorem artin_galois_le_lem_3546 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (h : IsCoreArithmeticEqPred v a < 1) (hf : Full D v δ a X) (hnb : absDef v a ≠ matrix_linear_eq_of_mvpoly_poly_lem_4 v a ^ 8) :
    CombinatoricsGraphNs72 D v δ a ∧ IsCoreArithmeticLtPred20 D v δ a = X ^ 2 ∧ IsCoreArithmeticLePred184 D v δ a ≤ v 2 * X ∧ v (coreArithmeticDef_576 D δ a) = X := by
  obtain ⟨⟨s, hr, hz, h_mem_hyp_3560⟩, matrix_eq_of_mvpoly_poly_lem_14⟩ := hf
  cases s with
  | true =>
    exfalso
    have hs : fourCycleEndpoints true a = core_arithmetic_prop_lem_170 a := by simp [fourCycleEndpoints]
    have hnot : ¬ IsCoreArithmeticEqPred v (core_arithmetic_prop_lem_170 a) < 1 := by rw [(artin_galois_eq_lem_10436 v a ha h).2]; exact lt_irrefl 1
    rw [hs] at hr
    simp only [CombinatoricsGraphNs72, hnot, ↓reduceIte] at hr
    have prop_fld_1970 : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 a) = a := by funext i; fin_cases i <;> rfl
    rw [prop_fld_1970] at hr
    exact absurd hr.1 (ne_of_lt h)
  | false =>
    have hs : fourCycleEndpoints false a = a := by simp [fourCycleEndpoints]
    rw [hs] at hr hz h_mem_hyp_3560
    exact ⟨hr, hz, h_mem_hyp_3560, matrix_eq_of_mvpoly_poly_lem_14.resolve_left hnb⟩


theorem artin_galois_le_lem_1888 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_exists_hyp_20 : CoreArithmeticOneNs D a) (matrix_linear_exists_of_mvpoly_poly_lem_80 : Flat S a X) (hst : IsArtinGaloisExistsPred454 S a L) (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a < 1)
    (core_arithmetic_le_lem_1142 : ¬ MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 a) (hn : MatrixLinearExpansionNs (S.w d0) a) :
    (∀ d, S.w d 2 < 1 ∧ IsCoreArithmeticEqPred (S.w d) a < 1 ∧ CombinatoricsGraphNs72 D (S.w d) (S.δ d) a ∧
      IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) a = X ^ 2 ∧ IsCoreArithmeticLePred184 D (S.w d) (S.δ d) a ≤ S.w d 2 * X ∧
      S.w d (coreArithmeticDef_576 D (S.δ d) a) = X) ∧
    S.polynomial_rings_lt_lem_158 (a 0) = S.polynomial_rings_lt_lem_158 (a 1) ∧ absDef S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ^ 8 ∧ CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 a ∧
      IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 a = X ^ 2 ∧ IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ S.polynomial_rings_lt_lem_158 2 * X ∧ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 a) = X := by
  obtain ⟨hmul, hlt, -⟩ := artin_galois_iff_lem_404 K F D S
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha := h_exists_hyp_20.ne
  have hbe : artinGaloisDef_44 a ≠ 0 := sub_ne_zero.mpr h_exists_hyp_20.off.1
  obtain ⟨M, hM⟩ : ∃ M, M = max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 0))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 1))) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = max M (max (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 2))) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a 3)))) := ⟨_, rfl⟩
  have log_height_finrank_log_le_lem_8 := fun (v : Valuation F Γ) (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g)) =>
    artin_galois_prop_lem_2994 hmul hlt v S.polynomial_rings_lt_lem_158 a ha hbe M N hM hN core_arithmetic_eq_lem_15176
  obtain ⟨-, -, he0, h_le_hyp_10054, polynomial_rings_eq_lem_496, h_ne_zero_hyp_782⟩ := log_height_finrank_log_le_lem_8 S.polynomial_rings_lt_lem_158 fun _ => rfl
  obtain ⟨h_step_hyp_26980, h_eq_hyp_9796⟩ := artin_galois_eq_zero_lem_386 hmul S.polynomial_rings_lt_lem_158 a ha hbe S.prop_fld_810
  have matrix_linear_le_lem_796 := artin_galois_eq_zero_lem_640 hmul
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h4 : (4 : F) ≠ 0 := by norm_num
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hL2 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < 0 := by
    have h := artin_galois_lt_lem_302 hlt core_arithmetic_exists_lem_718 one_ne_zero (by rw [S.prop_fld_810, matrix_linear_le_lem_796.2]) polynomial_rings_eq_of_mvpoly_poly_lem_560
    rwa [matrix_linear_le_lem_796.1] at h
  have val_fld_1586 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 4) < 0 := by
    have h_step_hyp_13280 : (4 : F) = 2 * 2 := by norm_num
    rw [h_step_hyp_13280, map_mul, (hmul _ _ core_arithmetic_exists_lem_718 core_arithmetic_exists_lem_718).1]; linarith
  have hMN : M - N < 0 := by
    have h := artin_galois_lt_lem_302 hlt he0 one_ne_zero (by rw [h_step_hyp_26980, matrix_linear_le_lem_796.2]) hem
    rwa [h_le_hyp_10054, matrix_linear_le_lem_796.1] at h
  have h_step_hyp_8340 : ∀ d, IsCoreArithmeticEqPred (S.w d) a < 1 := fun d => by
    obtain ⟨-, -, he, hle, -, -⟩ := log_height_finrank_log_le_lem_8 (S.w d) (S.size d)
    exact artin_galois_lt_lem_12 hlt he one_ne_zero (by rw [hle, matrix_linear_le_lem_796.1]; exact hMN)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ v : Valuation F Γ, (∀ g, matrixLinearDef_900 (v g) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g)) → IsCoreArithmeticEqPred v a < 1 →
      v 4 * matrix_linear_eq_of_mvpoly_poly_lem_4 v a ^ 8 ≠ 0 ∧ matrixLinearDef_900 (v 4 * matrix_linear_eq_of_mvpoly_poly_lem_4 v a ^ 8) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 4) + 8 * (M - N) := by
    intro v core_arithmetic_eq_lem_15176 h
    obtain ⟨-, -, he, hle, -, -⟩ := log_height_finrank_log_le_lem_8 v core_arithmetic_eq_lem_15176
    have h_eq_hyp_5498 : v 4 ≠ 0 := (Valuation.ne_zero_iff _).2 h4
    rw [(artin_galois_eq_lem_10436 v a ha h).1]
    refine ⟨mul_ne_zero h_eq_hyp_5498 (pow_ne_zero 8 he), ?_⟩
    rw [(hmul _ _ h_eq_hyp_5498 (pow_ne_zero 8 he)).1, (artin_galois_eq_lem_7006 hmul he 8).1, hle, core_arithmetic_eq_lem_15176]; norm_num
  have h_eq_hyp_322 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 a)) - 8 * N = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 4) + 8 * (M - N) := by
    obtain ⟨polynomial_rings_eq_lem_1442, h_log_lt_hyp_62⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 S.polynomial_rings_lt_lem_158 (fun _ => rfl) hem
    obtain ⟨h_step_hyp_9328, h_log_le_hyp_130⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 (S.w d0) (S.size d0) (h_step_hyp_8340 d0)
    obtain ⟨-, -, -, -, h_step_hyp_45490, h_step_hyp_15598⟩ := log_height_finrank_log_le_lem_8 (S.w d0) (S.size d0)
    have h_eq_hyp_1548 : ¬ absDef S.polynomial_rings_lt_lem_158 a < S.polynomial_rings_lt_lem_158 4 * matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a ^ 8 := core_arithmetic_le_lem_1142
    have hn' : absDef (S.w d0) a < S.w d0 4 * matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d0) a ^ 8 := hn
    have core_arithmetic_le_lem_4728 := artin_galois_le_lem_144 hlt polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_496 (not_lt.mp h_eq_hyp_1548)
    have core_arithmetic_le_lem_2850 := artin_galois_le_lem_144 hlt h_step_hyp_45490 h_step_hyp_9328 (le_of_lt hn')
    rw [h_log_lt_hyp_62, h_ne_zero_hyp_782] at core_arithmetic_le_lem_4728
    rw [h_log_le_hyp_130, h_step_hyp_15598] at core_arithmetic_le_lem_2850
    linarith
  have hnb : ∀ v : Valuation F Γ, (∀ g, matrixLinearDef_900 (v g) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g)) → IsCoreArithmeticEqPred v a < 1 →
      absDef v a ≠ matrix_linear_eq_of_mvpoly_poly_lem_4 v a ^ 8 := by
    intro v core_arithmetic_eq_lem_15176 h heq
    obtain ⟨-, -, he, hle, -, hlb⟩ := log_height_finrank_log_le_lem_8 v core_arithmetic_eq_lem_15176
    rw [(artin_galois_eq_lem_10436 v a ha h).1] at heq
    have hl := congrArg matrixLinearDef_900 heq
    rw [hlb, (artin_galois_eq_lem_7006 hmul he 8).1, hle] at hl
    push_cast at hl
    linarith
  have hc := artin_galois_le_lem_3546 D S.polynomial_rings_lt_lem_158 S.δ0 a X ha hem matrix_linear_exists_of_mvpoly_poly_lem_80.2.2.1 (hnb S.polynomial_rings_lt_lem_158 (fun _ => rfl) hem)
  have h_step_hyp_41766 : absDef S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ^ 8 := by
    obtain ⟨polynomial_rings_eq_lem_1442, h_log_lt_hyp_62⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 S.polynomial_rings_lt_lem_158 (fun _ => rfl) hem
    rw [(artin_galois_eq_lem_10436 S.polynomial_rings_lt_lem_158 a ha hem).1] at polynomial_rings_eq_lem_1442 h_log_lt_hyp_62
    refine artin_galois_eq_lem_1016 hlt polynomial_rings_eq_lem_496 polynomial_rings_eq_lem_1442 (by rw [h_ne_zero_hyp_782, h_log_lt_hyp_62]; linarith) ?_
    rw [h_eq_hyp_9796, (hmul _ _ ((Valuation.ne_zero_iff _).2 h4) (pow_ne_zero 8 he0)).2, S.prop_fld_810,
      (artin_galois_eq_lem_7006 hmul he0 8).2, h_step_hyp_26980]
    simp
  have matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (a 0) = S.polynomial_rings_lt_lem_158 (a 1) := by
    have hx0 : S.polynomial_rings_lt_lem_158 (a 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 0)
    have hx1 : S.polynomial_rings_lt_lem_158 (a 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 1)
    have p0 := (artin_galois_eq_lem_7006 hmul hx0 8).1
    have p1 := (artin_galois_eq_lem_7006 hmul hx1 8).1
    by_contra coeff_ne_zero_of_val_lem
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hl | hl
    · have hlg := artin_galois_lt_lem_302 hlt hx0 hx1 (by rw [S.prop_fld_810, S.prop_fld_810]) hl
      have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 (a 0 ^ 8) < S.polynomial_rings_lt_lem_158 (a 1 ^ 8) := by
        rw [map_pow, map_pow]
        exact artin_galois_lt_lem_12 hlt (pow_ne_zero 8 hx0) (pow_ne_zero 8 hx1)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 a) = S.polynomial_rings_lt_lem_158 (a 1 ^ 8) := S.polynomial_rings_lt_lem_158.map_sub_eq_of_lt_right h_dvd_hyp_98
      rw [hb, map_pow, p1, hM, max_eq_right (le_of_lt hlg)] at h_eq_hyp_322
      push_cast at h_eq_hyp_322
      linarith
    · have hlg := artin_galois_lt_lem_302 hlt hx1 hx0 (by rw [S.prop_fld_810, S.prop_fld_810]) hl
      have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 (a 1 ^ 8) < S.polynomial_rings_lt_lem_158 (a 0 ^ 8) := by
        rw [map_pow, map_pow]
        exact artin_galois_lt_lem_12 hlt (pow_ne_zero 8 hx1) (pow_ne_zero 8 hx0)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 a) = S.polynomial_rings_lt_lem_158 (a 0 ^ 8) := S.polynomial_rings_lt_lem_158.map_sub_eq_of_lt_left h_dvd_hyp_98
      rw [hb, map_pow, p0, hM, max_eq_left (le_of_lt hlg)] at h_eq_hyp_322
      push_cast at h_eq_hyp_322
      linarith
  refine ⟨fun d => ?_, matrix_linear_le_lem_662, h_step_hyp_41766, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  have has_deriv_eq_lem_62 : S.w d 2 < 1 := artin_galois_lt_lem_12 hlt ((Valuation.ne_zero_iff _).2 h2) one_ne_zero
    (by rw [S.size, matrix_linear_le_lem_796.1]; exact hL2)
  obtain ⟨r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := artin_galois_le_lem_3546 D (S.w d) (S.δ d) a X ha (h_step_hyp_8340 d) (matrix_linear_exists_of_mvpoly_poly_lem_80.2.2.2 d)
    (hnb _ (S.size d) (h_step_hyp_8340 d))
  exact ⟨has_deriv_eq_lem_62, h_step_hyp_8340 d, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩

theorem artin_galois_ne_zero_lem_672 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  have hy : y ≠ 0 := by
    rintro rfl; exact hx (le_antisymm h zero_le)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := by
    exact_mod_cast h
  exact (Prod.Lex.le_iff'.mp h').1

theorem artin_galois_eq_lem_10272 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem artin_galois_eq_lem_4154 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y) (ho : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) :
    x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem artin_galois_eq_lem_5094 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x / y) = matrixLinearDef_900 x - matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x / y) = IsPolynomialRingsIffPred48 x - IsPolynomialRingsIffPred48 y := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := artin_galois_eq_lem_10272 hq hy
  rw [div_mul_cancel₀ x hy] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem artin_galois_eq_lem_10438 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x ∧ IsPolynomialRingsIffPred48 (x ^ n) = n * IsPolynomialRingsIffPred48 x := by
  induction n with
  | zero =>
    have h := artin_galois_eq_lem_10272 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  | succ n ih =>
    rw [pow_succ, (artin_galois_eq_lem_10272 (pow_ne_zero n hx) hx).1,
      (artin_galois_eq_lem_10272 (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem artin_galois_eq_zero_lem_270 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (x * y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simpa [h1] using hy
  rw [(artin_galois_eq_lem_10272 h0 h1).2, hx, hy, add_zero]

theorem artin_galois_eq_zero_lem_266 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (x / y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simp [h1, IsPolynomialRingsIffPred48]
  rw [(artin_galois_eq_lem_5094 h0 h1).2, hx, hy, sub_zero]

theorem abs_eq_zero_lem_426 {x : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (n : ℕ) : IsPolynomialRingsIffPred48 (x ^ n) = 0 := by
  induction n with
  | zero =>
    by_cases h0 : (1 : Γ) = 0
    · exact absurd h0 one_ne_zero
    have h := (artin_galois_eq_lem_10272 h0 h0).2
    rw [one_mul] at h
    simp only [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact artin_galois_eq_zero_lem_270 ih hx

theorem artin_galois_iff_lem_456 {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (hz : ∀ i, f i = 0 ↔ g i = 0) (hl : ∀ i, matrixLinearDef_900 (f i) = matrixLinearDef_900 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ matrixLinearDef_900 (s.sup f) = matrixLinearDef_900 (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, h_ne_zero_hyp_298⟩ := Finset.exists_mem_eq_sup s hs g
  have hb : f j ≤ f i := hfi ▸ Finset.le_sup hj
  have ha : g i ≤ g j := h_ne_zero_hyp_298 ▸ Finset.le_sup hi
  rw [hfi, h_ne_zero_hyp_298]
  by_cases h0 : f i = 0
  · have h_step_hyp_20038 : f j = 0 := le_antisymm (h0 ▸ hb) zero_le
    have h_ne_zero_hyp_322 : g j = 0 := (hz j).mp h_step_hyp_20038
    simp [h0, h_ne_zero_hyp_322]
  · have hgi : g i ≠ 0 := fun h => h0 ((hz i).mpr h)
    have h_ne_zero_hyp_322 : g j ≠ 0 := fun h => hgi (le_antisymm (h ▸ ha) zero_le)
    have h_step_hyp_20038 : f j ≠ 0 := fun h => h_ne_zero_hyp_322 ((hz j).mp h)
    refine ⟨⟨fun h => absurd h h0, fun h => absurd h h_ne_zero_hyp_322⟩, ?_⟩
    have h1 := artin_galois_ne_zero_lem_672 h_step_hyp_20038 hb
    have h2 := artin_galois_ne_zero_lem_672 hgi ha
    rw [hl i] at h1 ⊢; rw [hl j] at h1
    linarith

theorem artin_galois_iff_lem_256 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ matrixLinearDef_900 x = matrixLinearDef_900 x')
    (hy : (y = 0 ↔ y' = 0) ∧ matrixLinearDef_900 y = matrixLinearDef_900 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ matrixLinearDef_900 (max x y) = matrixLinearDef_900 (max x' y') := by
  have h := artin_galois_iff_lem_456 Finset.univ Finset.univ_nonempty (fun b : Bool => if b then x else y)
    (fun b => if b then x' else y') (by intro b; cases b <;> simp [hx.1, hy.1])
    (by intro b; cases b <;> simp [hx.2, hy.2])
  simpa [Fintype.univ_bool, max_comm] using h

theorem artin_galois_iff_lem_872 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ matrixLinearDef_900 x = matrixLinearDef_900 x')
    (hy : (y = 0 ↔ y' = 0) ∧ matrixLinearDef_900 y = matrixLinearDef_900 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ matrixLinearDef_900 (x * y) = matrixLinearDef_900 (x' * y') := by
  refine ⟨by simp [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have h_deriv_hyp_28 : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h_eq_hyp_8490 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(artin_galois_eq_lem_10272 h0 h1).1, (artin_galois_eq_lem_10272 h_deriv_hyp_28 h_eq_hyp_8490).1, hx.2, hy.2]

theorem artin_galois_iff_lem_558 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ matrixLinearDef_900 x = matrixLinearDef_900 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ matrixLinearDef_900 (x ^ n) = matrixLinearDef_900 (x' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ] using artin_galois_iff_lem_872 ih hx

theorem artin_galois_iff_lem_374 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ matrixLinearDef_900 x = matrixLinearDef_900 x')
    (hy : (y = 0 ↔ y' = 0) ∧ matrixLinearDef_900 y = matrixLinearDef_900 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ matrixLinearDef_900 (x / y) = matrixLinearDef_900 (x' / y') := by
  refine ⟨by simp [div_eq_zero_iff, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have h_deriv_hyp_28 : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h_eq_hyp_8490 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(artin_galois_eq_lem_5094 h0 h1).1, (artin_galois_eq_lem_5094 h_deriv_hyp_28 h_eq_hyp_8490).1, hx.2, hy.2]

theorem artin_galois_eq_lem_5808 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_exists_hyp_20 : CoreArithmeticOneNs D a) (matrix_linear_exists_of_mvpoly_poly_lem_80 : Flat S a X) (hst : IsArtinGaloisExistsPred454 S a L) (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a < 1)
    (core_arithmetic_le_lem_1142 : ¬ MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 a) (hn : MatrixLinearExpansionNs (S.w d0) a)
    (hb : IsCoreArithmeticLtPred20 D (S.w d0) (S.δ d0) a ≤ (S.w d0 2 * (IsCoreArithmeticEqPred (S.w d0) a * tensor_liouville_eq_lem D (S.w d0) a) ^ 2) ^ 2) :
    X = S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ^ 4 * L ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnb, -, h_step_hyp_21172, -, -⟩ := artin_galois_le_lem_1888 K F D S a X L d0 h_exists_hyp_20 matrix_linear_exists_of_mvpoly_poly_lem_80 hst hem core_arithmetic_le_lem_1142 hn
  obtain ⟨-, -, -, h_diff_hyp_86, -, -⟩ := hdir d0
  obtain ⟨hX, h_le_hyp_14208, -⟩ := matrix_linear_exists_of_mvpoly_poly_lem_80
  have hw : ∀ g, (S.w d0 g = 0 ↔ S.polynomial_rings_lt_lem_158 g = 0) ∧ matrixLinearDef_900 (S.w d0 g) = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) :=
    fun g => ⟨by simp, S.size d0 g⟩
  have h_eq_hyp_1928 := artin_galois_iff_lem_456 Finset.univ Finset.univ_nonempty (fun i => S.w d0 (a i))
    (fun i => S.polynomial_rings_lt_lem_158 (a i)) (fun i => (hw _).1) (fun i => (hw _).2)
  have h_iff_hyp_102 : (IsCoreArithmeticEqPred (S.w d0) a = 0 ↔ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a = 0) ∧ matrixLinearDef_900 (IsCoreArithmeticEqPred (S.w d0) a) = matrixLinearDef_900 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a) :=
    artin_galois_iff_lem_374 (artin_galois_iff_lem_256 (hw _) (hw _)) h_eq_hyp_1928
  have h_step_hyp_11990 : (tensor_liouville_eq_lem D (S.w d0) a = 0 ↔ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a = 0) ∧ matrixLinearDef_900 (tensor_liouville_eq_lem D (S.w d0) a) = matrixLinearDef_900 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) :=
    artin_galois_iff_lem_374 (artin_galois_iff_lem_456 Finset.univ Finset.univ_nonempty _ _ (fun q => (hw _).1)
      (fun q => (hw _).2)) (artin_galois_iff_lem_558 h_eq_hyp_1928 2)
  have h_step_hyp_32752 := artin_galois_iff_lem_872 (hw 2) (artin_galois_iff_lem_558 (artin_galois_iff_lem_872 h_iff_hyp_102 h_step_hyp_11990) 2)
  have ha0 : S.polynomial_rings_lt_lem_158 (a 0) ≠ 0 := by simpa using h_exists_hyp_20.ne 0
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0)
    (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ 0)))
  have hM : max (S.polynomial_rings_lt_lem_158 (a 0)) (S.polynomial_rings_lt_lem_158 (a 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0) (le_max_left _ _))
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ≠ 0 := div_ne_zero hM hnA
  have matrix_linear_eq_lem_8968 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1) ≠ 0 := by simpa using h_exists_hyp_20.core_arithmetic_exists_lem_1016 0 1 (by decide)
  have h_lt_hyp_838 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr matrix_linear_eq_lem_8968) ?_)) (pow_ne_zero _ hnA)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
  have hbe : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 a) ≠ 0 := by
    simpa [artinGaloisDef_44, sub_eq_zero] using h_exists_hyp_20.off.1
  have h_ne_zero_hyp_1982 : absDef S.polynomial_rings_lt_lem_158 a ≠ 0 := div_ne_zero hbe (pow_ne_zero _ hnA)
  have h2 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := by simp
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a := by
    have hlt : max (S.polynomial_rings_lt_lem_158 (a 0)) (S.polynomial_rings_lt_lem_158 (a 1)) < norm_le_lem S.polynomial_rings_lt_lem_158 a :=
      (div_lt_one₀ (zero_lt_iff.mpr hnA)).mp hem
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4 IsCoreArithmeticEqPred
    rw [min_eq_left]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.polynomial_rings_lt_lem_158 (a i))
    have hi' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a i) := hi
    fin_cases i
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_left _ _))
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_right _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_left _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_right _ _))
  have hL : L = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a / IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a := by
    rw [← hst.1]; unfold sumDef_20; rw [mvpoly_poly_supp_mem_lem_114]
  have h_le_hyp_4022 : L ≠ 0 := hL ▸ div_ne_zero h_lt_hyp_838 h_ne_zero_hyp_598
  have h4 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 := by rw [← map_mul]; norm_num
  have h_step_hyp_45838 : matrixLinearDef_900 L = matrixLinearDef_900 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) - matrixLinearDef_900 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a) := hL ▸ (artin_galois_eq_lem_5094 h_lt_hyp_838 h_ne_zero_hyp_598).1
  have h_step_hyp_8118 : matrixLinearDef_900 (absDef S.polynomial_rings_lt_lem_158 a) = 2 * matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) + 8 * matrixLinearDef_900 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a) := by
    rw [hnb, h4, (artin_galois_eq_lem_10272 (mul_ne_zero h2 h2) (pow_ne_zero _ h_ne_zero_hyp_598)).1,
      (artin_galois_eq_lem_10272 h2 h2).1, (artin_galois_eq_lem_10438 h_ne_zero_hyp_598 8).1]
    push_cast; ring
  have hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 a ≤ X ^ 2 := by
    rw [← h_step_hyp_21172]; unfold IsCoreArithmeticLtPred20; exact le_max_of_le_left (le_max_right _ _)
  have h_lt_hyp_852 : matrixLinearDef_900 (coreArithmeticDef D S.polynomial_rings_lt_lem_158 a) = 4 * matrixLinearDef_900 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) + matrixLinearDef_900 (absDef S.polynomial_rings_lt_lem_158 a) -
      4 * matrixLinearDef_900 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a) := by
    unfold coreArithmeticDef
    rw [← hnb, max_self,
      (artin_galois_eq_lem_5094 (mul_ne_zero (pow_ne_zero _ h_lt_hyp_838) (pow_ne_zero _ h_ne_zero_hyp_1982))
        (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_598) h_ne_zero_hyp_1982)).1,
      (artin_galois_eq_lem_10272 (pow_ne_zero _ h_lt_hyp_838) (pow_ne_zero _ h_ne_zero_hyp_1982)).1,
      (artin_galois_eq_lem_10272 (pow_ne_zero _ h_ne_zero_hyp_598) h_ne_zero_hyp_1982).1, (artin_galois_eq_lem_10438 h_lt_hyp_838 4).1,
      (artin_galois_eq_lem_10438 h_ne_zero_hyp_1982 2).1, (artin_galois_eq_lem_10438 h_ne_zero_hyp_598 4).1]
    push_cast; ring
  have h_eq_hyp_6838 : coreArithmeticDef D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    unfold coreArithmeticDef
    rw [← hnb, max_self]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h_lt_hyp_838) (pow_ne_zero _ h_ne_zero_hyp_1982))
      (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_598) h_ne_zero_hyp_1982)
  have hlo := artin_galois_ne_zero_lem_672 h_eq_hyp_6838 hpos
  rw [(artin_galois_eq_lem_10438 hX 2).1, h_lt_hyp_852, h_step_hyp_8118] at hlo
  have mvpoly_poly_ideal_exists_lem_42 := hb
  rw [h_diff_hyp_86] at mvpoly_poly_ideal_exists_lem_42
  have h_prod_ne_zero_hyp_6 : S.w d0 2 * (IsCoreArithmeticEqPred (S.w d0) a * tensor_liouville_eq_lem D (S.w d0) a) ^ 2 ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at mvpoly_poly_ideal_exists_lem_42
    exact pow_ne_zero 2 hX (le_antisymm mvpoly_poly_ideal_exists_lem_42 zero_le)
  have hhi := artin_galois_ne_zero_lem_672 (pow_ne_zero _ hX) mvpoly_poly_ideal_exists_lem_42
  rw [(artin_galois_eq_lem_10438 hX 2).1, (artin_galois_eq_lem_10438 h_prod_ne_zero_hyp_6 2).1, h_step_hyp_32752.2,
    (artin_galois_eq_lem_10272 h2 (pow_ne_zero _ (mul_ne_zero h_ne_zero_hyp_598 h_lt_hyp_838))).1,
    (artin_galois_eq_lem_10438 (mul_ne_zero h_ne_zero_hyp_598 h_lt_hyp_838) 2).1, (artin_galois_eq_lem_10272 h_ne_zero_hyp_598 h_lt_hyp_838).1] at hhi
  have h_step_hyp_46662 : ∀ {ι : Type} (f : ι → F) (s : Finset ι), IsPolynomialRingsIffPred48 (s.sup fun i => S.polynomial_rings_lt_lem_158 (f i)) = 0 := by
    intro ι f s
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs, IsPolynomialRingsIffPred48]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup s hs (fun i => S.polynomial_rings_lt_lem_158 (f i))
    rw [hi]; exact S.prop_fld_810 _
  have h_step_hyp_36560 : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a) = 0 := by
    unfold IsCoreArithmeticEqPred
    refine artin_galois_eq_zero_lem_266 ?_ (h_step_hyp_46662 a Finset.univ)
    rcases max_choice (S.polynomial_rings_lt_lem_158 (a 0)) (S.polynomial_rings_lt_lem_158 (a 1)) with h | h <;> rw [h] <;> exact S.prop_fld_810 _
  have h_step_hyp_35442 : IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) = 0 := by
    unfold tensor_liouville_eq_lem
    exact artin_galois_eq_zero_lem_266 (h_step_hyp_46662 (fun q : Fin 4 × Fin 4 => mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) Finset.univ)
      (abs_eq_zero_lem_426 (h_step_hyp_46662 a Finset.univ) 2)
  have h_finrank_le_hyp_98 : IsPolynomialRingsIffPred48 L = 0 := hL ▸ artin_galois_eq_zero_lem_266 h_step_hyp_35442 h_step_hyp_36560
  have h_mem_hyp_2608 : S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ^ 4 * L ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ h_ne_zero_hyp_598)) (pow_ne_zero _ h_le_hyp_4022)
  have h_eq_hyp_1020 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ^ 4 * L ^ 2) =
      matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) + 4 * matrixLinearDef_900 (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a) + 2 * matrixLinearDef_900 L := by
    rw [(artin_galois_eq_lem_10272 (mul_ne_zero h2 (pow_ne_zero _ h_ne_zero_hyp_598)) (pow_ne_zero _ h_le_hyp_4022)).1,
      (artin_galois_eq_lem_10272 h2 (pow_ne_zero _ h_ne_zero_hyp_598)).1, (artin_galois_eq_lem_10438 h_ne_zero_hyp_598 4).1,
      (artin_galois_eq_lem_10438 h_le_hyp_4022 2).1]
    push_cast; ring
  have h_step_hyp_59658 : IsPolynomialRingsIffPred48 (S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ^ 4 * L ^ 2) = 0 :=
    artin_galois_eq_zero_lem_270 (artin_galois_eq_zero_lem_270 (S.prop_fld_810 2) (abs_eq_zero_lem_426 h_step_hyp_36560 4)) (abs_eq_zero_lem_426 h_finrank_le_hyp_98 2)
  refine artin_galois_eq_lem_4154 hX h_mem_hyp_2608 ?_ (by rw [h_le_hyp_14208, h_step_hyp_59658])
  rw [h_eq_hyp_1020, h_step_hyp_45838]
  push_cast at hlo hhi
  linarith

theorem artin_galois_le_lem_230 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (h_exists_hyp_20 : CoreArithmeticOneNs D a)
    (hem : IsCoreArithmeticEqPred w a < 1) (h_integral_hyp_2 : CombinatoricsGraphNs72 D w δ a) (hb : absDef w a < w 2 * IsCoreArithmeticEqPred w a ^ 8) :
    w (a 0) = w (a 1) ∧ w (a 2) = norm_le_lem w a ∧ w (a 3) = norm_le_lem w a ∧ w (lam D a) * IsCoreArithmeticEqPred w a = tensor_liouville_eq_lem D w a ∧
      w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) ≤ max (IsCoreArithmeticEqPred w a ^ 6 * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1)) (absDef w a * w (lam D a) * norm_le_lem w a ^ 2) := by
  unfold CombinatoricsGraphNs72 at h_integral_hyp_2
  simp only [hem, ↓reduceIte] at h_integral_hyp_2
  have h_discr_le_hyp_2 := h_integral_hyp_2.1
  clear h_integral_hyp_2
  unfold IsCoreArithmeticEqPred absDef at hb ⊢
  unfold IsCoreArithmeticEqPred at hem
  unfold suppCoeffSumDef_2 IsCoreArithmeticEqPred tensor_liouville_eq_lem at h_discr_le_hyp_2
  unfold tensor_liouville_eq_lem
  set N := norm_le_lem w a with h_step_hyp_57466
  set T := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) with h_step_hyp_60652
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  have hle : ∀ i, w (a i) ≤ N := fun i => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (a i) := fun i => (Valuation.pos_iff w).2 (coeff_ne_zero_of_val_lem i)
  have h_le_hyp_1950 : 0 < N := lt_of_lt_of_le (hpos 0) (hle 0)
  have val_fld_4070 : N ≠ 0 := h_le_hyp_1950.ne'
  have h_step_hyp_62116 : max (w (a 0)) (w (a 1)) < N := (div_lt_one₀ h_le_hyp_1950).1 hem
  have hb' : w (artinGaloisDef_44 a) < w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
    have h1 := (div_lt_iff₀ (pow_pos h_le_hyp_1950 8)).1 hb
    have e : w 2 * (max (w (a 0)) (w (a 1)) / N) ^ 8 * N ^ 8 =
        w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
      field_simp
    rwa [e] at h1
  have hB : w (artinGaloisDef_44 a) < max (w (a 0)) (w (a 1)) ^ 8 :=
    lt_of_lt_of_le hb' (mul_le_of_le_one_left zero_le h2.le)
  have matrix_linear_le_lem_662 : w (a 0) = w (a 1) := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have e : w (artinGaloisDef_44 a) = w (a 1) ^ 8 := by
        unfold artinGaloisDef_44
        rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at hB
      exact lt_irrefl _ hB
    · have e : w (artinGaloisDef_44 a) = w (a 0) ^ 8 := by
        unfold artinGaloisDef_44
        rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at hB
      exact lt_irrefl _ hB
  have hM : max (w (a 0)) (w (a 1)) = w (a 0) := by rw [matrix_linear_le_lem_662, max_self]
  rw [hM] at hb' hB h_step_hyp_62116 h_discr_le_hyp_2 ⊢
  have heq : artinGaloisDef_44 a = a 2 ^ 8 - a 3 ^ 8 := by
    unfold artinGaloisDef_44
    linear_combination h_exists_hyp_20.eq
  have hBN : w (artinGaloisDef_44 a) < N ^ 8 := lt_trans hB (pow_lt_pow_left₀ h_step_hyp_62116 zero_le (by norm_num))
  have h23 : w (a 2) = N ∧ w (a 3) = N := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (a i))
    have hi' : N = w (a i) := hi
    fin_cases i
    · change N = w (a 0) at hi'
      rw [hi'] at h_step_hyp_62116
      exact absurd h_step_hyp_62116 (lt_irrefl _)
    · change N = w (a 1) at hi'
      rw [hi', ← matrix_linear_le_lem_662] at h_step_hyp_62116
      exact absurd h_step_hyp_62116 (lt_irrefl _)
    · change N = w (a 2) at hi'
      refine ⟨hi'.symm, ?_⟩
      by_contra h
      have hlt : w (a 3) < w (a 2) := hi' ▸ lt_of_le_of_ne (hle 3) h
      have e : w (artinGaloisDef_44 a) = w (a 2) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
    · change N = w (a 3) at hi'
      refine ⟨?_, hi'.symm⟩
      by_contra h
      have hlt : w (a 2) < w (a 3) := hi' ▸ lt_of_le_of_ne (hle 2) h
      have e : w (artinGaloisDef_44 a) = w (a 3) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hb'
    exact not_lt_zero hb'
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h_ne_zero_hyp_556
  have core_arithmetic_exists_lem_828 := congrArg D h_exists_hyp_20.eq
  simp only [Derivation.leibniz_pow, map_add, smul_eq_mul, nsmul_eq_mul] at core_arithmetic_exists_lem_828
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ h_dvd_hyp_98
    linear_combination core_arithmetic_exists_lem_828
  have hI : a 1 * a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 2 3 = a 3 * a 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 - artinGaloisDef_44 a * mvpoly_poly_coeff_ne_zero_lem D a 3 1 := by
    unfold mvpoly_poly_coeff_ne_zero_lem artinGaloisDef_44
    linear_combination (a 1 * a 3) * hd - (a 1 * D (a 3)) * h_exists_hyp_20.eq
  have hc : 0 < w (a 0) * N ^ 7 := mul_pos (hpos 0) (pow_pos h_le_hyp_1950 7)
  have hw : w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) * (w (a 0) * N ^ 7) ≤
      max (N * w (a 0) ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1)) (w (artinGaloisDef_44 a) * w (mvpoly_poly_coeff_ne_zero_lem D a 3 1)) := by
    have h := Valuation.map_sub w (a 3 * a 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 0 1) (artinGaloisDef_44 a * mvpoly_poly_coeff_ne_zero_lem D a 3 1)
    rw [← hI] at h
    simp only [Valuation.map_mul, Valuation.map_pow, h23.1, h23.2, ← matrix_linear_le_lem_662] at h
    rw [mul_comm]
    exact h
  have val_fld_4140 : w (lam D a) = w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) / (w (a 0) * N) := by
    unfold lam
    rw [Valuation.map_div, Valuation.map_mul, ← matrix_linear_le_lem_662, h23.2]
  have h_ne_zero_hyp_1684 : w (a 0) ≠ 0 := (hpos 0).ne'
  have h5 : w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) ≤ max ((w (a 0) / N) ^ 6 * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1))
      (w (artinGaloisDef_44 a) / N ^ 8 * w (lam D a) * N ^ 2) := by
    have zmodDef_180 : (w (a 0) / N) ^ 6 * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) * (w (a 0) * N ^ 7) =
        N * w (a 0) ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) := by
      field_simp
    have zmodDef_270 : w (artinGaloisDef_44 a) / N ^ 8 * w (lam D a) * N ^ 2 * (w (a 0) * N ^ 7) =
        w (artinGaloisDef_44 a) * w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) := by
      rw [val_fld_4140]
      field_simp
    rcases le_max_iff.1 hw with h | h
    · apply le_max_of_le_left
      rw [← mul_le_mul_iff_of_pos_right hc, zmodDef_180]
      exact h
    · apply le_max_of_le_right
      rw [← mul_le_mul_iff_of_pos_right hc, zmodDef_270]
      exact h
  have h_step_hyp_18708 : w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) ≤ T :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (3, 1))
  have h_step_hyp_18944 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) * N < w (a 0) * T := by
    have h := mul_lt_mul_of_pos_right h_discr_le_hyp_2 (pow_pos h_le_hyp_1950 3)
    have e1 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) / N ^ 2 * N ^ 3 = w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) * N := by
      field_simp
    have e2 : w (a 0) / N * (T / N ^ 2) * N ^ 3 = w (a 0) * T := by
      field_simp
    rwa [e1, e2] at h
  have h_step_hyp_61742 : w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) = T := by
    refine le_antisymm h_step_hyp_18708 ?_
    by_contra hlt
    rw [not_le] at hlt
    have h_lt_hyp_1728 : 0 < T := lt_of_le_of_lt zero_le hlt
    have hanti : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D a j i) = w (mvpoly_poly_coeff_ne_zero_lem D a i j) := by
      intro i j
      rw [show mvpoly_poly_coeff_ne_zero_lem D a j i = -mvpoly_poly_coeff_ne_zero_lem D a i j by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
    have hdiag : ∀ i, w (mvpoly_poly_coeff_ne_zero_lem D a i i) = 0 := by
      intro i
      rw [show mvpoly_poly_coeff_ne_zero_lem D a i i = 0 by unfold mvpoly_poly_coeff_ne_zero_lem; ring, map_zero]
    have h_step_hyp_40050 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < T := by
      have h : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) * N < T * N := by
        refine lt_of_lt_of_le h_step_hyp_18944 ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hle 0) zero_le
      exact (mul_lt_mul_iff_of_pos_right h_le_hyp_1950).1 h
    have h_step_hyp_50530 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 3) < T := by
      rw [hanti]
      exact hlt
    have hUc : w (a 0) ^ 8 * T ≤ T * (w (a 0) * N ^ 7) := by
      have e : w (a 0) ^ 8 = w (a 0) * w (a 0) ^ 7 := by rw [← pow_succ']
      rw [mul_comm, e]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (hle 0) 7) zero_le) zero_le
    have h_step_hyp_8356 : w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < T := by
      have val_fld_4958 : N * w (a 0) ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < w (a 0) ^ 8 * T := by
        calc N * w (a 0) ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) = w (a 0) ^ 7 * (w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) * N) := by
              ac_rfl
          _ < w (a 0) ^ 7 * (w (a 0) * T) := mul_lt_mul_of_pos_left h_step_hyp_18944 (pow_pos (hpos 0) 7)
          _ = w (a 0) ^ 8 * T := by rw [← mul_assoc, ← pow_succ]
      have h31 : 0 < w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) := (Valuation.pos_iff w).2 (h_exists_hyp_20.core_arithmetic_exists_lem_1016 3 1 (by decide))
      have polynomial_rings_le_lem_644 : w (artinGaloisDef_44 a) * w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) < w (a 0) ^ 8 * T :=
        mul_lt_mul hB h_step_hyp_18708 h31 zero_le
      have h : w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) * (w (a 0) * N ^ 7) < T * (w (a 0) * N ^ 7) :=
        lt_of_le_of_lt hw (max_lt (lt_of_lt_of_le val_fld_4958 hUc) (lt_of_lt_of_le polynomial_rings_le_lem_644 hUc))
      exact (mul_lt_mul_iff_of_pos_right hc).1 h
    have h_step_hyp_14968 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 2) < T := by
      have rel : mvpoly_poly_coeff_ne_zero_lem D a 1 2 * a 3 = -(mvpoly_poly_coeff_ne_zero_lem D a 2 3 * a 1) - mvpoly_poly_coeff_ne_zero_lem D a 3 1 * a 2 := by
        unfold mvpoly_poly_coeff_ne_zero_lem
        ring
      have h : w (mvpoly_poly_coeff_ne_zero_lem D a 1 2) * N < T * N := by
        have e := congrArg w rel
        rw [Valuation.map_mul, h23.2] at e
        rw [e]
        apply Valuation.map_sub_lt
        · rw [Valuation.map_neg, Valuation.map_mul, ← matrix_linear_le_lem_662]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h_step_hyp_8356 (hle 0) zero_le h_le_hyp_1950
        · rw [Valuation.map_mul, h23.1]
          exact mul_lt_mul_of_pos_right hlt h_le_hyp_1950
      exact (mul_lt_mul_iff_of_pos_right h_le_hyp_1950).1 h
    have h_step_hyp_10534 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 2) < T := by
      have rel : mvpoly_poly_coeff_ne_zero_lem D a 0 2 * a 1 = mvpoly_poly_coeff_ne_zero_lem D a 0 1 * a 2 + mvpoly_poly_coeff_ne_zero_lem D a 1 2 * a 0 := by
        unfold mvpoly_poly_coeff_ne_zero_lem
        ring
      have h : w (mvpoly_poly_coeff_ne_zero_lem D a 0 2) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← matrix_linear_le_lem_662] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.1, mul_comm T]
          exact h_step_hyp_18944
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right h_step_hyp_14968 (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have h_step_hyp_10914 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 3) < T := by
      have rel : mvpoly_poly_coeff_ne_zero_lem D a 0 3 * a 1 = mvpoly_poly_coeff_ne_zero_lem D a 0 1 * a 3 + mvpoly_poly_coeff_ne_zero_lem D a 1 3 * a 0 := by
        unfold mvpoly_poly_coeff_ne_zero_lem
        ring
      have h : w (mvpoly_poly_coeff_ne_zero_lem D a 0 3) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← matrix_linear_le_lem_662] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.2, mul_comm T]
          exact h_step_hyp_18944
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right h_step_hyp_50530 (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have core_arithmetic_eq_lem_7230 : ∀ q : Fin 4 × Fin 4, w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) < T := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact h_step_hyp_40050 | exact h_step_hyp_10534 | exact h_step_hyp_10914 | exact h_step_hyp_14968 | exact h_step_hyp_50530 | exact h_step_hyp_8356 | exact hlt
        | (rw [hanti]; first | exact h_step_hyp_40050 | exact h_step_hyp_10534 | exact h_step_hyp_10914 | exact h_step_hyp_14968 | exact h_step_hyp_8356)
        | (rw [hdiag]; exact h_lt_hyp_1728)
    have h : T < T :=
      (Finset.sup_lt_iff (s := Finset.univ) (lt_of_le_of_lt bot_le hlt)).2 (fun q _ => core_arithmetic_eq_lem_7230 q)
    exact lt_irrefl T h
  refine ⟨matrix_linear_le_lem_662, h23.1, h23.2, ?_, h5⟩
  rw [val_fld_4140, h_step_hyp_61742]
  field_simp

theorem artin_galois_prop_lem_1706 (t em tensor_liouville_eq_lem suppCoeffSumDef_2 mvpolyPolySumDef_62 nb X r wl : Γ) (ht : t < 1) (hem : em < 1) (h_ne_zero_hyp_598 : em ≠ 0)
    (hep : tensor_liouville_eq_lem ≠ 0) (hpn0 : suppCoeffSumDef_2 ≠ 0) (h_step_hyp_61424 : X ≠ 0) (hnb : nb < t ^ 2 * em ^ 8)
    (hpn : suppCoeffSumDef_2 < em * tensor_liouville_eq_lem) (hX : t * (em * tensor_liouville_eq_lem) ^ 2 < X)
    (val_fld_2826 : tensor_liouville_eq_lem * suppCoeffSumDef_2 ≤ t * X ∨ tensor_liouville_eq_lem * suppCoeffSumDef_2 ≤ em ^ 7 * mvpolyPolySumDef_62 ^ 2 ∨ tensor_liouville_eq_lem * suppCoeffSumDef_2 ≤ nb * em * tensor_liouville_eq_lem ^ 2)
    (val_fld_1674 : mvpolyPolySumDef_62 ^ 2 ≤ t * X ∨ mvpolyPolySumDef_62 ^ 2 ≤ em * tensor_liouville_eq_lem * suppCoeffSumDef_2)
    (hr : r ≤ em ^ 6 * suppCoeffSumDef_2 ∨ r ≤ nb * wl) (hwl : wl * em = tensor_liouville_eq_lem) :
    mvpolyPolySumDef_62 * em * tensor_liouville_eq_lem < X ∧ max suppCoeffSumDef_2 r * tensor_liouville_eq_lem < X := by
  have h_le_hyp_15196 : 0 < X := zero_lt_iff.2 h_step_hyp_61424
  have hemp : 0 < em := zero_lt_iff.2 h_ne_zero_hyp_598
  have h_lt_hyp_1546 : 0 < tensor_liouville_eq_lem := zero_lt_iff.2 hep
  have h_step_hyp_30444 : X * (t * (em * tensor_liouville_eq_lem) ^ 2) < X ^ 2 := by
    rw [pow_two X]; exact mul_lt_mul_of_pos_left hX h_le_hyp_15196
  have g1 : mvpolyPolySumDef_62 * em * tensor_liouville_eq_lem < X := by
    refine lt_of_not_ge fun h => ?_
    have hX2 : X ^ 2 ≤ mvpolyPolySumDef_62 ^ 2 * (em * tensor_liouville_eq_lem) ^ 2 := by
      calc X ^ 2 ≤ (mvpolyPolySumDef_62 * em * tensor_liouville_eq_lem) ^ 2 := pow_le_pow_left₀ zero_le h 2
        _ = mvpolyPolySumDef_62 ^ 2 * (em * tensor_liouville_eq_lem) ^ 2 := by simp only [pow_two]; ac_rfl
    rcases val_fld_1674 with h2 | h2
    · have : X ^ 2 ≤ X * (t * (em * tensor_liouville_eq_lem) ^ 2) :=
        calc X ^ 2 ≤ mvpolyPolySumDef_62 ^ 2 * (em * tensor_liouville_eq_lem) ^ 2 := hX2
          _ ≤ (t * X) * (em * tensor_liouville_eq_lem) ^ 2 := mul_le_mul' h2 le_rfl
          _ = X * (t * (em * tensor_liouville_eq_lem) ^ 2) := by ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this h_step_hyp_30444)
    rcases val_fld_2826 with h1 | h1 | h1
    · have : X ^ 2 ≤ X * (t * (em * tensor_liouville_eq_lem) ^ 2) :=
        calc X ^ 2 ≤ mvpolyPolySumDef_62 ^ 2 * (em * tensor_liouville_eq_lem) ^ 2 := hX2
          _ ≤ (em * tensor_liouville_eq_lem * suppCoeffSumDef_2) * (em * tensor_liouville_eq_lem) ^ 2 := mul_le_mul' h2 le_rfl
          _ = em * ((tensor_liouville_eq_lem * suppCoeffSumDef_2) * (em * tensor_liouville_eq_lem) ^ 2) := by ac_rfl
          _ ≤ 1 * ((t * X) * (em * tensor_liouville_eq_lem) ^ 2) := mul_le_mul' hem.le (mul_le_mul' h1 le_rfl)
          _ = X * (t * (em * tensor_liouville_eq_lem) ^ 2) := by rw [one_mul]; ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this h_step_hyp_30444)
    · have hpos : 0 < tensor_liouville_eq_lem * suppCoeffSumDef_2 := zero_lt_iff.2 (mul_ne_zero hep hpn0)
      have h_dvd_hyp_98 : em ^ 8 < 1 := pow_lt_one₀ zero_le hem (by norm_num)
      have : tensor_liouville_eq_lem * suppCoeffSumDef_2 < tensor_liouville_eq_lem * suppCoeffSumDef_2 :=
        calc tensor_liouville_eq_lem * suppCoeffSumDef_2 ≤ em ^ 7 * mvpolyPolySumDef_62 ^ 2 := h1
          _ ≤ em ^ 7 * (em * tensor_liouville_eq_lem * suppCoeffSumDef_2) := mul_le_mul' le_rfl h2
          _ = em ^ 8 * (tensor_liouville_eq_lem * suppCoeffSumDef_2) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < 1 * (tensor_liouville_eq_lem * suppCoeffSumDef_2) := mul_lt_mul_of_pos_right h_dvd_hyp_98 hpos
          _ = tensor_liouville_eq_lem * suppCoeffSumDef_2 := one_mul _
      exact lt_irrefl _ this
    · have hp : suppCoeffSumDef_2 ≤ nb * em * tensor_liouville_eq_lem := by
        refine le_of_mul_le_mul_left ?_ h_lt_hyp_1546
        calc tensor_liouville_eq_lem * suppCoeffSumDef_2 ≤ nb * em * tensor_liouville_eq_lem ^ 2 := h1
          _ = tensor_liouville_eq_lem * (nb * em * tensor_liouville_eq_lem) := by simp only [pow_two]; ac_rfl
      have hY : 0 < (em * tensor_liouville_eq_lem) ^ 4 := pow_pos (mul_pos hemp h_lt_hyp_1546) 4
      have : X ^ 2 < X ^ 2 :=
        calc X ^ 2 ≤ mvpolyPolySumDef_62 ^ 2 * (em * tensor_liouville_eq_lem) ^ 2 := hX2
          _ ≤ (em * tensor_liouville_eq_lem * suppCoeffSumDef_2) * (em * tensor_liouville_eq_lem) ^ 2 := mul_le_mul' h2 le_rfl
          _ ≤ (em * tensor_liouville_eq_lem * (nb * em * tensor_liouville_eq_lem)) * (em * tensor_liouville_eq_lem) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl
          _ = nb * (em * tensor_liouville_eq_lem) ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < (t ^ 2 * em ^ 8) * (em * tensor_liouville_eq_lem) ^ 4 := mul_lt_mul_of_pos_right hnb hY
          _ ≤ (t ^ 2 * 1) * (em * tensor_liouville_eq_lem) ^ 4 :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_le_one' hem.le 8)) le_rfl
          _ = (t * (em * tensor_liouville_eq_lem) ^ 2) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
          _ < X ^ 2 := pow_lt_pow_left₀ hX zero_le two_ne_zero
      exact lt_irrefl _ this
  have g2 : suppCoeffSumDef_2 * tensor_liouville_eq_lem < X := by
    refine lt_of_not_ge fun h => ?_
    rcases val_fld_2826 with h1 | h1 | h1
    · have : X < X :=
        calc X ≤ suppCoeffSumDef_2 * tensor_liouville_eq_lem := h
          _ = tensor_liouville_eq_lem * suppCoeffSumDef_2 := mul_comm _ _
          _ ≤ t * X := h1
          _ < 1 * X := mul_lt_mul_of_pos_right ht h_le_hyp_15196
          _ = X := one_mul X
      exact lt_irrefl _ this
    · have hg : (mvpolyPolySumDef_62 * em * tensor_liouville_eq_lem) ^ 2 < X ^ 2 := pow_lt_pow_left₀ g1 zero_le two_ne_zero
      have h7 : 0 < em ^ 7 := pow_pos hemp 7
      have : X * (em * tensor_liouville_eq_lem) ^ 2 < X * (em * tensor_liouville_eq_lem) ^ 2 :=
        calc X * (em * tensor_liouville_eq_lem) ^ 2 ≤ (tensor_liouville_eq_lem * suppCoeffSumDef_2) * (em * tensor_liouville_eq_lem) ^ 2 :=
            mul_le_mul' (by rwa [mul_comm]) le_rfl
          _ ≤ (em ^ 7 * mvpolyPolySumDef_62 ^ 2) * (em * tensor_liouville_eq_lem) ^ 2 := mul_le_mul' h1 le_rfl
          _ = em ^ 7 * (mvpolyPolySumDef_62 * em * tensor_liouville_eq_lem) ^ 2 := by simp only [pow_two]; ac_rfl
          _ < em ^ 7 * X ^ 2 := mul_lt_mul_of_pos_left hg h7
          _ = X * (em ^ 7 * X) := by simp only [pow_two]; ac_rfl
          _ ≤ X * (em ^ 7 * (suppCoeffSumDef_2 * tensor_liouville_eq_lem)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl h)
          _ ≤ X * (em ^ 7 * (em * tensor_liouville_eq_lem * tensor_liouville_eq_lem)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hpn.le le_rfl))
          _ = X * ((em * tensor_liouville_eq_lem) ^ 2 * em ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ X * ((em * tensor_liouville_eq_lem) ^ 2 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_one' hem.le 6))
          _ = X * (em * tensor_liouville_eq_lem) ^ 2 := by rw [mul_one]
      exact lt_irrefl _ this
    · have hq : 0 < em * tensor_liouville_eq_lem ^ 2 := mul_pos hemp (pow_pos h_lt_hyp_1546 2)
      have : X < X :=
        calc X ≤ suppCoeffSumDef_2 * tensor_liouville_eq_lem := h
          _ = tensor_liouville_eq_lem * suppCoeffSumDef_2 := mul_comm _ _
          _ ≤ nb * em * tensor_liouville_eq_lem ^ 2 := h1
          _ = nb * (em * tensor_liouville_eq_lem ^ 2) := mul_assoc _ _ _
          _ < (t ^ 2 * em ^ 8) * (em * tensor_liouville_eq_lem ^ 2) := mul_lt_mul_of_pos_right hnb hq
          _ = t * (em * tensor_liouville_eq_lem) ^ 2 * (t * em ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ t * (em * tensor_liouville_eq_lem) ^ 2 * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 7))
          _ = t * (em * tensor_liouville_eq_lem) ^ 2 := by rw [mul_one, mul_one]
          _ < X := hX
      exact lt_irrefl _ this
  refine ⟨g1, ?_⟩
  rcases le_total suppCoeffSumDef_2 r with hpr | hpr
  · rw [max_eq_right hpr]
    rcases hr with h3 | h3
    · calc r * tensor_liouville_eq_lem ≤ (em ^ 6 * suppCoeffSumDef_2) * tensor_liouville_eq_lem := mul_le_mul' h3 le_rfl
        _ ≤ (1 * suppCoeffSumDef_2) * tensor_liouville_eq_lem := mul_le_mul' (mul_le_mul' (pow_le_one' hem.le 6) le_rfl) le_rfl
        _ = suppCoeffSumDef_2 * tensor_liouville_eq_lem := by rw [one_mul]
        _ < X := g2
    · refine lt_of_mul_lt_mul_left (a := em) ?_ zero_le
      calc em * (r * tensor_liouville_eq_lem) ≤ em * (nb * wl * tensor_liouville_eq_lem) := mul_le_mul' le_rfl (mul_le_mul' h3 le_rfl)
        _ = nb * tensor_liouville_eq_lem * (wl * em) := by ac_rfl
        _ = nb * tensor_liouville_eq_lem ^ 2 := by rw [hwl, pow_two, mul_assoc]
        _ < (t ^ 2 * em ^ 8) * tensor_liouville_eq_lem ^ 2 := mul_lt_mul_of_pos_right hnb (pow_pos h_lt_hyp_1546 2)
        _ = em * (t * (em * tensor_liouville_eq_lem) ^ 2) * (t * em ^ 5) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ em * (t * (em * tensor_liouville_eq_lem) ^ 2) * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 5))
        _ = em * (t * (em * tensor_liouville_eq_lem) ^ 2) := by rw [mul_one, mul_one]
        _ < em * X := mul_lt_mul_of_pos_left hX hemp
  · rw [max_eq_left hpr]; exact g2

theorem artin_galois_le_lem_2126 (x core_arithmetic_le_lem_1694 y2 h_val_hyp_172 u v1 v2 v3 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 (max v2 v3))
    (hu : u = x * c) (h1 : v1 ≤ core_arithmetic_le_lem_1694 * c) (h2 : v2 = y2 * c) (h3 : v3 = h_val_hyp_172 * c) :
    x ≤ core_arithmetic_le_lem_1694 ∨ x ≤ y2 ∨ x ≤ h_val_hyp_172 := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  rcases le_max_iff.1 h' with h'' | h''
  · exact Or.inr (Or.inl (le_of_mul_le_mul_right (hu ▸ h2 ▸ h'') hcp))
  · exact Or.inr (Or.inr (le_of_mul_le_mul_right (hu ▸ h3 ▸ h'') hcp))

theorem artin_galois_le_lem_2454 (x core_arithmetic_le_lem_1694 y2 u v1 v2 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 v2)
    (hu : u = x * c) (h1 : v1 ≤ core_arithmetic_le_lem_1694 * c) (h2 : v2 = y2 * c) : x ≤ core_arithmetic_le_lem_1694 ∨ x ≤ y2 := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  · exact Or.inr (le_of_mul_le_mul_right (hu ▸ h2 ▸ h') hcp)

theorem artin_galois_eq_lem_8522 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : polynomial_rings_eq_lem D δ (core_arithmetic_prop_lem_170 a) 0 = polynomial_rings_eq_lem D δ a 2 := by
  unfold polynomial_rings_eq_lem
  congr 1
  simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, core_arithmetic_prop_lem_170, Fin.succAbove]
  ring

theorem artin_galois_lt_lem_606 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (h_exists_hyp_20 : CoreArithmeticOneNs D a)
    (hem : IsCoreArithmeticEqPred w a < 1) (h_integral_hyp_2 : CombinatoricsGraphNs72 D w δ a) (hn : MatrixLinearExpansionNs w a) (hX : X ≠ 0)
    (hz : IsCoreArithmeticLtPred20 D w δ a = X ^ 2) (h_le_hyp_13234 : ¬ IsCoreArithmeticLtPred20 D w δ a ≤ (w 2 * (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) ^ 2) ^ 2)
    (h_le_hyp_9430 : coreArithmeticDef_458 D w δ a ≤ w 2 * X) :
    mvpolyPolySumDef_62 D w δ a 2 * IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a < X ∧ polynomial_rings_eq_lem_2 D w a * tensor_liouville_eq_lem D w a < X := by
  have hw0 : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (h_exists_hyp_20.ne i)
  have hle : ∀ i, w (a i) ≤ norm_le_lem w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have val_fld_4070 : norm_le_lem w a ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hw0 0 (le_antisymm h0 zero_le)
  have h_lt_hyp_628 : 0 < norm_le_lem w a := zero_lt_iff.2 val_fld_4070
  have hmax : max (w (a 0)) (w (a 1)) < norm_le_lem w a := by
    have h := hem
    rw [IsCoreArithmeticEqPred, div_lt_iff₀ h_lt_hyp_628, one_mul] at h
    exact h
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w a = IsCoreArithmeticEqPred w a := by
    have h23 : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      have key : ∀ i, w (a i) ≤ max (w (a 0)) (w (a 1)) := by
        intro i
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
        · exact (le_max_left _ _).trans hc'.le
        · exact (le_max_right _ _).trans hc'.le
      exact absurd (Finset.sup_le fun i _ => key i) (not_le.2 hmax)
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, IsCoreArithmeticEqPred, min_eq_left h23]
  have matrix_linear_prop_lem_1010 : w (4 : F) = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, pow_two]
  have hnb : absDef w a < w 2 ^ 2 * IsCoreArithmeticEqPred w a ^ 8 := by
    have h := hn
    rw [MatrixLinearExpansionNs, mvpoly_poly_supp_mem_lem_114, matrix_linear_prop_lem_1010] at h
    exact h
  have hb : absDef w a < w 2 * IsCoreArithmeticEqPred w a ^ 8 :=
    hnb.trans_le (mul_le_mul' (by rw [pow_two]; exact mul_le_of_le_one_right' h2.le) le_rfl)
  obtain ⟨matrix_linear_le_lem_662, h_step_hyp_18246, h_step_hyp_5782, val_fld_4140, h23⟩ := artin_galois_le_lem_230 K F D w δ a h2 h_exists_hyp_20 hem h_integral_hyp_2 hb
  have hP : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) = suppCoeffSumDef_2 D w a * norm_le_lem w a ^ 2 := by
    rw [suppCoeffSumDef_2, div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
  have hM : w (polynomial_rings_eq_lem D δ a 2) = mvpolyPolySumDef_62 D w δ a 2 * norm_le_lem w a ^ 3 := by
    rw [mvpolyPolySumDef_62, div_mul_cancel₀ _ (pow_ne_zero 3 val_fld_4070)]
  have hB : w (artinGaloisDef_44 a) = absDef w a * norm_le_lem w a ^ 8 := by
    rw [absDef, div_mul_cancel₀ _ (pow_ne_zero 8 val_fld_4070)]
  have hA : w (a 0) = IsCoreArithmeticEqPred w a * norm_le_lem w a := by
    rw [IsCoreArithmeticEqPred, ← matrix_linear_le_lem_662, max_self, div_mul_cancel₀ _ val_fld_4070]
  have hA1 : w (a 1) = IsCoreArithmeticEqPred w a * norm_le_lem w a := matrix_linear_le_lem_662 ▸ hA
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred w a ≠ 0 := by
    intro h
    have h' := hA
    rw [h, zero_mul] at h'
    exact hw0 0 h'
  have hQ : w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) = tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 := by
    have coeff_ne_zero_of_val_lem : IsCoreArithmeticEqPred w a * norm_le_lem w a * norm_le_lem w a ≠ 0 := mul_ne_zero (mul_ne_zero h_ne_zero_hyp_598 val_fld_4070) val_fld_4070
    rw [← val_fld_4140, lam, map_div₀, map_mul, hA1, h_step_hyp_5782]
    calc w (mvpoly_poly_coeff_ne_zero_lem D a 3 1)
        = w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) / (IsCoreArithmeticEqPred w a * norm_le_lem w a * norm_le_lem w a) * (IsCoreArithmeticEqPred w a * norm_le_lem w a * norm_le_lem w a) :=
          (div_mul_cancel₀ _ coeff_ne_zero_of_val_lem).symm
      _ = w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) / (IsCoreArithmeticEqPred w a * norm_le_lem w a * norm_le_lem w a) * IsCoreArithmeticEqPred w a * norm_le_lem w a ^ 2 := by
          rw [pow_two]; ac_rfl
  have h_lt_hyp_838 : tensor_liouville_eq_lem D w a ≠ 0 := by
    intro h
    have h' := hQ
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (h_exists_hyp_20.core_arithmetic_exists_lem_1016 3 1 (by decide)) h'
  have hpn0 : suppCoeffSumDef_2 D w a ≠ 0 := by
    intro h
    have h' := hP
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (h_exists_hyp_20.core_arithmetic_exists_lem_1016 0 1 (by decide)) h'
  have h_eq_hyp_2980 := h_integral_hyp_2
  rw [CombinatoricsGraphNs72, if_pos hem] at h_eq_hyp_2980
  have h_mem_hyp_2866 : w 2 * (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) ^ 2 < X := by
    rw [hz] at h_le_hyp_13234
    exact lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_not_ge h_le_hyp_13234)
  have h_step_hyp_10528 : w (a 0) ≠ norm_le_lem w a := fun h => (ne_of_lt hmax) (by rw [← matrix_linear_le_lem_662, max_self, h])
  have h_le_hyp_1756 : derivDef_100 D w δ a ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivDef_100 D w δ (coreArithmeticDef_182 k a)) (Finset.mem_univ 0)) h_le_hyp_9430
  rw [derivDef_100, if_neg h_step_hyp_10528, if_pos h_step_hyp_18246] at h_le_hyp_1756
  have h_step_hyp_52400 : coreArithmeticDef_1270 D δ a * a 2 ^ 14 = a 0 ^ 7 * polynomial_rings_eq_lem D δ a 2 ^ 2 +
      mvpoly_poly_coeff_ne_zero_lem D a 1 3 * (a 2 ^ 8 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 + artinGaloisDef_44 a * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3) := by
    rw [coreArithmeticDef_1270, div_mul_cancel₀ _ (pow_ne_zero 14 (h_exists_hyp_20.ne 2))]
  have val_fld_6406 : mvpoly_poly_coeff_ne_zero_lem D a 1 3 * (a 2 ^ 8 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1) = coreArithmeticDef_1270 D δ a * a 2 ^ 14 -
      (a 0 ^ 7 * polynomial_rings_eq_lem D δ a 2 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D a 1 3 * (artinGaloisDef_44 a * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3)) := by
    rw [h_step_hyp_52400]; ring
  have h_le_hyp_10920 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 3) = w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) := by
    rw [show mvpoly_poly_coeff_ne_zero_lem D a 1 3 = -mvpoly_poly_coeff_ne_zero_lem D a 3 1 by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]
  have h_step_hyp_26924 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 3 * (a 2 ^ 8 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1)) ≤ max (w (coreArithmeticDef_1270 D δ a * a 2 ^ 14))
      (max (w (a 0 ^ 7 * polynomial_rings_eq_lem D δ a 2 ^ 2)) (w (mvpoly_poly_coeff_ne_zero_lem D a 1 3 * (artinGaloisDef_44 a * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3)))) := by
    rw [val_fld_6406]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl (Valuation.map_add _ _ _))
  have val_fld_2826 := artin_galois_le_lem_2126 (tensor_liouville_eq_lem D w a * suppCoeffSumDef_2 D w a) (w 2 * X) (IsCoreArithmeticEqPred w a ^ 7 * mvpolyPolySumDef_62 D w δ a 2 ^ 2)
    (absDef w a * IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a ^ 2) _ _ _ _ (norm_le_lem w a ^ 13) (pow_ne_zero 13 val_fld_4070) h_step_hyp_26924
    (by simp only [map_mul, map_pow, h_le_hyp_10920, hQ, h_step_hyp_18246, h_step_hyp_5782, hP]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (coreArithmeticDef_1270 D δ a * a 2 ^ 14) = norm_le_lem w a * w (coreArithmeticDef_1270 D δ a) * norm_le_lem w a ^ 13 := by
            rw [map_mul, map_pow, h_step_hyp_18246]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * norm_le_lem w a ^ 13 := mul_le_mul' h_le_hyp_1756 le_rfl)
    (by simp only [map_mul, map_pow, hA, hM]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by simp only [map_mul, h_le_hyp_10920, hQ, hB, hA]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have h_step_hyp_62530 : norm_le_lem w (core_arithmetic_prop_lem_170 a) = norm_le_lem w a := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i
      · exact hle 2
      · exact hle 3
      · exact hle 0
      · exact hle 1
    · rw [← h_step_hyp_18246]
      exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 a i)) (Finset.mem_univ 0)
  have h_step_hyp_46532 : derivDef_100 D w δ (core_arithmetic_prop_lem_170 a) ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivDef_100 D w δ (coreArithmeticDef_182 k a)) (Finset.mem_univ 2)) h_le_hyp_9430
  rw [derivDef_100, h_step_hyp_62530, if_pos (show w (core_arithmetic_prop_lem_170 a 0) = norm_le_lem w a from h_step_hyp_18246)] at h_step_hyp_46532
  have h_step_hyp_5446 : coreArithmeticDef_394 D δ (core_arithmetic_prop_lem_170 a) * a 2 ^ 7 =
      polynomial_rings_eq_lem D δ a 2 ^ 2 + a 3 * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 := by
    have h_step_hyp_31906 : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 a) 1 3 = mvpoly_poly_coeff_ne_zero_lem D a 3 1 := rfl
    have h_sum_mem_hyp_66 : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 a) 2 3 = mvpoly_poly_coeff_ne_zero_lem D a 0 1 := rfl
    have e0 : core_arithmetic_prop_lem_170 a 0 = a 2 := rfl
    have e1 : core_arithmetic_prop_lem_170 a 1 = a 3 := rfl
    have e2 : core_arithmetic_prop_lem_170 a 2 = a 0 := rfl
    rw [coreArithmeticDef_394, h_step_hyp_31906, h_sum_mem_hyp_66, e0, e1, e2, artin_galois_eq_lem_8522, div_mul_cancel₀ _ (pow_ne_zero 7 (h_exists_hyp_20.ne 2))]
  have h_step_hyp_38318 : w (polynomial_rings_eq_lem D δ a 2 ^ 2) ≤
      max (w (coreArithmeticDef_394 D δ (core_arithmetic_prop_lem_170 a) * a 2 ^ 7)) (w (a 3 * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 1)) := by
    rw [show polynomial_rings_eq_lem D δ a 2 ^ 2 = coreArithmeticDef_394 D δ (core_arithmetic_prop_lem_170 a) * a 2 ^ 7 - a 3 * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 1
      by rw [h_step_hyp_5446]; ring]
    exact Valuation.map_sub _ _ _
  have val_fld_1674 := artin_galois_le_lem_2454 (mvpolyPolySumDef_62 D w δ a 2 ^ 2) (w 2 * X) (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a * suppCoeffSumDef_2 D w a) _ _ _
    (norm_le_lem w a ^ 6) (pow_ne_zero 6 val_fld_4070) h_step_hyp_38318
    (by simp only [map_pow, hM]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (coreArithmeticDef_394 D δ (core_arithmetic_prop_lem_170 a) * a 2 ^ 7) = norm_le_lem w a * w (coreArithmeticDef_394 D δ (core_arithmetic_prop_lem_170 a)) * norm_le_lem w a ^ 6 := by
            rw [map_mul, map_pow, h_step_hyp_18246]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * norm_le_lem w a ^ 6 := mul_le_mul' h_step_hyp_46532 le_rfl)
    (by simp only [map_mul, h_step_hyp_5782, hA, hQ, hP]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hr := artin_galois_le_lem_2454 (w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) / norm_le_lem w a ^ 2) (IsCoreArithmeticEqPred w a ^ 6 * suppCoeffSumDef_2 D w a)
    (absDef w a * w (lam D a)) _ _ _ (norm_le_lem w a ^ 2) (pow_ne_zero 2 val_fld_4070) h23
    (div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)).symm
    (by rw [hP, mul_assoc])
    rfl
  obtain ⟨g1, g2⟩ := artin_galois_prop_lem_1706 (w 2) (IsCoreArithmeticEqPred w a) (tensor_liouville_eq_lem D w a) (suppCoeffSumDef_2 D w a) (mvpolyPolySumDef_62 D w δ a 2) (absDef w a)
    X (w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) / norm_le_lem w a ^ 2) (w (lam D a)) h2 hem h_ne_zero_hyp_598 h_lt_hyp_838 hpn0 hX hnb h_eq_hyp_2980.1 h_mem_hyp_2866
    val_fld_2826 val_fld_1674 hr val_fld_4140
  refine ⟨g1, lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) g2⟩
  rw [polynomial_rings_eq_lem_2]
  rcases le_total (w (mvpoly_poly_coeff_ne_zero_lem D a 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D a 2 3)) with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h, suppCoeffSumDef_2]; exact le_max_left _ _

theorem artin_galois_le_lem_3134 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (g : F) : w (δ (g ^ 2) - 2 * g * δ g) ≤ w 2 * w g ^ 2 := by
  have hm := hap.mul g g
  simp only [Nat.cast_ofNat] at hm
  have e : δ (g ^ 2) - 2 * g * δ g = δ (g * g) - g * δ g - g * δ g := by rw [sq]; ring
  rw [e, sq (w g)]
  exact hm

theorem artin_galois_le_lem_2808 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (h2 : w 2 < 1) (h : F) : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have t1 := artin_galois_le_lem_3134 w δ hap (h ^ 4)
  have t2 := artin_galois_le_lem_3134 w δ hap (h ^ 2)
  have matrix_linear_le_lem_2088 := artin_galois_le_lem_3134 w δ hap h
  have e1 : (h ^ 4) ^ 2 = h ^ 8 := by ring
  have e2 : (h ^ 2) ^ 2 = h ^ 4 := by ring
  rw [e1] at t1
  rw [e2] at t2
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - 2 * h ^ 4 * δ (h ^ 4)) +
      (2 * h ^ 4) * (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2)) +
      (4 * h ^ 6) * (δ (h ^ 2) - 2 * h * δ h) := by ring
  have core_arithmetic_exists_lem_718 : w 2 ≤ 1 := h2.le
  have h_step_hyp_21354 : w (4 : F) = w 2 * w 2 := by
    rw [← map_mul]; norm_num
  rw [e]
  refine le_trans (w.map_add _ _) (max_le (le_trans (w.map_add _ _) (max_le ?_ ?_)) ?_)
  · calc _ ≤ _ := t1
      _ = w 2 * w h ^ 8 := by rw [map_pow, ← pow_mul]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2))
        ≤ w 2 * w h ^ 4 * (w 2 * (w h ^ 2) ^ 2) := by
          rw [map_pow] at t2; exact mul_le_mul_right t2 _
      _ = w 2 * (w 2 * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w 2 * (1 * w h ^ 8) := mul_le_mul_right (mul_le_mul_left core_arithmetic_exists_lem_718 _) _
      _ = w 2 * w h ^ 8 := by rw [one_mul]
  · rw [map_mul, map_mul, map_pow, h_step_hyp_21354]
    calc w 2 * w 2 * w h ^ 6 * w (δ (h ^ 2) - 2 * h * δ h)
        ≤ w 2 * w 2 * w h ^ 6 * (w 2 * w h ^ 2) := mul_le_mul_right matrix_linear_le_lem_2088 _
      _ = w 2 * ((w 2 * w 2) * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w 2 * (1 * w h ^ 8) := by
          refine mul_le_mul_right (mul_le_mul_left ?_ _) _
          calc w 2 * w 2 ≤ 1 * 1 := mul_le_mul' core_arithmetic_exists_lem_718 core_arithmetic_exists_lem_718
            _ = 1 := one_mul 1
      _ = w 2 * w h ^ 8 := by rw [one_mul]

theorem artin_galois_eq_lem_4802 {F : Type} [Field F] (A h G dA polynomialRingsDef_188 x y u v z : F) (hh : h ≠ 0)
    (hG : G ≠ 0) (h_step_hyp_60666 : polynomialRingsDef_188 ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * G / 2 * (polynomialRingsDef_188 / h) *
        ((u * polynomialRingsDef_188 - y * (8 * h ^ 7 * polynomialRingsDef_188 * G + h ^ 8 * (8 * A ^ 7 * dA))) / (h ^ 8 * G * h)) -
      h ^ 4 * (polynomialRingsDef_188 / h) ^ 2 * (A ^ 8 * (4 * ((x * polynomialRingsDef_188 - y * dA) / (A * h)) / (polynomialRingsDef_188 / h)) + A ^ 4 - 1) =
    h ^ 4 * (polynomialRingsDef_188 / h) ^ 2 * ((z / 2 - 4 * A ^ 7 * x - (A ^ 4 - 1)) +
      ((u - h ^ 8 * z - G * v) + G * (v - 8 * h ^ 7 * y)) / (2 * h ^ 8)) := by
  field_simp
  ring

theorem artin_galois_prop_lem_586 (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h_exists_hyp_20 : CoreArithmeticOneNs D a) (hA : w (a 0 / a 1 - 1) < 1) :
    w (coreArithmeticDef_576 D δ a - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) ≤
      w ((a 1 / a 3) ^ 4 * lam D a ^ 2) *
        max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) := by
  obtain ⟨-, coeff_ne_zero_of_val_lem, hoff, h_cont_hyp_126⟩ := h_exists_hyp_20
  have ha0 := coeff_ne_zero_of_val_lem 0
  have polynomial_rings_lt_lem_106 := coeff_ne_zero_of_val_lem 1
  have polynomial_rings_eq_lem_5864 := coeff_ne_zero_of_val_lem 3
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := two_ne_zero
  have hR' := hR (a 0 / a 1) hA
  set A := a 0 / a 1 with h_step_hyp_60346
  set h := a 1 / a 3 with h_step_hyp_46598
  have hh : h ≠ 0 := div_ne_zero polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864
  have hG : A ^ 8 - 1 ≠ 0 := by
    rw [h_step_hyp_60346, div_pow, sub_ne_zero, Ne, div_eq_one_iff_eq (pow_ne_zero _ polynomial_rings_lt_lem_106)]
    exact hoff.1
  have e1 : a 1 = h * a 3 := by rw [h_step_hyp_46598]; field_simp
  have hD1 : D (a 1) = h * D (a 3) + a 3 * D h := by
    conv_lhs => rw [e1]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hl : lam D a = D h / h := by
    simp only [lam, mvpoly_poly_coeff_ne_zero_lem]
    rw [hD1, e1]
    field_simp
    ring
  have h_ne_zero_hyp_608 : lam D a ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (h_cont_hyp_126 3 1 (by decide)) (mul_ne_zero polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864)
  have h_step_hyp_60666 : D h ≠ 0 := by
    intro h0
    rw [hl, h0, zero_div] at h_ne_zero_hyp_608
    exact h_ne_zero_hyp_608 rfl
  have hbe : artinGaloisDef_44 a / a 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
    simp only [artinGaloisDef_44, h_step_hyp_60346, h_step_hyp_46598]
    field_simp
  have h_step_hyp_49240 : artinGaloisDef_44 a / (2 * a 1 ^ 4 * a 3 ^ 4) = h ^ 4 * (A ^ 8 - 1) / 2 := by
    simp only [artinGaloisDef_44, h_step_hyp_60346, h_step_hyp_46598]
    field_simp
  have h_step_hyp_22772 : coreArithmeticDef_576 D δ a = artinGaloisDef_44 a / (2 * a 1 ^ 4 * a 3 ^ 4) * lam D a *
      symbol D δ (h ^ 8 * (A ^ 8 - 1)) h := by
    simp only [coreArithmeticDef_576]
    rw [hbe]
    ring
  have h_le_hyp_8456 : D (h ^ 8 * (A ^ 8 - 1)) =
      8 * h ^ 7 * D h * (A ^ 8 - 1) + h ^ 8 * (8 * A ^ 7 * D A) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have key : coreArithmeticDef_576 D δ a - h ^ 4 * lam D a ^ 2 *
      (A ^ 8 * (4 * symbol D δ A h / lam D a) + A ^ 4 - 1) =
      h ^ 4 * lam D a ^ 2 * ((δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) +
        ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
          (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) / (2 * h ^ 8)) := by
    rw [h_step_hyp_22772, h_step_hyp_49240, hl]
    simp only [symbol]
    rw [h_le_hyp_8456]
    exact artin_galois_eq_lem_4802 A h (A ^ 8 - 1) (D A) (D h) (δ A) (δ h) (δ (h ^ 8 * (A ^ 8 - 1)))
      (δ (h ^ 8)) (δ (A ^ 8 - 1)) hh hG h_step_hyp_60666 h_ne_zero_hyp_556
  rw [key, map_mul (w) (h ^ 4 * lam D a ^ 2)]
  refine mul_le_mul_right ?_ _
  refine le_trans (w.map_add _ _) (max_le hR' ?_)
  have hP := hap.mul (h ^ 8) (A ^ 8 - 1)
  simp only [Nat.cast_ofNat] at hP
  have hQ := artin_galois_le_lem_2808 w δ hap h2 h
  have hN : w ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
      (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
    refine le_trans (w.map_add _ _) (max_le ?_ ?_)
    · calc _ ≤ _ := hP
        _ = w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
          simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_pow (w) h 8]
      exact mul_le_mul_right hQ _
  have hpos : (0 : Γ) < w (2 * h ^ 8) :=
    (Valuation.pos_iff w).2 (mul_ne_zero h_ne_zero_hyp_556 (pow_ne_zero _ hh))
  rw [map_div₀, div_le_iff₀ hpos]
  calc _ ≤ _ := hN
    _ = w (A ^ 8 - 1) * w (2 * h ^ 8) := by rw [map_mul (w) 2]
    _ ≤ max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1))) * w (2 * h ^ 8) :=
      mul_le_mul_left (le_max_of_le_right (le_max_right _ _)) _

theorem artin_galois_le_lem_2072 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y) / (x / y) - (δ x / x - δ y / y)) ≤ w 2 := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at h
  simp only [Nat.cast_ofNat] at h
  have he : δ (x / y) / (x / y) - (δ x / x - δ y / y) =
      -(δ x - x / y * δ y - y * δ (x / y)) * x⁻¹ := by
    field_simp
    ring
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [he, map_mul, Valuation.map_neg, map_inv₀]
  calc w (δ x - x / y * δ y - y * δ (x / y)) * (w x)⁻¹ ≤ w 2 * (w (x / y) * w y) * (w x)⁻¹ :=
        mul_le_mul_of_nonneg_right h zero_le
    _ = w 2 := by rw [← map_mul, div_mul_cancel₀ x hy, mul_assoc, mul_inv_cancel₀ hwx, mul_one]

theorem artin_galois_eq_lem_4374 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    polynomial_rings_eq_lem D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) =
      4 * (a 0 * a 1 * a 3) * (D (a 0 / a 1) / (a 0 / a 1) *
        -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) := by
  have e0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have e1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have e2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, symbol, lam, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply, e0, e1, e2,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ,
    Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem artin_galois_le_lem_636 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (hap : ConvexMeasureNs14 2 w δ) (h_exists_hyp_20 : CoreArithmeticOneNs D a) :
    w (polynomial_rings_eq_lem D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) ≤
      w 8 * (w (a 0 * a 1 * a 3) * max (w (D (a 0 / a 1) / (a 0 / a 1))) (w (lam D a))) := by
  have h0 := h_exists_hyp_20.ne 0
  have h1 := h_exists_hyp_20.ne 1
  have h3 := h_exists_hyp_20.ne 3
  rw [artin_galois_eq_lem_4374 D δ a h0 h1 h3]
  have hp := artin_galois_le_lem_2072 w δ hap (a 0) (a 1) h0 h1
  have hq := artin_galois_le_lem_2072 w δ hap (a 1) (a 3) h1 h3
  have h_dvd_hyp_98 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  set U := D (a 0 / a 1) / (a 0 / a 1)
  set M := max (w U) (w (lam D a))
  have hS : w (U * -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
      lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) ≤ w 2 * M := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg]
      calc w U * w (δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3))
          ≤ w U * w 2 := mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 * w U := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le
    · rw [map_mul]
      calc w (lam D a) * w (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))
          ≤ w (lam D a) * w 2 := mul_le_mul_of_nonneg_left hp zero_le
        _ = w 2 * w (lam D a) := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le
  rw [map_mul, map_mul]
  calc w 4 * w (a 0 * a 1 * a 3) * w (U * -(δ (a 1 / a 3) / (a 1 / a 3) -
        (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1)))
      ≤ w 4 * w (a 0 * a 1 * a 3) * (w 2 * M) := mul_le_mul_of_nonneg_left hS zero_le
    _ = w 8 * (w (a 0 * a 1 * a 3) * M) := by rw [h_dvd_hyp_98]; ac_rfl

theorem artin_galois_prop_lem_530 (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h_exists_hyp_20 : CoreArithmeticOneNs D a) (hem : IsCoreArithmeticEqPred w a < 1) (h_integral_hyp_2 : CombinatoricsGraphNs72 D w δ a) (hn : MatrixLinearExpansionNs w a)
    (hz : IsCoreArithmeticLtPred20 D w δ a = X ^ 2) (h_le_hyp_13234 : ¬ IsCoreArithmeticLtPred20 D w δ a ≤ (w 2 * (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) ^ 2) ^ 2)
    (h_step_hyp_7972 : polynomial_rings_eq_lem_2 D w a * tensor_liouville_eq_lem D w a < X) :
    mvpolyPolySumDef_62 D w δ a 2 * IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a = X := by
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  have core_arithmetic_eq_lem_15176 : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hn1 := coeff_ne_zero_of_val_lem 1
  have hn3 := coeff_ne_zero_of_val_lem 3
  have core_arithmetic_le_lem_1142 := coeff_ne_zero_of_val_lem 0
  have val_fld_4140 : lam D a ≠ 0 :=
    div_ne_zero (h_exists_hyp_20.core_arithmetic_exists_lem_1016 3 1 (by decide)) (mul_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
  have hle : ∀ i, w (a i) ≤ norm_le_lem w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have val_fld_4070 : 0 < norm_le_lem w a := lt_of_lt_of_le (core_arithmetic_eq_lem_15176 _ (coeff_ne_zero_of_val_lem 0)) (hle 0)
  have hMN : max (w (a 0)) (w (a 1)) < norm_le_lem w a := by
    have h := hem
    unfold IsCoreArithmeticEqPred at h
    rwa [div_lt_iff₀ val_fld_4070, one_mul] at h
  have h_abs_le_hyp_82 : max (w (a 2)) (w (a 3)) = norm_le_lem w a := by
    apply le_antisymm (max_le (hle 2) (hle 3))
    have h : norm_le_lem w a ≤ max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
      apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [le_max_iff]
    rcases le_or_gt (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h' | h'
    · exact h.trans (max_le h' le_rfl)
    · exact absurd (h.trans (max_le le_rfl h'.le)) (not_le.2 hMN)
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w a = IsCoreArithmeticEqPred w a := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4 IsCoreArithmeticEqPred
    rw [h_abs_le_hyp_82, min_eq_left (le_of_lt hMN)]
  have h_eq_hyp_9768 : absDef w a < w 4 * IsCoreArithmeticEqPred w a ^ 8 := by
    have h := hn
    unfold MatrixLinearExpansionNs at h
    rwa [mvpoly_poly_supp_mem_lem_114] at h
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h2.le
  have h_le_hyp_6364 : w 4 < 1 := lt_of_le_of_lt h42 h2
  have h_dvd_hyp_98 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_of_le_one_right zero_le h_le_hyp_6364.le
  have hb : absDef w a < w 2 * IsCoreArithmeticEqPred w a ^ 8 :=
    lt_of_lt_of_le h_eq_hyp_9768 (mul_le_mul_of_nonneg_right h42 zero_le)
  obtain ⟨matrix_linear_le_lem_662, -, h3, hl, -⟩ := artin_galois_le_lem_230 K F D w δ a h2 h_exists_hyp_20 hem h_integral_hyp_2 hb
  have hM : max (w (a 0)) (w (a 1)) = w (a 1) := by rw [matrix_linear_le_lem_662, max_self]
  have h_step_hyp_8160 : IsCoreArithmeticEqPred w a = w (a 1 / a 3) := by unfold IsCoreArithmeticEqPred; rw [hM, map_div₀, h3]
  have hP : tensor_liouville_eq_lem D w a = w (lam D a * (a 1 / a 3)) := by rw [← hl, h_step_hyp_8160, map_mul]
  have hr0 : 0 < w (a 1 / a 3) := core_arithmetic_eq_lem_15176 _ (div_ne_zero hn1 hn3)
  have h_ne_zero_hyp_598 : 0 < IsCoreArithmeticEqPred w a := by rw [h_step_hyp_8160]; exact hr0
  have h_lt_hyp_994 : (w 2 * (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.1 h_le_hyp_13234
  have h_step_hyp_22188 : w 2 * (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) ^ 2 < X := lt_of_pow_lt_pow_left₀ 2 zero_le h_lt_hyp_994
  have h_lt_hyp_1134 : absDef w a < IsCoreArithmeticEqPred w a ^ 8 :=
    lt_of_lt_of_le h_eq_hyp_9768 (mul_le_of_le_one_left zero_le h_le_hyp_6364.le)
  have h_lt_hyp_114 : coreArithmeticDef D w a < X ^ 2 := by
    refine lt_of_le_of_lt ?_ h_lt_hyp_994
    unfold coreArithmeticDef
    rw [max_eq_right h_eq_hyp_9768.le, div_le_iff₀ (mul_pos (pow_pos h_ne_zero_hyp_598 4)
      (mul_pos (core_arithmetic_eq_lem_15176 4 (by norm_num)) (pow_pos h_ne_zero_hyp_598 8)))]
    calc tensor_liouville_eq_lem D w a ^ 4 * absDef w a ^ 2 ≤ tensor_liouville_eq_lem D w a ^ 4 * (w 4 * IsCoreArithmeticEqPred w a ^ 8) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h_eq_hyp_9768.le 2) zero_le
      _ = _ := by
          rw [h_step_hyp_8160, hP]
          simp only [← map_pow, ← map_mul]
          congr 1
          ring
  have h_le_hyp_5536 : (polynomial_rings_eq_lem_2 D w a * tensor_liouville_eq_lem D w a) ^ 2 < X ^ 2 := pow_lt_pow_left₀ h_step_hyp_7972 zero_le two_ne_zero
  have h_step_hyp_22772 : w (coreArithmeticDef_576 D δ a) = X := by
    have hz' := hz
    unfold IsCoreArithmeticLtPred20 at hz'
    simp only [h_lt_hyp_1134, ↓reduceIte] at hz'
    have hsq : w (coreArithmeticDef_576 D δ a) ^ 2 = X ^ 2 := by
      rcases lt_trichotomy (w (coreArithmeticDef_576 D δ a) ^ 2) (X ^ 2) with h | h | h
      · exact absurd hz' (ne_of_lt (max_lt (max_lt h_le_hyp_5536 h_lt_hyp_114) h))
      · exact h
      · exact absurd hz' (ne_of_gt (lt_of_lt_of_le h (le_max_right _ _)))
    exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.ge)
  have hA1 : w (a 0 / a 1) = 1 := by
    rw [map_div₀, matrix_linear_le_lem_662, div_self ((Valuation.ne_zero_iff w).2 hn1)]
  have hG : w ((a 0 / a 1) ^ 8 - 1) < w 4 := by
    have he : (a 0 / a 1) ^ 8 - 1 = (artinGaloisDef_44 a / a 3 ^ 8) / (a 1 / a 3) ^ 8 := by
      unfold artinGaloisDef_44
      field_simp
    have hnb : absDef w a = w (artinGaloisDef_44 a / a 3 ^ 8) := by unfold absDef; rw [map_div₀, map_pow, h3]
    rw [he, map_div₀, map_pow, div_lt_iff₀ (pow_pos hr0 8)]
    rw [hnb, h_step_hyp_8160] at h_eq_hyp_9768
    exact h_eq_hyp_9768
  have hsq : ∀ x : F, w 2 < w (x - 1) → w (x ^ 2 - 1) = w (x - 1) ^ 2 := by
    intro x hx
    rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul,
      Valuation.map_add_eq_of_lt_left _ hx, sq]
  have mvpoly_poly_ideal_exists_lem_42 : ∀ x : F, w (x ^ 2 - 1) < 1 → w (x - 1) < 1 := by
    intro x hx
    by_contra hc
    rw [not_lt] at hc
    rw [hsq x (lt_of_lt_of_le h2 hc)] at hx
    exact absurd hx (not_lt.2 (one_le_pow₀ hc))
  have hA : w (a 0 / a 1 - 1) < 1 := by
    apply mvpoly_poly_ideal_exists_lem_42; apply mvpoly_poly_ideal_exists_lem_42; apply mvpoly_poly_ideal_exists_lem_42
    rw [show (((a 0 / a 1) ^ 2) ^ 2) ^ 2 = (a 0 / a 1) ^ 8 by ring]
    exact lt_trans hG h_le_hyp_6364
  have val_fld_5760 : w ((a 0 / a 1) ^ 4 - 1) ≤ w 2 := by
    by_contra hc
    rw [not_le] at hc
    have h := hsq _ hc
    rw [show ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8 by ring] at h
    rw [h, h4] at hG
    exact absurd hG (not_lt.2 (pow_le_pow_left₀ zero_le hc.le 2))
  have hF := artin_galois_prop_lem_586 K F D w δ a h2 hap hR h_exists_hyp_20 hA
  have hWl : w ((a 1 / a 3) ^ 4 * lam D a ^ 2) = (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) ^ 2 := by
    rw [h_step_hyp_8160, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    ring
  have hA2 : w ((a 0 / a 1) ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq w.map_one))
    rw [map_pow, hA1, one_pow]
  have hE : max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) ≤ w 2 := by
    refine max_le ?_ (max_le h42 (le_trans hG.le h42))
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le hA2
  have h_step_hyp_47216 : (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) ^ 2 * w 2 < X := by rw [mul_comm]; exact h_step_hyp_22188
  have hT : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) = X := by
    rw [← h_step_hyp_22772]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, h_step_hyp_22772]
    refine lt_of_le_of_lt hF (lt_of_le_of_lt ?_ h_step_hyp_47216)
    rw [hWl]
    exact mul_le_mul_of_nonneg_left hE zero_le
  have hU : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a))) = X := by
    rw [← hT]
    apply Valuation.map_eq_of_sub_lt
    rw [hT, show (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
        (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) = -((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 4 - 1)) by ring,
      Valuation.map_neg, map_mul, hWl]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left val_fld_5760 zero_le) h_step_hyp_47216
  have h_eq_hyp_2980 := h_integral_hyp_2
  unfold CombinatoricsGraphNs72 at h_eq_hyp_2980
  simp only [hem, ↓reduceIte] at h_eq_hyp_2980
  obtain ⟨hpn, -⟩ := h_eq_hyp_2980
  have h_step_hyp_41728 : IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 = w (lam D a * (a 0 * a 1)) := by
    rw [map_mul w (lam D a), map_mul w (a 0), matrix_linear_le_lem_662, h_step_hyp_8160, hP, ← h3]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have matrix_linear_eq_lem_8968 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < w (lam D a * (a 0 * a 1)) := by
    unfold suppCoeffSumDef_2 at hpn
    rw [div_lt_iff₀ (pow_pos val_fld_4070 2)] at hpn
    rw [← h_step_hyp_41728]
    exact hpn
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -mvpoly_poly_coeff_ne_zero_lem D a 0 1 / (a 0 * a 1) := by
    rw [Derivation.leibniz_div]
    simp only [mvpoly_poly_coeff_ne_zero_lem, smul_eq_mul]
    field_simp
    ring
  have h_step_hyp_28348 : w (D (a 0 / a 1) / (a 0 / a 1)) ≤ w (lam D a) := by
    rw [hDA, map_div₀, Valuation.map_neg, div_le_iff₀ (core_arithmetic_eq_lem_15176 _ (mul_ne_zero core_arithmetic_le_lem_1142 hn1)), ← map_mul]
    exact matrix_linear_eq_lem_8968.le
  have hG' := artin_galois_le_lem_636 K F D w δ a hap h_exists_hyp_20
  rw [max_eq_right h_step_hyp_28348] at hG'
  have h_diff_hyp : 0 < w (lam D a * a 1 ^ 2 / a 3 ^ 5) :=
    core_arithmetic_eq_lem_15176 _ (div_ne_zero (mul_ne_zero val_fld_4140 (pow_ne_zero _ hn1)) (pow_ne_zero _ hn3))
  have h_step_hyp_19092 : (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) =
      4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) *
        (lam D a * a 1 ^ 2 / a 3 ^ 5) * (a 0 / a 1) ^ 7 := by
    field_simp
  rw [h_step_hyp_19092, map_mul, map_pow, hA1, one_pow, mul_one, map_mul] at hU
  have h_step_hyp_60098 : w (a 0 * a 1 * a 3) * w (lam D a) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) =
      (IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a) ^ 2 := by
    rw [map_mul w (a 0 * a 1), map_mul w (a 0), matrix_linear_le_lem_662, h_step_hyp_8160, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have h_sum_hyp_8 : w 8 * (w (a 0 * a 1 * a 3) * w (lam D a)) <
      w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← mul_lt_mul_iff_of_pos_right h_diff_hyp, hU, mul_assoc, h_step_hyp_60098]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_dvd_hyp_98 zero_le) h_step_hyp_22188
  have hmi : w (polynomial_rings_eq_lem D δ a 2) = w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← Valuation.map_neg w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3))]
    apply Valuation.map_eq_of_sub_lt
    rw [sub_neg_eq_add, Valuation.map_neg]
    exact lt_of_le_of_lt hG' h_sum_hyp_8
  have hgoal : mvpolyPolySumDef_62 D w δ a 2 * IsCoreArithmeticEqPred w a * tensor_liouville_eq_lem D w a =
      w (polynomial_rings_eq_lem D δ a 2) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) := by
    unfold mvpolyPolySumDef_62
    rw [h_step_hyp_8160, hP, ← h3]
    simp only [← map_pow, ← map_mul, ← map_div₀]
    congr 1
    field_simp
  rw [hgoal, hmi, hU]

theorem artin_galois_lt_lem_562 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine not_le.1 fun hc => ?_
  have e1 : w (x + 1) = w (x - 1) := by
    rw [show x + 1 = (x - 1) + 2 by ring]
    exact Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le h2 hc)
  have e2 : w ((x - 1) * (x + 1)) = w (x - 1) ^ 2 := by rw [map_mul, e1, sq]
  have matrix_linear_eq_lem_9940 : w ((x ^ 2 + 1) * ((x - 1) * (x + 1))) = w (x - 1) ^ 4 := by
    have : w (x ^ 2 + 1) = w (x - 1) ^ 2 := by
      rw [show x ^ 2 + 1 = (x - 1) * (x + 1) + 2 by ring, Valuation.map_add_eq_of_lt_left w
        (by rw [e2]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), e2]
    rw [map_mul, this, e2, ← pow_add]
  have matrix_linear_eq_lem_662 : w (x ^ 4 + 1) = w (x - 1) ^ 4 := by
    rw [show x ^ 4 + 1 = (x ^ 2 + 1) * ((x - 1) * (x + 1)) + 2 by ring,
      Valuation.map_add_eq_of_lt_left w (by rw [matrix_linear_eq_lem_9940]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), matrix_linear_eq_lem_9940]
  have matrix_linear_eq_lem_8308 : x ^ 8 - 1 = (x ^ 4 + 1) * ((x ^ 2 + 1) * ((x - 1) * (x + 1))) := by ring
  rw [matrix_linear_eq_lem_8308, map_mul, matrix_linear_eq_lem_662, matrix_linear_eq_lem_9940] at hx
  exact absurd hx (not_lt.2 (one_le_mul (one_le_pow₀ hc) (one_le_pow₀ hc)))

theorem artin_galois_lt_lem_860 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) < 1) : w (x ^ 2 - 1) < 1 := by
  rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_add_lt w hx h2).le) hx

theorem artin_galois_lt_lem_938 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hy : y ≠ 0) (hz : w z < 1) : w x < w y := by
  rw [h, map_mul]
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)) hz

theorem artin_galois_le_lem_2238 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hz : w z ≤ 1) : w x ≤ w y := by
  rw [h, map_mul]
  exact mul_le_of_le_one_right' hz

theorem artin_galois_le_lem_1180 {F : Type} [Field F] (w : Valuation F Γ) {y z : F} (hy : y ≠ 0)
    (h : w (y * z) ≤ w y) : w z ≤ 1 := by
  rw [map_mul] at h
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy))

theorem artin_galois_lt_lem_176 {F : Type} [Field F] (w : Valuation F Γ) {y z : F}
    (h : w (y * z) < w y) : w z < 1 := by
  rw [map_mul] at h
  exact lt_of_mul_lt_mul_left' (by rwa [mul_one])

theorem artin_galois_le_lem_2540 {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * x) ≤ w (c * y) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl h

theorem artin_galois_le_lem_2988 {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * (x * x)) ≤ w (c * (y * y)) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl (mul_le_mul' h h)

theorem artin_galois_prop_lem_498 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_exists_hyp_20 : CoreArithmeticOneNs D a) (matrix_linear_exists_of_mvpoly_poly_lem_80 : Flat S a X) (hst : IsArtinGaloisExistsPred454 S a L) (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a < 1)
    (core_arithmetic_le_lem_1142 : ¬ MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 a) (hn : MatrixLinearExpansionNs (S.w d0) a) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h1 : X = S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ^ 4 * L ^ 2) (d : S.Dir)
    (hd : ¬ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) a ≤ (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) a * tensor_liouville_eq_lem D (S.w d) a) ^ 2) ^ 2) :
    S.w d (Q D S.δ0 a) ≤ X := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha0 : a 0 ≠ 0 := h_exists_hyp_20.ne 0
  have polynomial_rings_lt_lem_106 : a 1 ≠ 0 := h_exists_hyp_20.ne 1
  have matrix_linear_eq_lem_2406 : a 2 ≠ 0 := h_exists_hyp_20.ne 2
  have polynomial_rings_eq_lem_5864 : a 3 ≠ 0 := h_exists_hyp_20.ne 3
  have h_ne_zero_hyp_1534 : mvpoly_poly_coeff_ne_zero_lem D a 3 1 ≠ 0 := h_exists_hyp_20.core_arithmetic_exists_lem_1016 3 1 (by decide)
  have val_fld_4140 : lam D a ≠ 0 := div_ne_zero h_ne_zero_hyp_1534 (mul_ne_zero polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864)
  have hA : a 0 / a 1 ≠ 0 := div_ne_zero ha0 polynomial_rings_lt_lem_106
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864
  have h_le_hyp_5712 : MatrixLinearNs2444 D a ≠ 0 := by
    rw [MatrixLinearNs2444]; exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hh)) (pow_ne_zero _ val_fld_4140)
  have core_arithmetic_eq_lem_15176 : ∀ (v : Valuation F Γ) {x : F}, x ≠ 0 → v x ≠ 0 := fun v x hx =>
    (Valuation.ne_zero_iff v).2 hx
  obtain ⟨hdir, -, h_step_hyp_46634, h_step_hyp_15722, h_step_hyp_25386, h_step_hyp_49344, h_step_hyp_57502⟩ :=
    artin_galois_le_lem_1888 K F D S a X L d0 h_exists_hyp_20 matrix_linear_exists_of_mvpoly_poly_lem_80 hst hem core_arithmetic_le_lem_1142 hn
  obtain ⟨h_step_hyp_43548, h_step_hyp_8340, h_step_hyp_30298, h_step_hyp_30868, h_step_hyp_52020, h_step_hyp_13406⟩ := hdir d
  obtain ⟨-, hcmp, matrix_linear_mem_lem_1702, -, hsym⟩ := artin_galois_iff_lem_404 K F D S
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_eq_hyp_5498 : S.polynomial_rings_lt_lem_158 4 < S.polynomial_rings_lt_lem_158 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 (core_arithmetic_eq_lem_15176 _ two_ne_zero)) h_le_hyp_11598
  have h4 : S.polynomial_rings_lt_lem_158 4 < 1 := h_eq_hyp_5498.trans h_le_hyp_11598
  have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 8 < 1 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h4.le) h_le_hyp_11598
  have h_norm_lt_hyp_22 : S.polynomial_rings_lt_lem_158 16 < 1 := by
    rw [show (16 : F) = 2 * 8 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h_dvd_hyp_98.le) h_le_hyp_11598
  have hnA : ∀ v : Valuation F Γ, v (a 0) ≤ norm_le_lem v a := fun v =>
    Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0)
  have h_step_hyp_15606 : ∀ v : Valuation F Γ, IsCoreArithmeticEqPred v a ≠ 0 := fun v => div_ne_zero
    (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (core_arithmetic_eq_lem_15176 v ha0)) (le_max_left _ _)))
    (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (core_arithmetic_eq_lem_15176 v ha0)) (hnA v)))
  have polynomial_rings_eq_lem_496 : absDef S.polynomial_rings_lt_lem_158 a < S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ^ 8 := by
    rw [h_step_hyp_46634]; exact mul_lt_mul_of_pos_right h_eq_hyp_5498 (zero_lt_iff.2 (pow_ne_zero _ (h_step_hyp_15606 _)))
  obtain ⟨h_step_hyp_48666, h_step_hyp_34618, h_step_hyp_47696, h_step_hyp_21326, -⟩ := artin_galois_le_lem_230 K F D S.polynomial_rings_lt_lem_158 S.δ0 a h_le_hyp_11598 h_exists_hyp_20 hem h_step_hyp_15722 polynomial_rings_eq_lem_496
  have h_step_hyp_3646 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = norm_le_lem v a →
      IsCoreArithmeticEqPred v a = v (a 1 / a 3) := by
    intro v matrix_linear_le_lem_662 h3; rw [IsCoreArithmeticEqPred, matrix_linear_le_lem_662, max_self, ← h3, map_div₀]
  have h_step_hyp_52362 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = norm_le_lem v a →
      v (lam D a) * IsCoreArithmeticEqPred v a = tensor_liouville_eq_lem D v a → tensor_liouville_eq_lem D v a = v (lam D a * (a 1 / a 3)) := by
    intro v matrix_linear_le_lem_662 h3 hl; rw [← hl, h_step_hyp_3646 v matrix_linear_le_lem_662 h3, map_mul]
  have h_step_hyp_11476 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = norm_le_lem v a →
      v (lam D a) * IsCoreArithmeticEqPred v a = tensor_liouville_eq_lem D v a → v 2 * (IsCoreArithmeticEqPred v a * tensor_liouville_eq_lem D v a) ^ 2 = v (MatrixLinearNs2444 D a) := by
    intro v matrix_linear_le_lem_662 h3 hl
    rw [h_step_hyp_52362 v matrix_linear_le_lem_662 h3 hl, h_step_hyp_3646 v matrix_linear_le_lem_662 h3]
    simp only [← map_pow, ← map_mul]
    congr 1; rw [MatrixLinearNs2444]; ring
  have h_ne_zero_hyp_598 := h_step_hyp_3646 _ h_step_hyp_48666 h_step_hyp_47696
  have h_lt_hyp_838 := h_step_hyp_52362 _ h_step_hyp_48666 h_step_hyp_47696 h_step_hyp_21326
  have infPlaceFinPlaceDiscrDef : S.polynomial_rings_lt_lem_158 (a 1 / a 3) < 1 := by rw [← h_ne_zero_hyp_598]; exact hem
  have h_ne_zero_hyp_1824 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, IsCoreArithmeticEqPred, h_step_hyp_48666, max_self, h_step_hyp_34618, h_step_hyp_47696, max_self, min_eq_left (h_step_hyp_48666.symm.le.trans (hnA _))]
  have hL : L = S.polynomial_rings_lt_lem_158 (lam D a) := by
    rw [← hst.1, sumDef_20, h_ne_zero_hyp_1824, h_lt_hyp_838, h_ne_zero_hyp_598, ← map_div₀, mul_div_cancel_right₀ _ hh]
  have hX : X = S.polynomial_rings_lt_lem_158 (MatrixLinearNs2444 D a) := by
    rw [h1, h_ne_zero_hyp_598, hL, MatrixLinearNs2444]; simp only [map_mul, map_pow]
  have h_ne_zero_hyp_1368 : S.polynomial_rings_lt_lem_158 (a 0 / a 1) = 1 := by rw [map_div₀, h_step_hyp_48666, div_self (core_arithmetic_eq_lem_15176 _ polynomial_rings_lt_lem_106)]
  have hu0 : S.polynomial_rings_lt_lem_158 ((a 0 / a 1) ^ 8 - 1) = S.polynomial_rings_lt_lem_158 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = artinGaloisDef_44 a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      rw [artinGaloisDef_44]; field_simp
    have h' := h_step_hyp_46634
    rw [absDef, h_ne_zero_hyp_598, ← h_step_hyp_47696] at h'
    simp only [← map_pow, ← map_div₀, ← map_mul] at h'
    rw [e, map_div₀ S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 a / a 3 ^ 8), h', map_mul, mul_div_assoc,
      div_self (core_arithmetic_eq_lem_15176 _ (pow_ne_zero _ hh)), mul_one]
  have h_step_hyp_47650 : S.polynomial_rings_lt_lem_158 (a 0 / a 1 - 1) < 1 := artin_galois_lt_lem_562 S.polynomial_rings_lt_lem_158 h_le_hyp_11598 _ (by rw [hu0]; exact h4)
  have h_step_hyp_19090 : S.polynomial_rings_lt_lem_158 ((a 0 / a 1) ^ 2 - 1) < 1 := artin_galois_lt_lem_860 S.polynomial_rings_lt_lem_158 h_le_hyp_11598 _ h_step_hyp_47650
  have matrix_linear_exists_lem_1318 : S.polynomial_rings_lt_lem_158 ((a 0 / a 1) ^ 4 - 1) ≤ S.polynomial_rings_lt_lem_158 2 := by
    refine not_lt.1 fun hc => ?_
    have e := Valuation.map_add_eq_of_lt_left S.polynomial_rings_lt_lem_158 hc
    have : S.polynomial_rings_lt_lem_158 ((a 0 / a 1) ^ 8 - 1) =
        S.polynomial_rings_lt_lem_158 ((a 0 / a 1) ^ 4 - 1) * S.polynomial_rings_lt_lem_158 ((a 0 / a 1) ^ 4 - 1) := by
      rw [show (a 0 / a 1) ^ 8 - 1 = ((a 0 / a 1) ^ 4 - 1) * ((a 0 / a 1) ^ 4 - 1 + 2) by ring,
        map_mul, e]
    rw [hu0, show (4 : F) = 2 * 2 by norm_num, map_mul] at this
    exact absurd this (ne_of_lt (lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hc (zero_lt_iff.2 (core_arithmetic_eq_lem_15176 _ two_ne_zero))) (mul_le_mul' le_rfl hc.le)))
  have h_le_hyp_11208 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 2) ^ 2 := by
    rw [h_step_hyp_25386, h_step_hyp_11476 _ h_step_hyp_48666 h_step_hyp_47696 h_step_hyp_21326, ← hX]
  have h_le_hyp_8818 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≤ S.polynomial_rings_lt_lem_158 2 * X := by
    have := h_step_hyp_49344; simpa only [IsCoreArithmeticLePred184, h_le_hyp_11208, ↓reduceIte] using this
  have h_ne_zero_hyp_352 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 3 ^ 2) ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 a := by
    rw [polynomial_rings_eq_lem_2, ← h_step_hyp_47696, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have h_step_hyp_25252 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3))) ≤ S.polynomial_rings_lt_lem_158 (2 * MatrixLinearNs2444 D a) := by
    rw [map_mul, map_mul S.polynomial_rings_lt_lem_158 2, ← h_lt_hyp_838, ← hX]; exact (mul_le_mul' h_ne_zero_hyp_352 le_rfl).trans h_le_hyp_8818
  have h_log_le_hyp_244 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / (a 0 * a 1)) ≤ S.polynomial_rings_lt_lem_158 (4 * lam D a * (a 1 / a 3)) := by
    have h_ne_zero_hyp_454 : 2 * MatrixLinearNs2444 D a ≠ 0 := mul_ne_zero two_ne_zero h_le_hyp_5712
    have hz : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) / (2 * MatrixLinearNs2444 D a)) ≤ 1 :=
      artin_galois_le_lem_1180 S.polynomial_rings_lt_lem_158 h_ne_zero_hyp_454 (by rw [mul_div_cancel₀ _ h_ne_zero_hyp_454]; exact h_step_hyp_25252)
    refine artin_galois_le_lem_2238 S.polynomial_rings_lt_lem_158
      (z := mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) / (2 * MatrixLinearNs2444 D a) * (a 1 / a 0)) ?_ ?_
    · rw [MatrixLinearNs2444]; field_simp; ring
    · rw [map_mul, map_div₀ S.polynomial_rings_lt_lem_158 (a 1), ← h_step_hyp_48666, div_self (core_arithmetic_eq_lem_15176 _ ha0), mul_one]; exact hz
  have h_step_hyp_34790 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / (a 0 * a 1)) ≤ S.polynomial_rings_lt_lem_158 (lam D a) := by
    refine h_log_le_hyp_244.trans (artin_galois_le_lem_2238 S.polynomial_rings_lt_lem_158 (z := 4 * (a 1 / a 3)) (by ring) ?_)
    rw [map_mul]; exact mul_le_one' h4.le infPlaceFinPlaceDiscrDef.le
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -(mvpoly_poly_coeff_ne_zero_lem D a 0 1 / (a 0 * a 1)) := by
    rw [Derivation.leibniz_div]; simp only [mvpoly_poly_coeff_ne_zero_lem, smul_eq_mul]; field_simp; ring
  have h_eq_hyp_6942 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    rw [Derivation.leibniz_div]; simp only [lam, mvpoly_poly_coeff_ne_zero_lem, smul_eq_mul]; field_simp
  have h_step_hyp_35146 : S.polynomial_rings_lt_lem_158 (D (a 0 / a 1) / (a 0 / a 1)) ≤ S.polynomial_rings_lt_lem_158 (lam D a) := by
    rw [hDA, Valuation.map_neg]; exact h_step_hyp_34790
  have h_step_hyp_44920 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_246 D a / 2) < X := by
    rw [hX]
    have coeff_ne_zero_of_val_lem : 4 * lam D a * (a 1 / a 3) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) val_fld_4140) hh
    refine artin_galois_lt_lem_938 S.polynomial_rings_lt_lem_158 (z := mvpoly_poly_coeff_ne_zero_lem D a 0 1 / (a 0 * a 1) / (4 * lam D a * (a 1 / a 3)) *
      (a 1 / a 3) * (a 0 / a 1) ^ 8) ?_ h_le_hyp_5712 ?_
    · rw [core_arithmetic_eq_lem_246, MatrixLinearNs2444]; field_simp; ring
    · have hq : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / (a 0 * a 1) / (4 * lam D a * (a 1 / a 3))) ≤ 1 :=
        artin_galois_le_lem_1180 S.polynomial_rings_lt_lem_158 coeff_ne_zero_of_val_lem (by rw [mul_div_cancel₀ _ coeff_ne_zero_of_val_lem]; exact h_log_le_hyp_244)
      rw [map_mul, map_mul, map_pow, h_ne_zero_hyp_1368, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) infPlaceFinPlaceDiscrDef
  have h_step_hyp_14068 := (core_arithmetic_eq_lem_21646 K F S.polynomial_rings_lt_lem_158 S.δ0 h_le_hyp_11598 S.matrix_linear_eq_lem_1908).2
  have hF0 := artin_galois_prop_lem_586 K F D S.polynomial_rings_lt_lem_158 S.δ0 a h_le_hyp_11598 S.matrix_linear_eq_lem_1908 h_step_hyp_14068 h_exists_hyp_20 h_step_hyp_47650
  have artin_galois_eq_lem_3870 := hsym d (a 0 / a 1) (a 1 / a 3) hA hh
  have hT : ∀ g, S.polynomial_rings_lt_lem_158 g < X → S.w d g < X := fun g hg => (matrix_linear_mem_lem_1702 d g X matrix_linear_exists_of_mvpoly_poly_lem_80.2.1).1 hg
  have h_step_hyp_4370 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by simpa using S.prop_fld_810 1
  have val_fld_5822 : ∀ g, S.polynomial_rings_lt_lem_158 g < 1 → S.w d g < 1 := fun g hg => (matrix_linear_mem_lem_1702 d g 1 h_step_hyp_4370).1 hg
  have h_step_hyp_38494 : S.w d (a 0 / a 1 - 1) < 1 := val_fld_5822 _ h_step_hyp_47650
  have combinatoricsGraphDef_90 : S.w d (a 0 / a 1) = 1 := by
    have := Valuation.map_one_add_of_lt (S.w d) h_step_hyp_38494; rwa [add_sub_cancel] at this
  have h_step_hyp_34496 : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
    have hl := S.size d 2
    have ho : IsPolynomialRingsIffPred48 (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
    have h_le_hyp_1724 := S.prop_fld_810 2
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · rcases (hcmp _ _ (core_arithmetic_eq_lem_15176 _ two_ne_zero) (core_arithmetic_eq_lem_15176 _ two_ne_zero)).1 h with h' | ⟨-, h'⟩
      · rw [hl] at h'; exact lt_irrefl _ h'
      · rw [ho, h_le_hyp_1724] at h'; exact lt_irrefl _ h'
    · rcases (hcmp _ _ (core_arithmetic_eq_lem_15176 _ two_ne_zero) (core_arithmetic_eq_lem_15176 _ two_ne_zero)).1 h with h' | ⟨-, h'⟩
      · rw [hl] at h'; exact lt_irrefl _ h'
      · rw [ho, h_le_hyp_1724] at h'; exact lt_irrefl _ h'
  have hud : S.w d ((a 0 / a 1) ^ 8 - 1) < S.w d 2 := by
    rw [h_step_hyp_34496]; exact (matrix_linear_mem_lem_1702 d _ (S.polynomial_rings_lt_lem_158 2) (S.prop_fld_810 2)).1 (by rw [hu0]; exact h_eq_hyp_5498)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : absDef (S.w d) a < S.w d 2 * IsCoreArithmeticEqPred (S.w d) a ^ 8 := by
    have coeff_ne_zero_of_val_lem : norm_le_lem (S.w d) a ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (core_arithmetic_eq_lem_15176 _ ha0)) (hnA _))
    rw [absDef, IsCoreArithmeticEqPred, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.2 (inv_ne_zero (pow_ne_zero _ coeff_ne_zero_of_val_lem)))
    rw [show artinGaloisDef_44 a = a 1 ^ 8 * ((a 0 / a 1) ^ 8 - 1) by rw [artinGaloisDef_44]; field_simp, map_mul, map_pow,
      mul_comm (S.w d 2)]
    calc S.w d (a 1) ^ 8 * S.w d ((a 0 / a 1) ^ 8 - 1) < S.w d (a 1) ^ 8 * S.w d 2 :=
          mul_lt_mul_of_pos_left hud (zero_lt_iff.2 (pow_ne_zero _ (core_arithmetic_eq_lem_15176 _ polynomial_rings_lt_lem_106)))
      _ ≤ max (S.w d (a 0)) (S.w d (a 1)) ^ 8 * S.w d 2 :=
          mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 8) le_rfl
  obtain ⟨h_ne_hyp_312, has_deriv_eq_lem_62, h_poly_hyp_102, h_step_hyp_35466, -⟩ := artin_galois_le_lem_230 K F D (S.w d) (S.δ d) a h_step_hyp_43548 h_exists_hyp_20 h_step_hyp_8340 h_step_hyp_30298 supp_coeff_le_of_mvpoly_poly_lem_80
  have h_eq_hyp_2886 := h_step_hyp_3646 _ h_ne_hyp_312 h_poly_hyp_102
  have h_eq_hyp_9592 := h_step_hyp_52362 _ h_ne_hyp_312 h_poly_hyp_102 h_step_hyp_35466
  have h_step_hyp_41950 : S.w d (MatrixLinearNs2444 D a) < X := by
    have h := hd
    rw [h_step_hyp_30868, h_step_hyp_11476 _ h_ne_hyp_312 h_poly_hyp_102 h_step_hyp_35466] at h
    exact lt_of_pow_lt_pow_left' 2 (not_le.1 h)
  have h_step_hyp_33862 := (core_arithmetic_eq_lem_21646 K F (S.w d) (S.δ d) h_step_hyp_43548 (S.ap d)).2
  have h_diff_hyp_104 := artin_galois_prop_lem_586 K F D (S.w d) (S.δ d) a h_step_hyp_43548 (S.ap d) h_step_hyp_33862 h_exists_hyp_20 h_step_hyp_38494
  have hG := artin_galois_le_lem_636 K F D (S.w d) (S.δ d) a (S.ap d) h_exists_hyp_20
  set s0 := symbol D S.δ0 (a 0 / a 1) (a 1 / a 3) with h_step_hyp_37852
  set s := symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) with h_step_hyp_2560
  set P := (a 1 / a 3) ^ 4 * lam D a ^ 2 with h_step_hyp_50862
  have h_step_hyp_2968 : MatrixLinearNs2444 D a = 2 * P := by rw [MatrixLinearNs2444, h_step_hyp_50862]; ring
  have hX2 : S.polynomial_rings_lt_lem_158 P * S.polynomial_rings_lt_lem_158 2 = X := by rw [hX, h_step_hyp_2968, map_mul S.polynomial_rings_lt_lem_158 2 P]; exact mul_comm _ _
  have h_le_hyp_11478 : max (S.polynomial_rings_lt_lem_158 (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.polynomial_rings_lt_lem_158 4) (S.polynomial_rings_lt_lem_158 ((a 0 / a 1) ^ 8 - 1))) ≤ S.polynomial_rings_lt_lem_158 2 := by
    refine max_le ?_ (max_le h_eq_hyp_5498.le (by rw [hu0]; exact h_eq_hyp_5498.le))
    rw [map_mul]; exact mul_le_of_le_one_right' h_step_hyp_19090.le
  have h_step_hyp_51018 : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 a - P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a) +
      (a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rw [← hX2]; exact hF0.trans (mul_le_mul' le_rfl h_le_hyp_11478)
  have h_step_hyp_62366 : S.polynomial_rings_lt_lem_158 (P * ((a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rw [← hX2, map_mul]; exact mul_le_mul' le_rfl matrix_linear_exists_lem_1318
  have hs0 : S.polynomial_rings_lt_lem_158 (2 * s0) ≤ S.polynomial_rings_lt_lem_158 (lam D a) := by
    have hk : S.polynomial_rings_lt_lem_158 (P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a))) ≤ X := by
      rw [show P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a)) = coreArithmeticDef_576 D S.δ0 a -
        P * ((a 0 / a 1) ^ 4 - 1) - (coreArithmeticDef_576 D S.δ0 a - P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a) +
        (a 0 / a 1) ^ 4 - 1)) by ring]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_step_hyp_57502.le h_step_hyp_62366) h_step_hyp_51018
    have hu : S.polynomial_rings_lt_lem_158 ((a 0 / a 1) ^ 8 * (2 * s0 / lam D a)) ≤ 1 := by
      refine artin_galois_le_lem_1180 S.polynomial_rings_lt_lem_158 h_le_hyp_5712 ?_
      rw [show MatrixLinearNs2444 D a * ((a 0 / a 1) ^ 8 * (2 * s0 / lam D a)) =
        P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a)) by rw [h_step_hyp_2968]; ring, ← hX]
      exact hk
    refine artin_galois_le_lem_2238 S.polynomial_rings_lt_lem_158 (z := (a 0 / a 1) ^ 8 * (2 * s0 / lam D a) / (a 0 / a 1) ^ 8)
      (by field_simp) ?_
    rw [map_div₀, map_pow, h_ne_zero_hyp_1368, one_pow, div_one]; exact hu
  have h_ne_zero_hyp_2070 : S.polynomial_rings_lt_lem_158 (s - s0) ≤ S.polynomial_rings_lt_lem_158 (2 * lam D a) := by
    rw [h_eq_hyp_6942, max_eq_right h_step_hyp_35146, ← map_mul] at artin_galois_eq_lem_3870; exact artin_galois_eq_lem_3870
  have hs : S.polynomial_rings_lt_lem_158 (2 * s) ≤ S.polynomial_rings_lt_lem_158 (lam D a) := by
    rw [show 2 * s = 2 * s0 + 2 * (s - s0) by ring]
    refine Valuation.map_add_le _ hs0 ?_
    refine (artin_galois_le_lem_2238 S.polynomial_rings_lt_lem_158 (z := 2) (by ring) h_le_hyp_11598.le).trans (h_ne_zero_hyp_2070.trans ?_)
    exact artin_galois_le_lem_2238 S.polynomial_rings_lt_lem_158 (z := 2) (by ring) h_le_hyp_11598.le
  have h_step_hyp_37270 : S.polynomial_rings_lt_lem_158 (2 * (s0 - s)) ≤ S.polynomial_rings_lt_lem_158 (4 * lam D a) := by
    rw [map_mul, Valuation.map_sub_swap, show (4 : F) * lam D a = 2 * (2 * lam D a) by ring,
      map_mul S.polynomial_rings_lt_lem_158 2 (2 * lam D a)]
    exact mul_le_mul' le_rfl h_ne_zero_hyp_2070
  have h_step_hyp_2170 : S.polynomial_rings_lt_lem_158 (2 * (s0 + s)) ≤ S.polynomial_rings_lt_lem_158 (lam D a) := by
    rw [mul_add]; exact Valuation.map_add_le _ hs0 hs
  have h_step_hyp_288 : S.polynomial_rings_lt_lem_158 (4 * lam D a) < S.polynomial_rings_lt_lem_158 (lam D a) :=
    artin_galois_lt_lem_938 S.polynomial_rings_lt_lem_158 (z := 4) (by ring) val_fld_4140 h4
  have h_step_hyp_32678 : norm_le_lem (S.w d) (core_arithmetic_prop_lem_170 a) = norm_le_lem (S.w d) a := by
    unfold norm_le_lem
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 2)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 3)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 1)
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact Finset.le_sup (f := fun i => S.w d (core_arithmetic_prop_lem_170 a i)) (Finset.mem_univ 2)
      · exact Finset.le_sup (f := fun i => S.w d (core_arithmetic_prop_lem_170 a i)) (Finset.mem_univ 3)
      · exact Finset.le_sup (f := fun i => S.w d (core_arithmetic_prop_lem_170 a i)) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun i => S.w d (core_arithmetic_prop_lem_170 a i)) (Finset.mem_univ 1)
  have hmi : polynomial_rings_eq_lem D (S.δ d) (core_arithmetic_prop_lem_170 a) 0 = polynomial_rings_eq_lem D (S.δ d) a 2 := by
    unfold polynomial_rings_eq_lem; congr 1; simp [mvpolyPolyMvpolyDef, core_arithmetic_prop_lem_170, Matrix.det_fin_three, Fin.succAbove]; ring
  have h_eq_hyp_2426 : S.w d (a 2) * S.w d (coreArithmeticDef_394 D (S.δ d) (core_arithmetic_prop_lem_170 a)) ≤ S.w d 2 * X := by
    have h_eq_hyp_8490 : derivDef_100 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 a) ≤ coreArithmeticDef_458 D (S.w d) (S.δ d) a :=
      Finset.le_sup (f := fun k => derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k a)) (Finset.mem_univ 2)
    have h2' : coreArithmeticDef_458 D (S.w d) (S.δ d) a ≤ S.w d 2 * X := by
      have := h_step_hyp_52020; simpa only [IsCoreArithmeticLePred184, hd, ↓reduceIte] using this
    have e : S.w d (core_arithmetic_prop_lem_170 a 0) = norm_le_lem (S.w d) (core_arithmetic_prop_lem_170 a) := by rw [h_step_hyp_32678]; exact has_deriv_eq_lem_62
    have h_eq_hyp_9622 : derivDef_100 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 a) =
        S.w d (a 2) * S.w d (coreArithmeticDef_394 D (S.δ d) (core_arithmetic_prop_lem_170 a)) := by
      rw [derivDef_100, ite_cond_eq_true _ _ (eq_true e), h_step_hyp_32678, ← has_deriv_eq_lem_62]
    rw [← h_eq_hyp_9622]; exact h_eq_hyp_8490.trans h2'
  have hE : S.w d ((polynomial_rings_eq_lem D (S.δ d) a 2 ^ 2 + a 3 * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 1) /
      (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) ≤ X := by
    have e : 2 * ((polynomial_rings_eq_lem D (S.δ d) a 2 ^ 2 + a 3 * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) =
        a 2 * coreArithmeticDef_394 D (S.δ d) (core_arithmetic_prop_lem_170 a) * (a 2 ^ 6 / (a 3 ^ 6 * (a 0 / a 1) ^ 2)) := by
      have h_step_hyp_5446 : coreArithmeticDef_394 D (S.δ d) (core_arithmetic_prop_lem_170 a) =
          (polynomial_rings_eq_lem D (S.δ d) a 2 ^ 2 + a 3 * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 1) / a 2 ^ 7 := by
        rw [coreArithmeticDef_394, hmi]; rfl
      rw [h_step_hyp_5446]; field_simp
    have hu : S.w d (a 2 ^ 6 / (a 3 ^ 6 * (a 0 / a 1) ^ 2)) = 1 := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_pow, combinatoricsGraphDef_90, has_deriv_eq_lem_62, ← h_poly_hyp_102, one_pow, mul_one,
        div_self (pow_ne_zero _ (core_arithmetic_eq_lem_15176 _ polynomial_rings_eq_lem_5864))]
    have h' : S.w d 2 * S.w d ((polynomial_rings_eq_lem D (S.δ d) a 2 ^ 2 + a 3 * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) ≤ S.w d 2 * X := by
      rw [← map_mul, e, map_mul, hu, mul_one, map_mul]; exact h_eq_hyp_2426
    exact le_of_mul_le_mul_left h' (zero_lt_iff.2 (core_arithmetic_eq_lem_15176 _ two_ne_zero))
  have h_step_hyp_30338 : S.w d (P * ((a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rcases le_or_gt (S.w d ((a 0 / a 1) ^ 4 - 1)) (S.w d 2) with ht | ht
    · refine le_of_lt (lt_of_le_of_lt ?_ h_step_hyp_41950)
      rw [h_step_hyp_2968, map_mul (S.w d) 2 P, map_mul (S.w d) P, mul_comm (S.w d 2)]
      exact mul_le_mul' le_rfl ht
    · have htne : (a 0 / a 1) ^ 4 - 1 ≠ 0 := by
        intro h; rw [h, map_zero] at ht; exact absurd ht (not_lt.2 zero_le)
      have e := Valuation.map_add_eq_of_lt_left (S.w d) ht
      have hnb : absDef (S.w d) a = S.w d ((a 1 / a 3) ^ 8 * ((a 0 / a 1) ^ 4 - 1) ^ 2) := by
        rw [absDef, ← h_poly_hyp_102, show artinGaloisDef_44 a = a 3 ^ 8 * ((a 1 / a 3) ^ 8 * (((a 0 / a 1) ^ 4 - 1) *
          ((a 0 / a 1) ^ 4 - 1 + 2))) by rw [artinGaloisDef_44]; field_simp; ring, map_mul (S.w d) (a 3 ^ 8),
          map_pow (S.w d) (a 3) 8, mul_div_cancel_left₀ _ (pow_ne_zero _ (core_arithmetic_eq_lem_15176 _ polynomial_rings_eq_lem_5864))]
        simp only [map_mul, map_pow, e, sq]
      have hle : S.w d 4 * IsCoreArithmeticEqPred (S.w d) a ^ 8 ≤ absDef (S.w d) a := by
        rw [hnb, h_eq_hyp_2886, show (4 : F) = 2 * 2 by norm_num]
        simp only [map_mul, map_pow, sq]
        rw [mul_comm (S.w d 2 * S.w d 2)]
        exact mul_le_mul' le_rfl (mul_le_mul' ht.le ht.le)
      have hpos : coreArithmeticDef D (S.w d) a = S.w d (P * ((a 0 / a 1) ^ 4 - 1)) ^ 2 := by
        rw [coreArithmeticDef, max_eq_left hle, hnb, h_eq_hyp_9592, h_eq_hyp_2886]
        simp only [← map_pow, ← map_mul, ← map_div₀]
        congr 1; rw [h_step_hyp_50862]; field_simp
      have hz : coreArithmeticDef D (S.w d) a ≤ X ^ 2 := by
        rw [← h_step_hyp_30868, IsCoreArithmeticLtPred20]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      rw [hpos] at hz
      exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hz
  have h_step_hyp_34366 : S.w d (coreArithmeticDef_576 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) +
      (a 0 / a 1) ^ 4 - 1)) < X := by
    refine lt_of_le_of_lt h_diff_hyp_104 ?_
    have linear_recurrence_eq_lem_486 : S.w d P * S.w d (2 * ((a 0 / a 1) ^ 2 - 1)) < X := by
      rw [← map_mul]; apply hT; rw [hX]
      exact artin_galois_lt_lem_938 S.polynomial_rings_lt_lem_158 (z := (a 0 / a 1) ^ 2 - 1) (by rw [h_step_hyp_2968]; ring) h_le_hyp_5712 h_step_hyp_19090
    have linear_recurrence_eq_lem_500 : S.w d P * S.w d 4 < X := by
      rw [← map_mul]; apply hT; rw [hX]
      exact artin_galois_lt_lem_938 S.polynomial_rings_lt_lem_158 (z := 2) (by rw [h_step_hyp_2968]; ring) h_le_hyp_5712 h_le_hyp_11598
    have linear_recurrence_eq_lem_320 : S.w d P * S.w d ((a 0 / a 1) ^ 8 - 1) < X := by
      rw [← map_mul]; apply hT; rw [hX]
      refine artin_galois_lt_lem_938 S.polynomial_rings_lt_lem_158 (z := ((a 0 / a 1) ^ 8 - 1) / 2) (by rw [h_step_hyp_2968]; ring) h_le_hyp_5712 ?_
      rw [map_div₀, hu0, show (4 : F) = 2 * 2 by norm_num, map_mul,
        mul_div_cancel_right₀ _ (core_arithmetic_eq_lem_15176 _ two_ne_zero)]
      exact h_le_hyp_11598
    rcases max_cases (S.w d (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1))) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact linear_recurrence_eq_lem_486
    · rcases max_cases (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1)) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
      · exact linear_recurrence_eq_lem_500
      · exact linear_recurrence_eq_lem_320
  generalize hg : polynomial_rings_eq_lem D (S.δ d) a 2 + 4 * (a 0 * a 1 * a 3) * s = g at hG
  have hc : 2 * a 3 ^ 6 * (a 0 / a 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ polynomial_rings_eq_lem_5864)) (pow_ne_zero _ hA)
  have hq : S.polynomial_rings_lt_lem_158 (2 * s / lam D a) ≤ 1 :=
    artin_galois_le_lem_1180 S.polynomial_rings_lt_lem_158 val_fld_4140 (by rw [mul_div_cancel₀ _ val_fld_4140]; exact hs)
  have h_step_hyp_53592 : S.w d ((g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) /
      (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) < X := by
    have key : ∀ z : F, S.polynomial_rings_lt_lem_158 z ≤ S.polynomial_rings_lt_lem_158 (lam D a) →
        S.w d g ≤ S.w d (8 * (a 0 * a 1 * a 3) * z) →
        S.w d ((g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) < X := by
      intro z hz h_ne_zero_hyp_186
      have h_mem_hyp_2608 : S.polynomial_rings_lt_lem_158 (8 * (a 0 * a 1 * a 3) * z) ≤ S.polynomial_rings_lt_lem_158 (8 * (a 0 * a 1 * a 3) * lam D a) :=
        artin_galois_le_lem_2540 S.polynomial_rings_lt_lem_158 (8 * (a 0 * a 1 * a 3)) hz
      rw [show (g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) =
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)⁻¹ * (g * g) +
          -((2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)⁻¹ * (8 * (a 0 * a 1 * a 3) * s) * g) by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · refine lt_of_le_of_lt (artin_galois_le_lem_2988 (S.w d) _ h_ne_zero_hyp_186) (hT _ ?_)
        refine lt_of_le_of_lt (artin_galois_le_lem_2988 S.polynomial_rings_lt_lem_158 _ h_mem_hyp_2608) ?_
        rw [hX]
        exact artin_galois_lt_lem_938 S.polynomial_rings_lt_lem_158 (z := 16) (by rw [MatrixLinearNs2444]; field_simp; ring) h_le_hyp_5712 h_norm_lt_hyp_22
      · rw [Valuation.map_neg]
        refine lt_of_le_of_lt (artin_galois_le_lem_2540 (S.w d) _ h_ne_zero_hyp_186) (hT _ ?_)
        refine lt_of_le_of_lt (artin_galois_le_lem_2540 S.polynomial_rings_lt_lem_158 _ h_mem_hyp_2608) ?_
        rw [hX]
        refine artin_galois_lt_lem_938 S.polynomial_rings_lt_lem_158 (z := 8 * (2 * s / lam D a)) (by rw [MatrixLinearNs2444]; field_simp; ring) h_le_hyp_5712 ?_
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) h_dvd_hyp_98
    rcases le_total (S.w d (D (a 0 / a 1) / (a 0 / a 1))) (S.w d (lam D a)) with hm | hm
    · rw [max_eq_right hm] at hG
      exact key (lam D a) le_rfl (by simpa only [map_mul, mul_assoc] using hG)
    · rw [max_eq_left hm] at hG
      exact key _ h_step_hyp_35146 (by simpa only [map_mul, mul_assoc] using hG)
  have h_le_hyp_14072 : S.polynomial_rings_lt_lem_158 (8 * (a 1 / a 3) ^ 4 * (s0 ^ 2 - s ^ 2)) < X := by
    rw [hX]
    refine artin_galois_lt_lem_938 S.polynomial_rings_lt_lem_158 (z := 4 * (s0 ^ 2 - s ^ 2) / lam D a ^ 2)
      (by rw [MatrixLinearNs2444]; field_simp; ring) h_le_hyp_5712 ?_
    refine artin_galois_lt_lem_176 S.polynomial_rings_lt_lem_158 (y := lam D a ^ 2) ?_
    rw [show lam D a ^ 2 * (4 * (s0 ^ 2 - s ^ 2) / lam D a ^ 2) =
      2 * (s0 - s) * (2 * (s0 + s)) by field_simp; ring]
    calc S.polynomial_rings_lt_lem_158 (2 * (s0 - s) * (2 * (s0 + s))) ≤ S.polynomial_rings_lt_lem_158 (4 * lam D a) * S.polynomial_rings_lt_lem_158 (lam D a) := by
          rw [map_mul]; exact mul_le_mul' h_step_hyp_37270 h_step_hyp_2170
      _ < S.polynomial_rings_lt_lem_158 (lam D a ^ 2) := by
          rw [← map_mul]
          exact artin_galois_lt_lem_938 S.polynomial_rings_lt_lem_158 (z := 4) (by ring) (pow_ne_zero _ val_fld_4140) h4
  have val_fld_6406 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_246 D a / 2 * (1 - 1 / (a 0 / a 1) ^ 8)) < X := by
    refine lt_of_le_of_lt (artin_galois_le_lem_2238 S.polynomial_rings_lt_lem_158 rfl ?_) h_step_hyp_44920
    refine le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_one]) ?_)
    rw [map_div₀, map_one, map_pow, h_ne_zero_hyp_1368, one_pow, div_one]
  have val_fld_5644 : S.polynomial_rings_lt_lem_158 (4 * (a 1 / a 3) ^ 4 * lam D a * (s0 - s)) < X := by
    rw [hX]
    refine artin_galois_lt_lem_938 S.polynomial_rings_lt_lem_158 (z := 2 * (s0 - s) / lam D a) (by rw [MatrixLinearNs2444]; field_simp; ring) h_le_hyp_5712 ?_
    refine artin_galois_lt_lem_176 S.polynomial_rings_lt_lem_158 (y := lam D a) ?_
    rw [mul_div_cancel₀ _ val_fld_4140]
    exact lt_of_le_of_lt h_step_hyp_37270 h_step_hyp_288
  have hM : S.w d ((coreArithmeticDef_576 D (S.δ d) a - P * ((a 0 / a 1) ^ 4 - 1) -
      (coreArithmeticDef_576 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) + (a 0 / a 1) ^ 4 - 1))) /
      (a 0 / a 1) ^ 8) ≤ X := by
    rw [map_div₀, map_pow, combinatoricsGraphDef_90, one_pow, div_one]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_step_hyp_13406.le h_step_hyp_30338) h_step_hyp_34366.le
  have matrix_linear_eq_lem_8968 : mvpoly_poly_coeff_ne_zero_lem D a 3 1 = lam D a * (a 1 * a 3) := by rw [lam]; field_simp
  have h_eq_hyp_1326 : Q D S.δ0 a =
      (polynomial_rings_eq_lem D (S.δ d) a 2 ^ 2 + a 3 * a 0 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) +
      8 * (a 1 / a 3) ^ 4 * (s0 ^ 2 - s ^ 2) + core_arithmetic_eq_lem_246 D a / 2 * (1 - 1 / (a 0 / a 1) ^ 8) -
      (g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) +
      (coreArithmeticDef_576 D (S.δ d) a - P * ((a 0 / a 1) ^ 4 - 1) -
        (coreArithmeticDef_576 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) + (a 0 / a 1) ^ 4 - 1))) /
        (a 0 / a 1) ^ 8 +
      4 * (a 1 / a 3) ^ 4 * lam D a * (s0 - s) := by
    rw [Q, polynomial_rings_exists_lem_10, ← h_step_hyp_37852, core_arithmetic_eq_lem_246, MatrixLinearNs2444, ← hg, matrix_linear_eq_lem_8968, h_step_hyp_50862]
    field_simp
    ring
  rw [h_eq_hyp_1326]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ hE (hT _ h_le_hyp_14072).le) (hT _ val_fld_6406).le)
    h_step_hyp_53592.le) hM) (hT _ val_fld_5644).le

theorem artin_galois_lt_lem_704 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (x y : F) (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) : S.w d x < S.w d y := by
  obtain ⟨-, h2, -, -, -⟩ := artin_galois_iff_lem_404 K F D S
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero' h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
  have hx0 : S.polynomial_rings_lt_lem_158 x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hy0 : S.polynomial_rings_lt_lem_158 y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hxd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have h_step_hyp_37684 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 x) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 y) := by
    rcases (h2 _ _ hx0 hy0).1 h with h' | ⟨-, h'⟩
    · exact h'
    · rw [S.prop_fld_810, S.prop_fld_810] at h'
      exact absurd h' (lt_irrefl _)
  exact (h2 _ _ hxd h_step_hyp_37684).2 (Or.inl (by rw [S.size, S.size]; exact hl))

theorem artin_galois_le_lem_2326 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (x y : F) (h : S.w d x ≤ S.w d y) : S.polynomial_rings_lt_lem_158 x ≤ S.polynomial_rings_lt_lem_158 y :=
  not_lt.1 fun h' => not_lt.2 h (artin_galois_lt_lem_704 K F D S d y x h')

theorem artin_galois_eq_lem_9358 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) (X : Γ) (hX : X ≠ 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 X = 0)
    (h : S.w d g = X) : S.polynomial_rings_lt_lem_158 g = X := by
  obtain ⟨-, h2, -, -, -⟩ := artin_galois_iff_lem_404 K F D S
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact hX h.symm
  have hg0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hs := S.size d g
  rw [h] at hs
  rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 g) X with hlt | heq | hgt
  · exfalso
    rcases (h2 _ _ hg0 hX).1 hlt with h' | ⟨-, h'⟩
    · rw [← hs] at h'
      exact lt_irrefl _ h'
    · rw [S.prop_fld_810, matrix_linear_eq_lem_1488] at h'
      exact lt_irrefl _ h'
  · exact heq
  · exfalso
    rcases (h2 _ _ hX hg0).1 hgt with h' | ⟨-, h'⟩
    · rw [← hs] at h'
      exact lt_irrefl _ h'
    · rw [S.prop_fld_810, matrix_linear_eq_lem_1488] at h'
      exact lt_irrefl _ h'

theorem artin_galois_lt_lem_854 {F : Type} [Field F] (w : Valuation F Γ) (y : F) (t : Γ) (h2 : w 2 < t)
    (h : w (y ^ 2 - 1) < t ^ 2) : w (y - 1) < t := by
  by_contra H
  push_neg at H
  have h1 : w 2 < w (y - 1) := lt_of_lt_of_le h2 H
  have h3 : w (y + 1) = w (y - 1) := by
    have e : y + 1 = (y - 1) + 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ h1]
  have e2 : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
  rw [e2, map_mul, h3, ← pow_two] at h
  exact not_lt.2 (pow_le_pow_left₀ zero_le' H 2) h

theorem artin_galois_le_lem_2248 {F : Type} [Field F] (w : Valuation F Γ) (y : F) (t : Γ) (h2 : w 2 ≤ t)
    (h : w (y ^ 2 - 1) ≤ t ^ 2) : w (y - 1) ≤ t := by
  by_contra H
  push_neg at H
  have h1 : w 2 < w (y - 1) := lt_of_le_of_lt h2 H
  have h3 : w (y + 1) = w (y - 1) := by
    have e : y + 1 = (y - 1) + 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ h1]
  have e2 : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
  rw [e2, map_mul, h3, ← pow_two] at h
  exact not_lt.2 h (pow_lt_pow_left₀ H zero_le' two_ne_zero)

theorem artin_galois_lt_lem_26 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) : 0 < IsCoreArithmeticEqPred w a := by
  have h0 : 0 < w (a 0) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (ha 0))
  have hA : 0 < norm_le_lem w a :=
    lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  exact div_pos (lt_of_lt_of_le h0 (le_max_left _ _)) hA

theorem artin_galois_eq_lem_10248 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (L : Γ) (h2 : w 2 < 1) (h_exists_hyp_20 : CoreArithmeticOneNs D a)
    (hem : IsCoreArithmeticEqPred w a < 1) (h_integral_hyp_2 : CombinatoricsGraphNs72 D w δ a) (hb : absDef w a < w 2 * IsCoreArithmeticEqPred w a ^ 8)
    (mvpoly_poly_submodule_exists_lem_6 : sumDef_20 D w a = L) :
    w (a 0) = w (a 1) ∧ norm_le_lem w a = w (a 3) ∧ IsCoreArithmeticEqPred w a = w (a 1 / a 3) ∧ w (lam D a) = L ∧
      tensor_liouville_eq_lem D w a = L * w (a 1 / a 3) ∧ absDef w a = w (artinGaloisDef_44 a / a 3 ^ 8) := by
  obtain ⟨matrix_linear_le_lem_662, h_step_hyp_25644, h_exp_le_hyp_68, hl, -⟩ := artin_galois_le_lem_230 K F D w δ a h2 h_exists_hyp_20 hem h_integral_hyp_2 hb
  have hle : max (w (a 0)) (w (a 1)) ≤ norm_le_lem w a :=
    max_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 1))
  have h23 : max (w (a 2)) (w (a 3)) = norm_le_lem w a := by rw [h_step_hyp_25644, h_exp_le_hyp_68, max_self]
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w a = IsCoreArithmeticEqPred w a := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, IsCoreArithmeticEqPred, h23, min_eq_left hle]
  have h_step_hyp_8160 : IsCoreArithmeticEqPred w a = w (a 1 / a 3) := by
    rw [IsCoreArithmeticEqPred, matrix_linear_le_lem_662, max_self, ← h_exp_le_hyp_68, map_div₀]
  have coeff_ne_zero_of_val_lem : IsCoreArithmeticEqPred w a ≠ 0 := (artin_galois_lt_lem_26 w a h_exists_hyp_20.ne).ne'
  have hep : tensor_liouville_eq_lem D w a = L * IsCoreArithmeticEqPred w a := by
    rw [sumDef_20, mvpoly_poly_supp_mem_lem_114] at mvpoly_poly_submodule_exists_lem_6
    rw [← mvpoly_poly_submodule_exists_lem_6, div_mul_cancel₀ _ coeff_ne_zero_of_val_lem]
  refine ⟨matrix_linear_le_lem_662, h_exp_le_hyp_68.symm, h_step_hyp_8160, ?_, by rw [hep, h_step_hyp_8160], ?_⟩
  · rw [hep] at hl
    exact mul_right_cancel₀ coeff_ne_zero_of_val_lem hl
  · rw [absDef, ← h_exp_le_hyp_68, map_div₀, map_pow]

theorem artin_galois_lt_lem_570 {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (MatrixLinearNs2444 N u v α A E : F)
    (h_le_hyp_5712 : w MatrixLinearNs2444 = X) (hN : w N = X) (hX : X ≠ 0) (hA : w A = 1) (h_step_hyp_51472 : w (A ^ 8 - 1) < 1)
    (h2 : w 2 < 1) (hα : w α ≤ 1) (hE : E = N - MatrixLinearNs2444 * (A ^ 8 * v + α)) (h_step_hyp_42726 : w E < X)
    (huv : w (u - v) < 1) :
    w (MatrixLinearNs2444 * (u ^ 2 + u) - MatrixLinearNs2444 * (α ^ 2 + α) - N ^ 2 / MatrixLinearNs2444 - N) < X := by
  have h_le_hyp_4022 : MatrixLinearNs2444 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_le_hyp_5712
    exact hX h_le_hyp_5712.symm
  have h_ne_zero_hyp_1368 : A ≠ 0 := by
    intro h
    rw [h, map_zero] at hA
    exact zero_ne_one hA
  have h_le_hyp_15196 : 0 < X := zero_lt_iff.2 hX
  have h_ne_zero_hyp_354 : w (N / MatrixLinearNs2444) = 1 := by rw [map_div₀, hN, h_le_hyp_5712, div_self hX]
  have hy1 : w (N / MatrixLinearNs2444 - α) ≤ 1 := Valuation.map_sub_le _ h_ne_zero_hyp_354.le hα
  have h_finrank_le_hyp_168 : w (E / MatrixLinearNs2444) < 1 := by rw [map_div₀, h_le_hyp_5712, div_lt_one₀ h_le_hyp_15196]; exact h_step_hyp_42726
  have hvy : w (v - (N / MatrixLinearNs2444 - α)) < 1 := by
    have e : v - (N / MatrixLinearNs2444 - α) = ((N / MatrixLinearNs2444 - α) * (1 - A ^ 8) - E / MatrixLinearNs2444) / A ^ 8 := by
      rw [hE]; field_simp; try ring
    rw [e, map_div₀, map_pow, hA, one_pow, div_one]
    refine Valuation.map_sub_lt _ ?_ h_finrank_le_hyp_168
    rw [map_mul, Valuation.map_sub_swap _ 1 (A ^ 8)]
    exact (mul_le_mul_left hy1 _).trans_lt (by rw [one_mul]; exact h_step_hyp_51472)
  have huy : w (u - (N / MatrixLinearNs2444 - α)) < 1 := by
    have e : u - (N / MatrixLinearNs2444 - α) = (u - v) + (v - (N / MatrixLinearNs2444 - α)) := by ring
    rw [e]
    exact Valuation.map_add_lt _ huv hvy
  have hu1 : w (u + (N / MatrixLinearNs2444 - α) + 1) ≤ 1 := by
    have e : u + (N / MatrixLinearNs2444 - α) + 1 = (u - (N / MatrixLinearNs2444 - α)) + 2 * (N / MatrixLinearNs2444 - α) + 1 := by ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ huy.le ?_) (by rw [map_one])
    rw [map_mul]
    exact mul_le_one' h2.le hy1
  have e : MatrixLinearNs2444 * (u ^ 2 + u) - MatrixLinearNs2444 * (α ^ 2 + α) - N ^ 2 / MatrixLinearNs2444 - N =
      MatrixLinearNs2444 * (u - (N / MatrixLinearNs2444 - α)) * (u + (N / MatrixLinearNs2444 - α) + 1) - 2 * α * (N + MatrixLinearNs2444) := by
    field_simp; try ring
  rw [e]
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul, map_mul, h_le_hyp_5712]
    exact (mul_le_mul_right hu1 _).trans_lt
      (by rw [mul_one]; exact mul_lt_of_lt_one_right h_le_hyp_15196 huy)
  · rw [map_mul, map_mul]
    have h_step_hyp_23676 : w (N + MatrixLinearNs2444) ≤ X := Valuation.map_add_le _ hN.le h_le_hyp_5712.le
    calc w 2 * w α * w (N + MatrixLinearNs2444) ≤ w 2 * 1 * X := mul_le_mul' (mul_le_mul_right hα _) h_step_hyp_23676
      _ < X := by rw [mul_one]; exact mul_lt_of_lt_one_left h_le_hyp_15196 h2

theorem artin_galois_prop_lem_818 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_exists_hyp_20 : CoreArithmeticOneNs D a) (matrix_linear_exists_of_mvpoly_poly_lem_80 : Flat S a X) (hst : IsArtinGaloisExistsPred454 S a L) (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a < 1)
    (core_arithmetic_le_lem_1142 : ¬ MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 a) (hn : MatrixLinearExpansionNs (S.w d0) a) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h1 : X = S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ^ 4 * L ^ 2) (d : S.Dir)
    (hd : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) a ≤ (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) a * tensor_liouville_eq_lem D (S.w d) a) ^ 2) ^ 2) :
    S.w d (Q D S.δ0 a) ≤ X := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnbc, h_step_hyp_8012, h_step_hyp_57812, h_step_hyp_43332, -⟩ :=
    artin_galois_le_lem_1888 K F D S a X L d0 h_exists_hyp_20 matrix_linear_exists_of_mvpoly_poly_lem_80 hst hem core_arithmetic_le_lem_1142 hn
  obtain ⟨h_step_hyp_43548, h_step_hyp_8340, h_step_hyp_30298, h_step_hyp_30868, -, h_step_hyp_13406⟩ := hdir d
  obtain ⟨h_step_hyp_61424, h_step_hyp_41926, -⟩ := matrix_linear_exists_of_mvpoly_poly_lem_80
  obtain ⟨h_ne_zero_hyp_1978, h_step_hyp_52716, -⟩ := hst
  have h_le_hyp_15196 : 0 < X := zero_lt_iff.2 h_step_hyp_61424
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 < 1 := S.small
  have coeff_ne_zero_of_val_lem := h_exists_hyp_20.ne
  have ha0 := coeff_ne_zero_of_val_lem 0
  have polynomial_rings_lt_lem_106 := coeff_ne_zero_of_val_lem 1
  have polynomial_rings_eq_lem_5864 := coeff_ne_zero_of_val_lem 3
  have h_ne_zero_hyp_740 : (2 : F) ≠ 0 := two_ne_zero
  have val_fld_4140 : lam D a ≠ 0 := div_ne_zero (h_exists_hyp_20.core_arithmetic_exists_lem_1016 3 1 (by decide)) (mul_ne_zero polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864)
  have h_step_hyp_9938 : artinGaloisDef_44 a / a 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.2 h_exists_hyp_20.off.1) (pow_ne_zero _ polynomial_rings_eq_lem_5864)
  have hpos : ∀ (v : Valuation F Γ) (x : F), x ≠ 0 → 0 < v x :=
    fun v x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  have core_arithmetic_exists_lem_718 : 0 < S.polynomial_rings_lt_lem_158 2 := hpos _ _ h_ne_zero_hyp_740
  have h4 : ∀ v : Valuation F Γ, v 4 = v 2 * v 2 := fun v => by
    rw [← map_mul]; norm_num
  have h42 : ∀ v : Valuation F Γ, v 2 < 1 → v 4 < v 2 := fun v core_arithmetic_eq_lem_15176 => by
    rw [h4]
    exact mul_lt_of_lt_one_left (hpos _ _ h_ne_zero_hyp_740) core_arithmetic_eq_lem_15176
  have hT : ∀ x y : F, S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y → S.w d x < S.w d y := artin_galois_lt_lem_704 K F D S d
  have val_fld_4070 : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) a) = X := artin_galois_eq_lem_9358 K F D S d _ X h_step_hyp_61424 h_step_hyp_41926 h_step_hyp_13406
  have h_le_hyp_286 : ∀ x : F, S.polynomial_rings_lt_lem_158 x < X → S.w d x < X := fun x hx => by
    rw [← h_step_hyp_13406]; exact hT _ _ (by rwa [val_fld_4070])
  have polynomial_rings_eq_lem_496 : absDef S.polynomial_rings_lt_lem_158 a < S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ^ 8 := by
    rw [hnbc]
    exact mul_lt_mul_of_pos_right (h42 _ h_le_hyp_11598) (pow_pos (artin_galois_lt_lem_26 _ a coeff_ne_zero_of_val_lem) 8)
  obtain ⟨h_eq_hyp_6922, h_ne_zero_hyp_894, h_ne_zero_hyp_598, h_ne_zero_hyp_608, h_lt_hyp_838, h_ne_zero_hyp_1982⟩ :=
    artin_galois_eq_lem_10248 K F D S.polynomial_rings_lt_lem_158 S.δ0 a L h_le_hyp_11598 h_exists_hyp_20 hem h_step_hyp_8012 polynomial_rings_eq_lem_496 h_ne_zero_hyp_1978
  have hA1 : S.polynomial_rings_lt_lem_158 (a 0 / a 1) = 1 := by
    rw [map_div₀, h_eq_hyp_6922, div_self ((Valuation.ne_zero_iff _).2 polynomial_rings_lt_lem_106)]
  have hLp : 0 < L := by rw [← h_ne_zero_hyp_608]; exact hpos _ _ val_fld_4140
  have hbe : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 a / a 3 ^ 8) < S.polynomial_rings_lt_lem_158 (2 * (a 1 / a 3) ^ 8) := by
    rw [← h_ne_zero_hyp_1982, hnbc, h_ne_zero_hyp_598, map_mul, map_pow]
    exact mul_lt_mul_of_pos_right (h42 _ h_le_hyp_11598)
      (pow_pos (hpos _ _ (div_ne_zero polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864)) 8)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : absDef (S.w d) a < S.w d 2 * IsCoreArithmeticEqPred (S.w d) a ^ 8 := by
    have h_eq_hyp_8490 := hT _ _ hbe
    have h3 : 0 < S.w d (a 3 ^ 8) := hpos _ _ (pow_ne_zero _ polynomial_rings_eq_lem_5864)
    have e : 2 * (a 1 / a 3) ^ 8 = 2 * a 1 ^ 8 / a 3 ^ 8 := by ring
    rw [e, map_div₀, map_div₀, div_lt_div_iff_of_pos_right h3] at h_eq_hyp_8490
    have hA : 0 < norm_le_lem (S.w d) a ^ 8 := pow_pos (lt_of_lt_of_le (hpos _ _ ha0)
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0))) 8
    calc absDef (S.w d) a = S.w d (artinGaloisDef_44 a) / norm_le_lem (S.w d) a ^ 8 := rfl
      _ < S.w d (2 * a 1 ^ 8) / norm_le_lem (S.w d) a ^ 8 := div_lt_div_of_pos_right h_eq_hyp_8490 hA
      _ = S.w d 2 * (S.w d (a 1) / norm_le_lem (S.w d) a) ^ 8 := by
        rw [map_mul, map_pow, div_pow, mul_div_assoc]
      _ ≤ S.w d 2 * IsCoreArithmeticEqPred (S.w d) a ^ 8 := mul_le_mul_right (pow_le_pow_left₀ zero_le'
          (div_le_div_of_nonneg_right (le_max_right _ _) zero_le') 8) _
  obtain ⟨-, -, h_eq_hyp_2886, h_diff_hyp_84, h_eq_hyp_9592, h_step_hyp_10670⟩ :=
    artin_galois_eq_lem_10248 K F D (S.w d) (S.δ d) a L h_step_hyp_43548 h_exists_hyp_20 h_step_hyp_8340 h_step_hyp_30298 supp_coeff_le_of_mvpoly_poly_lem_80 (h_step_hyp_52716 d)
  have h_step_hyp_57588 : ∀ v : Valuation F Γ,
      v (MatrixLinearNs2444 D a) = v 2 * v (a 1 / a 3) ^ 4 * v (lam D a) ^ 2 := fun v => by
    rw [MatrixLinearNs2444, map_mul, map_mul, map_pow, map_pow]
  have hG : ∀ c e l : Γ, c * (e * (l * e)) ^ 2 = c * e ^ 4 * l ^ 2 := fun c e l => by
    simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_hyp_21364 : S.polynomial_rings_lt_lem_158 (MatrixLinearNs2444 D a) = X := by
    rw [h_step_hyp_57588, h_ne_zero_hyp_608, ← h_ne_zero_hyp_598, h1]
  have h_step_hyp_41950 : X ≤ S.w d (MatrixLinearNs2444 D a) := by
    have e : S.w d 2 * (IsCoreArithmeticEqPred (S.w d) a * tensor_liouville_eq_lem D (S.w d) a) ^ 2 = S.w d (MatrixLinearNs2444 D a) := by
      rw [h_step_hyp_57588, h_diff_hyp_84, h_eq_hyp_9592, h_eq_hyp_2886, hG]
    rw [h_step_hyp_30868, e] at hd
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' hd
  have h_lt_hyp_1664 : 0 < S.w d (MatrixLinearNs2444 D a) := h_le_hyp_15196.trans_le h_step_hyp_41950
  have h_le_hyp_11208 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 2) ^ 2 := by
    have e : S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 2 = S.polynomial_rings_lt_lem_158 (MatrixLinearNs2444 D a) := by
      rw [h_step_hyp_57588, h_ne_zero_hyp_608, h_lt_hyp_838, h_ne_zero_hyp_598, hG]
    rw [h_step_hyp_57812, e, h_step_hyp_21364]
  have hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≤ S.polynomial_rings_lt_lem_158 2 * X := by
    rw [IsCoreArithmeticLePred184, if_pos h_le_hyp_11208] at h_step_hyp_43332
    exact h_step_hyp_43332
  have hp : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 3 ^ 2) ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 a := by
    rw [polynomial_rings_eq_lem_2, h_ne_zero_hyp_894, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le'
  have core_arithmetic_prop_lem_2528 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_246 D a / 2) < X := by
    have e : core_arithmetic_eq_lem_246 D a / 2 = mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) * (a 1 / a 3) *
        (a 0 / a 1) ^ 7 / 2 := by
      rw [core_arithmetic_eq_lem_246]; field_simp; try ring
    have e2 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_246 D a / 2) = S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 3 ^ 2) *
        (S.polynomial_rings_lt_lem_158 (lam D a) * S.polynomial_rings_lt_lem_158 (a 1 / a 3)) * S.polynomial_rings_lt_lem_158 (a 1 / a 3) * S.polynomial_rings_lt_lem_158 (a 0 / a 1) ^ 7 /
        S.polynomial_rings_lt_lem_158 2 := by
      rw [e]; simp only [map_mul, map_pow, map_div₀]
    rw [e2, hA1, one_pow, mul_one, h_ne_zero_hyp_608, div_lt_iff₀ core_arithmetic_exists_lem_718]
    have h5 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 3 ^ 2) * (L * S.polynomial_rings_lt_lem_158 (a 1 / a 3)) ≤ S.polynomial_rings_lt_lem_158 2 * X := by
      rw [← h_lt_hyp_838]; exact (mul_le_mul_left hp _).trans hnn
    have core_arithmetic_eq_lem_23628 : S.polynomial_rings_lt_lem_158 (a 1 / a 3) < 1 := by rw [← h_ne_zero_hyp_598]; exact hem
    calc S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 3 ^ 2) * (L * S.polynomial_rings_lt_lem_158 (a 1 / a 3)) * S.polynomial_rings_lt_lem_158 (a 1 / a 3)
        ≤ S.polynomial_rings_lt_lem_158 2 * X * S.polynomial_rings_lt_lem_158 (a 1 / a 3) := mul_le_mul_left h5 _
      _ < S.polynomial_rings_lt_lem_158 2 * X := mul_lt_of_lt_one_right (mul_pos core_arithmetic_exists_lem_718 h_le_hyp_15196) core_arithmetic_eq_lem_23628
      _ = X * S.polynomial_rings_lt_lem_158 2 := mul_comm _ _
  have h_step_hyp_51472 : S.polynomial_rings_lt_lem_158 ((a 0 / a 1) ^ 8 - 1) = S.polynomial_rings_lt_lem_158 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = artinGaloisDef_44 a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      rw [artinGaloisDef_44]; field_simp
    rw [e, map_div₀, map_pow, ← h_ne_zero_hyp_1982, hnbc, ← h_ne_zero_hyp_598,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (artin_galois_lt_lem_26 _ a coeff_ne_zero_of_val_lem).ne')]
  have val_fld_5760 : S.polynomial_rings_lt_lem_158 ((a 0 / a 1) ^ 4 - 1) ≤ S.polynomial_rings_lt_lem_158 2 := by
    refine artin_galois_le_lem_2248 _ ((a 0 / a 1) ^ 4) (S.polynomial_rings_lt_lem_158 2) le_rfl ?_
    rw [(by ring : ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8), h_step_hyp_51472, h4, pow_two]
  have hA2 : S.polynomial_rings_lt_lem_158 ((a 0 / a 1) ^ 2 - 1) < 1 := by
    refine artin_galois_lt_lem_854 _ _ 1 h_le_hyp_11598 ?_
    rw [one_pow, (by ring : ((a 0 / a 1) ^ 2) ^ 2 = (a 0 / a 1) ^ 4)]
    exact lt_of_le_of_lt val_fld_5760 h_le_hyp_11598
  have h_measurable_hyp_14 : S.polynomial_rings_lt_lem_158 (a 0 / a 1 - 1) < 1 :=
    artin_galois_lt_lem_854 _ _ 1 h_le_hyp_11598 (by rw [one_pow]; exact hA2)
  have combinatoricsGraphDef_90 : S.w d (a 0 / a 1 - 1) < 1 := by
    have := hT _ _ (by rwa [map_one] : S.polynomial_rings_lt_lem_158 (a 0 / a 1 - 1) < S.polynomial_rings_lt_lem_158 1)
    rwa [map_one] at this
  have hR := (core_arithmetic_eq_lem_21646 K F (S.w d) (S.δ d) h_step_hyp_43548 (S.ap d)).2
  have h_diff_hyp_104 := artin_galois_prop_lem_586 K F D (S.w d) (S.δ d) a h_step_hyp_43548 (S.ap d) hR h_exists_hyp_20 combinatoricsGraphDef_90
  set E := coreArithmeticDef_576 D (S.δ d) a - (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
    (4 * symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1) with h_step_hyp_46612
  have h_step_hyp_4904 : S.polynomial_rings_lt_lem_158 E < X := by
    have hm : ∀ m : F, S.polynomial_rings_lt_lem_158 m < S.polynomial_rings_lt_lem_158 2 →
        S.w d E ≤ S.w d ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.w d m → S.polynomial_rings_lt_lem_158 E < X := by
      intro m hm hle
      rw [← map_mul] at hle
      have h7 := artin_galois_le_lem_2326 K F D S d _ _ hle
      rw [map_mul] at h7
      refine h7.trans_lt ?_
      have hq : 0 < S.polynomial_rings_lt_lem_158 ((a 1 / a 3) ^ 4 * lam D a ^ 2) :=
        hpos _ _ (mul_ne_zero (pow_ne_zero _ (div_ne_zero polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864)) (pow_ne_zero _ val_fld_4140))
      calc S.polynomial_rings_lt_lem_158 ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.polynomial_rings_lt_lem_158 m
          < S.polynomial_rings_lt_lem_158 ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.polynomial_rings_lt_lem_158 2 := mul_lt_mul_of_pos_left hm hq
        _ = X := by rw [← h_step_hyp_21364, h_step_hyp_57588, map_mul, map_pow, map_pow]; ac_rfl
    rcases max_choice (S.w d (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1))) with hc | hc <;> rw [hc] at h_diff_hyp_104
    · exact hm _ (by rw [map_mul]; exact mul_lt_of_lt_one_right core_arithmetic_exists_lem_718 hA2) h_diff_hyp_104
    · rcases max_choice (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1)) with hc' | hc' <;>
        rw [hc'] at h_diff_hyp_104
      · exact hm _ (h42 _ h_le_hyp_11598) h_diff_hyp_104
      · exact hm _ (by rw [h_step_hyp_51472]; exact h42 _ h_le_hyp_11598) h_diff_hyp_104
  have h_eq_hyp_6942 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    rw [Derivation.leibniz_div]
    simp only [lam, mvpoly_poly_coeff_ne_zero_lem, smul_eq_mul]
    field_simp
    try ring
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -(mvpoly_poly_coeff_ne_zero_lem D a 0 1 / (a 0 * a 1)) := by
    rw [Derivation.leibniz_div]
    simp only [mvpoly_poly_coeff_ne_zero_lem, smul_eq_mul]
    field_simp
    try ring
  have h_eq_hyp_2980 := h_step_hyp_8012
  rw [CombinatoricsGraphNs72, if_pos hem] at h_eq_hyp_2980
  have hpn : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 3 ^ 2) <
      S.polynomial_rings_lt_lem_158 (lam D a) * S.polynomial_rings_lt_lem_158 (a 1 / a 3 * (a 1 / a 3)) := by
    have e1 : suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 3 ^ 2) := by
      rw [suppCoeffSumDef_2, h_ne_zero_hyp_894, map_div₀, map_pow]
    have e2 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (lam D a) * S.polynomial_rings_lt_lem_158 (a 1 / a 3 * (a 1 / a 3)) := by
      rw [h_lt_hyp_838, h_ne_zero_hyp_598, ← h_ne_zero_hyp_608, map_mul]; ac_rfl
    rw [← e1, ← e2]; exact h_eq_hyp_2980.1
  have h_step_hyp_60004 : S.polynomial_rings_lt_lem_158 (D (a 0 / a 1) / (a 0 / a 1)) < L := by
    have e : D (a 0 / a 1) / (a 0 / a 1) =
        -(mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 3 ^ 2 / (a 1 / a 3 * (a 1 / a 3)) / (a 0 / a 1)) := by
      rw [hDA]; field_simp; try ring
    have h_step_hyp_11700 : 0 < S.polynomial_rings_lt_lem_158 (a 1 / a 3 * (a 1 / a 3)) :=
      hpos _ _ (mul_ne_zero (div_ne_zero polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864) (div_ne_zero polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864))
    rw [e, Valuation.map_neg, map_div₀, hA1, div_one, map_div₀, div_lt_iff₀ h_step_hyp_11700, ← h_ne_zero_hyp_608]
    exact hpn
  obtain ⟨-, -, -, -, val_fld_918⟩ := artin_galois_iff_lem_404 K F D S
  have hsym := val_fld_918 d (a 0 / a 1) (a 1 / a 3) (div_ne_zero ha0 polynomial_rings_lt_lem_106) (div_ne_zero polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864)
  rw [h_eq_hyp_6942, h_ne_zero_hyp_608] at hsym
  have h_step_hyp_37800 : S.polynomial_rings_lt_lem_158 (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
      symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) ≤ S.polynomial_rings_lt_lem_158 2 * L :=
    hsym.trans (mul_le_mul_right (max_le h_step_hyp_60004.le le_rfl) _)
  have huv : S.polynomial_rings_lt_lem_158 (polynomial_rings_exists_lem_10 D S.δ0 a - polynomial_rings_exists_lem_10 D (S.δ d) a) < 1 := by
    have e : polynomial_rings_exists_lem_10 D S.δ0 a - polynomial_rings_exists_lem_10 D (S.δ d) a = 2 * (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
        symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) / lam D a * (-1) := by
      simp only [polynomial_rings_exists_lem_10]; ring
    rw [e]
    simp only [map_mul, map_div₀, Valuation.map_neg, map_one, mul_one]
    rw [h_ne_zero_hyp_608, div_lt_one₀ hLp]
    calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
          symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) ≤ S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 2 * L) :=
          mul_le_mul_right h_step_hyp_37800 _
      _ < L := by
        rw [← mul_assoc]
        exact mul_lt_of_lt_one_left hLp (by rw [← h4]; exact (h42 _ h_le_hyp_11598).trans h_le_hyp_11598)
  have hα : S.polynomial_rings_lt_lem_158 (((a 0 / a 1) ^ 4 - 1) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ core_arithmetic_exists_lem_718]; exact val_fld_5760
  have h_sum_hyp_8 := artin_galois_lt_lem_570 S.polynomial_rings_lt_lem_158 X (MatrixLinearNs2444 D a) (coreArithmeticDef_576 D (S.δ d) a) (polynomial_rings_exists_lem_10 D S.δ0 a) (polynomial_rings_exists_lem_10 D (S.δ d) a)
    (((a 0 / a 1) ^ 4 - 1) / 2) (a 0 / a 1) E h_step_hyp_21364 val_fld_4070 h_step_hyp_61424 hA1
    (by rw [h_step_hyp_51472]; exact (h42 _ h_le_hyp_11598).trans h_le_hyp_11598) h_le_hyp_11598 hα
    (by rw [h_step_hyp_46612]; simp only [MatrixLinearNs2444, polynomial_rings_exists_lem_10]; ring) h_step_hyp_4904 huv
  have h_step_hyp_21390 : card_iff_lem_12 D a = lam D a ^ 2 * (artinGaloisDef_44 a / a 3 ^ 8) / (2 * (a 1 / a 3) ^ 4) := by
    simp only [card_iff_lem_12]; field_simp; try ring
  have deriv_sum_eq_of_diff_lem_2 : S.w d (card_iff_lem_12 D a) ≤ X := by
    have hp2 : coreArithmeticDef D (S.w d) a ≤ X ^ 2 := by
      rw [← h_step_hyp_30868, IsCoreArithmeticLtPred20]; exact le_max_of_le_left (le_max_right _ _)
    rw [coreArithmeticDef, h_eq_hyp_9592, h_step_hyp_10670, h_eq_hyp_2886, ← h_diff_hyp_84] at hp2
    rcases max_choice (S.w d (artinGaloisDef_44 a / a 3 ^ 8)) (S.w d 4 * S.w d (a 1 / a 3) ^ 8) with hc | hc <;>
      rw [hc] at hp2
    · have e1 : (S.w d (lam D a) * S.w d (a 1 / a 3)) ^ 4 * S.w d (artinGaloisDef_44 a / a 3 ^ 8) ^ 2 /
          (S.w d (a 1 / a 3) ^ 4 * S.w d (artinGaloisDef_44 a / a 3 ^ 8)) = S.w d ((lam D a * (a 1 / a 3)) ^ 4 *
          (artinGaloisDef_44 a / a 3 ^ 8) ^ 2 / ((a 1 / a 3) ^ 4 * (artinGaloisDef_44 a / a 3 ^ 8))) := by
        simp only [map_mul, map_pow, map_div₀]
      have e2 : (lam D a * (a 1 / a 3)) ^ 4 * (artinGaloisDef_44 a / a 3 ^ 8) ^ 2 /
          ((a 1 / a 3) ^ 4 * (artinGaloisDef_44 a / a 3 ^ 8)) = card_iff_lem_12 D a * MatrixLinearNs2444 D a := by
        rw [h_step_hyp_21390, MatrixLinearNs2444]; field_simp; try ring
      rw [e1, e2, map_mul, pow_two] at hp2
      exact le_of_mul_le_mul_right (hp2.trans (mul_le_mul_right h_step_hyp_41950 X)) h_lt_hyp_1664
    · have e1 : (S.w d (lam D a) * S.w d (a 1 / a 3)) ^ 4 * S.w d (artinGaloisDef_44 a / a 3 ^ 8) ^ 2 /
          (S.w d (a 1 / a 3) ^ 4 * (S.w d 4 * S.w d (a 1 / a 3) ^ 8)) = S.w d ((lam D a *
          (a 1 / a 3)) ^ 4 * (artinGaloisDef_44 a / a 3 ^ 8) ^ 2 / ((a 1 / a 3) ^ 4 * (4 * (a 1 / a 3) ^ 8))) := by
        simp only [map_mul, map_pow, map_div₀]
      have e2 : (lam D a * (a 1 / a 3)) ^ 4 * (artinGaloisDef_44 a / a 3 ^ 8) ^ 2 /
          ((a 1 / a 3) ^ 4 * (4 * (a 1 / a 3) ^ 8)) = card_iff_lem_12 D a ^ 2 := by
        rw [h_step_hyp_21390]; field_simp; try ring
      rw [e1, e2, map_pow] at hp2
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' hp2
  have hNN : S.w d (coreArithmeticDef_576 D (S.δ d) a ^ 2 / MatrixLinearNs2444 D a) ≤ X := by
    rw [map_div₀, map_pow, h_step_hyp_13406, div_le_iff₀ h_lt_hyp_1664, pow_two]
    exact mul_le_mul_right h_step_hyp_41950 X
  have hQ : Q D S.δ0 a = (MatrixLinearNs2444 D a * (polynomial_rings_exists_lem_10 D S.δ0 a ^ 2 + polynomial_rings_exists_lem_10 D S.δ0 a) -
      MatrixLinearNs2444 D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) -
      coreArithmeticDef_576 D (S.δ d) a ^ 2 / MatrixLinearNs2444 D a - coreArithmeticDef_576 D (S.δ d) a) + card_iff_lem_12 D a +
      coreArithmeticDef_576 D (S.δ d) a ^ 2 / MatrixLinearNs2444 D a + coreArithmeticDef_576 D (S.δ d) a + core_arithmetic_eq_lem_246 D a / 2 := by
    have e : card_iff_lem_12 D a = MatrixLinearNs2444 D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) := by
      simp only [card_iff_lem_12, MatrixLinearNs2444, artinGaloisDef_44]; field_simp; try ring
    rw [e, Q]; ring
  rw [hQ]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (h_le_hyp_286 _ h_sum_hyp_8).le deriv_sum_eq_of_diff_lem_2) hNN) h_step_hyp_13406.le) (h_le_hyp_286 _ core_arithmetic_prop_lem_2528).le

theorem artin_galois_lt_lem_62 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (t : F)
    (ht : w t ≤ 1) (hq : w (t ^ 2 + 2 * t) < 1) : w t < 1 := by
  by_contra h
  have h1 : w t = 1 := le_antisymm ht (not_lt.1 h)
  have hlt : w (2 * t) < w (t ^ 2) := by
    rw [map_mul, map_pow, h1, one_pow, mul_one]; exact h2
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, h1, one_pow] at hq
  exact lt_irrefl _ hq

theorem artin_galois_le_lem_524 {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (hq : w (t ^ 2 + 2 * t) ≤ w 4) : w t ≤ w 2 := by
  by_contra h
  rw [not_le] at h
  have h0 : 0 < w t := lt_of_le_of_lt zero_le h
  have hlt : w (2 * t) < w (t ^ 2) := by
    rw [map_mul, map_pow, sq]; exact mul_lt_mul_of_pos_right h h0
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow,
    show (4 : F) = 2 ^ 2 by norm_num, map_pow] at hq
  exact absurd hq (not_le.2 (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem artin_galois_le_lem_3324 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (h_dvd_hyp_98 : w (A ^ 8 - 1) ≤ w 4) :
    w (A ^ 4 - 1) ≤ w 2 ∧ w (A ^ 2 - 1) < 1 ∧ w (A - 1) < 1 := by
  have h4 : w (A ^ 4 - 1) ≤ w 2 :=
    artin_galois_le_lem_524 w _ (by rw [show (A ^ 4 - 1) ^ 2 + 2 * (A ^ 4 - 1) = A ^ 8 - 1 by ring]; exact h_dvd_hyp_98)
  have hle : ∀ B : F, w B = 1 → w (B - 1) ≤ 1 := fun B hB =>
    (Valuation.map_sub _ _ _).trans (by rw [hB, map_one, max_self])
  have hA2 : w (A ^ 2 - 1) < 1 := artin_galois_lt_lem_62 w h2 _ (hle _ (by rw [map_pow, hA, one_pow]))
    (by rw [show (A ^ 2 - 1) ^ 2 + 2 * (A ^ 2 - 1) = A ^ 4 - 1 by ring]
        exact lt_of_le_of_lt h4 h2)
  exact ⟨h4, hA2, artin_galois_lt_lem_62 w h2 _ (hle _ hA)
    (by rw [show (A - 1) ^ 2 + 2 * (A - 1) = A ^ 2 - 1 by ring]; exact hA2)⟩

theorem artin_galois_eq_lem_6742 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hb : artinGaloisDef_44 a ≠ 0) :
    D (artinGaloisDef_44 a / a 3 ^ 8) / (artinGaloisDef_44 a / a 3 ^ 8) = 8 * lam D a -
      8 * (a 0 / a 1) ^ 8 * (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / (a 0 * a 1)) / ((a 0 / a 1) ^ 8 - 1) := by
  have hb' : a 0 ^ 8 - a 1 ^ 8 ≠ 0 := hb
  have hA : (a 0 / a 1) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 1 ^ 8 := by field_simp
  rw [hA, Derivation.leibniz_div]
  simp only [artinGaloisDef_44, lam, mvpoly_poly_coeff_ne_zero_lem, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem artin_galois_eq_lem_7814 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    card_iff_lem_12 D a = MatrixLinearNs2444 D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) := by
  unfold card_iff_lem_12 MatrixLinearNs2444 artinGaloisDef_44; field_simp; ring

theorem artin_galois_eq_lem_2682 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_exists_hyp_20 : CoreArithmeticOneNs D a) (matrix_linear_exists_of_mvpoly_poly_lem_80 : Flat S a X) (hst : IsArtinGaloisExistsPred454 S a L) (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a < 1)
    (core_arithmetic_le_lem_1142 : ¬ MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 a) (hn : MatrixLinearExpansionNs (S.w d0) a) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h1 : X = S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ^ 4 * L ^ 2) :
    ∃ c c' : K, S.polynomial_rings_lt_lem_158 (algebraMap K F c) = X ∧
      S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D a * MatrixLinearNs2444 D a - algebraMap K F c' * MatrixLinearNs2444 D a + algebraMap K F c ^ 2) < X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, matrix_linear_le_lem_662, hnb, h_integral_hyp_2, hz2, h_le_hyp_13008, hN⟩ :=
    artin_galois_le_lem_1888 K F D S a X L d0 h_exists_hyp_20 matrix_linear_exists_of_mvpoly_poly_lem_80 hst hem core_arithmetic_le_lem_1142 hn
  obtain ⟨-, -, val_fld_2980, val_fld_5760, val_fld_918⟩ := artin_galois_iff_lem_404 K F D S
  have h_step_hyp_61424 : X ≠ 0 := matrix_linear_exists_of_mvpoly_poly_lem_80.1
  have h_step_hyp_41926 : IsPolynomialRingsIffPred48 X = 0 := matrix_linear_exists_of_mvpoly_poly_lem_80.2.1
  have h_norm_lt_hyp_42 : (0 : Γ) < X := zero_lt_iff.2 h_step_hyp_61424
  have ha := h_exists_hyp_20.ne
  have ha0 := ha 0
  have polynomial_rings_lt_lem_106 := ha 1
  have polynomial_rings_eq_lem_5864 := ha 3
  have hw0 : ∀ {g : F}, g ≠ 0 → S.polynomial_rings_lt_lem_158 g ≠ 0 := fun hg => (Valuation.ne_zero_iff _).2 hg
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := S.small
  have h_le_hyp_11598 : (0 : Γ) < S.polynomial_rings_lt_lem_158 2 := zero_lt_iff.2 (hw0 two_ne_zero)
  have h4 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 := by rw [← map_mul]; norm_num
  have h42 : S.polynomial_rings_lt_lem_158 4 < S.polynomial_rings_lt_lem_158 2 := by rw [h4]; exact mul_lt_of_lt_one_left h_le_hyp_11598 h2
  have h_le_hyp_6364 : S.polynomial_rings_lt_lem_158 4 < 1 := h42.trans h2
  have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 8 ≤ 1 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_one' h2.le h_le_hyp_6364.le
  have h_le_hyp_10054 : S.polynomial_rings_lt_lem_158 (a 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a :=
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ 0)
  have h_val_hyp_138 : S.polynomial_rings_lt_lem_158 (a 1) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a :=
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ 1)
  have h_ne_zero_hyp_894 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := fun h => hw0 (ha 0) (le_antisymm (h ▸ h_le_hyp_10054) zero_le)
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    unfold IsCoreArithmeticEqPred
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hw0 (ha 0)))
      (le_max_left _ _))) h_ne_zero_hyp_894
  have h_lt_hyp_2200 : absDef S.polynomial_rings_lt_lem_158 a < S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ^ 8 := by
    rw [hnb]; exact mul_lt_mul_of_pos_right h42 (pow_pos (zero_lt_iff.2 h_ne_zero_hyp_598) 8)
  obtain ⟨-, h2n, h_step_hyp_31410, val_fld_4140, -⟩ := artin_galois_le_lem_230 K F D S.polynomial_rings_lt_lem_158 S.δ0 a h2 h_exists_hyp_20 hem h_integral_hyp_2 h_lt_hyp_2200
  have h_step_hyp_54680 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a 1 / a 3) := by
    unfold IsCoreArithmeticEqPred; rw [matrix_linear_le_lem_662, max_self, ← h_step_hyp_31410, map_div₀]
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4 IsCoreArithmeticEqPred; rw [h2n, h_step_hyp_31410, max_self, min_eq_left (max_le h_le_hyp_10054 h_val_hyp_138)]
  have h_le_hyp_11608 : lam D a ≠ 0 :=
    div_ne_zero (h_exists_hyp_20.core_arithmetic_exists_lem_1016 3 1 (by decide)) (mul_ne_zero (ha 1) (ha 3))
  have h_ne_zero_hyp_608 : S.polynomial_rings_lt_lem_158 (lam D a) ≠ 0 := hw0 h_le_hyp_11608
  have hL : L = S.polynomial_rings_lt_lem_158 (lam D a) := by
    have := hst.1; unfold sumDef_20 at this
    rw [mvpoly_poly_supp_mem_lem_114, ← val_fld_4140, mul_div_cancel_right₀ _ h_ne_zero_hyp_598] at this; exact this.symm
  have h_step_hyp_14158 : X = S.polynomial_rings_lt_lem_158 (MatrixLinearNs2444 D a) := by
    rw [h1, h_step_hyp_54680, hL]; unfold MatrixLinearNs2444; simp only [map_mul, map_pow]
  have prop_fld_1538 : S.polynomial_rings_lt_lem_158 (a 1 / a 3) ≠ 0 := hw0 (div_ne_zero (ha 1) (ha 3))
  have hM1 : S.polynomial_rings_lt_lem_158 (a 1 / a 3) < 1 := h_step_hyp_54680 ▸ hem
  have h_le_hyp_11208 : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 a = polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    have hc : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 2) ^ 2 := by
      rw [hz2, ← val_fld_4140, h_step_hyp_54680, h_step_hyp_14158]
      apply le_of_eq
      congr 1
      rw [show MatrixLinearNs2444 D a = 2 * (a 1 / a 3 * (lam D a * (a 1 / a 3))) ^ 2 by unfold MatrixLinearNs2444; ring]
      simp only [map_mul, map_pow]
    simp only [IsCoreArithmeticLePred184, hc, ↓reduceIte]
  have hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≤ S.polynomial_rings_lt_lem_158 2 * X := h_le_hyp_11208 ▸ h_le_hyp_13008
  have h_step_hyp_11418 : S.polynomial_rings_lt_lem_158 (a 0 / a 3) = S.polynomial_rings_lt_lem_158 (a 1 / a 3) := by rw [map_div₀, map_div₀, matrix_linear_le_lem_662]
  have hq : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / (a 0 * a 1)) ≤ S.polynomial_rings_lt_lem_158 (4 * (a 1 / a 3) * lam D a) := by
    have hpn : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1) / norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 a := by
      unfold polynomial_rings_eq_lem_2; exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le
    have h := (mul_le_mul_of_nonneg_right hpn zero_le).trans hnn
    have e1 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1) / norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a =
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / (a 0 * a 1)) * S.polynomial_rings_lt_lem_158 (a 1 / a 3 * ((a 1 / a 3) ^ 2 * lam D a)) := by
      have abelianHeightsDef_260 := hw0 (ha 1)
      have complexAnalyticDef_128 := hw0 (ha 3)
      rw [← h_step_hyp_31410, ← val_fld_4140, h_step_hyp_54680]
      simp only [map_mul, map_div₀, map_pow, matrix_linear_le_lem_662]
      field_simp
    have e2 : S.polynomial_rings_lt_lem_158 2 * X =
        S.polynomial_rings_lt_lem_158 (4 * (a 1 / a 3) * lam D a) * S.polynomial_rings_lt_lem_158 (a 1 / a 3 * ((a 1 / a 3) ^ 2 * lam D a)) := by
      rw [h_step_hyp_14158, ← map_mul, ← map_mul]
      exact congrArg S.polynomial_rings_lt_lem_158 (by unfold MatrixLinearNs2444; ring)
    rw [e1, e2] at h
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (hw0 (mul_ne_zero
      (div_ne_zero (ha 1) (ha 3)) (mul_ne_zero (pow_ne_zero 2 (div_ne_zero (ha 1) (ha 3)))
      h_le_hyp_11608))))).1 h
  have hA1 : S.polynomial_rings_lt_lem_158 (a 0 / a 1) = 1 := by rw [map_div₀, matrix_linear_le_lem_662, div_self (hw0 (ha 1))]
  have h_step_hyp_51472 : S.polynomial_rings_lt_lem_158 ((a 0 / a 1) ^ 8 - 1) = S.polynomial_rings_lt_lem_158 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = artinGaloisDef_44 a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      unfold artinGaloisDef_44; field_simp
    have h_step_hyp_43540 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 a / a 3 ^ 8) = S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 (a 1 / a 3) ^ 8 := by
      rw [← h_step_hyp_54680, ← hnb]; unfold absDef; rw [← h_step_hyp_31410, map_div₀, map_pow]
    rw [e, map_div₀, h_step_hyp_43540, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero 8 prop_fld_1538)]
  obtain ⟨h_lt_hyp_562, h_dvd_hyp_158, h_le_hyp_8264⟩ := artin_galois_le_lem_3324 S.polynomial_rings_lt_lem_158 h2 (a 0 / a 1) hA1 h_step_hyp_51472.le
  have h_ne_zero_hyp_668 : (0 : Γ) < S.polynomial_rings_lt_lem_158 4 := zero_lt_iff.2 (hw0 (by norm_num : (4 : F) ≠ 0))
  have h_eq_hyp_5340 : (0 : Γ) < S.polynomial_rings_lt_lem_158 ((a 1 / a 3) ^ 4 * lam D a ^ 2) :=
    zero_lt_iff.2 (hw0 (mul_ne_zero (pow_ne_zero 4 (div_ne_zero polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864)) (pow_ne_zero 2 h_le_hyp_11608)))
  have h_step_hyp_34242 : S.polynomial_rings_lt_lem_158 (MatrixLinearNs2444 D a) = X := h_step_hyp_14158.symm
  have h_step_hyp_21422 : S.polynomial_rings_lt_lem_158 (MatrixLinearNs2444 D a) = S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
    rw [← map_mul]; exact congrArg S.polynomial_rings_lt_lem_158 (by unfold MatrixLinearNs2444; ring)
  have hE := artin_galois_prop_lem_586 K F D S.polynomial_rings_lt_lem_158 S.δ0 a h2 S.matrix_linear_eq_lem_1908 (core_arithmetic_eq_lem_21646 K F S.polynomial_rings_lt_lem_158 S.δ0 h2 S.matrix_linear_eq_lem_1908).2 h_exists_hyp_20 h_le_hyp_8264
  obtain ⟨R, h_eq_hyp_7114⟩ : ∃ R : F, R = (a 1 / a 3) ^ 4 * lam D a ^ 2 *
      ((a 0 / a 1) ^ 8 * (4 * symbol D S.δ0 (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) := ⟨_, rfl⟩
  rw [← h_eq_hyp_7114] at hE
  have h_le_hyp_11796 : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 a - R) < X := by
    refine hE.trans_lt ?_
    rw [h_step_hyp_14158, h_step_hyp_21422, mul_comm (S.polynomial_rings_lt_lem_158 2)]
    refine mul_lt_mul_of_pos_left (max_lt ?_ (max_lt h42 (h_step_hyp_51472 ▸ h42))) h_eq_hyp_5340
    rw [map_mul]; exact mul_lt_of_lt_one_right h_le_hyp_11598 h_dvd_hyp_158
  have h_step_hyp_4348 : R = MatrixLinearNs2444 D a * ((a 0 / a 1) ^ 8 * polynomial_rings_exists_lem_10 D S.δ0 a + ((a 0 / a 1) ^ 4 - 1) / 2) := by
    rw [h_eq_hyp_7114]; unfold MatrixLinearNs2444 polynomial_rings_exists_lem_10; field_simp; ring
  have hbe : artinGaloisDef_44 a ≠ 0 := fun h => h_exists_hyp_20.off.1 (sub_eq_zero.1 h)
  have hg0 : artinGaloisDef_44 a / a 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero 8 polynomial_rings_eq_lem_5864)
  have infPlaceFinPlaceDiscrDef : a 1 / a 3 ≠ 0 := div_ne_zero polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864
  have h_step_hyp_36492 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    unfold lam mvpoly_poly_coeff_ne_zero_lem; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hq4 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / (a 0 * a 1)) ≤ S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 (lam D a) := by
    refine hq.trans ?_
    rw [map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le hM1.le) zero_le
  have hlg : S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_44 a / a 3 ^ 8) / (artinGaloisDef_44 a / a 3 ^ 8)) ≤ S.polynomial_rings_lt_lem_158 (lam D a) := by
    rw [artin_galois_eq_lem_6742 D a polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864 hbe]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left zero_le h_dvd_hyp_98
    · rw [map_div₀, h_step_hyp_51472, div_le_iff₀ h_ne_zero_hyp_668, map_mul, map_mul, map_pow, hA1, one_pow, mul_one]
      calc S.polynomial_rings_lt_lem_158 8 * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / (a 0 * a 1)) ≤ 1 * (S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 (lam D a)) :=
            mul_le_mul' h_dvd_hyp_98 hq4
        _ = S.polynomial_rings_lt_lem_158 (lam D a) * S.polynomial_rings_lt_lem_158 4 := by rw [one_mul, mul_comm]
  have h_tot_deg_le_hyp_6 : ∀ d, S.w d (coreArithmeticDef_576 D S.δ0 a) ≤ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 a) := by
    intro d
    obtain ⟨-, -, -, -, -, h_tot_deg_le_hyp_6⟩ := hdir d
    have e : coreArithmeticDef_576 D S.δ0 a - coreArithmeticDef_576 D (S.δ d) a = artinGaloisDef_44 a * lam D a / (a 1 ^ 4 * a 3 ^ 4) *
        ((symbol D S.δ0 (artinGaloisDef_44 a / a 3 ^ 8) (a 1 / a 3) -
          symbol D (S.δ d) (artinGaloisDef_44 a / a 3 ^ 8) (a 1 / a 3)) / 2) := by
      unfold coreArithmeticDef_576; ring
    have hs : S.polynomial_rings_lt_lem_158 ((symbol D S.δ0 (artinGaloisDef_44 a / a 3 ^ 8) (a 1 / a 3) -
        symbol D (S.δ d) (artinGaloisDef_44 a / a 3 ^ 8) (a 1 / a 3)) / 2) ≤ S.polynomial_rings_lt_lem_158 (lam D a) := by
      rw [map_div₀, div_le_iff₀ h_le_hyp_11598, Valuation.map_sub_swap, mul_comm]
      exact (val_fld_918 d _ _ hg0 infPlaceFinPlaceDiscrDef).trans (mul_le_mul_of_nonneg_left
        (max_le hlg (le_of_eq (congrArg S.polynomial_rings_lt_lem_158 h_step_hyp_36492))) zero_le)
    have polynomialRingsDef_244 : artinGaloisDef_44 a * lam D a / (a 1 ^ 4 * a 3 ^ 4) * lam D a =
        ((a 0 / a 1) ^ 8 - 1) * ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
      unfold artinGaloisDef_44; field_simp
    have hdiff : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 a - coreArithmeticDef_576 D (S.δ d) a) < X := by
      rw [e, map_mul]
      calc _ ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 a * lam D a / (a 1 ^ 4 * a 3 ^ 4)) * S.polynomial_rings_lt_lem_158 (lam D a) :=
            mul_le_mul_of_nonneg_left hs zero_le
        _ = S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
            rw [← map_mul, polynomialRingsDef_244, map_mul, h_step_hyp_51472]
        _ < S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 ((a 1 / a 3) ^ 4 * lam D a ^ 2) := mul_lt_mul_of_pos_right h42 h_eq_hyp_5340
        _ = X := by rw [h_step_hyp_14158, h_step_hyp_21422]
    have h' := (val_fld_2980 d _ X h_step_hyp_41926).1 hdiff
    rw [hN, ← sub_add_cancel (coreArithmeticDef_576 D S.δ0 a) (coreArithmeticDef_576 D (S.δ d) a)]
    exact Valuation.map_add_le _ h'.le h_tot_deg_le_hyp_6.le
  have val_fld_4070 : coreArithmeticDef_576 D S.δ0 a ≠ 0 := fun h => h_step_hyp_61424 (by rw [← hN, h, map_zero])
  obtain ⟨k, hk, h_le_hyp_9864⟩ := val_fld_5760 _ val_fld_4070 h_tot_deg_le_hyp_6
  rw [hN] at hk h_le_hyp_9864
  have h_step_hyp_19510 : ∀ d, S.w d (Q D S.δ0 a) ≤ X := fun d => by
    by_cases hd : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) a ≤
        (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) a * tensor_liouville_eq_lem D (S.w d) a) ^ 2) ^ 2
    · exact artin_galois_prop_lem_818 K F D S a X L d0 h_exists_hyp_20 matrix_linear_exists_of_mvpoly_poly_lem_80 hst hem core_arithmetic_le_lem_1142 hn core_arithmetic_eq_lem_21646 h1 d hd
    · exact artin_galois_prop_lem_498 K F D S a X L d0 h_exists_hyp_20 matrix_linear_exists_of_mvpoly_poly_lem_80 hst hem core_arithmetic_le_lem_1142 hn core_arithmetic_eq_lem_21646 h1 d hd
  obtain ⟨matrix_linear_prop_of_prime_lem_26, h_le_hyp_2628⟩ : ∃ matrix_linear_prop_of_prime_lem_26 : K, S.polynomial_rings_lt_lem_158 (Q D S.δ0 a - algebraMap K F matrix_linear_prop_of_prime_lem_26) < X := by
    rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 (Q D S.δ0 a)) X with hlt | heq | hgt
    · exact ⟨0, by rwa [map_zero, sub_zero]⟩
    · have h_ne_zero_hyp_604 : Q D S.δ0 a ≠ 0 := fun h => h_step_hyp_61424 (by rw [← heq, h, map_zero])
      obtain ⟨c, -, hc⟩ := val_fld_5760 _ h_ne_zero_hyp_604 (fun d => (h_step_hyp_19510 d).trans heq.ge)
      exact ⟨c, hc.trans_eq heq⟩
    · exact absurd (h_step_hyp_19510 d0) (not_le.2 ((val_fld_2980 d0 _ X h_step_hyp_41926).2 hgt))
  refine ⟨k, k - matrix_linear_prop_of_prime_lem_26, hk, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : F, u = ((a 0 / a 1) ^ 4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : F, b = polynomial_rings_exists_lem_10 D S.δ0 a := ⟨_, rfl⟩
  have hu1 : S.polynomial_rings_lt_lem_158 u ≤ 1 := by rw [hu, map_div₀, div_le_one₀ h_le_hyp_11598]; exact h_lt_hyp_562
  have hR : S.polynomial_rings_lt_lem_158 R ≤ X := by
    rw [show R = coreArithmeticDef_576 D S.δ0 a - (coreArithmeticDef_576 D S.δ0 a - R) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hN.le h_le_hyp_11796.le)
  have h_ne_zero_hyp_1758 : S.polynomial_rings_lt_lem_158 (MatrixLinearNs2444 D a * b) ≤ X := by
    have e : MatrixLinearNs2444 D a * b * (a 0 / a 1) ^ 8 = R - MatrixLinearNs2444 D a * u := by rw [h_step_hyp_4348, hu, hb]; ring
    have h := congrArg S.polynomial_rings_lt_lem_158 e
    rw [map_mul (S.polynomial_rings_lt_lem_158) (MatrixLinearNs2444 D a * b), map_pow, hA1, one_pow, mul_one] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans (max_le hR ?_)
    rw [map_mul, h_step_hyp_34242]; exact mul_le_of_le_one_right zero_le hu1
  have h_step_hyp_18884 : S.polynomial_rings_lt_lem_158 (R - MatrixLinearNs2444 D a * (b + u)) < X := by
    rw [show R - MatrixLinearNs2444 D a * (b + u) = MatrixLinearNs2444 D a * b * ((a 0 / a 1) ^ 8 - 1) by rw [h_step_hyp_4348, hu, hb]; ring,
      map_mul, h_step_hyp_51472]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_ne_zero_hyp_1758 zero_le) (mul_lt_of_lt_one_right h_norm_lt_hyp_42 h_le_hyp_6364)
  have h_step_hyp_15586 : S.polynomial_rings_lt_lem_158 (MatrixLinearNs2444 D a * (b + u) - algebraMap K F k) < X := by
    rw [show MatrixLinearNs2444 D a * (b + u) - algebraMap K F k = (coreArithmeticDef_576 D S.δ0 a - algebraMap K F k) -
      (coreArithmeticDef_576 D S.δ0 a - R) - (R - MatrixLinearNs2444 D a * (b + u)) by ring]
    exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ h_le_hyp_9864 h_le_hyp_11796) h_step_hyp_18884
  have h_step_hyp_56146 : S.polynomial_rings_lt_lem_158 (MatrixLinearNs2444 D a * (b + u) + algebraMap K F k) ≤ X := by
    rw [show MatrixLinearNs2444 D a * (b + u) + algebraMap K F k =
      (MatrixLinearNs2444 D a * (b + u) - algebraMap K F k) + 2 * algebraMap K F k by ring]
    refine Valuation.map_add_le _ h_step_hyp_15586.le ?_
    rw [map_mul, hk]; exact mul_le_of_le_one_left zero_le h2.le
  have core_arithmetic_prop_lem_2528 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_246 D a / 2) < X := by
    have matrix_linear_eq_lem_9940 : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_246 D a) ≤ S.polynomial_rings_lt_lem_158 (2 * MatrixLinearNs2444 D a) * S.polynomial_rings_lt_lem_158 (a 1 / a 3) := by
      have e : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_246 D a) = S.polynomial_rings_lt_lem_158 (lam D a) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / (a 0 * a 1)) *
          S.polynomial_rings_lt_lem_158 ((a 1 / a 3) ^ 4) := by
        unfold core_arithmetic_eq_lem_246; rw [map_mul, map_mul, map_mul, map_pow (S.polynomial_rings_lt_lem_158) (a 0 / a 1), hA1, one_pow,
          mul_one]
      have e' : S.polynomial_rings_lt_lem_158 (2 * MatrixLinearNs2444 D a) * S.polynomial_rings_lt_lem_158 (a 1 / a 3) = S.polynomial_rings_lt_lem_158 (lam D a) *
          S.polynomial_rings_lt_lem_158 (4 * (a 1 / a 3) * lam D a) * S.polynomial_rings_lt_lem_158 ((a 1 / a 3) ^ 4) := by
        rw [← map_mul, ← map_mul, ← map_mul]
        exact congrArg S.polynomial_rings_lt_lem_158 (by unfold MatrixLinearNs2444; ring)
      rw [e, e']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq zero_le) zero_le
    have h : S.polynomial_rings_lt_lem_158 (core_arithmetic_eq_lem_246 D a / 2) * S.polynomial_rings_lt_lem_158 2 < X * S.polynomial_rings_lt_lem_158 2 := by
      rw [← map_mul, div_mul_cancel₀ _ two_ne_zero, h_step_hyp_14158, mul_comm, ← map_mul]
      exact lt_of_le_of_lt matrix_linear_eq_lem_9940 (mul_lt_of_lt_one_right
        (zero_lt_iff.2 (hw0 (mul_ne_zero two_ne_zero (fun h => h_step_hyp_61424 (by rw [h_step_hyp_14158, h, map_zero])))))
        hM1)
    exact (mul_lt_mul_iff_of_pos_right h_le_hyp_11598).1 h
  have deriv_sum_eq_of_diff_lem_2 := artin_galois_eq_lem_7814 D a polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864
  rw [← hu] at deriv_sum_eq_of_diff_lem_2
  have hQ : Q D S.δ0 a = MatrixLinearNs2444 D a * (b ^ 2 + b) + core_arithmetic_eq_lem_246 D a / 2 := by rw [hb]; rfl
  rw [map_sub, show card_iff_lem_12 D a * MatrixLinearNs2444 D a - (algebraMap K F k - algebraMap K F matrix_linear_prop_of_prime_lem_26) * MatrixLinearNs2444 D a +
      algebraMap K F k ^ 2 =
      (MatrixLinearNs2444 D a * (b + u) - algebraMap K F k) * (MatrixLinearNs2444 D a * (b + u) + algebraMap K F k) +
        2 * algebraMap K F k ^ 2 + MatrixLinearNs2444 D a * (MatrixLinearNs2444 D a * (b + u) - algebraMap K F k) -
        MatrixLinearNs2444 D a * (Q D S.δ0 a - algebraMap K F matrix_linear_prop_of_prime_lem_26) + MatrixLinearNs2444 D a * (core_arithmetic_eq_lem_246 D a / 2) -
        2 * MatrixLinearNs2444 D a * (MatrixLinearNs2444 D a * b) * u by rw [deriv_sum_eq_of_diff_lem_2, hQ]; ring]
  have h_step_hyp_30444 : (0 : Γ) < X * X := mul_pos h_norm_lt_hyp_42 h_norm_lt_hyp_42
  rw [sq X]
  refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h_step_hyp_15586 h_step_hyp_56146 zero_le h_norm_lt_hyp_42
  · rw [map_mul, map_pow, hk, sq]; exact mul_lt_of_lt_one_left h_step_hyp_30444 h2
  · rw [map_mul, h_step_hyp_34242]; exact mul_lt_mul_of_pos_left h_step_hyp_15586 h_norm_lt_hyp_42
  · rw [map_mul, h_step_hyp_34242]; exact mul_lt_mul_of_pos_left h_le_hyp_2628 h_norm_lt_hyp_42
  · rw [map_mul, h_step_hyp_34242]; exact mul_lt_mul_of_pos_left core_arithmetic_prop_lem_2528 h_norm_lt_hyp_42
  · rw [map_mul, map_mul, map_mul, h_step_hyp_34242]
    calc S.polynomial_rings_lt_lem_158 2 * X * S.polynomial_rings_lt_lem_158 (MatrixLinearNs2444 D a * b) * S.polynomial_rings_lt_lem_158 u ≤ S.polynomial_rings_lt_lem_158 2 * X * X * 1 :=
          mul_le_mul' (mul_le_mul_of_nonneg_left h_ne_zero_hyp_1758 zero_le) hu1
      _ < X * X := by rw [mul_one, mul_assoc]; exact mul_lt_of_lt_one_left h_step_hyp_30444 h2

theorem artin_galois_eq_lem_4638 (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 →
      (x < y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y < IsPolynomialRingsIffPred48 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y) (ho : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | h'
    · exact absurd hl (ne_of_lt h')
    · exact absurd ho (ne_of_gt h'.2)
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | h'
    · exact absurd hl.symm (ne_of_lt h')
    · exact absurd ho (ne_of_lt h'.2)

theorem artin_galois_eq_lem_9540 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y < IsPolynomialRingsIffPred48 x)))
    (d : S.Dir) (c : K) : S.w d (algebraMap K F c) = S.polynomial_rings_lt_lem_158 (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have coeff_ne_zero_of_val_lem : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  exact artin_galois_eq_lem_4638 hlt ((Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem) ((Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem)
    (S.size d _) (by rw [S.const d c, S.prop_fld_810])

theorem abs_lt_lem_470 {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le hn))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le hn))

theorem artin_galois_eq_lem_5232 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w (x ^ 8 - 1) < 1) :
    w x = 1 := by
  have h1 : w (x ^ 8 - 1) < w 1 := by rwa [Valuation.map_one]
  have h_dvd_hyp_98 : w (x ^ 8) = 1 := by
    rw [← sub_add_cancel (x ^ 8) 1, Valuation.map_add_eq_of_lt_right _ h1, Valuation.map_one]
  have h_eq_hyp_8048 : w x ^ 8 = 1 ^ 8 := by rw [one_pow, ← Valuation.map_pow, h_dvd_hyp_98]
  exact abs_lt_lem_470 (by norm_num) h_eq_hyp_8048

theorem artin_galois_eq_lem_5398 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (hxy : y - x = 2)
    (hp : w x * w y = w 2 ^ 2) : w x = w 2 ∧ w y = w 2 := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = w 2 := by rw [← hxy, Valuation.map_sub_eq_of_lt_left _ h]
    have h1 : w x * w y < w y * w y := mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h)
    rw [hp, hy, ← sq] at h1
    exact lt_irrefl _ h1
  · rw [← h, ← sq] at hp
    have hx := abs_lt_lem_470 two_ne_zero hp
    exact ⟨hx, h ▸ hx⟩
  · exfalso
    have hx : w x = w 2 := by rw [← hxy, Valuation.map_sub_eq_of_lt_right _ h]
    have h1 : w y * w x < w x * w x := mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h)
    rw [mul_comm, hp, hx, ← sq] at h1
    exact lt_irrefl _ h1

theorem artin_galois_eq_lem_3942 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    norm_le_lem w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  unfold norm_le_lem
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem artin_galois_lt_lem_788 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (h_exists_hyp_20 : CoreArithmeticOneNs D a) (hem : IsCoreArithmeticEqPred w a < 1) :
    max (w (a 0)) (w (a 1)) < w (a 3) ∧ w (a 2) = w (a 3) ∧ norm_le_lem w a = w (a 3) := by
  have hnA := artin_galois_eq_lem_3942 w a
  have hpos : 0 < norm_le_lem w a := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (h_exists_hyp_20.ne 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm : max (w (a 0)) (w (a 1)) < norm_le_lem w a := by
    have e : max (w (a 0)) (w (a 1)) = IsCoreArithmeticEqPred w a * norm_le_lem w a := by
      rw [IsCoreArithmeticEqPred, div_mul_cancel₀ _ hpos.ne']
    rw [e]
    exact mul_lt_of_lt_one_left hpos hem
  have h23 : norm_le_lem w a = max (w (a 2)) (w (a 3)) := by
    rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [hnA, max_eq_right h]
    · rw [hnA, max_eq_left h] at hm
      exact absurd hm (lt_irrefl _)
  rw [h23] at hm
  have hbe : w (a 2 ^ 8 - a 3 ^ 8) < max (w (a 2)) (w (a 3)) ^ 8 := by
    have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination (-1 : F) * h_exists_hyp_20.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_) <;> rw [Valuation.map_pow] <;>
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) hm) zero_le (by norm_num)
  rcases lt_trichotomy (w (a 2)) (w (a 3)) with h | h | h
  · exfalso
    have h_dvd_hyp_98 : w (a 2 ^ 8) < w (a 3 ^ 8) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_dvd_hyp_98, Valuation.map_pow, max_eq_right h.le] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h, ?_⟩
    · rw [h, max_self] at hm
      exact hm
    · rw [h23, h, max_self]
  · exfalso
    have h_dvd_hyp_98 : w (a 3 ^ 8) < w (a 2 ^ 8) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_dvd_hyp_98, Valuation.map_pow, max_eq_left h.le] at hbe
    exact lt_irrefl _ hbe

theorem artin_galois_exists_lem_572 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (X : Γ) (hX : X ≠ 0) (h_eq_hyp_3738 : IsPolynomialRingsIffPred48 X = 0) (y M : F) (c : K)
    (hc : S.polynomial_rings_lt_lem_158 (algebraMap K F c) = X) (hy : S.polynomial_rings_lt_lem_158 y = X)
    (hs : ∀ d, S.w d (y * y + y * M + algebraMap K F c ^ 2) < X * X)
    (hp : ∃ d, X < S.w d M) : ∃ d, X < S.w d M ∧ X < S.w d y := by
  obtain ⟨-, hlt, hdir, hres, -⟩ := artin_galois_iff_lem_404 K F D S
  have h_step_hyp_61424 : 0 < X := zero_lt_iff.2 hX
  have hcd : ∀ d, S.w d (algebraMap K F c ^ 2) = X * X := fun d => by
    rw [Valuation.map_pow, artin_galois_eq_lem_9540 S hlt, hc, sq]
  by_contra hno
  push Not at hno
  have hle : ∀ d, S.w d y ≤ X := by
    intro d
    by_cases hpd : X < S.w d M
    · exact hno d hpd
    push Not at hpd
    by_contra hgt
    push Not at hgt
    have h_step_hyp_19990 : X * X < S.w d (y * y) := by
      rw [Valuation.map_mul]
      exact lt_trans (mul_lt_mul_of_pos_right hgt h_step_hyp_61424) (mul_lt_mul_of_pos_left hgt (h_step_hyp_61424.trans hgt))
    have h_step_hyp_10622 : S.w d (y * M) < S.w d (y * y) := by
      rw [Valuation.map_mul, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpd zero_le)
        (mul_lt_mul_of_pos_left hgt (h_step_hyp_61424.trans hgt))
    have h1 : S.w d (y * y + y * M) = S.w d (y * y) := Valuation.map_add_eq_of_lt_left _ h_step_hyp_10622
    have norm_le_lem_26 : S.w d (algebraMap K F c ^ 2) < S.w d (y * y + y * M) := by
      rw [hcd, h1]
      exact h_step_hyp_19990
    have h2 : S.w d (y * y + y * M + algebraMap K F c ^ 2) = S.w d (y * y) := by
      rw [Valuation.map_add_eq_of_lt_left _ norm_le_lem_26, h1]
    exact absurd (hs d) (not_lt.2 (by rw [h2]; exact h_step_hyp_19990.le))
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hy
    exact hX hy.symm
  obtain ⟨k, hk, hyk⟩ := hres y hy0 (fun d => by rw [hy]; exact hle d)
  have h_step_hyp_37684 : ∀ d, S.w d y = X := by
    intro d
    have h1 : S.w d (y - algebraMap K F k) < X := (hdir d _ X h_eq_hyp_3738).1 (by rw [← hy]; exact hyk)
    have h2 : S.w d (algebraMap K F k) = X := by rw [artin_galois_eq_lem_9540 S hlt, hk, hy]
    have h3 : S.w d (y - algebraMap K F k) < S.w d (algebraMap K F k) := by
      rw [h2]
      exact h1
    rw [← sub_add_cancel y (algebraMap K F k), Valuation.map_add_eq_of_lt_right _ h3, h2]
  obtain ⟨d, hd⟩ := hp
  have h_step_hyp_10622 : X * X < S.w d (y * M) := by
    rw [Valuation.map_mul, h_step_hyp_37684 d]
    exact mul_lt_mul_of_pos_left hd h_step_hyp_61424
  have h_step_hyp_19990 : S.w d (y * y + algebraMap K F c ^ 2) ≤ X * X := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq ?_) (hcd d).le)
    rw [Valuation.map_mul, h_step_hyp_37684 d]
  have h_le_hyp_7034 : S.w d (y * y + y * M + algebraMap K F c ^ 2) = S.w d (y * M) := by
    have e : y * y + y * M + algebraMap K F c ^ 2 = y * M + (y * y + algebraMap K F c ^ 2) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt h_step_hyp_19990 h_step_hyp_10622)]
  exact absurd (hs d) (not_lt.2 (by rw [h_le_hyp_7034]; exact h_step_hyp_10622.le))

theorem artin_galois_prop_lem_3066 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_exists_hyp_20 : CoreArithmeticOneNs D a) (matrix_linear_exists_of_mvpoly_poly_lem_80 : Flat S a X) (hst : IsArtinGaloisExistsPred454 S a L) (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a < 1)
    (core_arithmetic_le_lem_1142 : ¬ MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 a) (hn : MatrixLinearExpansionNs (S.w d0) a) (h1 : X = S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ^ 4 * L ^ 2)
    (hc : ∃ c c' : K, S.polynomial_rings_lt_lem_158 (algebraMap K F c) = X ∧
      S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D a * MatrixLinearNs2444 D a - algebraMap K F c' * MatrixLinearNs2444 D a + algebraMap K F c ^ 2) < X ^ 2) :
    (∃ d, IsArtinGaloisLtPred44 S a d ∧ S.w d (card_iff_lem_12 D a) = X) ∨
      (∃ d d', d ≠ d' ∧ IsArtinGaloisLtPred44 S a d ∧ IsArtinGaloisLtPred44 S a d') ∧ ∀ d, IsPolynomialRingsIffPred48 (absDef (S.w d) a) = 0 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hmul, hlt, hdir, hres, -⟩ := artin_galois_iff_lem_404 K F D S
  obtain ⟨h_step_hyp_16512, matrix_linear_le_lem_662, h_ne_zero_hyp_1982, h_log_le_hyp_538, -⟩ := artin_galois_le_lem_1888 K F D S a X L d0 h_exists_hyp_20 matrix_linear_exists_of_mvpoly_poly_lem_80 hst hem core_arithmetic_le_lem_1142 hn
  have hX : X ≠ 0 := matrix_linear_exists_of_mvpoly_poly_lem_80.1
  have h_eq_hyp_3738 : IsPolynomialRingsIffPred48 X = 0 := matrix_linear_exists_of_mvpoly_poly_lem_80.2.1
  have h_step_hyp_61424 : 0 < X := zero_lt_iff.2 hX
  have coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0 := h_exists_hyp_20.ne
  have polynomial_rings_lt_lem_106 : a 1 ≠ 0 := coeff_ne_zero_of_val_lem 1
  have polynomial_rings_eq_lem_5864 : a 3 ≠ 0 := coeff_ne_zero_of_val_lem 3
  have core_arithmetic_eq_lem_15176 : ∀ (w : Valuation F Γ) (g : F), g ≠ 0 → w g ≠ 0 :=
    fun w g hg => (Valuation.ne_zero_iff w).2 hg
  have hE : a 1 / a 3 ≠ 0 := div_ne_zero polynomial_rings_lt_lem_106 polynomial_rings_eq_lem_5864
  have h_nat_deg_ne_zero_hyp_8 : ∀ w : Valuation F Γ, w (a 1 / a 3) ≠ 0 := fun w => core_arithmetic_eq_lem_15176 w _ hE
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := core_arithmetic_eq_lem_15176 _ _ two_ne_zero
  have hcon : ∀ d (c : K), S.w d (algebraMap K F c) = S.polynomial_rings_lt_lem_158 (algebraMap K F c) :=
    artin_galois_eq_lem_9540 S hlt
  have norm_le_lem_26 : ∀ d, S.w d 2 = S.polynomial_rings_lt_lem_158 2 := fun d => by
    have h := hcon d 2
    rwa [map_ofNat] at h
  have h_eq_hyp_1426 : ∀ d, S.w d 4 = S.polynomial_rings_lt_lem_158 4 := fun d => by
    have h := hcon d 4
    rwa [map_ofNat] at h
  have h4 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 ^ 2 := by rw [← Valuation.map_pow]; norm_num
  have h_le_hyp_6364 : S.polynomial_rings_lt_lem_158 4 < 1 := by rw [h4]; exact pow_lt_one₀ zero_le h2 two_ne_zero
  have h_eq_hyp_5498 : S.polynomial_rings_lt_lem_158 4 ≠ 0 := core_arithmetic_eq_lem_15176 _ _ (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A : F, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : F, G = A ^ 8 - 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : F, P = (A ^ 4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : F, Q = (A ^ 4 + 1) / 2 := ⟨_, rfl⟩
  have hbe : artinGaloisDef_44 a = a 1 ^ 8 * G := by
    rw [hG, hA, artinGaloisDef_44]
    field_simp
    try ring
  have hQP : Q = P + 1 := by rw [hQ, hP]; ring
  have hPQ : P * Q = G / 4 := by rw [hP, hQ, hG]; ring
  have deriv_sum_eq_of_diff_lem_2 : card_iff_lem_12 D a = MatrixLinearNs2444 D a * (G / 4) := by
    rw [card_iff_lem_12, MatrixLinearNs2444, hbe]
    field_simp
    try ring
  have h_step_hyp_16538 : card_iff_lem_12 D a * MatrixLinearNs2444 D a = (a 1 / a 3) ^ 8 * G * lam D a ^ 4 := by
    rw [deriv_sum_eq_of_diff_lem_2, MatrixLinearNs2444]; ring
  have h_step_hyp_16478 : card_iff_lem_12 D a * MatrixLinearNs2444 D a = P * MatrixLinearNs2444 D a * (Q * MatrixLinearNs2444 D a) := by
    rw [deriv_sum_eq_of_diff_lem_2, ← hPQ]; ring
  have zmodDef_48 : ∀ w : Valuation F Γ, IsCoreArithmeticEqPred w a < 1 → w (a 0) = w (a 1) →
      IsCoreArithmeticEqPred w a = w (a 1 / a 3) ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w a = w (a 1 / a 3) ∧
        absDef w a = w (a 1 / a 3) ^ 8 * w G ∧ w (a 2) = w (a 3) := by
    intro w hw hw01
    obtain ⟨hm, h23, hnA⟩ := artin_galois_lt_lem_788 D w a h_exists_hyp_20 hw
    refine ⟨?_, ?_, ?_, h23⟩
    · rw [IsCoreArithmeticEqPred, hnA, hw01, max_self, Valuation.map_div]
    · rw [matrix_linear_eq_of_mvpoly_poly_lem_4, hnA, h23, max_self, min_eq_left hm.le, hw01, max_self, Valuation.map_div]
    · rw [absDef, hnA, hbe, Valuation.map_mul, Valuation.map_pow, Valuation.map_div, div_pow,
        mul_div_right_comm]
  have hw0 := zmodDef_48 S.polynomial_rings_lt_lem_158 hem matrix_linear_le_lem_662
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 a ≠ 0 := by rw [hw0.1]; exact h_nat_deg_ne_zero_hyp_8 _
  have h_ne_zero_hyp_1506 : S.polynomial_rings_lt_lem_158 G = S.polynomial_rings_lt_lem_158 4 := by
    have h := h_ne_zero_hyp_1982
    rw [hw0.2.2.1, hw0.1] at h
    exact mul_left_cancel₀ (pow_ne_zero 8 (h_nat_deg_ne_zero_hyp_8 _)) (h.trans (mul_comm _ _))
  have hD := artin_galois_le_lem_230 K F D S.polynomial_rings_lt_lem_158 S.δ0 a h2 h_exists_hyp_20 hem h_log_le_hyp_538 (by
    rw [h_ne_zero_hyp_1982, h4, sq, mul_assoc]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 (mul_ne_zero h_le_hyp_11598 (pow_ne_zero 8 h_ne_zero_hyp_598))) h2)
  have h_le_hyp_11608 : S.polynomial_rings_lt_lem_158 (lam D a) = L := by
    have hs := hst.1
    rw [sumDef_20, hw0.2.1, ← hw0.1, ← hD.2.2.2.1, mul_div_cancel_right₀ _ h_ne_zero_hyp_598] at hs
    exact hs
  have h_step_hyp_21364 : S.polynomial_rings_lt_lem_158 (MatrixLinearNs2444 D a) = X := by
    rw [h1, MatrixLinearNs2444, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, h_le_hyp_11608,
      ← hw0.1]
  have h_ne_zero_hyp_462 : MatrixLinearNs2444 D a ≠ 0 := fun h => hX (by rw [← h_step_hyp_21364, h, Valuation.map_zero])
  have h_le_hyp_4022 : L ≠ 0 := by
    rintro rfl
    apply hX
    rw [h1]
    simp
  have h_step_hyp_14576 : ∀ d, S.w d (a 0) = S.w d (a 1) := by
    intro d
    have val_fld_2938 : S.polynomial_rings_lt_lem_158 G < 1 := by rw [h_ne_zero_hyp_1506]; exact h_le_hyp_6364
    have h_eq_hyp_7670 : S.w d (A ^ 8 - 1) < 1 := by
      rw [← hG]
      exact (hdir d G 1 (by simpa using S.prop_fld_810 1)).1 val_fld_2938
    have combinatoricsGraphDef_90 := artin_galois_eq_lem_5232 (S.w d) A h_eq_hyp_7670
    rw [hA, Valuation.map_div, div_eq_one_iff_eq (core_arithmetic_eq_lem_15176 _ _ polynomial_rings_lt_lem_106)] at combinatoricsGraphDef_90
    exact combinatoricsGraphDef_90
  have h_deriv_hyp_20 : ∀ d, IsCoreArithmeticEqPred (S.w d) a = S.w d (a 1 / a 3) ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) a = S.w d (a 1 / a 3) ∧
      absDef (S.w d) a = S.w d (a 1 / a 3) ^ 8 * S.w d G ∧ S.w d (a 2) = S.w d (a 3) :=
    fun d => zmodDef_48 (S.w d) (h_step_hyp_16512 d).2.1 (h_step_hyp_14576 d)
  have h_lt_hyp_162 : ∀ d, S.w d (lam D a) = L := by
    intro d
    obtain ⟨κ, hκ⟩ := hst.2.2 matrix_linear_le_lem_662 hw0.2.2.2
    have h_ne_zero_hyp_608 : S.polynomial_rings_lt_lem_158 (lam D a) = S.polynomial_rings_lt_lem_158 (algebraMap K F κ) := by
      rw [← sub_add_cancel (lam D a) (algebraMap K F κ), Valuation.map_add_eq_of_lt_right _ hκ]
    have core_arithmetic_eq_lem_3242 : S.w d (lam D a - algebraMap K F κ) < S.w d (algebraMap K F κ) := by
      rw [hcon]
      exact (hdir d _ _ (S.prop_fld_810 _)).1 hκ
    rw [← sub_add_cancel (lam D a) (algebraMap K F κ), Valuation.map_add_eq_of_lt_right _ core_arithmetic_eq_lem_3242,
      hcon, ← h_ne_zero_hyp_608, h_le_hyp_11608]
  have h_step_hyp_41950 : ∀ d, S.w d (MatrixLinearNs2444 D a) = S.polynomial_rings_lt_lem_158 2 * S.w d (a 1 / a 3) ^ 4 * L ^ 2 := by
    intro d
    rw [MatrixLinearNs2444, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, norm_le_lem_26,
      h_lt_hyp_162]
  have h_step_hyp_54616 : X = S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (a 1 / a 3) ^ 4 * L ^ 2 := by
    rw [← h_step_hyp_21364, MatrixLinearNs2444, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      h_le_hyp_11608]
  have h_step_hyp_49208 : ∀ d, X < S.w d (MatrixLinearNs2444 D a) → S.polynomial_rings_lt_lem_158 (a 1 / a 3) < S.w d (a 1 / a 3) := by
    intro d hd
    by_contra hle
    push Not at hle
    have h' : S.w d (MatrixLinearNs2444 D a) ≤ X := by
      rw [h_step_hyp_41950, h_step_hyp_54616]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ zero_le hle 4) zero_le) zero_le
    exact absurd hd (not_lt.2 h')
  have h_lt_hyp_1086 : ∀ d, X < S.w d (MatrixLinearNs2444 D a) → IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred (S.w d) a) < 0 := by
    intro d hd
    have h := h_step_hyp_49208 d hd
    rw [(h_deriv_hyp_20 d).1]
    rcases (hlt _ _ (h_nat_deg_ne_zero_hyp_8 _) (h_nat_deg_ne_zero_hyp_8 _)).1 h with h' | h'
    · rw [S.size] at h'
      exact absurd h' (lt_irrefl _)
    · rw [S.prop_fld_810] at h'
      exact h'.2
  obtain ⟨c, c', h_subset_hyp_160, core_arithmetic_mem_lem_832⟩ := hc
  obtain ⟨ArtinGaloisNs2926, h_le_hyp_2696⟩ : ∃ ArtinGaloisNs2926 : F, ArtinGaloisNs2926 = card_iff_lem_12 D a * MatrixLinearNs2444 D a - algebraMap K F c' * MatrixLinearNs2444 D a +
      algebraMap K F c ^ 2 := ⟨_, rfl⟩
  rw [← h_le_hyp_2696] at core_arithmetic_mem_lem_832
  have h_step_hyp_14426 : IsPolynomialRingsIffPred48 (X ^ 2) = 0 := by simp [sq, (hmul X X hX hX).2, h_eq_hyp_3738]
  have h_eq_hyp_7304 : ∀ d, S.w d ArtinGaloisNs2926 < X ^ 2 := fun d => (hdir d ArtinGaloisNs2926 _ h_step_hyp_14426).1 core_arithmetic_mem_lem_832
  have hcd : ∀ d, S.w d (algebraMap K F c ^ 2) = X ^ 2 := fun d => by
    rw [Valuation.map_pow, hcon, h_subset_hyp_160]
  have h_le_hyp_1804 : S.polynomial_rings_lt_lem_158 (algebraMap K F c ^ 2) = X ^ 2 := by rw [Valuation.map_pow, h_subset_hyp_160]
  have h_step_hyp_38342 : S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D a * MatrixLinearNs2444 D a) = X ^ 2 := by
    rw [deriv_sum_eq_of_diff_lem_2, Valuation.map_mul, Valuation.map_mul, Valuation.map_div, h_ne_zero_hyp_1506, div_self h_eq_hyp_5498,
      mul_one, h_step_hyp_21364, sq]
  have h_step_hyp_47724 : S.polynomial_rings_lt_lem_158 (algebraMap K F c') ≤ X := by
    by_contra hgt
    push Not at hgt
    have e1 : algebraMap K F c' * MatrixLinearNs2444 D a = card_iff_lem_12 D a * MatrixLinearNs2444 D a + algebraMap K F c ^ 2 - ArtinGaloisNs2926 := by
      rw [h_le_hyp_2696]; ring
    have e2 : X ^ 2 < S.polynomial_rings_lt_lem_158 (algebraMap K F c' * MatrixLinearNs2444 D a) := by
      rw [Valuation.map_mul, h_step_hyp_21364, sq]
      exact mul_lt_mul_of_pos_right hgt h_step_hyp_61424
    have matrix_linear_eq_lem_9940 : S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D a * MatrixLinearNs2444 D a + algebraMap K F c ^ 2 - ArtinGaloisNs2926) ≤ X ^ 2 :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le h_step_hyp_38342.le h_le_hyp_1804.le)) core_arithmetic_mem_lem_832.le)
    rw [e1] at e2
    exact absurd e2 (not_lt.2 matrix_linear_eq_lem_9940)
  have h_step_hyp_59630 : ∃ d, X < S.w d (MatrixLinearNs2444 D a) := by
    by_contra hno
    push Not at hno
    obtain ⟨ℓ, hℓ, h_step_hyp_62176⟩ := hres (MatrixLinearNs2444 D a) h_ne_zero_hyp_462 (fun d => by rw [h_step_hyp_21364]; exact hno d)
    rw [h_step_hyp_21364] at hℓ h_step_hyp_62176
    have h_ne_zero_hyp_178 : S.w d0 (a 1 / a 3) ^ 8 * S.w d0 G < S.polynomial_rings_lt_lem_158 4 * S.w d0 (a 1 / a 3) ^ 8 := by
      have h := hn
      unfold MatrixLinearExpansionNs at h
      rwa [(h_deriv_hyp_20 d0).2.2.1, (h_deriv_hyp_20 d0).2.1, h_eq_hyp_1426] at h
    have h_diff_hyp_4 : S.w d0 (G / 4) < 1 := by
      rw [Valuation.map_div, h_eq_hyp_1426]
      by_contra IsSumExistsPred28
      push Not at IsSumExistsPred28
      rw [le_div_iff₀ (zero_lt_iff.2 h_eq_hyp_5498), one_mul] at IsSumExistsPred28
      exact absurd h_ne_zero_hyp_178 (not_lt.2 ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_left IsSumExistsPred28 zero_le)))
    have h_eq_hyp_8490 : S.w d0 (card_iff_lem_12 D a * MatrixLinearNs2444 D a) < X ^ 2 := by
      rw [deriv_sum_eq_of_diff_lem_2, Valuation.map_mul, Valuation.map_mul, sq]
      calc S.w d0 (MatrixLinearNs2444 D a) * S.w d0 (G / 4) * S.w d0 (MatrixLinearNs2444 D a)
          ≤ X * S.w d0 (G / 4) * X := mul_le_mul' (mul_le_mul' (hno d0) le_rfl) (hno d0)
        _ < X * 1 * X := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h_diff_hyp_4 h_step_hyp_61424) h_step_hyp_61424
        _ = X * X := by rw [mul_one]
    have hT : S.w d0 (algebraMap K F c' * MatrixLinearNs2444 D a - algebraMap K F c ^ 2) < X ^ 2 := by
      have e : algebraMap K F c' * MatrixLinearNs2444 D a - algebraMap K F c ^ 2 = card_iff_lem_12 D a * MatrixLinearNs2444 D a - ArtinGaloisNs2926 := by
        rw [h_le_hyp_2696]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_eq_hyp_8490 (h_eq_hyp_7304 d0))
    have val_fld_5668 : S.w d0 (algebraMap K F c' * (MatrixLinearNs2444 D a - algebraMap K F ℓ)) < X ^ 2 := by
      rw [Valuation.map_mul, hcon, sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_step_hyp_47724 zero_le)
        (mul_lt_mul_of_pos_left ((hdir d0 _ X h_eq_hyp_3738).1 h_step_hyp_62176) h_step_hyp_61424)
    have hm : S.polynomial_rings_lt_lem_158 (algebraMap K F (c' * ℓ - c ^ 2)) < X ^ 2 := by
      rw [← hcon d0]
      have e : algebraMap K F (c' * ℓ - c ^ 2) = (algebraMap K F c' * MatrixLinearNs2444 D a -
          algebraMap K F c ^ 2) - algebraMap K F c' * (MatrixLinearNs2444 D a - algebraMap K F ℓ) := by
        simp only [map_sub, map_mul, map_pow]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT val_fld_5668)
    have h_step_hyp_7956 : S.polynomial_rings_lt_lem_158 (algebraMap K F c' * (MatrixLinearNs2444 D a - algebraMap K F ℓ)) < X ^ 2 := by
      rw [Valuation.map_mul, sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_step_hyp_47724 zero_le)
        (mul_lt_mul_of_pos_left h_step_hyp_62176 h_step_hyp_61424)
    have prop_fld_860 : S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D a * MatrixLinearNs2444 D a) < X ^ 2 := by
      have e : card_iff_lem_12 D a * MatrixLinearNs2444 D a = algebraMap K F c' * (MatrixLinearNs2444 D a - algebraMap K F ℓ) +
          algebraMap K F (c' * ℓ - c ^ 2) + ArtinGaloisNs2926 := by
        rw [h_le_hyp_2696]; simp only [map_sub, map_mul, map_pow]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h_step_hyp_7956 hm)) core_arithmetic_mem_lem_832)
    rw [h_step_hyp_38342] at prop_fld_860
    exact lt_irrefl _ prop_fld_860
  rcases eq_or_lt_of_le h_step_hyp_47724 with hA' | hB'
  · left
    obtain ⟨d, hd⟩ := h_step_hyp_59630
    have h_step_hyp_55558 : S.w d (algebraMap K F c' * MatrixLinearNs2444 D a) = X * S.w d (MatrixLinearNs2444 D a) := by
      rw [Valuation.map_mul, hcon, hA']
    have h_lt_hyp_516 : S.w d (algebraMap K F c ^ 2) < S.w d (algebraMap K F c' * MatrixLinearNs2444 D a) := by
      rw [hcd, h_step_hyp_55558, sq]
      exact mul_lt_mul_of_pos_left hd h_step_hyp_61424
    have h_eq_hyp_4868 : S.w d ArtinGaloisNs2926 < S.w d (algebraMap K F c' * MatrixLinearNs2444 D a - algebraMap K F c ^ 2) := by
      rw [Valuation.map_sub_eq_of_lt_left _ h_lt_hyp_516, h_step_hyp_55558]
      exact lt_trans (h_eq_hyp_7304 d) (by rw [sq]; exact mul_lt_mul_of_pos_left hd h_step_hyp_61424)
    have h_step_hyp_19512 : S.w d (card_iff_lem_12 D a * MatrixLinearNs2444 D a) = X * S.w d (MatrixLinearNs2444 D a) := by
      have e : card_iff_lem_12 D a * MatrixLinearNs2444 D a = ArtinGaloisNs2926 + (algebraMap K F c' * MatrixLinearNs2444 D a - algebraMap K F c ^ 2) := by
        rw [h_le_hyp_2696]; ring
      rw [e, Valuation.map_add_eq_of_lt_right _ h_eq_hyp_4868, Valuation.map_sub_eq_of_lt_left _ h_lt_hyp_516,
        h_step_hyp_55558]
    have h_step_hyp_50072 : S.w d (MatrixLinearNs2444 D a) ≠ 0 := ne_of_gt (h_step_hyp_61424.trans hd)
    have h_step_hyp_25114 : S.w d (card_iff_lem_12 D a) = X := by
      rw [Valuation.map_mul] at h_step_hyp_19512
      exact mul_right_cancel₀ h_step_hyp_50072 h_step_hyp_19512
    refine ⟨d, ⟨?_, h_lt_hyp_1086 d hd⟩, h_step_hyp_25114⟩
    unfold MatrixLinearExpansionNs
    rw [(h_deriv_hyp_20 d).2.2.1, (h_deriv_hyp_20 d).2.1, h_eq_hyp_1426]
    have hq : S.w d (G / 4) < 1 := by
      by_contra IsSumExistsPred28
      push Not at IsSumExistsPred28
      have h' := le_mul_of_one_le_right (zero_le : (0 : Γ) ≤ S.w d (MatrixLinearNs2444 D a)) IsSumExistsPred28
      rw [← Valuation.map_mul, ← deriv_sum_eq_of_diff_lem_2, h_step_hyp_25114] at h'
      exact absurd hd (not_lt.2 h')
    have h_eq_hyp_7670 : S.w d G < S.polynomial_rings_lt_lem_158 4 := by
      rw [← div_mul_cancel₀ G (show (4 : F) ≠ 0 by norm_num), Valuation.map_mul, h_eq_hyp_1426]
      exact mul_lt_of_lt_one_left (zero_lt_iff.2 h_eq_hyp_5498) hq
    rw [mul_comm (S.polynomial_rings_lt_lem_158 4)]
    exact mul_lt_mul_of_pos_left h_eq_hyp_7670 (zero_lt_iff.2 (pow_ne_zero 8 (h_nat_deg_ne_zero_hyp_8 _)))
  · right
    have h_step_hyp_47216 : ∀ d, S.w d (algebraMap K F c' * MatrixLinearNs2444 D a) < X ^ 2 := by
      intro d
      by_cases hc0 : c' = 0
      · rw [hc0, map_zero, zero_mul, Valuation.map_zero]
        exact zero_lt_iff.2 (pow_ne_zero 2 hX)
      have hne' : S.polynomial_rings_lt_lem_158 (algebraMap K F c') ≠ 0 := core_arithmetic_eq_lem_15176 _ _ ((map_ne_zero _).2 hc0)
      have h_step_hyp_28892 : S.w d (MatrixLinearNs2444 D a) ≠ 0 := core_arithmetic_eq_lem_15176 _ _ h_ne_zero_hyp_462
      have hlg : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (algebraMap K F c')) < matrixLinearDef_900 X := by
        rcases (hlt _ _ hne' hX).1 hB' with h | h
        · exact h
        · rw [S.prop_fld_810, h_eq_hyp_3738] at h
          exact absurd h.2 (lt_irrefl _)
      rw [Valuation.map_mul, hcon, sq]
      refine (hlt _ _ (mul_ne_zero hne' h_step_hyp_28892) (mul_ne_zero hX hX)).2 (Or.inl ?_)
      rw [(hmul _ _ hne' h_step_hyp_28892).1, (hmul _ _ hX hX).1, S.size, h_step_hyp_21364]
      linarith
    have hsB : ∀ d, S.w d (card_iff_lem_12 D a * MatrixLinearNs2444 D a + algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : card_iff_lem_12 D a * MatrixLinearNs2444 D a + algebraMap K F c ^ 2 = ArtinGaloisNs2926 + algebraMap K F c' * MatrixLinearNs2444 D a := by
        rw [h_le_hyp_2696]; ring
      rw [e, ← sq]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (h_eq_hyp_7304 d) (h_step_hyp_47216 d))
    have h_mem_hyp_744 : ∀ d, S.w d (card_iff_lem_12 D a * MatrixLinearNs2444 D a) = X ^ 2 := by
      intro d
      have hs := hsB d
      rw [← sq] at hs
      rcases lt_trichotomy (S.w d (card_iff_lem_12 D a * MatrixLinearNs2444 D a)) (X ^ 2) with h | h | h
      · have h' : S.w d (card_iff_lem_12 D a * MatrixLinearNs2444 D a) < S.w d (algebraMap K F c ^ 2) := by
          rw [hcd]; exact h
        rw [Valuation.map_add_eq_of_lt_right _ h', hcd] at hs
        exact absurd hs (lt_irrefl _)
      · exact h
      · have h' : S.w d (algebraMap K F c ^ 2) < S.w d (card_iff_lem_12 D a * MatrixLinearNs2444 D a) := by
          rw [hcd]; exact h
        rw [Valuation.map_add_eq_of_lt_left _ h'] at hs
        exact absurd (hs.trans h) (lt_irrefl _)
    have h_step_hyp_28522 : ∀ d, S.w d ((a 1 / a 3) ^ 8 * G) = S.polynomial_rings_lt_lem_158 ((a 1 / a 3) ^ 8 * G) := by
      intro d
      have e1 : S.w d (card_iff_lem_12 D a * MatrixLinearNs2444 D a) = S.w d ((a 1 / a 3) ^ 8 * G) * L ^ 4 := by
        rw [h_step_hyp_16538, Valuation.map_mul _ ((a 1 / a 3) ^ 8 * G), Valuation.map_pow, h_lt_hyp_162]
      have e0 : S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D a * MatrixLinearNs2444 D a) = S.polynomial_rings_lt_lem_158 ((a 1 / a 3) ^ 8 * G) * L ^ 4 := by
        rw [h_step_hyp_16538, Valuation.map_mul _ ((a 1 / a 3) ^ 8 * G), Valuation.map_pow, h_le_hyp_11608]
      exact mul_right_cancel₀ (pow_ne_zero 4 h_le_hyp_4022) (by rw [← e1, ← e0, h_mem_hyp_744 d, h_step_hyp_38342])
    have h_step_hyp_10670 : ∀ d, absDef (S.w d) a = S.polynomial_rings_lt_lem_158 ((a 1 / a 3) ^ 8 * G) := by
      intro d
      rw [(h_deriv_hyp_20 d).2.2.1, ← Valuation.map_pow (S.w d), ← Valuation.map_mul (S.w d), h_step_hyp_28522]
    have h_lt_hyp_1724 : ∀ d, X < S.w d (MatrixLinearNs2444 D a) → IsArtinGaloisLtPred44 S a d := by
      intro d hd
      refine ⟨?_, h_lt_hyp_1086 d hd⟩
      unfold MatrixLinearExpansionNs
      rw [h_step_hyp_10670, Valuation.map_mul S.polynomial_rings_lt_lem_158, Valuation.map_pow S.polynomial_rings_lt_lem_158, h_ne_zero_hyp_1506, (h_deriv_hyp_20 d).2.1, h_eq_hyp_1426,
        mul_comm (S.polynomial_rings_lt_lem_158 4)]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (h_step_hyp_49208 d hd) zero_le (by norm_num))
        (zero_lt_iff.2 h_eq_hyp_5498)
    have h_step_hyp_32500 : S.polynomial_rings_lt_lem_158 P = 1 ∧ S.polynomial_rings_lt_lem_158 Q = 1 := by
      have hh := artin_galois_eq_lem_5398 S.polynomial_rings_lt_lem_158 (A ^ 4 - 1) (A ^ 4 + 1) (by ring) (by
        rw [← Valuation.map_mul, ← h4, ← h_ne_zero_hyp_1506, hG]
        congr 1
        ring)
      refine ⟨?_, ?_⟩
      · rw [hP, Valuation.map_div, hh.1, div_self h_le_hyp_11598]
      · rw [hQ, Valuation.map_div, hh.2, div_self h_le_hyp_11598]
    have h_step_hyp_56252 : ∀ d, S.w d (P * MatrixLinearNs2444 D a * (P * MatrixLinearNs2444 D a) + P * MatrixLinearNs2444 D a * MatrixLinearNs2444 D a +
        algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : P * MatrixLinearNs2444 D a * (P * MatrixLinearNs2444 D a) + P * MatrixLinearNs2444 D a * MatrixLinearNs2444 D a + algebraMap K F c ^ 2 =
          card_iff_lem_12 D a * MatrixLinearNs2444 D a + algebraMap K F c ^ 2 := by
        rw [deriv_sum_eq_of_diff_lem_2, ← hPQ, hQP]; ring
      rw [e]
      exact hsB d
    have h_step_hyp_55972 : ∀ d, S.w d (Q * MatrixLinearNs2444 D a * (Q * MatrixLinearNs2444 D a) + Q * MatrixLinearNs2444 D a * -MatrixLinearNs2444 D a +
        algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : Q * MatrixLinearNs2444 D a * (Q * MatrixLinearNs2444 D a) + Q * MatrixLinearNs2444 D a * -MatrixLinearNs2444 D a + algebraMap K F c ^ 2 =
          card_iff_lem_12 D a * MatrixLinearNs2444 D a + algebraMap K F c ^ 2 := by
        rw [deriv_sum_eq_of_diff_lem_2, ← hPQ, hQP]; ring
      rw [e]
      exact hsB d
    obtain ⟨d1, h_step_hyp_60392, h_step_hyp_1192⟩ := artin_galois_exists_lem_572 S X hX h_eq_hyp_3738 (P * MatrixLinearNs2444 D a) (MatrixLinearNs2444 D a) c h_subset_hyp_160
      (by rw [Valuation.map_mul, h_step_hyp_32500.1, one_mul, h_step_hyp_21364]) h_step_hyp_56252 h_step_hyp_59630
    obtain ⟨d2, h_step_hyp_33956, h_step_hyp_36076⟩ := artin_galois_exists_lem_572 S X hX h_eq_hyp_3738 (Q * MatrixLinearNs2444 D a) (-MatrixLinearNs2444 D a) c h_subset_hyp_160
      (by rw [Valuation.map_mul, h_step_hyp_32500.2, one_mul, h_step_hyp_21364]) h_step_hyp_55972
      (by
        obtain ⟨d, hd⟩ := h_step_hyp_59630
        exact ⟨d, by rw [Valuation.map_neg]; exact hd⟩)
    rw [Valuation.map_neg] at h_step_hyp_33956
    refine ⟨⟨d1, d2, ?_, h_lt_hyp_1724 d1 h_step_hyp_60392, h_lt_hyp_1724 d2 h_step_hyp_33956⟩, fun d => by rw [h_step_hyp_10670]; exact S.prop_fld_810 _⟩
    intro h
    subst h
    have h' : X * X < S.w d1 (card_iff_lem_12 D a * MatrixLinearNs2444 D a) := by
      rw [h_step_hyp_16478, Valuation.map_mul]
      exact lt_trans (mul_lt_mul_of_pos_right h_step_hyp_1192 h_step_hyp_61424)
        (mul_lt_mul_of_pos_left h_step_hyp_36076 (h_step_hyp_61424.trans h_step_hyp_1192))
    rw [h_mem_hyp_744 d1, sq] at h'
    exact lt_irrefl _ h'

end ArtinGaloisNs2444

theorem artin_galois_eq_lem_5730 : CoreArithmeticNs228 ArtinGaloisStruct442 := by
  intro core_arithmetic_eq_lem_21646 _ _ K F _ _ _ _ _ D S a z X _ h_exists_hyp_20 L d0 matrix_linear_exists_of_mvpoly_poly_lem_80 hst hem core_arithmetic_le_lem_1142 hn
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -⟩ := ArtinGaloisNs2444.artin_galois_le_lem_1888 K F D S a X L d0 h_exists_hyp_20 matrix_linear_exists_of_mvpoly_poly_lem_80 hst hem core_arithmetic_le_lem_1142 hn
  obtain ⟨h2, h_step_hyp_8160, h_integral_hyp_2, hz2, h_le_hyp_13008, -⟩ := hdir d0
  have hR := (core_arithmetic_eq_lem_21646 K F (S.w d0) (S.δ d0) h2 (S.ap d0)).2
  have hb : IsCoreArithmeticLtPred20 D (S.w d0) (S.δ d0) a ≤
      (S.w d0 2 * (IsCoreArithmeticEqPred (S.w d0) a * tensor_liouville_eq_lem D (S.w d0) a) ^ 2) ^ 2 := by
    by_contra h_le_hyp_13234
    have h_le_hyp_9430 : coreArithmeticDef_458 D (S.w d0) (S.δ d0) a ≤ S.w d0 2 * X := by
      simpa only [IsCoreArithmeticLePred184, h_le_hyp_13234, ↓reduceIte] using h_le_hyp_13008
    obtain ⟨hlt, h_step_hyp_7972⟩ := ArtinGaloisNs2444.artin_galois_lt_lem_606 K F D (S.w d0) (S.δ d0) a X h2 h_exists_hyp_20 h_step_hyp_8160 h_integral_hyp_2 hn matrix_linear_exists_of_mvpoly_poly_lem_80.1
      hz2 h_le_hyp_13234 h_le_hyp_9430
    exact (ne_of_lt hlt) (ArtinGaloisNs2444.artin_galois_prop_lem_530 K F D (S.w d0) (S.δ d0) a X h2 (S.ap d0) hR h_exists_hyp_20 h_step_hyp_8160 h_integral_hyp_2 hn
      hz2 h_le_hyp_13234 h_step_hyp_7972)
  have h1 := ArtinGaloisNs2444.artin_galois_eq_lem_5808 K F D S a X L d0 h_exists_hyp_20 matrix_linear_exists_of_mvpoly_poly_lem_80 hst hem core_arithmetic_le_lem_1142 hn hb
  exact ⟨h1, ArtinGaloisNs2444.artin_galois_prop_lem_3066 K F D S a X L d0 h_exists_hyp_20 matrix_linear_exists_of_mvpoly_poly_lem_80 hst hem core_arithmetic_le_lem_1142 hn h1
    (ArtinGaloisNs2444.artin_galois_eq_lem_2682 K F D S a X L d0 h_exists_hyp_20 matrix_linear_exists_of_mvpoly_poly_lem_80 hst hem core_arithmetic_le_lem_1142 hn core_arithmetic_eq_lem_21646 h1)⟩

end Arithmetic2.ArtinGaloisNs1284
