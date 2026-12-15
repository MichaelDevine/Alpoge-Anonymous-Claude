import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace ArtinGaloisNs2134

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem artin_galois_eq_lem_10274 {x : Γ} (hx : x ≠ 0) : x = mk (matrixLinearDef_900 x) (-IsPolynomialRingsIffPred48 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, matrixLinearDef_900, IsPolynomialRingsIffPred48, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem submodule_inj_eq_lem {x : Γ} (hx : x ≠ 0) : ∃ r n, x = mk r n := ⟨_, _, artin_galois_eq_lem_10274 hx⟩

theorem artin_galois_eq_lem_9110 (r : ℝ) (n : ℤ) : matrixLinearDef_900 (mk r n) = r := by
  simp [matrixLinearDef_900, mk]

theorem artin_galois_ne_zero_lem_282 (r : ℝ) (n : ℤ) : IsPolynomialRingsIffPred48 (mk r n) = -n := by
  simp [IsPolynomialRingsIffPred48, mk]

theorem artin_galois_iff_lem_6 {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem artin_galois_ne_zero_lem_10 : (1 : Γ) = mk 0 0 := rfl

theorem abs_eq_zero_lem_464 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ matrixLinearDef_900 x < matrixLinearDef_900 y) : x < y := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.mpr hy
  · by_cases hx : x = 0
    · rw [hx]; exact zero_lt_iff.mpr hy
    obtain ⟨r, n, rfl⟩ := submodule_inj_eq_lem hx
    obtain ⟨r', n', rfl⟩ := submodule_inj_eq_lem hy
    simp only [artin_galois_eq_lem_9110] at h
    exact artin_galois_iff_lem_6.mpr (Or.inl h)

theorem artin_galois_lt_lem_738 {x : Γ} (hx : x ≠ 0) (h0 : IsPolynomialRingsIffPred48 x = 0) (h : x < 1) : matrixLinearDef_900 x < 0 := by
  obtain ⟨r, n, rfl⟩ := submodule_inj_eq_lem hx
  simp only [artin_galois_ne_zero_lem_282] at h0
  have : n = 0 := by omega
  subst this
  rw [artin_galois_ne_zero_lem_10, artin_galois_iff_lem_6] at h
  simp only [artin_galois_eq_lem_9110]
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem artin_galois_ne_zero_lem_644 (S : CoreArithmeticNs212 2 K F D) {g : F} (hg : S.polynomial_rings_lt_lem_158 g < 1) (d : S.Dir) : S.w d g < 1 := by
  by_cases h0 : g = 0
  · simp [h0]
  have coeff_ne_zero_of_val_lem : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hl := artin_galois_lt_lem_738 coeff_ne_zero_of_val_lem (S.prop_fld_810 g) hg
  refine abs_eq_zero_lem_464 one_ne_zero (Or.inr ?_)
  rw [S.size d g, artin_galois_ne_zero_lem_10, artin_galois_eq_lem_9110]
  exact hl

omit [Field F] in
theorem artin_galois_lt_lem_60 (a : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 a) = a := by
  funext i; fin_cases i <;> rfl

omit [Field F] in
theorem artin_galois_lt_lem_94 (s : Bool) (a : Fin 4 → F) : fourCycleEndpoints s (core_arithmetic_prop_lem_170 a) = fourCycleEndpoints (!s) a := by
  cases s <;> simp [fourCycleEndpoints, artin_galois_lt_lem_60]

theorem artin_galois_eq_lem_1660 (w : Valuation F Γ) (a : Fin 4 → F) : norm_le_lem w (core_arithmetic_prop_lem_170 a) = norm_le_lem w a := by
  unfold norm_le_lem
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 a i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 a i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 a i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 a i)) (Finset.mem_univ 1)

def matrix_linear_eq_lem_2540 (i : Fin 4) : Fin 4 := ![2, 3, 0, 1] i

theorem artin_galois_lt_lem_406 (a : Fin 4 → F) (i j : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 a) i j = mvpoly_poly_coeff_ne_zero_lem D a (matrix_linear_eq_lem_2540 i) (matrix_linear_eq_lem_2540 j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem artin_galois_eq_lem_3250 (w : Valuation F Γ) (a : Fin 4 → F) : tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 a) = tensor_liouville_eq_lem D w a := by
  unfold tensor_liouville_eq_lem
  rw [artin_galois_eq_lem_1660]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [artin_galois_lt_lem_406]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (matrix_linear_eq_lem_2540 q.1, matrix_linear_eq_lem_2540 q.2))
  · refine Finset.sup_le fun q _ => ?_
    have : mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 = mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 a) (matrix_linear_eq_lem_2540 q.1) (matrix_linear_eq_lem_2540 q.2) := by
      rw [artin_galois_lt_lem_406]; obtain ⟨i, j⟩ := q; fin_cases i <;> fin_cases j <;> rfl
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 a) q.1 q.2))
      (Finset.mem_univ (matrix_linear_eq_lem_2540 q.1, matrix_linear_eq_lem_2540 q.2))

theorem artin_galois_eq_lem_8612 (w : Valuation F Γ) (a : Fin 4 → F) : matrix_linear_eq_of_mvpoly_poly_lem_4 w (core_arithmetic_prop_lem_170 a) = matrix_linear_eq_of_mvpoly_poly_lem_4 w a := by
  show min (max (w (a 2)) (w (a 3))) (max (w (a 0)) (w (a 1))) / norm_le_lem w (core_arithmetic_prop_lem_170 a) = _
  rw [artin_galois_eq_lem_1660, min_comm]; rfl

theorem artin_galois_eq_lem_9132 (w : Valuation F Γ) (a : Fin 4 → F) : polynomial_rings_eq_lem_2 D w (core_arithmetic_prop_lem_170 a) = polynomial_rings_eq_lem_2 D w a := by
  show max (w (mvpoly_poly_coeff_ne_zero_lem D a 2 3)) (w (mvpoly_poly_coeff_ne_zero_lem D a 0 1)) / norm_le_lem w (core_arithmetic_prop_lem_170 a) ^ 2 = _
  rw [artin_galois_eq_lem_1660, max_comm]; rfl

theorem artin_galois_eq_lem_448 {a : Fin 4 → F} (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    artinGaloisDef_44 (core_arithmetic_prop_lem_170 a) = artinGaloisDef_44 a := by
  show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8
  linear_combination -h

theorem artin_galois_eq_lem_5840 (w : Valuation F Γ) {a : Fin 4 → F} (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    absDef w (core_arithmetic_prop_lem_170 a) = absDef w a := by
  unfold absDef; rw [artin_galois_eq_lem_448 h, artin_galois_eq_lem_1660]

theorem artin_galois_eq_lem_4152 (a : Fin 4 → F) : lam D (core_arithmetic_prop_lem_170 a) = -lam D a := by
  show (a 1 * D (a 3) - a 3 * D (a 1)) / (a 3 * a 1) =
    -((a 3 * D (a 1) - a 1 * D (a 3)) / (a 1 * a 3))
  rw [mul_comm (a 3) (a 1)]; ring

theorem artin_galois_prop_lem_2206 {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (h : IsCoreArithmeticExistsPred4 D w δ a X) : IsCoreArithmeticExistsPred4 D w δ (core_arithmetic_prop_lem_170 a) X := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨!s, ?_, ?_, ?_⟩ <;> rwa [artin_galois_lt_lem_94, Bool.not_not]

theorem artin_galois_prop_lem_1004 {S : CoreArithmeticNs212 2 K F D} {a : Fin 4 → F} {L : Γ} (h : IsArtinGaloisExistsPred454 S a L) :
    IsArtinGaloisExistsPred454 S (core_arithmetic_prop_lem_170 a) L := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun d => ?_, fun e1 e2 => ?_⟩
  · rw [← h1]; simp only [sumDef_20, artin_galois_eq_lem_3250, artin_galois_eq_lem_8612]
  · rw [← h2 d]; simp only [sumDef_20, artin_galois_eq_lem_3250, artin_galois_eq_lem_8612]
  · obtain ⟨κ, hκ⟩ := h3 e2 e1
    refine ⟨-κ, ?_⟩
    have : lam D (core_arithmetic_prop_lem_170 a) - algebraMap K F (-κ) = -(lam D a - algebraMap K F κ) := by
      rw [artin_galois_eq_lem_4152, map_neg]; ring
    rw [this, Valuation.map_neg, map_neg, Valuation.map_neg]
    exact hκ

theorem artin_galois_eq_lem_5440 {w : Valuation F Γ} {a : Fin 4 → F}
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hb : absDef w a ≠ matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 8) :
    w (a 0) = w (a 1) := by
  by_contra coeff_ne_zero_of_val_lem
  have h_dvd_hyp_98 : w (a 0 ^ 8) ≠ w (-(a 1 ^ 8)) := by
    rw [Valuation.map_neg, map_pow, map_pow]
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · exact (pow_lt_pow_left₀ h zero_le (by norm_num)).ne
    · exact (pow_lt_pow_left₀ h zero_le (by norm_num)).ne'
  have hmax : ∀ x y : Γ, max x y ^ 8 = max (x ^ 8) (y ^ 8) := by
    intro x y
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ zero_le h 8)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ zero_le h 8)]
  have hbe : w (artinGaloisDef_44 a) = max (w (a 0)) (w (a 1)) ^ 8 := by
    show w (a 0 ^ 8 - a 1 ^ 8) = _
    rw [sub_eq_add_neg, Valuation.map_add_of_distinct_val _ h_dvd_hyp_98, Valuation.map_neg, map_pow,
      map_pow, hmax]
  have h_step_hyp_46502 : w (artinGaloisDef_44 a) ≤ max (w (a 2)) (w (a 3)) ^ 8 := by
    have : artinGaloisDef_44 a = a 2 ^ 8 - a 3 ^ 8 := by unfold artinGaloisDef_44; linear_combination heq
    rw [this, hmax]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_pow, map_pow]
  have hle : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
    by_contra h
    push Not at h
    exact absurd (hbe ▸ h_step_hyp_46502) (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))
  apply hb
  unfold absDef matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [hbe, min_eq_left hle, div_pow]

theorem polynomial_rings_exists_of_mvpoly_poly_lem_94 {w : Valuation F Γ} {δ : F → F} (hap : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simpa using h

theorem matrix_linear_le_lem_46 {w : Valuation F Γ} {δ : F → F} (hap : ConvexMeasureNs14 2 w δ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hxy : w (x * y) ≠ 0 := by simp [hx, hy]
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hxy), map_mul]
  simpa using h

theorem artin_galois_le_lem_3720 {w : Valuation F Γ} {δ : F → F} (hap : ConvexMeasureNs14 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h1 := matrix_linear_le_lem_46 hap (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, div_one] at h1
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x⁻¹ / x⁻¹ - δ x / x) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (polynomial_rings_exists_of_mvpoly_poly_lem_94 hap) h1)

theorem matrix_linear_le_lem_1614 {w : Valuation F Γ} {δ : F → F} (hap : ConvexMeasureNs14 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ (x ^ 2) / x ^ 2 - 2 * (δ x / x)) ≤ w 2 := by
  have h := matrix_linear_le_lem_46 hap hx hx
  rw [← sq] at h
  have e : δ (x ^ 2) / x ^ 2 - 2 * (δ x / x) = δ (x ^ 2) / x ^ 2 - δ x / x - δ x / x := by ring
  rwa [e]

theorem artin_galois_le_lem_3478 {w : Valuation F Γ} (hw : w 2 < 1) : w 4 ≤ w 2 ∧ w 8 ≤ w 2 := by
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
  refine ⟨h4, ?_⟩
  rw [show (8 : F) = 2 * 4 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le |>.trans h4

theorem artin_galois_le_lem_1216 {w : Valuation F Γ} {δ : F → F} (hap : ConvexMeasureNs14 2 w δ) (hw : w 2 < 1) {x : F}
    (hx : x ≠ 0) : w (δ (x ^ 8) / x ^ 8 - 8 * (δ x / x)) ≤ w 2 := by
  have A := matrix_linear_le_lem_1614 hap (pow_ne_zero 4 hx)
  have B := matrix_linear_le_lem_1614 hap (pow_ne_zero 2 hx)
  have C := matrix_linear_le_lem_1614 hap hx
  rw [show (x ^ 4) ^ 2 = x ^ 8 by ring] at A
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring] at B
  have e : δ (x ^ 8) / x ^ 8 - 8 * (δ x / x) = (δ (x ^ 8) / x ^ 8 - 2 * (δ (x ^ 4) / x ^ 4)) +
      2 * (δ (x ^ 4) / x ^ 4 - 2 * (δ (x ^ 2) / x ^ 2)) +
      4 * (δ (x ^ 2) / x ^ 2 - 2 * (δ x / x)) := by ring
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ A ?_) ?_
  · rw [map_mul]; exact (mul_le_of_le_one_left' hw.le).trans B
  · rw [map_mul]; exact (mul_le_of_le_one_left' ((artin_galois_le_lem_3478 hw).1.trans hw.le)).trans C

theorem artin_galois_le_lem_2160 {w : Valuation F Γ} {δ : F → F} (hap : ConvexMeasureNs14 2 w δ) (hw : w 2 < 1) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hu : h⁻¹ ≠ 0 := inv_ne_zero hh
  have A := matrix_linear_le_lem_46 hap hg (pow_ne_zero 8 hu)
  have B := artin_galois_le_lem_1216 hap hw hu
  have C := artin_galois_le_lem_3720 hap hh
  have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - 8 * (δ h⁻¹ / h⁻¹)) + 8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by ring
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ A B) ?_
  rw [map_mul]; exact (mul_le_of_le_one_left' ((artin_galois_le_lem_3478 hw).2.trans hw.le)).trans C

theorem artin_galois_eq_lem_3450 [CharZero F] (δ : F → F) {a : Fin 4 → F}
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0) (hb : artinGaloisDef_44 a ≠ 0) :
    coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 a) - coreArithmeticDef_576 D δ a =
      artinGaloisDef_44 a * lam D a ^ 2 * (δ (artinGaloisDef_44 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) /
        (artinGaloisDef_44 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) - δ (artinGaloisDef_44 a / a 3 ^ 8) / (artinGaloisDef_44 a / a 3 ^ 8) +
        8 * (δ (a 1 / a 3) / (a 1 / a 3))) / (2 * a 1 ^ 4 * a 3 ^ 4) +
      -4 * (δ (a 1 / a 3)⁻¹ / (a 1 / a 3)⁻¹ + δ (a 1 / a 3) / (a 1 / a 3)) * a 0 ^ 7 *
        mvpoly_poly_coeff_ne_zero_lem D a 0 1 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 / (a 1 ^ 6 * a 3 ^ 5) := by
  have h0 := coeff_ne_zero_of_val_lem 0; have h1 := coeff_ne_zero_of_val_lem 1; have h3 := coeff_ne_zero_of_val_lem 3
  have e1 : a 3 / a 1 = (a 1 / a 3)⁻¹ := (inv_div _ _).symm
  have e2 : artinGaloisDef_44 a / a 1 ^ 8 = artinGaloisDef_44 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8 := by
    field_simp
  have hx : coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 a) = artinGaloisDef_44 a * -lam D a *
      symbol D δ (artinGaloisDef_44 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) ((a 1 / a 3)⁻¹) /
        (2 * a 3 ^ 4 * a 1 ^ 4) := by
    rw [← artin_galois_eq_lem_4152, ← e2, ← e1, ← artin_galois_eq_lem_448 heq]; rfl
  rw [hx]
  unfold coreArithmeticDef_576 symbol
  generalize δ (artinGaloisDef_44 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) = u1
  generalize δ ((a 1 / a 3)⁻¹) = core_arithmetic_eq_lem_20322
  generalize δ (artinGaloisDef_44 a / a 3 ^ 8) = wittMvpolyPolyDef_84
  generalize δ (a 1 / a 3) = u4
  have matrix_linear_eq_lem_9940 : artinGaloisDef_44 a / a 3 ^ 8 * (a 3 / a 1) ^ 8 = artinGaloisDef_44 a / a 1 ^ 8 := by field_simp
  rw [← e1, matrix_linear_eq_lem_9940]
  have hb' : a 0 ^ 8 - a 1 ^ 8 ≠ 0 := hb
  unfold lam mvpoly_poly_coeff_ne_zero_lem artinGaloisDef_44 at *
  simp only [Derivation.leibniz_div, Derivation.leibniz_pow, map_sub, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem artin_galois_lt_lem_250 [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0) (hbe : artinGaloisDef_44 a ≠ 0) (hp : mvpoly_poly_coeff_ne_zero_lem D a 0 1 ≠ 0) (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D w δ a X)
    (matrix_linear_le_lem_662 : w (a 0) = w (a 1)) (h23 : w (a 2) = w (a 3)) (hle : w (a 0) ≤ w (a 2))
    (hb : absDef w a ≠ matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 8) : w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 a) - coreArithmeticDef_576 D δ a) < X := by
  have hwa : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem i)
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN : norm_le_lem w a = w (a 2) := by
    unfold norm_le_lem
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact hle
      · show w (a 1) ≤ w (a 2); rw [← matrix_linear_le_lem_662]; exact hle
      · exact le_rfl
      · show w (a 3) ≤ w (a 2); rw [← h23]
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 2)
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w a = w (a 0 / a 2) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [← matrix_linear_le_lem_662, ← h23, max_self, max_self, min_eq_left hle, hN, map_div₀]
  have hem : IsCoreArithmeticEqPred w a = w (a 0 / a 2) := by unfold IsCoreArithmeticEqPred; rw [← matrix_linear_le_lem_662, max_self, hN, map_div₀]
  have h_step_hyp_55314 : IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 a) = 1 := by
    show max (w (a 2)) (w (a 3)) / norm_le_lem w (core_arithmetic_prop_lem_170 a) = 1
    rw [artin_galois_eq_lem_1660, hN, ← h23, max_self, div_self (hwa 2)]
  have hnb : absDef w a = w (artinGaloisDef_44 a / a 2 ^ 8) := by unfold absDef; rw [hN, map_div₀, map_pow]
  have hc0 : w (a 0 / a 2) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (hwa 0) (hwa 2)
  have h_le_hyp_11674 : w (artinGaloisDef_44 a / a 2 ^ 8) ≤ w (a 0 / a 2) ^ 8 := by
    simp only [map_div₀, map_pow, div_pow]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    show w (a 0 ^ 8 - a 1 ^ 8) ≤ _
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_pow, map_pow, ← matrix_linear_le_lem_662, max_self]
  have hlt : w (artinGaloisDef_44 a / a 2 ^ 8) < w (a 0 / a 2) ^ 8 :=
    lt_of_le_of_ne h_le_hyp_11674 (by rw [← hnb, ← mvpoly_poly_supp_mem_lem_114]; exact hb)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
  have hmax : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := fun i j =>
    hq ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (i, j))
  have h_eq_hyp_6708 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp
  have hqw : w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) ≠ 0 := fun h0 => h_eq_hyp_6708 (le_antisymm ((hmax 0 1).trans h0.le) zero_le)
  have polynomial_rings_eq_lem_1442 : mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hqw
  have hep : tensor_liouville_eq_lem D w a = w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 / a 2 ^ 2) := by
    unfold tensor_liouville_eq_lem; rw [hq, hN, map_div₀, map_pow]
  obtain ⟨s, hR, hz, -⟩ := IsConvexMeasureExistsPred82
  have h_step_hyp_57970 : tensor_liouville_eq_lem D w (fourCycleEndpoints s a) = tensor_liouville_eq_lem D w a ∧ absDef w (fourCycleEndpoints s a) = absDef w a ∧
      polynomial_rings_eq_lem_2 D w (fourCycleEndpoints s a) = polynomial_rings_eq_lem_2 D w a ∧ IsCoreArithmeticEqPred w (fourCycleEndpoints s a) = w (a 0 / a 2) := by
    cases s
    · exact ⟨rfl, rfl, rfl, hem⟩
    · refine ⟨artin_galois_eq_lem_3250 _ _, artin_galois_eq_lem_5840 _ heq, artin_galois_eq_lem_9132 _ _, ?_⟩
      have hR' : CombinatoricsGraphNs72 D w δ (core_arithmetic_prop_lem_170 a) := hR
      unfold CombinatoricsGraphNs72 at hR'
      rw [if_neg (by rw [h_step_hyp_55314]; exact lt_irrefl _), artin_galois_lt_lem_60] at hR'
      show IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 a) = _
      rw [h_step_hyp_55314, ← hem, hR'.1]
  obtain ⟨hs1, det_eq_lem_132, h_le_hyp_13608, h_le_hyp_1842⟩ := h_step_hyp_57970
  unfold IsCoreArithmeticLtPred20 at hz
  have hpos : coreArithmeticDef D w (fourCycleEndpoints s a) ≤ X ^ 2 := hz ▸ le_max_of_le_left (le_max_right _ _)
  have h_le_hyp_4400 : (polynomial_rings_eq_lem_2 D w a * tensor_liouville_eq_lem D w a) ^ 2 ≤ X ^ 2 := by
    rw [← hs1, ← h_le_hyp_13608]; exact hz ▸ le_max_of_le_left (le_max_left _ _)
  have h4 : w 4 < 1 := (artin_galois_le_lem_3478 hw).1.trans_lt hw
  obtain ⟨m, hm0, hmw, h_lt_hyp_2150⟩ : ∃ m : F, m ≠ 0 ∧
      w m = max (w (artinGaloisDef_44 a / a 2 ^ 8)) (w 4 * w (a 0 / a 2) ^ 8) ∧ w m < w (a 0 / a 2) ^ 8 := by
    rcases le_total (w (artinGaloisDef_44 a / a 2 ^ 8)) (w 4 * w (a 0 / a 2) ^ 8) with h | h
    · refine ⟨4 * (a 0 / a 2) ^ 8, ?_, ?_, ?_⟩
      · exact mul_ne_zero (by norm_num) (pow_ne_zero _ (div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 2)))
      · rw [max_eq_right h, map_mul, map_pow]
      · rw [map_mul, map_pow]
        exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr hc0) 8) h4
    · exact ⟨artinGaloisDef_44 a / a 2 ^ 8, div_ne_zero hbe (pow_ne_zero _ (coeff_ne_zero_of_val_lem 2)), (max_eq_left h).symm, hlt⟩
  have h_lt_hyp_114 : coreArithmeticDef D w (fourCycleEndpoints s a) = w ((mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 / a 2 ^ 2) ^ 4 * (artinGaloisDef_44 a / a 2 ^ 8) ^ 2 /
      ((a 0 / a 2) ^ 4 * m)) := by
    unfold coreArithmeticDef; rw [hs1, det_eq_lem_132, h_le_hyp_1842, hep, hnb, ← hmw]; simp only [map_mul, map_div₀, map_pow]
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have hg : artinGaloisDef_44 a / a 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (coeff_ne_zero_of_val_lem 3))
  have val_fld_1674 := artin_galois_le_lem_2160 hap hw hg hh
  have val_fld_2826 := artin_galois_le_lem_3720 hap hh
  rw [artin_galois_eq_lem_3450 δ heq coeff_ne_zero_of_val_lem hbe]
  set E2 := δ (artinGaloisDef_44 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) / (artinGaloisDef_44 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) -
    δ (artinGaloisDef_44 a / a 3 ^ 8) / (artinGaloisDef_44 a / a 3 ^ 8) + 8 * (δ (a 1 / a 3) / (a 1 / a 3)) with h_step_hyp_27428
  set CoreArithmeticNs3744 := δ (a 1 / a 3)⁻¹ / (a 1 / a 3)⁻¹ + δ (a 1 / a 3) / (a 1 / a 3) with h_step_hyp_53016
  have f1 : w (mvpoly_poly_coeff_ne_zero_lem D a 3 1 / mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hqw)).mpr (hmax 3 1)
  have linear_recurrence_eq_lem_228 : w (a 2 / a 3) = 1 := by rw [map_div₀, h23, div_self (hwa 3)]
  have linear_recurrence_eq_lem_836 : w (a 0 / a 1) = 1 := by rw [map_div₀, matrix_linear_le_lem_662, div_self (hwa 1)]
  have linear_recurrence_iff_lem_14 : w (a 0 / a 2) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr (hwa 2))).mpr hle
  have hne' := coeff_ne_zero_of_val_lem
  have h0 := coeff_ne_zero_of_val_lem 0; have h1 := coeff_ne_zero_of_val_lem 1; have h2 := coeff_ne_zero_of_val_lem 2; have h3 := coeff_ne_zero_of_val_lem 3
  refine Valuation.map_add_lt _ ?_ ?_
  ·
    have key : (artinGaloisDef_44 a * lam D a ^ 2 * E2 / (2 * a 1 ^ 4 * a 3 ^ 4)) ^ 2 =
        (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 / a 2 ^ 2) ^ 4 * (artinGaloisDef_44 a / a 2 ^ 8) ^ 2 / ((a 0 / a 2) ^ 4 * m) *
        ((mvpoly_poly_coeff_ne_zero_lem D a 3 1 / mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) ^ 4 * (E2 / 2) ^ 2 * (a 2 / a 3) ^ 12 * (a 0 / a 1) ^ 12 *
          (m / (a 0 / a 2) ^ 8)) := by
      unfold lam
      field_simp
    have f2 : w (E2 / 2) ≤ 1 := by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr core_arithmetic_exists_lem_718)).mpr val_fld_1674
    have linear_recurrence_eq_lem_360 : w (m / (a 0 / a 2) ^ 8) < 1 := by
      rw [map_div₀, map_pow]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.mpr hc0) 8)).mpr h_lt_hyp_2150
    have hr : w ((mvpoly_poly_coeff_ne_zero_lem D a 3 1 / mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) ^ 4 * (E2 / 2) ^ 2 * (a 2 / a 3) ^ 12 *
        (a 0 / a 1) ^ 12 * (m / (a 0 / a 2) ^ 8)) < 1 := by
      simp only [map_mul, map_pow, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one₀ (pow_le_one₀ zero_le f1) zero_le
        (pow_le_one₀ zero_le f2))) linear_recurrence_eq_lem_360
    have hP : 0 < w ((mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 / a 2 ^ 2) ^ 4 * (artinGaloisDef_44 a / a 2 ^ 8) ^ 2 /
        ((a 0 / a 2) ^ 4 * m)) := by
      refine zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ?_)
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero polynomial_rings_eq_lem_1442 (pow_ne_zero _ h2)))
        (pow_ne_zero _ (div_ne_zero hbe (pow_ne_zero _ h2))))
        (mul_ne_zero (pow_ne_zero _ (div_ne_zero h0 h2)) hm0)
    have hsq : w (artinGaloisDef_44 a * lam D a ^ 2 * E2 / (2 * a 1 ^ 4 * a 3 ^ 4)) ^ 2 < X ^ 2 := by
      rw [← map_pow, key, map_mul]
      exact (mul_lt_of_lt_one_right hP hr).trans_le (h_lt_hyp_114 ▸ hpos)
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  ·
    have key : -4 * CoreArithmeticNs3744 * a 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 / (a 1 ^ 6 * a 3 ^ 5) =
        mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 2 ^ 2 * (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 / a 2 ^ 2) *
        ((mvpoly_poly_coeff_ne_zero_lem D a 3 1 / mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) * (a 0 / a 1) ^ 6 * (a 2 / a 3) ^ 5 * (a 0 / a 2) *
          (-4 * CoreArithmeticNs3744)) := by
      field_simp
    have g1 : w (-4 * CoreArithmeticNs3744) < 1 := by
      rw [map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (h4.le)).trans_lt (val_fld_2826.trans_lt hw)
    have hr : w ((mvpoly_poly_coeff_ne_zero_lem D a 3 1 / mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) * (a 0 / a 1) ^ 6 * (a 2 / a 3) ^ 5 * (a 0 / a 2) *
        (-4 * CoreArithmeticNs3744)) < 1 := by
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, one_pow, one_pow, mul_one,
        mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one₀ f1 zero_le linear_recurrence_iff_lem_14)) g1
    have hp0 : 0 < w (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 2 ^ 2) * w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 / a 2 ^ 2) := by
      refine zero_lt_iff.mpr (mul_ne_zero ?_ ?_) <;> rw [map_div₀, map_pow] <;>
        exact div_ne_zero (by assumption) (pow_ne_zero _ (hwa 2))
    have hnn : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 2 ^ 2) ≤ polynomial_rings_eq_lem_2 D w a := by
      unfold polynomial_rings_eq_lem_2
      rw [hN, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have h_le_hyp_11450 : polynomial_rings_eq_lem_2 D w a * tensor_liouville_eq_lem D w a ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h_le_hyp_4400
    rw [key, map_mul, map_mul]
    calc w (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 2 ^ 2) * w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 / a 2 ^ 2) * _
        < w (mvpoly_poly_coeff_ne_zero_lem D a 0 1 / a 2 ^ 2) * w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 / a 2 ^ 2) :=
          mul_lt_of_lt_one_right hp0 hr
      _ ≤ polynomial_rings_eq_lem_2 D w a * tensor_liouville_eq_lem D w a := by rw [hep]; exact mul_le_mul' hnn le_rfl
      _ ≤ X := h_le_hyp_11450

theorem artin_galois_lt_lem_714 [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (h_exists_hyp_20 : CoreArithmeticOneNs D a) (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D w δ a X)
    (hb : absDef w a ≠ matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 8) : w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 a) - coreArithmeticDef_576 D δ a) < X := by
  have matrix_linear_le_lem_662 := artin_galois_eq_lem_5440 (w := w) h_exists_hyp_20.eq hb
  have h_eq_hyp_8650 : (core_arithmetic_prop_lem_170 a) 0 ^ 8 + (core_arithmetic_prop_lem_170 a) 3 ^ 8 = (core_arithmetic_prop_lem_170 a) 1 ^ 8 + (core_arithmetic_prop_lem_170 a) 2 ^ 8 := by
    show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -h_exists_hyp_20.eq
  have h23 : w (a 2) = w (a 3) :=
    artin_galois_eq_lem_5440 (w := w) (a := core_arithmetic_prop_lem_170 a) h_eq_hyp_8650 (by rw [artin_galois_eq_lem_5840 w h_exists_hyp_20.eq, artin_galois_eq_lem_8612]; exact hb)
  have hbe : artinGaloisDef_44 a ≠ 0 := sub_ne_zero.mpr h_exists_hyp_20.off.1
  rcases le_total (w (a 0)) (w (a 2)) with hle | hle
  · exact artin_galois_lt_lem_250 hw hap h_exists_hyp_20.eq h_exists_hyp_20.ne hbe (h_exists_hyp_20.core_arithmetic_exists_lem_1016 0 1 (by decide)) IsConvexMeasureExistsPred82 matrix_linear_le_lem_662 h23 hle hb
  · have := artin_galois_lt_lem_250 (a := core_arithmetic_prop_lem_170 a) hw hap h_eq_hyp_8650 (fun i => by fin_cases i <;> exact h_exists_hyp_20.ne _)
      (by rw [artin_galois_eq_lem_448 h_exists_hyp_20.eq]; exact hbe) (h_exists_hyp_20.core_arithmetic_exists_lem_1016 2 3 (by decide)) (artin_galois_prop_lem_2206 IsConvexMeasureExistsPred82) h23 matrix_linear_le_lem_662
      hle (by rw [artin_galois_eq_lem_5840 w h_exists_hyp_20.eq, artin_galois_eq_lem_8612]; exact hb)
    rwa [artin_galois_lt_lem_60, Valuation.map_sub_swap] at this

theorem artin_galois_prop_lem_2484 [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (h_exists_hyp_20 : CoreArithmeticOneNs D a)
    (h : Full D w δ a X) : Full D w δ (core_arithmetic_prop_lem_170 a) X := by
  obtain ⟨IsConvexMeasureExistsPred82, matrix_eq_of_mvpoly_poly_lem_14⟩ := h
  refine ⟨artin_galois_prop_lem_2206 IsConvexMeasureExistsPred82, ?_⟩
  rw [artin_galois_eq_lem_5840 w h_exists_hyp_20.eq, artin_galois_eq_lem_8612]
  by_cases hb : absDef w a = matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 8
  · exact Or.inl hb
  right
  rcases matrix_eq_of_mvpoly_poly_lem_14 with h | h
  · exact absurd h hb
  rw [← h]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [h]
  exact artin_galois_lt_lem_714 hw hap h_exists_hyp_20 IsConvexMeasureExistsPred82 hb

end ArtinGaloisNs2134

theorem ArtinGaloisNs2134 : IsCoreArithmeticExistsPred20 := by
  intro K F _ _ _ _ _ D S a z X _ h_exists_hyp_20 L hF hS
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  obtain ⟨hX, matrix_linear_eq_lem_1488, h0, hd⟩ := hF
  exact ⟨⟨hX, matrix_linear_eq_lem_1488, ArtinGaloisNs2134.artin_galois_prop_lem_2484 h2 S.matrix_linear_eq_lem_1908 h_exists_hyp_20 h0,
    fun d => ArtinGaloisNs2134.artin_galois_prop_lem_2484 (ArtinGaloisNs2134.artin_galois_ne_zero_lem_644 S h2 d) (S.ap d) h_exists_hyp_20 (hd d)⟩,
    ArtinGaloisNs2134.artin_galois_prop_lem_1004 hS⟩

end Arithmetic2.ArtinGaloisNs1284
