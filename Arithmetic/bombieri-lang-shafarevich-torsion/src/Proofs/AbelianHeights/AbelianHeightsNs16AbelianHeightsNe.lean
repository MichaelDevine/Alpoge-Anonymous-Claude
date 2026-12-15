import Proofs.AbelianHeights.AbelianHeightsNs16DefsAbelianHeightsExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace ArtinGaloisNs1088
variable {K : Type} [Field K]

theorem abelian_heights_ne_zero_lem_360 (x : Option K) : mvpolyPolyMatrixDef_112 x ≠ 0 := by
  cases x with
  | none => exact fun h => one_ne_zero (congrFun h 0)
  | some a => exact fun h => one_ne_zero (congrFun h 1)

theorem abelian_heights_ne_zero_lem_34 (x : Option K) : IsAbelianHeightsExistsPred68 (mvpolyPolyMatrixDef_112 x) = x := by cases x <;> simp [IsAbelianHeightsExistsPred68, mvpolyPolyMatrixDef_112]

theorem abelian_heights_exists_lem_40 {c : K} (hc : c ≠ 0) (v : Fin 2 → K) : IsAbelianHeightsExistsPred68 (c • v) = IsAbelianHeightsExistsPred68 v := by
  simp [IsAbelianHeightsExistsPred68, hc, mul_div_mul_left]

theorem artin_galois_ne_zero_lem_280 {v : Fin 2 → K} (core_arithmetic_eq_lem_15176 : v ≠ 0) : ∃ c : K, c ≠ 0 ∧ mvpolyPolyMatrixDef_112 (IsAbelianHeightsExistsPred68 v) = c • v := by
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 => core_arithmetic_eq_lem_15176 (funext fun i => by fin_cases i <;> simp [h, h0])
    exact ⟨(v 0)⁻¹, inv_ne_zero h0, funext fun i => by fin_cases i <;> simp [IsAbelianHeightsExistsPred68, mvpolyPolyMatrixDef_112, h, h0]⟩
  · exact ⟨(v 1)⁻¹, inv_ne_zero h, funext fun i => by fin_cases i <;> simp [IsAbelianHeightsExistsPred68, mvpolyPolyMatrixDef_112, h, div_eq_inv_mul]⟩

theorem witt_subspace_prop_lem_2 (u : GL (Fin 2) K) (v : Fin 2 → K) : (u⁻¹).1.mulVec (u.1.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

theorem abelian_heights_ne_zero_of_matrix_lem (u : GL (Fin 2) K) {v : Fin 2 → K} (core_arithmetic_eq_lem_15176 : v ≠ 0) : u.1.mulVec v ≠ 0 := fun h =>
  core_arithmetic_eq_lem_15176 (by rw [← witt_subspace_prop_lem_2 u v, h, Matrix.mulVec_zero])

def matrix_linear_eq_lem_120 (u : GL (Fin 2) K) (x : Option K) : Option K := IsAbelianHeightsExistsPred68 (u.1.mulVec (mvpolyPolyMatrixDef_112 x))

theorem abelian_heights_eq_lem_858 (u : GL (Fin 2) K) {v : Fin 2 → K} (core_arithmetic_eq_lem_15176 : v ≠ 0) : matrix_linear_eq_lem_120 u (IsAbelianHeightsExistsPred68 v) = IsAbelianHeightsExistsPred68 (u.1.mulVec v) := by
  obtain ⟨c, hc, h⟩ := artin_galois_ne_zero_lem_280 core_arithmetic_eq_lem_15176
  rw [matrix_linear_eq_lem_120, h, Matrix.mulVec_smul, abelian_heights_exists_lem_40 hc]

theorem inj_eq_lem_198 (u : GL (Fin 2) K) : Function.Injective (matrix_linear_eq_lem_120 u) :=
  Function.LeftInverse.injective (g := matrix_linear_eq_lem_120 u⁻¹) fun x => by
    rw [matrix_linear_eq_lem_120.eq_1 u, abelian_heights_eq_lem_858 _ (abelian_heights_ne_zero_of_matrix_lem u (abelian_heights_ne_zero_lem_360 x)), witt_subspace_prop_lem_2, abelian_heights_ne_zero_lem_34]

end ArtinGaloisNs1088

theorem abelian_heights_eq_lem_1660 : LinearRecurrenceNs110 → MatrixLinearNs2616 → IsFinrankCardExistsPred22 := by
  intro abelian_heights_eq_lem_2914 val_fld_1812 de hde K _ _ f T
  obtain ⟨C, -, abelian_heights_eq_lem_2914⟩ := abelian_heights_eq_lem_2914 de hde
  have i0 : 0 ≤ ⨅ u : GL (Fin 2) K, logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 u f.F f.G) := Real.iInf_nonneg fun _ => logHeight_nonneg _
  obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ u : GL (Fin 2) K, logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 u f.F f.G)))
  obtain ⟨g, h₁, h₂, h₃⟩ := val_fld_1812 de hde K f u
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast finrank_pos
  refine ⟨le_add_of_nonneg_right i0, g, T.image (ArtinGaloisNs1088.matrix_linear_eq_lem_120 u), h₂, ?_, card_image_of_injective _ (ArtinGaloisNs1088.inj_eq_lem_198 u),
    fun x' hx' => ?_⟩
  · rw [h₁, h₂, size]; linarith
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    refine ⟨x, hx, ?_⟩
    rw [abelian_heights_eq_lem_1628, abelian_heights_eq_lem_1628, ArtinGaloisNs1088.matrix_linear_eq_lem_120, (abelian_heights_eq_lem_2914 K g _ (ArtinGaloisNs1088.abelian_heights_ne_zero_of_matrix_lem u (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x))).2.2.2.2.2,
      (h₃ _).2 (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x)]

theorem linear_recurrence_eq_lem_6 : PolynomialRingsNs1186 := by
  intro K L _ _ σ σ' a b c e X hX coeff_ne_zero_of_val_lem h
  obtain ⟨p, hp, q, hq, r, hr, polynomialRingsDef_1072, pr, submoduleMatrixMatrixDef_2⟩ := two_lt_card.1 hX
  have d : (!![q - r, -p * (q - r); q - p, -r * (q - p)] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of, show (q - r) * (-r * (q - p)) - -p * (q - r) * (q - p) = (q - r) * (q - p) * (p - r) by
      ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 submoduleMatrixMatrixDef_2) (sub_ne_zero.2 polynomialRingsDef_1072.symm)) (sub_ne_zero.2 pr)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, fun x hx t ht => ?_⟩
  have v0 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 0 = (x - p) * (q - r) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have v1 : (Matrix.GeneralLinearGroup.mkOfDetNeZero _ d).1.mulVec ![x, 1] 1 = (x - r) * (q - p) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [IsAbelianHeightsExistsPred68, v0, v1] at ht
  split_ifs at ht with h0
  obtain rfl := Option.some.inj ht
  have z : (!![σ x * σ' x, σ x, σ' x, 1; σ p * σ' p, σ p, σ' p, 1; σ q * σ' q, σ q, σ' q, 1; σ r * σ' r, σ r, σ' r, 1] :
      Matrix (Fin 4) (Fin 4) L).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨![a, b, c, e], fun h0 => coeff_ne_zero_of_val_lem
      ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2, congrFun h0 3⟩, funext fun i => ?_⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · linear_combination h x hx
    · linear_combination h p hp
    · linear_combination h q hq
    · linear_combination h r hr
  rw [map_div₀, map_div₀, div_eq_div_iff ((_root_.map_ne_zero σ).2 h0) ((_root_.map_ne_zero σ').2 h0)]
  simp only [map_mul, map_sub]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] at z
  first | linear_combination z | linear_combination -z

theorem linear_recurrence_eq_lem_228 : SchemesCurvesNs582 → IsFinrankCardExistsPred → IsFinrankCardExistsPred2 → IsFinrankCardExistsPred22 → ∀ de, MatrixLinearNs1690 de := by
  intro val_fld_5732 finrank_lt_lem_40 core_arithmetic_eq_lem_23218 abelian_heights_eq_lem_1660 de hde matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨C, hC, sup⟩ := val_fld_5732 de hde
  obtain ⟨c₀, ha⟩ := finrank_lt_lem_40 de C hde hC sup matrix_linear_mem_of_mvpoly_poly_lem_134
  have hb := core_arithmetic_eq_lem_23218 de C hde hC sup
  set c₁ := c₀ + 1024 with hc₁
  obtain ⟨A, hA⟩ : ∃ A, A = (de * c₁) ^ 1080 := ⟨_, rfl⟩
  have PolynomialRingsNs498 : 0 < A := by rw [hA]; exact pow_pos (Nat.mul_pos (by omega) (by omega)) _
  refine ⟨2 * A, by omega, ?_⟩
  suffices h : ∀ (d : ℕ) (K : Type) [Field K] [NumberField K] (f : AbelianHeightsNs180 K de) (T : Finset (Option K)),
      finrank ℚ K = d → (∀ x ∈ T, logHeightDef_4 f x ≤ size f / (2 * A * d ^ 1080 : ℕ)) → T.card ≤ 2 * A * d ^ 1080 by
    intro K _ _ f T hT
    exact_mod_cast h _ K f T rfl fun x hx => by simpa using hT x hx
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ f₀ T₀ hd hT₀
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := abelian_heights_eq_lem_1660 de hde K f₀ T₀
  have d0 : 0 < d := hd ▸ finrank_pos
  have hT : ∀ x ∈ T, logHeightDef_4 f x ≤ size f / (2 * A * d ^ 1080 : ℕ) := fun x hx => by
    obtain ⟨y, hy, e⟩ := e₄ x hx
    rw [e, e₁]; exact hT₀ y hy
  have s0 : 0 ≤ size f := by rw [e₁]; exact (Nat.cast_nonneg _).trans hs
  rw [← e₃]
  obtain ⟨W, hW⟩ : ∃ W, W = de ^ (Nat.log de (c₁ * d) + 1) := ⟨_, rfl⟩
  have W₁ : c₁ * d ≤ W := by rw [hW]; exact (Nat.lt_pow_succ_log_self (by omega) _).le
  have W₂ : W ≤ de * c₁ * d := by
    rw [hW, pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.mul_pos (by omega) d0).ne')
  have CoreArithmeticNs2152 : 0 < W := lt_of_lt_of_le (Nat.mul_pos (by omega) d0) W₁
  have W₃ : ∀ j ≤ 1080, W ^ j ≤ A * d ^ 1080 := fun j hj =>
    (Nat.pow_le_pow_right CoreArithmeticNs2152 hj).trans (by rw [hA, ← mul_pow]; exact Nat.pow_le_pow_left W₂ _)
  have matrix_linear_le_lem_2338 : ∀ x ∈ T, logHeightDef_4 f x ≤ size f / W ^ 1000 := fun x hx => (hT x hx).trans (by
    refine div_le_div_of_nonneg_left s0 (pow_pos (Nat.cast_pos.2 CoreArithmeticNs2152) _) ?_
    rw [← Nat.cast_pow, Nat.cast_le, mul_assoc]
    have := W₃ 1000 (by norm_num)
    omega)
  rw [mul_assoc]
  by_cases mvpolyPolyDef_720 : ∀ σ σ' : K →+* AlgebraicNumbers, σ ≠ σ' → ¬ MatrixLinearReductionNs σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)
  · have a := ha K f T _ W hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ matrix_linear_le_lem_2338 mvpolyPolyDef_720
    have b := W₃ 1041 (by norm_num)
    omega
  push Not at mvpolyPolyDef_720
  obtain ⟨σ, σ', hσ, mvpolyPolyDef_720⟩ := mvpolyPolyDef_720
  rcases hb K f T _ W σ σ' hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ matrix_linear_le_lem_2338 hσ mvpolyPolyDef_720 with
    a | ⟨K', _, _, f', T', k₁, k₂, k₃⟩
  · have b := W₃ 673 (by norm_num)
    omega
  have h_finrank_lt_hyp_26 : 0 < finrank ℚ K' := finrank_pos
  have p : 2 * finrank ℚ K' ^ 1080 ≤ d ^ 1080 := by
    rw [pow_succ' _ 1079, pow_succ' d 1079, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have p' : 2 * A * finrank ℚ K' ^ 1080 ≤ A * d ^ 1080 := by
    rw [mul_comm 2 A, mul_assoc]; exact Nat.mul_le_mul_left _ p
  have q := ih _ (by omega) K' f' T' rfl fun x hx => by
    refine (k₃ ((2 * A * d ^ 1080 : ℕ) : ℝ)⁻¹ (inv_nonneg.2 (Nat.cast_nonneg _))
      (fun x hx => by rw [← div_eq_inv_mul]; exact hT x hx) x hx).trans ?_
    rw [← div_eq_inv_mul]
    refine div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (abelian_heights_eq_lem_1660 de hde K' f' ∅).1)
      (Nat.cast_pos.2 (Nat.mul_pos (by omega) (pow_pos h_finrank_lt_hyp_26 _))) (Nat.cast_le.2 (p'.trans ?_))
    rw [mul_assoc]; omega
  have b := W₃ 672 (by norm_num)
  omega

end MatrixLinearNs184.AbelianHeightsNs16
