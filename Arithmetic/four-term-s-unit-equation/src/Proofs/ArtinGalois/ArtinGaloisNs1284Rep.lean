import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace ArtinGaloisNs216


theorem rep {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [matrixLinearDef_900, IsPolynomialRingsIffPred48]

theorem artin_galois_eq_lem_9110 (r : ℝ) (n : ℤ) :
    matrixLinearDef_900 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [matrixLinearDef_900]

theorem artin_galois_ne_zero_lem_282 (r : ℝ) (n : ℤ) :
    IsPolynomialRingsIffPred48 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [IsPolynomialRingsIffPred48]

theorem artin_galois_lt_of_ideal_norm_ideal_lem (r s : ℝ) (m n : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ m < n := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem artin_galois_le_lem_1172 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, artin_galois_eq_lem_9110]

theorem artin_galois_ne_zero_lem_252 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, artin_galois_ne_zero_lem_282]
  ring


section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem core_arithmetic_iff_lem_402 (w : Valuation F Γ) (a : Fin 4 → F) :
    norm_le_lem w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem artin_galois_eq_lem_1660 (w : Valuation F Γ) (a : Fin 4 → F) : norm_le_lem w (core_arithmetic_prop_lem_170 a) = norm_le_lem w a := by
  rw [core_arithmetic_iff_lem_402, core_arithmetic_iff_lem_402]; simp [core_arithmetic_prop_lem_170, max_comm]

theorem artin_galois_eq_lem_6938 (w : Valuation F Γ) (a : Fin 4 → F) :
    IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 a) = max (w (a 2)) (w (a 3)) / norm_le_lem w a := by
  rw [IsCoreArithmeticEqPred, artin_galois_eq_lem_1660]; simp [core_arithmetic_prop_lem_170]

theorem artin_galois_lt_lem_60 (a : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 a) = a := by
  funext i; fin_cases i <;> rfl

theorem artin_galois_le_lem_1918 (w : Valuation F Γ) : w 2 ≤ 1 := by
  have : (2 : F) = 1 + 1 := by norm_num
  rw [this]; exact (Valuation.map_add w 1 1).trans (by simp)

theorem artin_galois_le_lem_1164 (w : Valuation F Γ) : w 4 = w 2 ^ 2 := by
  rw [← map_pow]; norm_num

theorem artin_galois_ne_zero_lem_274 (w : Valuation F Γ) : w 4 ≤ 1 := by
  rw [artin_galois_le_lem_1164]; exact pow_le_one₀ zero_le (artin_galois_le_lem_1918 w)

theorem artin_galois_ne_zero_lem_90 (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) : norm_le_lem w a ≠ 0 := by
  rw [core_arithmetic_iff_lem_402]; intro h0
  have : w (a 0) ≤ 0 := h0 ▸ le_max_of_le_left (le_max_left _ _)
  exact h 0 ((Valuation.zero_iff w).mp (le_antisymm this zero_le))

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem artin_galois_eq_lem_238 (a : Fin 4 → F) : fourCycleEndpoints false a = a := rfl
theorem artin_galois_eq_lem_7228 (a : Fin 4 → F) : fourCycleEndpoints true a = core_arithmetic_prop_lem_170 a := rfl

theorem artin_galois_ne_zero_lem_158 (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) : norm_le_lem w (fourCycleEndpoints s a) = norm_le_lem w a := by
  cases s
  · rfl
  · exact artin_galois_eq_lem_1660 w a

theorem artin_galois_eq_lem_6622 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (s : Bool)
    (hR : CombinatoricsGraphNs72 D w δ (fourCycleEndpoints s a)) : IsCoreArithmeticEqPred w (fourCycleEndpoints s a) = matrix_linear_eq_of_mvpoly_poly_lem_4 w a := by
  have hN : 0 < norm_le_lem w a := zero_lt_iff.mpr (artin_galois_ne_zero_lem_90 w a ha)
  have hM : norm_le_lem w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := core_arithmetic_iff_lem_402 w a
  have hem : IsCoreArithmeticEqPred w a = max (w (a 0)) (w (a 1)) / norm_le_lem w a := rfl
  have h_step_hyp_8160 := artin_galois_eq_lem_6938 w a
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / norm_le_lem w a := rfl
  set p := max (w (a 0)) (w (a 1))
  set q := max (w (a 2)) (w (a 3))
  have matrix_linear_eq_lem_8968 : p ≤ norm_le_lem w a := hM ▸ le_max_left _ _
  have h_step_hyp_20832 : q ≤ norm_le_lem w a := hM ▸ le_max_right _ _
  cases s
  · rw [artin_galois_eq_lem_238] at hR ⊢
    rw [hem, mvpoly_poly_supp_mem_lem_114]; congr 1
    unfold CombinatoricsGraphNs72 at hR
    split_ifs at hR with h
    · rw [hem, div_lt_one₀ hN] at h
      have : p < q := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      exact (min_eq_left this.le).symm
    · rw [hem, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [h_step_hyp_8160, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm matrix_linear_eq_lem_8968 h, h1, min_self]
  · rw [artin_galois_eq_lem_7228] at hR ⊢
    rw [h_step_hyp_8160, mvpoly_poly_supp_mem_lem_114]; congr 1
    unfold CombinatoricsGraphNs72 at hR
    split_ifs at hR with h
    · rw [h_step_hyp_8160, div_lt_one₀ hN] at h
      have : q < p := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact h
        · exact absurd h (lt_irrefl _)
      exact (min_eq_right this.le).symm
    · rw [h_step_hyp_8160, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [artin_galois_lt_lem_60, hem, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm h_step_hyp_20832 h, h1, min_self]

theorem artin_galois_eq_lem_7726 (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    artinGaloisDef_44 a = a 2 ^ 8 - a 3 ^ 8 := by
  rw [artinGaloisDef_44]; linear_combination heq

theorem artin_galois_eq_lem_2892 (w : Valuation F Γ) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (s : Bool) : absDef w (fourCycleEndpoints s a) = absDef w a := by
  cases s
  · rfl
  · rw [artin_galois_eq_lem_7228, absDef, absDef, artin_galois_eq_lem_1660, artin_galois_eq_lem_7726 a heq]; rfl

theorem core_arithmetic_eventually_of_cont_lem (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : MatrixLinearExpansionNs w a) :
    w (a 0) = w (a 1) ∧ w (a 2) = w (a 3) := by
  have hN : 0 < norm_le_lem w a := zero_lt_iff.mpr (artin_galois_ne_zero_lem_90 w a ha)
  have h_le_hyp_6158 : 0 < norm_le_lem w a ^ 8 := pow_pos hN 8
  set m := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3)))
  have hb : w (artinGaloisDef_44 a) < m ^ 8 := by
    have h1 : absDef w a < (m / norm_le_lem w a) ^ 8 :=
      lt_of_lt_of_le hn (mul_le_of_le_one_left zero_le (artin_galois_ne_zero_lem_274 w))
    rw [absDef, div_pow] at h1
    exact (div_lt_div_iff_of_pos_right h_le_hyp_6158).mp h1
  have key : ∀ x y : F, artinGaloisDef_44 a = x ^ 8 - y ^ 8 → m ≤ max (w x) (w y) → w x = w y := by
    intro x y hxy hm
    by_contra coeff_ne_zero_of_val_lem
    have h_eq_hyp_6716 : m ^ 8 ≤ max (w x) (w y) ^ 8 := pow_le_pow_left₀ zero_le hm 8
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · have h_dvd_hyp_98 : w (x ^ 8) < w (y ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_right _ h_dvd_hyp_98, map_pow] at hb
      rw [max_eq_right h.le] at h_eq_hyp_6716; exact absurd (lt_of_lt_of_le hb h_eq_hyp_6716) (lt_irrefl _)
    · have h_dvd_hyp_98 : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_left _ h_dvd_hyp_98, map_pow] at hb
      rw [max_eq_left h.le] at h_eq_hyp_6716; exact absurd (lt_of_lt_of_le hb h_eq_hyp_6716) (lt_irrefl _)
  exact ⟨key _ _ rfl (min_le_left _ _), key _ _ (artin_galois_eq_lem_7726 a heq) (min_le_right _ _)⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem artin_galois_lt_lem_512 (a : Fin 4 → F) (k : Fin 4) : core_arithmetic_prop_lem_170 a k = a (![2, 3, 0, 1] k) := by
  fin_cases k <;> rfl

theorem artin_galois_eq_lem_9156 (w : Valuation F Γ) (a : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 a) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
  apply Finset.sup_le
  rintro ⟨i, j⟩ -
  have : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 a) i j = mvpoly_poly_coeff_ne_zero_lem D a (![2, 3, 0, 1] i) (![2, 3, 0, 1] j) := by
    simp only [mvpoly_poly_coeff_ne_zero_lem, artin_galois_lt_lem_512]
  rw [this]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (_, _))

theorem artin_galois_eq_lem_310 (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    tensor_liouville_eq_lem D w (fourCycleEndpoints s a) = tensor_liouville_eq_lem D w a := by
  cases s
  · rfl
  · rw [artin_galois_eq_lem_7228, tensor_liouville_eq_lem, tensor_liouville_eq_lem, artin_galois_eq_lem_1660]
    congr 1
    apply le_antisymm (artin_galois_eq_lem_9156 w a)
    have := artin_galois_eq_lem_9156 (D := D) w (core_arithmetic_prop_lem_170 a)
    rwa [artin_galois_lt_lem_60] at this

theorem artin_galois_eq_lem_9210 (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    polynomial_rings_eq_lem_2 D w (fourCycleEndpoints s a) = polynomial_rings_eq_lem_2 D w a := by
  cases s
  · rfl
  · rw [artin_galois_eq_lem_7228, polynomial_rings_eq_lem_2, polynomial_rings_eq_lem_2, artin_galois_eq_lem_1660, max_comm]; rfl

theorem artin_galois_le_lem_3524 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 := by
  have hN : 0 < norm_le_lem w a ^ 2 := pow_pos (zero_lt_iff.mpr (artin_galois_ne_zero_lem_90 w a ha)) 2
  rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ hN.ne']
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem artin_galois_eq_lem_6156 (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x * y = a 1 * a 3) :
    card_iff_lem_12 D a ^ 2 =
      (mvpoly_poly_coeff_ne_zero_lem D a 3 1 / y ^ 2) ^ 4 * (artinGaloisDef_44 a / y ^ 8) ^ 2 / ((x / y) ^ 4 * (4 * (x / y) ^ 8)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : card_iff_lem_12 D a = mvpoly_poly_coeff_ne_zero_lem D a 3 1 ^ 2 * artinGaloisDef_44 a / (2 * (a 1 * a 3) ^ 6) := by
    simp only [card_iff_lem_12, lam]; field_simp
  rw [e, ← hxy]; field_simp; ring

theorem artin_galois_le_lem_2476 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h_exists_hyp_20 : CoreArithmeticOneNs D a)
    (hz : IsCoreArithmeticExistsPred4 D w δ a X) (hn : MatrixLinearExpansionNs w a) (h2 : (2 : F) ≠ 0) : w (card_iff_lem_12 D a) ≤ X := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have ha := h_exists_hyp_20.ne
  have hN : 0 < norm_le_lem w a := zero_lt_iff.mpr (artin_galois_ne_zero_lem_90 w a ha)
  obtain ⟨matrix_linear_le_lem_662, h23⟩ := core_arithmetic_eventually_of_cont_lem w a ha h_exists_hyp_20.eq hn
  have hem := artin_galois_eq_lem_6622 w δ a ha s hR
  have hpos : coreArithmeticDef D w (fourCycleEndpoints s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [coreArithmeticDef, hem, artin_galois_eq_lem_2892 w a h_exists_hyp_20.eq, artin_galois_eq_lem_310] at hpos
  rw [max_eq_right hn.le] at hpos
  have hnA : norm_le_lem w a = max (w (a 1)) (w (a 3)) := by rw [core_arithmetic_iff_lem_402, matrix_linear_le_lem_662, h23, max_self, max_self]
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w a = min (w (a 1)) (w (a 3)) / norm_le_lem w a := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, matrix_linear_le_lem_662, h23, max_self, max_self]
  have hep : w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) / norm_le_lem w a ^ 2 ≤ tensor_liouville_eq_lem D w a := by
    rw [div_le_iff₀ (pow_pos hN 2)]; exact artin_galois_le_lem_3524 w a ha 3 1
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 1)
  have h_le_hyp_7358 : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 3)
  have h_ne_zero_hyp_1824 : 0 < matrix_linear_eq_of_mvpoly_poly_lem_4 w a := by
    rw [mvpoly_poly_supp_mem_lem_114]; apply div_pos _ hN
    rcases min_choice (w (a 1)) (w (a 3)) with h | h <;> rw [h] <;> exact zero_lt_iff.mpr ‹_›
  have hden : 0 < matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 4 * (w 4 * matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 8) := by
    have : (0 : Γ) < w 4 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2))
    exact mul_pos (pow_pos h_ne_zero_hyp_1824 4) (mul_pos this (pow_pos h_ne_zero_hyp_1824 8))
  suffices h : w (card_iff_lem_12 D a) ^ 2 ≤ X ^ 2 from
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine le_trans ?_ hpos
  calc w (card_iff_lem_12 D a) ^ 2
      = (w (mvpoly_poly_coeff_ne_zero_lem D a 3 1) / norm_le_lem w a ^ 2) ^ 4 * absDef w a ^ 2 / (matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 4 * (w 4 * matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 8)) := by
        rw [absDef, mvpoly_poly_supp_mem_lem_114, hnA]
        rcases le_total (w (a 1)) (w (a 3)) with h | h
        · rw [min_eq_left h, max_eq_right h, ← map_pow,
            artin_galois_eq_lem_6156 a ha (a 1) (a 3) (ha 1) (ha 3) rfl]
          simp only [map_div₀, map_mul, map_pow]
        · rw [min_eq_right h, max_eq_left h, ← map_pow,
            artin_galois_eq_lem_6156 a ha (a 3) (a 1) (ha 3) (ha 1) (mul_comm _ _)]
          simp only [map_div₀, map_mul, map_pow]
    _ ≤ tensor_liouville_eq_lem D w a ^ 4 * absDef w a ^ 2 / (matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 4 * (w 4 * matrix_linear_eq_of_mvpoly_poly_lem_4 w a ^ 8)) := by
        rw [div_le_div_iff_of_pos_right hden]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hep 4) le_rfl
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

def artinGaloisDef_970 (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 1 0 / a 1) / (2 * a 1 ^ 4 * a 3 ^ 4)
def matrix_linear_le_lem_412 (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 3 2 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)

theorem tot_deg_eq_of_mvpoly_poly_lem_16 (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (h_dvd_hyp_98 : (8 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  apply mul_left_cancel₀ h_dvd_hyp_98
  norm_num at h
  linear_combination h

theorem artin_galois_eq_lem_7686 (a : Fin 4 → F) (h_exists_hyp_20 : CoreArithmeticOneNs D a) (h_dvd_hyp_98 : (8 : F) ≠ 0) : card_iff_lem_12 D a = matrix_linear_le_lem_412 D a - artinGaloisDef_970 D a := by
  have h1 := h_exists_hyp_20.ne 1
  have h3 := h_exists_hyp_20.ne 3
  have hd := tot_deg_eq_of_mvpoly_poly_lem_16 (D := D) a h_exists_hyp_20.eq h_dvd_hyp_98
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : a 1 * a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 3 2 - a 0 ^ 7 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 1 0 = mvpoly_poly_coeff_ne_zero_lem D a 3 1 * artinGaloisDef_44 a := by
    simp only [mvpoly_poly_coeff_ne_zero_lem, artinGaloisDef_44]
    linear_combination (-(a 1 * a 3)) * hd + (a 1 * D (a 3)) * h_exists_hyp_20.eq
  have h_eq_hyp_322 : a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 3 2 / a 3 - a 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 1 0 / a 1 = lam D a * artinGaloisDef_44 a := by
    rw [lam]; field_simp
    linear_combination matrix_linear_eq_of_mvpoly_poly_lem_444
  simp only [card_iff_lem_12, artinGaloisDef_970, matrix_linear_le_lem_412]
  rw [← sub_div, ← mul_sub, h_eq_hyp_322]; ring
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem artin_galois_ne_zero_lem_338 (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) : 0 < w 2 :=
  zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)

theorem prod_le_lem (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : polynomial_rings_eq_lem_2 D w a * tensor_liouville_eq_lem D w a ≤ w 2 * X) (i j : Fin 4) (g : F)
    (hg : w g ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D a 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D a 2 3))) :
    w (mvpoly_poly_coeff_ne_zero_lem D a i j) * w g / (w 2 * norm_le_lem w a ^ 4) ≤ X := by
  have hN : 0 < norm_le_lem w a := zero_lt_iff.mpr (artin_galois_ne_zero_lem_90 w a ha)
  have hN2 : 0 < norm_le_lem w a ^ 2 := pow_pos hN 2
  rw [div_le_iff₀ (mul_pos (artin_galois_ne_zero_lem_338 w h2) (pow_pos hN 4))]
  have hg' : w g ≤ polynomial_rings_eq_lem_2 D w a * norm_le_lem w a ^ 2 := by
    rw [polynomial_rings_eq_lem_2, div_mul_cancel₀ _ hN2.ne']; exact hg
  calc w (mvpoly_poly_coeff_ne_zero_lem D a i j) * w g ≤ (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2) * (polynomial_rings_eq_lem_2 D w a * norm_le_lem w a ^ 2) :=
        mul_le_mul' (artin_galois_le_lem_3524 w a ha i j) hg'
    _ = (polynomial_rings_eq_lem_2 D w a * tensor_liouville_eq_lem D w a) * norm_le_lem w a ^ 4 := by
        rw [show norm_le_lem w a ^ 4 = norm_le_lem w a ^ 2 * norm_le_lem w a ^ 2 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]
    _ ≤ (w 2 * X) * norm_le_lem w a ^ 4 := mul_le_mul' hnn le_rfl
    _ = X * (w 2 * norm_le_lem w a ^ 4) := by simp only [mul_comm, mul_left_comm, mul_assoc]

theorem artin_galois_le_lem_2508 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : polynomial_rings_eq_lem_2 D w a * tensor_liouville_eq_lem D w a ≤ w 2 * X) (matrix_linear_le_lem_662 : w (a 0) = w (a 1)) (hnA : norm_le_lem w a = w (a 3)) :
    w (artinGaloisDef_970 D a) ≤ X * (w (a 1) / w (a 3)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : artinGaloisDef_970 D a = mvpoly_poly_coeff_ne_zero_lem D a 3 1 * mvpoly_poly_coeff_ne_zero_lem D a 1 0 / (2 * a 3 ^ 4) * (a 1 / a 3) * (a 0 / a 1) ^ 7 := by
    simp only [artinGaloisDef_970, lam]; field_simp
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr h1
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 0), matrix_linear_le_lem_662, div_self hw1, one_pow, mul_one,
    map_div₀ w (a 1) (a 3)]
  apply mul_le_mul' _ le_rfl
  have := prod_le_lem w a ha X h2 hnn 3 1 (mvpoly_poly_coeff_ne_zero_lem D a 1 0) (by
    rw [show mvpoly_poly_coeff_ne_zero_lem D a 1 0 = -mvpoly_poly_coeff_ne_zero_lem D a 0 1 by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]
    exact le_max_left _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem artin_galois_le_lem_132 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : polynomial_rings_eq_lem_2 D w a * tensor_liouville_eq_lem D w a ≤ w 2 * X) (h23 : w (a 2) = w (a 3)) (hnA : norm_le_lem w a = w (a 1)) :
    w (matrix_linear_le_lem_412 D a) ≤ X * (w (a 3) / w (a 1)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : matrix_linear_le_lem_412 D a = mvpoly_poly_coeff_ne_zero_lem D a 3 1 * mvpoly_poly_coeff_ne_zero_lem D a 3 2 / (2 * a 1 ^ 4) * (a 3 / a 1) * (a 2 / a 3) ^ 7 := by
    simp only [matrix_linear_le_lem_412, lam]; field_simp
  have h_le_hyp_7358 : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 2), h23, div_self h_le_hyp_7358, one_pow, mul_one,
    map_div₀ w (a 3) (a 1)]
  apply mul_le_mul' _ le_rfl
  have := prod_le_lem w a ha X h2 hnn 3 1 (mvpoly_poly_coeff_ne_zero_lem D a 3 2) (by
    rw [show mvpoly_poly_coeff_ne_zero_lem D a 3 2 = -mvpoly_poly_coeff_ne_zero_lem D a 2 3 by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]
    exact le_max_right _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem artin_galois_le_lem_2410 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (h_exists_hyp_20 : CoreArithmeticOneNs D a) (h2 : (2 : F) ≠ 0) (h_dvd_hyp_98 : (8 : F) ≠ 0) (hz : IsCoreArithmeticExistsPred4 D w δ a X) (hn : MatrixLinearExpansionNs w a)
    (hnn : polynomial_rings_eq_lem_2 D w a * tensor_liouville_eq_lem D w a ≤ w 2 * X) :
    w (artinGaloisDef_970 D a) ≤ X ∧ w (matrix_linear_le_lem_412 D a) ≤ X ∧ (w (a 1) < w (a 3) → w (artinGaloisDef_970 D a) < X) ∧
      (w (a 3) < w (a 1) → w (matrix_linear_le_lem_412 D a) < X) := by
  have ha := h_exists_hyp_20.ne
  obtain ⟨matrix_linear_le_lem_662, h23⟩ := core_arithmetic_eventually_of_cont_lem w a ha h_exists_hyp_20.eq hn
  have hE := artin_galois_le_lem_2476 w δ a X h_exists_hyp_20 hz hn h2
  have he := artin_galois_eq_lem_7686 a h_exists_hyp_20 h_dvd_hyp_98
  have h_step_hyp_61424 : 0 < X := zero_lt_iff.mpr hX
  have hw1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  have h_le_hyp_7358 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  have hnA : norm_le_lem w a = max (w (a 1)) (w (a 3)) := by rw [core_arithmetic_iff_lem_402, matrix_linear_le_lem_662, h23, max_self, max_self]
  rcases le_total (w (a 1)) (w (a 3)) with h | h
  · have hA := artin_galois_le_lem_2508 w a ha X h2 hnn matrix_linear_le_lem_662 (by rw [hnA, max_eq_right h])
    have hA' : w (artinGaloisDef_970 D a) ≤ X :=
      hA.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ h_le_hyp_7358).mpr h))
    have hB : w (matrix_linear_le_lem_412 D a) ≤ X := by
      rw [show matrix_linear_le_lem_412 D a = card_iff_lem_12 D a + artinGaloisDef_970 D a by rw [he]; ring]
      exact (Valuation.map_add w _ _).trans (max_le hE hA')
    refine ⟨hA', hB, fun hl => ?_, fun hl => absurd h (not_le.mpr hl)⟩
    exact lt_of_le_of_lt hA (mul_lt_of_lt_one_right h_step_hyp_61424 ((div_lt_one₀ h_le_hyp_7358).mpr hl))
  · have hB := artin_galois_le_lem_132 w a ha X h2 hnn h23 (by rw [hnA, max_eq_left h])
    have hB' : w (matrix_linear_le_lem_412 D a) ≤ X :=
      hB.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ hw1).mpr h))
    have hA : w (artinGaloisDef_970 D a) ≤ X := by
      rw [show artinGaloisDef_970 D a = matrix_linear_le_lem_412 D a - card_iff_lem_12 D a by rw [he]; ring]
      exact (Valuation.map_sub w _ _).trans (max_le hB' hE)
    refine ⟨hA, hB', fun hl => absurd h (not_le.mpr hl), fun hl => ?_⟩
    exact lt_of_le_of_lt hB (mul_lt_of_lt_one_right h_step_hyp_61424 ((div_lt_one₀ hw1).mpr hl))

theorem artin_galois_le_lem_2220 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h_exists_hyp_20 : CoreArithmeticOneNs D a)
    (hz : IsCoreArithmeticExistsPred4 D w δ a X) (hX : X ≤ w 2 * (matrix_linear_eq_of_mvpoly_poly_lem_4 w a * tensor_liouville_eq_lem D w a) ^ 2) :
    polynomial_rings_eq_lem_2 D w a * tensor_liouville_eq_lem D w a ≤ w 2 * X := by
  obtain ⟨s, hR, hz2, hN⟩ := hz
  have hem := artin_galois_eq_lem_6622 w δ a h_exists_hyp_20.ne s hR
  rw [IsCoreArithmeticLePred184, if_pos, artin_galois_eq_lem_9210, artin_galois_eq_lem_310] at hN
  · exact hN
  · rw [hz2, hem, artin_galois_eq_lem_310]; exact pow_le_pow_left₀ zero_le hX 2
end

theorem card_eq_lem_550 {x : Γ} (hx : x ≠ 0) (n : ℕ) : matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x := by
  induction n with
  | zero => simp [matrixLinearDef_900]; rfl
  | succ n ih => rw [pow_succ, artin_galois_le_lem_1172 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem abs_ne_zero_lem_230 {x : Γ} (hx : x ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (x ^ n) = n * IsPolynomialRingsIffPred48 x := by
  induction n with
  | zero => simp [IsPolynomialRingsIffPred48]; rfl
  | succ n ih => rw [pow_succ, artin_galois_ne_zero_lem_252 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem artin_galois_eq_lem_7070 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (x / y) = matrixLinearDef_900 x - matrixLinearDef_900 y := by
  have := artin_galois_le_lem_1172 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at this; linarith

theorem matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 (1 : Γ) = 0 := by simp [matrixLinearDef_900]; rfl

theorem abs_eq_zero_lem_464 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : matrixLinearDef_900 x < matrixLinearDef_900 y) : x < y := by
  rw [rep hx, rep hy, artin_galois_lt_of_ideal_norm_ideal_lem]; exact Or.inl h

theorem combinatorics_graph_lt_lem_342 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) :
    matrixLinearDef_900 x < matrixLinearDef_900 y := by
  rw [rep hx, rep hy, artin_galois_lt_of_ideal_norm_ideal_lem, matrix_linear_eq_lem_1488] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

theorem artin_galois_le_lem_2104 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y)
    (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 y = 0) : 0 ≤ IsPolynomialRingsIffPred48 x := by
  by_contra hc
  apply absurd h (not_le.mpr _)
  rw [rep hx, rep hy, artin_galois_lt_of_ideal_norm_ideal_lem, hl, matrix_linear_eq_lem_1488]
  exact Or.inr ⟨rfl, by omega⟩

theorem core_arithmetic_eq_lem_5866 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : matrixLinearDef_900 x = matrixLinearDef_900 y) (h2 : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) :
    x = y := by
  rw [rep hx, rep hy, h1, h2]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem artin_galois_lt_lem_896 (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F} (hgh : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    intro h0; rw [h0, map_zero] at hgh; exact absurd hgh (not_lt.mpr zero_le)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hh)
  have h_eq_hyp_6152 := (Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158).mpr hg
  have h_eq_hyp_5374 := (Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158).mpr hh
  have l := combinatorics_graph_lt_lem_342 h_eq_hyp_6152 h_eq_hyp_5374 hgh (by rw [S.prop_fld_810, S.prop_fld_810])
  rw [← S.size d, ← S.size d] at l
  exact abs_eq_zero_lem_464 ((Valuation.ne_zero_iff _).mpr hg) ((Valuation.ne_zero_iff _).mpr hh) l

theorem artin_galois_eq_lem_10418 (S : CoreArithmeticNs212 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 X = 0)
    (h0 : S.polynomial_rings_lt_lem_158 g = X) (hd : ∀ d, S.w d g ≤ X) : ∀ d, S.w d g = X := by
  have hg : g ≠ 0 := by intro h; rw [h, map_zero] at h0; exact hX h0.symm
  have nd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  have hl : ∀ d, matrixLinearDef_900 (S.w d g) = matrixLinearDef_900 X := fun d => by rw [S.size d, h0]
  have hnn : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d g) := fun d => artin_galois_le_lem_2104 (nd d) hX (hd d) (hl d) matrix_linear_eq_lem_1488
  intro d
  have hle := single_le_finsum d (S.fin g) hnn
  rw [S.sum g] at hle
  exact core_arithmetic_eq_lem_5866 (nd d) hX (hl d) (by rw [matrix_linear_eq_lem_1488]; exact le_antisymm hle (hnn d))

theorem artin_galois_lt_lem_620 (S : CoreArithmeticNs212 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 X = 0)
    (h0 : S.polynomial_rings_lt_lem_158 g ≤ X) (hd : ∀ d, S.w d g ≤ X) (d1 : S.Dir) (h1 : S.w d1 g < X) : S.polynomial_rings_lt_lem_158 g < X := by
  by_contra hc
  have := artin_galois_eq_lem_10418 S g X hX matrix_linear_eq_lem_1488 (le_antisymm h0 (not_lt.mp hc)) hd d1
  exact absurd h1 (by rw [this]; exact lt_irrefl _)
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem artin_galois_lt_lem_800 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (hn : MatrixLinearExpansionNs w a) :
    w (artinGaloisDef_44 a) < w 4 * min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ^ 8 := by
  have h_le_hyp_6158 : 0 < norm_le_lem w a ^ 8 := pow_pos (zero_lt_iff.mpr (artin_galois_ne_zero_lem_90 w a ha)) 8
  have h := hn
  rw [MatrixLinearExpansionNs, absDef, matrix_linear_eq_of_mvpoly_poly_lem_4, div_pow, ← mul_div_assoc] at h
  exact (div_lt_div_iff_of_pos_right h_le_hyp_6158).mp h

theorem artin_galois_lt_lem_658 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : MatrixLinearExpansionNs w a) :
    w (artinGaloisDef_44 a) < w (4 * a 1 ^ 8) ∧ w (artinGaloisDef_44 a) < w (4 * a 3 ^ 8) := by
  obtain ⟨matrix_linear_le_lem_662, h23⟩ := core_arithmetic_eventually_of_cont_lem w a ha heq hn
  have h := artin_galois_lt_lem_800 w a ha hn
  rw [matrix_linear_le_lem_662, h23, max_self, max_self] at h
  rw [map_mul, map_pow, map_mul, map_pow]
  exact ⟨h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_left _ _) 8)),
    h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_right _ _) 8))⟩

theorem artin_galois_prop_lem_2572 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (h1 : w (artinGaloisDef_44 a) < w (4 * a 1 ^ 8)) (h3 : w (artinGaloisDef_44 a) < w (4 * a 3 ^ 8)) : MatrixLinearExpansionNs w a := by
  have h_le_hyp_6158 : 0 < norm_le_lem w a ^ 8 := pow_pos (zero_lt_iff.mpr (artin_galois_ne_zero_lem_90 w a ha)) 8
  rw [MatrixLinearExpansionNs, absDef, matrix_linear_eq_of_mvpoly_poly_lem_4, div_pow, ← mul_div_assoc, div_lt_div_iff_of_pos_right h_le_hyp_6158]
  rw [map_mul, map_pow] at h1 h3
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;> rw [h]
  · exact h1.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))
  · exact h3.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))

theorem artin_galois_prop_lem_294 (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 a) : MatrixLinearExpansionNs (S.w d) a := by
  obtain ⟨h1, h3⟩ := artin_galois_lt_lem_658 S.polynomial_rings_lt_lem_158 a ha heq hn
  exact artin_galois_prop_lem_2572 (S.w d) a ha (artin_galois_lt_lem_896 S d h1) (artin_galois_lt_lem_896 S d h3)

theorem artin_galois_prop_lem_1456 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h_exists_hyp_20 : CoreArithmeticOneNs D a)
    (hz : IsCoreArithmeticExistsPred4 D w δ a X) (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w a = 1) (hX : X < w 2 * tensor_liouville_eq_lem D w a ^ 2) : MatrixLinearExpansionNs w a := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have hem := artin_galois_eq_lem_6622 w δ a h_exists_hyp_20.ne s hR
  have hpos : coreArithmeticDef D w (fourCycleEndpoints s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [coreArithmeticDef, hem, mvpoly_poly_supp_mem_lem_114, artin_galois_eq_lem_2892 w a h_exists_hyp_20.eq, artin_galois_eq_lem_310, one_pow, one_pow, mul_one, one_mul] at hpos
  by_contra hn
  rw [MatrixLinearExpansionNs, mvpoly_poly_supp_mem_lem_114, one_pow, mul_one, not_lt] at hn
  rw [max_eq_left hn] at hpos
  have hnb : absDef w a ≠ 0 := by
    rw [absDef]; apply div_ne_zero
    · rw [Valuation.ne_zero_iff, artinGaloisDef_44]; exact sub_ne_zero.mpr h_exists_hyp_20.off.1
    · exact pow_ne_zero _ (artin_galois_ne_zero_lem_90 w a h_exists_hyp_20.ne)
  rw [pow_two (absDef w a), ← mul_assoc, mul_div_cancel_right₀ _ hnb] at hpos
  have h1 : (w 2 * tensor_liouville_eq_lem D w a ^ 2) ^ 2 ≤ X ^ 2 := by
    rw [mul_pow, ← artin_galois_le_lem_1164, ← pow_mul, mul_comm]
    exact (mul_le_mul' le_rfl hn).trans hpos
  exact absurd h1 (not_le.mpr (pow_lt_pow_left₀ hX zero_le two_ne_zero))

theorem artin_galois_eq_zero_lem_482 (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) : IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) = 0 := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.polynomial_rings_lt_lem_158 (a i))
  rw [tensor_liouville_eq_lem, hq, norm_le_lem, hi, ← map_pow, ← map_div₀]
  exact S.prop_fld_810 _

theorem artin_galois_ne_zero_lem_354 (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 a) (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a = 1) :
    matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) a) = 0 ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) a ≠ 0 := by
  obtain ⟨matrix_linear_le_lem_662, h23⟩ := core_arithmetic_eventually_of_cont_lem S.polynomial_rings_lt_lem_158 a ha heq hn
  obtain ⟨h_eq_hyp_6922, h_sum_mem_hyp_66⟩ := core_arithmetic_eventually_of_cont_lem (S.w d) a ha heq (artin_galois_prop_lem_294 S d a ha heq hn)
  have hN := artin_galois_ne_zero_lem_90 S.polynomial_rings_lt_lem_158 a ha
  have h13 : S.polynomial_rings_lt_lem_158 (a 1) = S.polynomial_rings_lt_lem_158 (a 3) := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, div_eq_one_iff_eq hN, core_arithmetic_iff_lem_402, matrix_linear_le_lem_662, h23, max_self, max_self] at mvpoly_poly_supp_mem_lem_114
    exact le_antisymm ((le_max_left _ _).trans (mvpoly_poly_supp_mem_lem_114 ▸ min_le_right _ _))
      ((le_max_right _ _).trans (mvpoly_poly_supp_mem_lem_114 ▸ min_le_left _ _))
  have n1 : S.w d (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have convexMeasureDef_106 : S.w d (a 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 3)
  have h_log_hyp_512 : matrixLinearDef_900 (S.w d (a 1)) = matrixLinearDef_900 (S.w d (a 3)) := by rw [S.size, S.size, h13]
  have h_step_hyp_35390 : matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) a = min (S.w d (a 1)) (S.w d (a 3)) / max (S.w d (a 1)) (S.w d (a 3)) := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, core_arithmetic_iff_lem_402, h_eq_hyp_6922, h_sum_mem_hyp_66, max_self, max_self]
  have artin_galois_exists_of_submodule_matrix_lem : matrixLinearDef_900 (min (S.w d (a 1)) (S.w d (a 3))) = matrixLinearDef_900 (S.w d (a 1)) := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact h_log_hyp_512.symm
  have hmax : matrixLinearDef_900 (max (S.w d (a 1)) (S.w d (a 3))) = matrixLinearDef_900 (S.w d (a 1)) := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact h_log_hyp_512.symm
  have mvpolyPolySumDef_62 : min (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  have IsMatrixLinearLePred76 : max (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  rw [h_step_hyp_35390]
  exact ⟨by rw [artin_galois_eq_lem_7070 mvpolyPolySumDef_62 IsMatrixLinearLePred76, artin_galois_exists_of_submodule_matrix_lem, hmax, sub_self], div_ne_zero mvpolyPolySumDef_62 IsMatrixLinearLePred76⟩

theorem artin_galois_le_lem_552 (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (X L : Γ) (h_step_hyp_61424 : X ≠ 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 X = 0)
    (hn : MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 a) (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a = 1) (h_le_hyp_4022 : sumDef_20 D S.polynomial_rings_lt_lem_158 a = L)
    (h_eq_hyp_5348 : sumDef_20 D (S.w d) a = L) (h_step_hyp_27468 : X < S.polynomial_rings_lt_lem_158 2 * L ^ 2) (h2 : (2 : F) ≠ 0) :
    X ≤ S.w d 2 * (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) a * tensor_liouville_eq_lem D (S.w d) a) ^ 2 := by
  obtain ⟨hl, hs0⟩ := artin_galois_ne_zero_lem_354 S d a ha heq hn mvpoly_poly_supp_mem_lem_114
  have hep : tensor_liouville_eq_lem D (S.w d) a = L * matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) a := by
    rw [← h_eq_hyp_5348, sumDef_20, div_mul_cancel₀ _ hs0]
  have hL : L ≠ 0 := by
    rintro rfl; rw [zero_pow two_ne_zero, mul_zero] at h_step_hyp_27468; exact absurd h_step_hyp_27468 (not_lt.mpr zero_le)
  have h_step_hyp_50800 : IsPolynomialRingsIffPred48 L = 0 := by rw [← h_le_hyp_4022, sumDef_20, mvpoly_poly_supp_mem_lem_114, div_one, artin_galois_eq_zero_lem_482]
  have h_ne_zero_hyp_326 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have h_ne_zero_hyp_12 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero _ hL
  apply le_of_lt
  rw [hep]
  have hA : matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) a * (L * matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) a) ≠ 0 := mul_ne_zero hs0 (mul_ne_zero hL hs0)
  apply abs_eq_zero_lem_464 h_step_hyp_61424 (mul_ne_zero h_ne_zero_hyp_326 (pow_ne_zero _ hA))
  have h1 := combinatorics_graph_lt_lem_342 h_step_hyp_61424 (mul_ne_zero h_ne_zero_hyp_12 hL2) h_step_hyp_27468
    (by rw [matrix_linear_eq_lem_1488, artin_galois_ne_zero_lem_252 h_ne_zero_hyp_12 hL2, abs_ne_zero_lem_230 hL, h_step_hyp_50800, S.prop_fld_810]; simp)
  rw [artin_galois_le_lem_1172 h_ne_zero_hyp_12 hL2, card_eq_lem_550 hL] at h1
  rw [artin_galois_le_lem_1172 h_ne_zero_hyp_326 (pow_ne_zero _ hA), card_eq_lem_550 hA, artin_galois_le_lem_1172 hs0 (mul_ne_zero hL hs0), artin_galois_le_lem_1172 hL hs0, hl,
    S.size]
  linarith

theorem artin_galois_lt_lem_360 (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (he : w e ≤ 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x * y - c * e) < 1 := by
  have : x * y - c * e = x * (y - e) + e * (x - c) := by ring
  rw [this]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hx, one_mul]; exact h2
  · rw [map_mul]
    calc w e * w (x - c) ≤ 1 * w (x - c) := mul_le_mul' he le_rfl
      _ < 1 := by rw [one_mul]; exact h1

theorem artin_galois_lt_lem_942 (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (hy : w y = 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x / y - c / e) < 1 := by
  have he : w e = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := y) (y := e)
      (by rw [Valuation.map_sub_swap, hy]; exact h2), hy]
  have hc : w c = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := x) (y := c)
      (by rw [Valuation.map_sub_swap, hx]; exact h1), hx]
  have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have he0 : e ≠ 0 := by intro h; rw [h, map_zero] at he; exact zero_ne_one he
  have : x / y - c / e = (e * (x - c) - c * (y - e)) / (y * e) := by field_simp; ring
  rw [this, map_div₀, map_mul, hy, he, mul_one, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
    (max_lt (by rw [map_mul, he, one_mul]; exact h1) (by rw [map_mul, hc, one_mul]; exact h2))

theorem artin_galois_exists_lem_432 (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (h_exists_hyp_20 : CoreArithmeticOneNs D a) (hn : MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 a)
    (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 a = 1) (h_exists_hyp_124 : ConvexMeasureNs1152 S a) :
    (∃ d, S.w d (a 1) < S.w d (a 3)) ∧ ∃ d, S.w d (a 3) < S.w d (a 1) := by
  have ha := h_exists_hyp_20.ne
  have heq := h_exists_hyp_20.eq
  obtain ⟨matrix_linear_le_lem_662, h23⟩ := core_arithmetic_eventually_of_cont_lem S.polynomial_rings_lt_lem_158 a ha heq hn
  have hN := artin_galois_ne_zero_lem_90 S.polynomial_rings_lt_lem_158 a ha
  have h13 : S.polynomial_rings_lt_lem_158 (a 1) = S.polynomial_rings_lt_lem_158 (a 3) := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, div_eq_one_iff_eq hN, core_arithmetic_iff_lem_402, matrix_linear_le_lem_662, h23, max_self, max_self] at mvpoly_poly_supp_mem_lem_114
    exact le_antisymm ((le_max_left _ _).trans (mvpoly_poly_supp_mem_lem_114 ▸ min_le_right _ _))
      ((le_max_right _ _).trans (mvpoly_poly_supp_mem_lem_114 ▸ min_le_left _ _))
  have core_arithmetic_eq_lem_7230 : ∀ k, S.polynomial_rings_lt_lem_158 (a k) = S.polynomial_rings_lt_lem_158 (a 1) := by
    intro k; fin_cases k
    · exact matrix_linear_le_lem_662
    · rfl
    · exact h23.trans h13.symm
    · exact h13.symm
  have n1 : S.polynomial_rings_lt_lem_158 (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have one : ∀ i j, S.polynomial_rings_lt_lem_158 (a i / a j) = 1 := by
    intro i j; rw [map_div₀, core_arithmetic_eq_lem_7230 i, core_arithmetic_eq_lem_7230 j, div_self n1]
  have pos : ∀ (d : S.Dir) k, 0 < S.w d (a k) :=
    fun d k => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (ha k))
  have reg : ∀ i j, (∀ d, S.w d (a i) = S.w d (a j)) →
      ∃ c : K, S.polynomial_rings_lt_lem_158 (a i / a j - algebraMap K F c) < 1 := by
    intro i j h
    exact S.regular _ fun d => by rw [map_div₀, h d, div_self (pos d j).ne']
  obtain ⟨c0, abelianHeightsDef_526⟩ := reg 0 1 fun d => (core_arithmetic_eventually_of_cont_lem _ a ha heq (artin_galois_prop_lem_294 S d a ha heq hn)).1
  obtain ⟨c2, r2⟩ := reg 2 3 fun d => (core_arithmetic_eventually_of_cont_lem _ a ha heq (artin_galois_prop_lem_294 S d a ha heq hn)).2
  have key : (∃ c : K, S.polynomial_rings_lt_lem_158 (a 3 / a 1 - algebraMap K F c) < 1) → False := by
    rintro ⟨matrix_linear_eq_lem_12938, matrix_linear_le_lem_238⟩
    have complexAnalyticDef_128 : S.polynomial_rings_lt_lem_158 (algebraMap K F matrix_linear_eq_lem_12938) ≤ 1 := by
      rw [Valuation.map_eq_of_sub_lt S.polynomial_rings_lt_lem_158 (x := a 3 / a 1) (y := algebraMap K F matrix_linear_eq_lem_12938)
        (by rw [Valuation.map_sub_swap, one]; exact matrix_linear_le_lem_238), one]
    have happ : ∀ k, ∃ c : K, S.polynomial_rings_lt_lem_158 (a k / a 1 - algebraMap K F c) < 1 := by
      intro k; fin_cases k
      · exact ⟨c0, abelianHeightsDef_526⟩
      · refine ⟨1, ?_⟩
        simp only [Fin.mk_one, Fin.isValue, map_one]
        rw [div_self (ha 1), sub_self, map_zero]; exact zero_lt_one
      · refine ⟨c2 * matrix_linear_eq_lem_12938, ?_⟩
        have : a 2 / a 1 = a 2 / a 3 * (a 3 / a 1) := by field_simp [ha 1, ha 3]
        simp only [Fin.reduceFinMk, Fin.isValue]
        rw [this, map_mul]
        exact artin_galois_lt_lem_360 S.polynomial_rings_lt_lem_158 (one 2 3) complexAnalyticDef_128 r2 matrix_linear_le_lem_238
      · exact ⟨matrix_linear_eq_lem_12938, matrix_linear_le_lem_238⟩
    obtain ⟨i, j, -, hj⟩ := h_exists_hyp_124
    obtain ⟨ci, hci⟩ := happ i
    obtain ⟨val_lt_lem_128, hcj⟩ := happ j
    apply hj (val_lt_lem_128 / ci)
    have : a j / a i = a j / a 1 / (a i / a 1) := by field_simp [ha 1, ha i]
    rw [this, map_div₀]
    exact artin_galois_lt_lem_942 S.polynomial_rings_lt_lem_158 (one j 1) (one i 1) hcj hci
  constructor
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    apply key
    exact S.regular _ fun d => by rw [map_div₀]; exact (div_le_one₀ (pos d 1)).mpr (hno d)
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀]; exact (div_le_one₀ (pos d 3)).mpr (hno d)
    apply key
    refine ⟨1 / c, ?_⟩
    rw [show a 3 / a 1 = 1 / (a 1 / a 3) by field_simp [ha 1, ha 3], map_div₀, map_one]
    exact artin_galois_lt_lem_942 S.polynomial_rings_lt_lem_158 (map_one _) (one 1 3) (by rw [sub_self, map_zero]; exact zero_lt_one) hc
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem artin_galois_lt_lem_330 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : MatrixLinearExpansionNs w a) (h : w (a 1) < w (a 3)) :
    IsCoreArithmeticEqPred w a < 1 := by
  obtain ⟨matrix_linear_le_lem_662, h23⟩ := core_arithmetic_eventually_of_cont_lem w a ha heq hn
  have h3 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  rw [IsCoreArithmeticEqPred, core_arithmetic_iff_lem_402, matrix_linear_le_lem_662, h23, max_self, max_self, max_eq_right h.le, div_lt_one₀ h3]
  exact h

theorem artin_galois_lt_lem_528 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : MatrixLinearExpansionNs w a) (h : w (a 3) < w (a 1)) :
    IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 a) < 1 := by
  obtain ⟨matrix_linear_le_lem_662, h23⟩ := core_arithmetic_eventually_of_cont_lem w a ha heq hn
  have h1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  rw [artin_galois_eq_lem_6938, core_arithmetic_iff_lem_402, matrix_linear_le_lem_662, h23, max_self, max_self, max_eq_left h.le, div_lt_one₀ h1]
  exact h
end
end ArtinGaloisNs216

theorem ArtinGaloisNs216 : CoreArithmeticNs228 ArtinGaloisDegreeNs := by
  unfold CoreArithmeticNs228 ArtinGaloisDegreeNs CoreArithmeticNs186
  intro _ _ _ K F _ _ _ _ _ D S a z X _ h_exists_hyp_20 L matrix_linear_exists_of_mvpoly_poly_lem_80 hst
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
  obtain ⟨h_step_hyp_61424, matrix_linear_eq_lem_1488, hF0, h_diff_hyp_104⟩ := matrix_linear_exists_of_mvpoly_poly_lem_80
  obtain ⟨h_le_hyp_4022, h_eq_hyp_5348, -⟩ := hst
  have ha := h_exists_hyp_20.ne
  have heq := h_exists_hyp_20.eq
  refine ⟨fun hn => ?_, fun h_step_hyp_27468 mvpoly_poly_supp_mem_lem_114 => ?_⟩
  · have hnd := fun d => ArtinGaloisNs216.artin_galois_prop_lem_294 S d a ha heq hn
    have polynomial_rings_eq_lem_496 := ArtinGaloisNs216.artin_galois_le_lem_2476 S.polynomial_rings_lt_lem_158 S.δ0 a X h_exists_hyp_20 hF0.1 hn h2
    by_cases hlt : S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D a) < X
    · exact Or.inl hlt
    · exact Or.inr (ArtinGaloisNs216.artin_galois_eq_lem_10418 S _ X h_step_hyp_61424 matrix_linear_eq_lem_1488 (le_antisymm polynomial_rings_eq_lem_496 (not_lt.mp hlt))
        fun d => ArtinGaloisNs216.artin_galois_le_lem_2476 (S.w d) (S.δ d) a X h_exists_hyp_20 (h_diff_hyp_104 d).1 (hnd d) h2)
  · have h_lt_hyp_838 : sumDef_20 D S.polynomial_rings_lt_lem_158 a = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by rw [sumDef_20, mvpoly_poly_supp_mem_lem_114, div_one]
    have hn : MatrixLinearExpansionNs S.polynomial_rings_lt_lem_158 a := ArtinGaloisNs216.artin_galois_prop_lem_1456                    S.polynomial_rings_lt_lem_158 S.δ0 a X h_exists_hyp_20 hF0.1 mvpoly_poly_supp_mem_lem_114
      (by rw [← h_lt_hyp_838, h_le_hyp_4022]; exact h_step_hyp_27468)
    refine ⟨hn, fun h_exists_hyp_124 => ?_⟩
    obtain ⟨⟨d1, core_arithmetic_eq_lem_3242⟩, ⟨d2, has_deriv_eq_lem_62⟩⟩ := ArtinGaloisNs216.artin_galois_exists_lem_432            S a h_exists_hyp_20 hn mvpoly_poly_supp_mem_lem_114 h_exists_hyp_124
    have hnd := fun d => ArtinGaloisNs216.artin_galois_prop_lem_294 S d a                          ha heq hn
    have matrix_linear_eq_lem_4104 := ArtinGaloisNs216.artin_galois_le_lem_2410 S.polynomial_rings_lt_lem_158 S.δ0 a X                  h_step_hyp_61424 h_exists_hyp_20 h2 h_dvd_hyp_98 hF0.1 hn
      (ArtinGaloisNs216.artin_galois_le_lem_2220 S.polynomial_rings_lt_lem_158 S.δ0 a X h_exists_hyp_20 hF0.1
        (by rw [mvpoly_poly_supp_mem_lem_114, one_mul, ← h_lt_hyp_838, h_le_hyp_4022]; exact h_step_hyp_27468.le))
    have IsMvpolyPolyCardExistsPred10 := fun d => ArtinGaloisNs216.artin_galois_le_lem_2410 (S.w                       d) (S.δ d) a X h_step_hyp_61424 h_exists_hyp_20 h2 h_dvd_hyp_98 (h_diff_hyp_104 d).1
      (hnd d) (ArtinGaloisNs216.artin_galois_le_lem_2220 (S.w d) (S.δ d) a                        X h_exists_hyp_20 (h_diff_hyp_104 d).1
        (ArtinGaloisNs216.artin_galois_le_lem_552 S d a ha heq X L h_step_hyp_61424                       matrix_linear_eq_lem_1488 hn mvpoly_poly_supp_mem_lem_114 h_le_hyp_4022 (h_eq_hyp_5348 d) h_step_hyp_27468 h2))
    have hA := ArtinGaloisNs216.artin_galois_lt_lem_620 S (ArtinGaloisNs216.artinGaloisDef_970                       D a) X h_step_hyp_61424 matrix_linear_eq_lem_1488 matrix_linear_eq_lem_4104.1 (fun d => (IsMvpolyPolyCardExistsPred10 d).1) d1
      ((IsMvpolyPolyCardExistsPred10 d1).2.2.1 core_arithmetic_eq_lem_3242)
    have hB := ArtinGaloisNs216.artin_galois_lt_lem_620 S (ArtinGaloisNs216.matrix_linear_le_lem_412                       D a) X h_step_hyp_61424 matrix_linear_eq_lem_1488 matrix_linear_eq_lem_4104.2.1 (fun d => (IsMvpolyPolyCardExistsPred10 d).2.1) d2
      ((IsMvpolyPolyCardExistsPred10 d2).2.2.2 has_deriv_eq_lem_62)
    refine ⟨?_, ⟨d1, ArtinGaloisNs216.artin_galois_lt_lem_330 _ a ha heq (hnd                    d1) core_arithmetic_eq_lem_3242⟩,
      ⟨d2, ArtinGaloisNs216.artin_galois_lt_lem_528 _ a ha heq (hnd                              d2) has_deriv_eq_lem_62⟩⟩
    rw [ArtinGaloisNs216.artin_galois_eq_lem_7686 a h_exists_hyp_20 h_dvd_hyp_98]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt              hB hA)

end Arithmetic2.ArtinGaloisNs1284
