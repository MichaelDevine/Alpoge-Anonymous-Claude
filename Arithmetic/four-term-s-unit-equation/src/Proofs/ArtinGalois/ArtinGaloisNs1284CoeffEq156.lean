import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace ArtinGaloisNs694

theorem coeff_eq_lem_156 {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [matrixLinearDef_900, IsPolynomialRingsIffPred48]

theorem prime_spectrum_fin_place_log_height_ne_zero_lem {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ') (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ') :
    γ = γ' := by
  rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h', hl, ho]

theorem val_iff_lem {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ') :
    γ ≤ γ' ↔ IsPolynomialRingsIffPred48 γ' ≤ IsPolynomialRingsIffPred48 γ := by
  have e : γ ≤ γ' ↔ toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ) ≤ toLex (matrixLinearDef_900 γ', -IsPolynomialRingsIffPred48 γ') := by
    conv_lhs => rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem artin_galois_eq_zero_lem_916 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (g : F) (h : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d g)) (d : S.Dir) :
    IsPolynomialRingsIffPred48 (S.w d g) = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm coeff_ne_zero_of_val_lem)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem combinatorics_graph_eq_lem_1312 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.polynomial_rings_lt_lem_158 (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr hc
  exact prime_spectrum_fin_place_log_height_ne_zero_lem (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d c, S.prop_fld_810])

theorem artin_galois_lt_lem_146 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, combinatorics_graph_eq_lem_1312 S d, ← e]
  exact_mod_cast S.small

theorem artin_galois_eq_lem_4748 (h_card_hyp_78 : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (ζ : F)
    (hz : ζ ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (d : S.Dir) (q : Fin 3 × Bool) :
    CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ q) ∧ (CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ q) →
      IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ = IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ q) ∧
      matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a ζ = IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ q) ∧
      ∀ q', CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ q') → q'.1 = q.1) :=
  h_card_hyp_78 K F D (S.w d) (S.δ d) a ζ (artin_galois_lt_lem_146 S d) (S.ap d) hz hs q

theorem artin_galois_ne_lem_142 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ} (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D w δ b X)
    (hF : ¬ Full D w δ b X) : absDef w b ≠ matrix_linear_eq_of_mvpoly_poly_lem_4 w b ^ 8 ∧ w (coreArithmeticDef_576 D δ b) ≠ X :=
  ⟨fun h => hF ⟨IsConvexMeasureExistsPred82, Or.inl h⟩, fun h => hF ⟨IsConvexMeasureExistsPred82, Or.inr h⟩⟩

def artinGaloisDef_664 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (mvpoly_poly_coeff_ne_zero_lem D c 1 0 / (c 0 * c 1)) * (c 0 / c 1) ^ 8 * (c 1 / c 3) ^ 4

def IsArtinGaloisLtPred48 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (mvpoly_poly_coeff_ne_zero_lem D c 3 2 / (c 2 * c 3)) * (c 2 / c 3) ^ 8 / (c 1 / c 3) ^ 4

theorem artin_galois_eq_lem_4242 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (h2 : IsCoreArithmeticLtPred20 D w δ c = X ^ 2)
    (hA : (polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2 < X ^ 2) (hnb : absDef w c < IsCoreArithmeticEqPred w c ^ 8)
    (hE : w (coreArithmeticDef_576 D δ c) ^ 2 < X ^ 2) : coreArithmeticDef D w c = X ^ 2 := by
  unfold IsCoreArithmeticLtPred20 at h2
  rw [ite_cond_eq_true _ _ (eq_true hnb)] at h2
  have hle : coreArithmeticDef D w c ≤ X ^ 2 := by
    rw [← h2]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  rcases lt_or_ge (coreArithmeticDef D w c) (X ^ 2) with hlt | IsSumExistsPred28
  · have h := max_lt (max_lt hA hlt) hE
    rw [h2] at h
    exact absurd h (lt_irrefl _)
  · exact le_antisymm hle IsSumExistsPred28

theorem artin_galois_lt_lem_692 {t t2 X : Γ} (h2 : t2 < 1) (hX : X ≠ 0) (ht : t ≤ t2 * X) :
    t ^ 2 < X ^ 2 := by
  have h1 : t2 * X < X := by
    have := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
    simpa using this
  exact pow_lt_pow_left₀ (lt_of_le_of_lt ht h1) zero_le two_ne_zero

theorem artin_galois_eq_lem_2864 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hd : IsCoreArithmeticLtPred20 D w δ c ≤ (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2) :
    IsCoreArithmeticLePred184 D w δ c = polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c := by
  simp only [IsCoreArithmeticLePred184, hd, ↓reduceIte]

namespace ArtinGaloisNs1120

theorem artin_galois_lt_lem_204 {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (h2 : w 2 < 1) (hw : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  have hB : w B ≤ 1 := by
    by_contra h
    push_neg at h
    have h_dvd_hyp_98 : w 1 < w (B ^ 8) := by
      rw [Valuation.map_one, Valuation.map_pow]; exact one_lt_pow₀ h (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h_dvd_hyp_98, Valuation.map_pow] at hw
    exact absurd hw (not_lt.mpr (one_lt_pow₀ h (by norm_num)).le)
  have hBi : B ∈ w.integer := (Valuation.mem_integer_iff w B).mpr hB
  have t : ∀ (n : ℤ) (k : ℕ), (n : F) * B ^ k ∈ w.integer := fun n k =>
    mul_mem (intCast_mem _ n) (pow_mem hBi k)
  have hP : ((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 + ((14 : ℤ) : F) * B ^ 2 +
      ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 + ((-28 : ℤ) : F) * B ^ 5 +
      ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7 ∈ w.integer :=
    add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (t _ _) (t _ _)) (t _ _))
      (t _ _)) (t _ _)) (t _ _)) (t _ _)) (t _ _)
  rw [Valuation.mem_integer_iff] at hP
  have key : (B - 1) ^ 8 = (B ^ 8 - 1) + 2 * (((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 +
      ((14 : ℤ) : F) * B ^ 2 + ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 +
      ((-28 : ℤ) : F) * B ^ 5 + ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7) := by
    push_cast; ring
  have h_dvd_hyp_98 : w ((B - 1) ^ 8) < 1 := by
    rw [key]
    refine Valuation.map_add_lt w hw ?_
    rw [Valuation.map_mul]
    calc w 2 * _ ≤ w 2 * 1 := mul_le_mul_right hP _
      _ < 1 := by rw [mul_one]; exact h2
  rw [Valuation.map_pow] at h_dvd_hyp_98
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h_dvd_hyp_98

theorem artin_galois_eq_lem_7978 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1) :
    (B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b) =
      (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * (D b / b) := by
  have hβ : B ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]; exact (map_ne_zero _).mpr two_ne_zero
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
      smul_eq_mul]
    push_cast; ring
  unfold symbol
  rw [hD]
  field_simp
  ring

theorem artin_galois_le_lem_1570 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1)
    (hw : w (B ^ 8 - 1) < 1) :
    w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b)) ≤
      w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) := by
  rw [artin_galois_eq_lem_7978 D δ B b hB hb h1, Valuation.map_mul]
  exact (mul_comm _ _).trans_le (mul_le_mul_right
    ((core_arithmetic_eq_lem_21646 K F w δ h2 hap).2 B (artin_galois_lt_lem_204 w B h2 hw)) _)

theorem artin_galois_eq_lem_1314 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem artin_galois_le_lem_1624 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ x / x - δ y / y - δ (x / y) / (x / y)) ≤ w 2 := by
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy, ← map_mul, div_mul_cancel₀ x hy] at h
  have e : δ x / x - δ y / y - δ (x / y) / (x / y) =
      (δ x - x / y * δ y - y * δ (x / y)) / x := by
    field_simp
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hwx)]
  simpa using h

theorem artin_galois_le_lem_478 {F : Type} [Field F] (w : Valuation F Γ) (s x y e f : F)
    (he : w e ≤ w 2) (hf : w f ≤ w 2) :
    w (4 * s + 4 * (x * e - f * y)) ≤ max (w (4 * s)) (w 8 * max (w x) (w y)) := by
  refine le_trans (Valuation.map_add w _ _) (max_le_max le_rfl ?_)
  have h_dvd_hyp_98 : (8 : F) = 4 * 2 := by norm_num
  rw [map_mul, h_dvd_hyp_98, map_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact le_trans (mul_le_mul_left he _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left hf _) (mul_le_mul_right (le_max_right _ _) _)

theorem artin_galois_le_lem_3122 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    w (polynomial_rings_eq_lem D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (polynomial_rings_eq_lem D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h_le_hyp_2858 := artin_galois_eq_lem_1314 D (c 2) (c 3) h2 h3
  have cont_sum_eq_lem_2 := artin_galois_eq_lem_1314 D (c 1) (c 3) h1 h3
  have dA := artin_galois_eq_lem_1314 D (c 0) (c 1) h0 h1
  have eB := artin_galois_le_lem_1624 w δ hap (c 2) (c 3) h2 h3
  have artin_galois_le_lem_2990 := artin_galois_le_lem_1624 w δ hap (c 1) (c 3) h1 h3
  have eA := artin_galois_le_lem_1624 w δ hap (c 0) (c 1) h0 h1
  have hB : c 2 / c 3 ≠ 0 := div_ne_zero h2 h3
  have hb : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have sumDef_148 : D (c 2 / c 3) = c 2 / c 3 * (D (c 2) / c 2 - D (c 3) / c 3) := by
    rw [← h_le_hyp_2858]; field_simp
  have CombinatoricsGraphNs460 : D (c 1 / c 3) = c 1 / c 3 * (D (c 1) / c 1 - D (c 3) / c 3) := by
    rw [← cont_sum_eq_lem_2]; field_simp
  have complex_analytic_eq_lem_248 : D (c 0 / c 1) = c 0 / c 1 * (D (c 0) / c 0 - D (c 1) / c 1) := by
    rw [← dA]; field_simp
  constructor
  · have e : polynomial_rings_eq_lem D δ c 0 = c 1 * c 2 * c 3 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 2) / c 2 - δ (c 3) / c 3 -
          δ (c 2 / c 3) / (c 2 / c 3)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 2 / c 3) / (c 2 / c 3)))) := by
      unfold polynomial_rings_eq_lem mvpolyPolyMvpolyDef symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [sumDef_148, CombinatoricsGraphNs460]
      generalize δ (c 2 / c 3) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, map_mul]
    exact mul_le_mul_right (artin_galois_le_lem_478 w _ _ _ _ _ eB artin_galois_le_lem_2990) _
  · have e : polynomial_rings_eq_lem D δ c 2 = -(c 0 * c 1 * c 3 * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 0) / c 0 - δ (c 1) / c 1 -
          δ (c 0 / c 1) / (c 0 / c 1)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 0 / c 1) / (c 0 / c 1))))) := by
      unfold polynomial_rings_eq_lem mvpolyPolyMvpolyDef symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [complex_analytic_eq_lem_248, CombinatoricsGraphNs460]
      generalize δ (c 0 / c 1) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_mul_right (artin_galois_le_lem_478 w _ _ _ _ _ eA artin_galois_le_lem_2990) _

theorem artin_galois_le_lem_3364 {E x a b c d R : Γ} (h : x ≤ max a (max b (max c d)))
    (ha : (E * a) ^ 2 ≤ R) (hb : (E * b) ^ 2 ≤ R) (hc : (E * c) ^ 2 ≤ R)
    (hd : (E * d) ^ 2 ≤ R) : (E * x) ^ 2 ≤ R := by
  have key : ∀ t, x ≤ t → (E * t) ^ 2 ≤ R → (E * x) ^ 2 ≤ R := fun t hx ht =>
    le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left hx zero_le) 2) ht
  rcases le_max_iff.mp h with h' | h'
  · exact key _ h' ha
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hb
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hc
  · exact key _ h' hd

theorem artin_galois_eq_lem_7400 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ k, c k ≠ 0) (i j : Fin 4) :
    D (c i / c j) / (c i / c j) = mvpoly_poly_coeff_ne_zero_lem D c j i / (c i * c j) := by
  rw [Derivation.leibniz_div, mvpoly_poly_coeff_ne_zero_lem]
  simp only [smul_eq_mul]
  field_simp [coeff_ne_zero_of_val_lem i, coeff_ne_zero_of_val_lem j]

theorem artin_galois_prop_lem_2858 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (artin_galois_exists_of_submodule_matrix_lem : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (polynomial_rings_eq_lem D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (polynomial_rings_eq_lem D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (hc : ∀ k, w (c k) = norm_le_lem w c) (hnb : absDef w c < 1)
    (hla : w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) :
    (tensor_liouville_eq_lem D w c * mvpolyPolySumDef_62 D w δ c 0) ^ 2 ≤
      max (max (w (coreArithmeticDef_576 D δ c) ^ 2) (coreArithmeticDef D w c)) ((w 2 * tensor_liouville_eq_lem D w c ^ 2) ^ 2) := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have val_fld_4070 : norm_le_lem w c ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0)
  have h_lt_hyp_628 : ∀ n : ℕ, 0 < norm_le_lem w c ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n val_fld_4070)
  have hem : IsCoreArithmeticEqPred w c = 1 := by rw [IsCoreArithmeticEqPred, hc 0, hc 1, max_self, div_self val_fld_4070]
  have hsup : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    intro i j
    rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_step_hyp_53660 : ∀ i j, w (D (c i / c j) / (c i / c j)) = w (mvpoly_poly_coeff_ne_zero_lem D c j i) / norm_le_lem w c ^ 2 := by
    intro i j
    rw [artin_galois_eq_lem_7400 D c coeff_ne_zero_of_val_lem, map_div₀, map_mul, hc i, hc j, ← sq]
  have h31 : mvpoly_poly_coeff_ne_zero_lem D c 3 1 = -mvpoly_poly_coeff_ne_zero_lem D c 1 3 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  have hdb : w (D (c 1 / c 3) / (c 1 / c 3)) = tensor_liouville_eq_lem D w c := by
    rw [h_step_hyp_53660, h31, Valuation.map_neg, hla, mul_div_cancel_right₀ _ (pow_ne_zero 2 val_fld_4070)]
  have h_step_hyp_38314 : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ tensor_liouville_eq_lem D w c := by
    rw [h_step_hyp_53660, div_le_iff₀ (h_lt_hyp_628 2)]; exact hsup 3 2
  have hB1 : w (c 2 / c 3) = 1 := by rw [map_div₀, hc 2, hc 3, div_self val_fld_4070]
  have hb1 : w (c 1 / c 3) = 1 := by rw [map_div₀, hc 1, hc 3, div_self val_fld_4070]
  have hB0 : c 2 / c 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
  have polynomial_rings_eq_lem_496 : c 1 / c 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have h_step_hyp_10732 : artinGaloisDef_44 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
    have e := hs.eq
    rw [div_pow, div_sub_one (pow_ne_zero 8 (coeff_ne_zero_of_val_lem 3))]
    unfold artinGaloisDef_44
    congr 1
    linear_combination e
  have h_le_hyp_4588 : artinGaloisDef_44 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have h_step_hyp_32704 : w ((c 2 / c 3) ^ 8 - 1) = absDef w c := by
    rw [← h_step_hyp_10732, map_div₀, map_pow, hc 3]; rfl
  have h_le_hyp_2972 : (c 2 / c 3) ^ 8 ≠ 1 := by
    intro h
    apply h_le_hyp_4588
    have h0 : artinGaloisDef_44 c / c 3 ^ 8 = 0 := by rw [h_step_hyp_10732, h, sub_self]
    exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 8 (coeff_ne_zero_of_val_lem 3))
  have hy := hsym _ _ hB0 polynomial_rings_eq_lem_496 h_le_hyp_2972 (h_step_hyp_32704 ▸ hnb)
  rw [hdb, h_step_hyp_32704] at hy
  obtain ⟨x, hx⟩ : ∃ x, x = ((c 2 / c 3) ^ 8 - 1) / 2 *
      symbol D δ ((c 2 / c 3) ^ 8 - 1) (c 1 / c 3) := ⟨_, rfl⟩
  obtain ⟨y, hy'⟩ : ∃ y, y = 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (c 2 / c 3) ^ 4 - 1 := ⟨_, rfl⟩
  rw [← hx, ← hy', ← hq] at hy
  have hwy : w y = w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) := by
    rw [hy', show 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) =
      (c 2 / c 3) ^ 8 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) by ring, map_mul, map_pow, hB1,
      one_pow, one_mul]
  have hwz : w (q * (D (c 1 / c 3) / (c 1 / c 3))) = w q * tensor_liouville_eq_lem D w c := by rw [map_mul, hdb]
  have h_step_hyp_37882 : w y ≤ max (w x) (max (w (q * (D (c 1 / c 3) / (c 1 / c 3))))
      (w (x - y - q * (D (c 1 / c 3) / (c 1 / c 3))))) := by
    set z := q * (D (c 1 / c 3) / (c 1 / c 3))
    have e : y = x - (x - y - z) - z := by ring
    have h1 := w.map_sub (x - (x - y - z)) z
    have h2 := w.map_sub x (x - y - z)
    rw [← e] at h1
    exact le_trans h1 (max_le (le_trans h2 (max_le (le_max_left _ _)
      (le_max_of_le_right (le_max_right _ _)))) (le_max_of_le_right (le_max_left _ _)))
  have h_step_hyp_22772 : w (coreArithmeticDef_576 D δ c) = tensor_liouville_eq_lem D w c * w x := by
    have e : coreArithmeticDef_576 D δ c = lam D c * x * (c 3 ^ 4 / c 1 ^ 4) := by
      rw [coreArithmeticDef_576, h_step_hyp_10732, hx, ← h_step_hyp_10732]
      by_cases h_le_hyp_11598 : (2 : F) = 0
      · simp [h_le_hyp_11598]
      · field_simp [coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3]
    have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
      rw [lam, artin_galois_eq_lem_7400 D c coeff_ne_zero_of_val_lem]
    rw [e, map_mul, map_mul, hl, hdb, map_div₀, map_pow, map_pow, hc 1, hc 3,
      div_self (pow_ne_zero 4 val_fld_4070), mul_one]
  have h_step_hyp_21354 : w 4 = w 2 ^ 2 := by
    rw [sq, ← map_mul]; norm_num
  have h_le_hyp_5228 : w 4 ≤ w 2 := by
    rw [h_step_hyp_21354, sq]; exact (mul_le_mul_of_nonneg_left h2.le zero_le).trans (mul_one _).le
  have h_le_hyp_2964 : w 4 ≤ 1 := h_le_hyp_5228.trans h2.le
  have h_step_hyp_35968 : w 8 ≤ w 2 := by
    have e : w 8 = w 2 * w 4 := by rw [← map_mul]; norm_num
    rw [e]; exact (mul_le_mul_of_nonneg_left h_le_hyp_2964 zero_le).trans (mul_one _).le
  have h_val_hyp_138 : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 :=
    (w.map_sub _ _).trans (max_le (by rw [map_pow, hB1, one_pow]) w.map_one.le)
  have h_step_hyp_13280 : w (2 * ((c 2 / c 3) ^ 2 - 1)) ≤ w 2 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left h_val_hyp_138 zero_le).trans (mul_one _).le
  have hS : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) ≤
      max (w x) (max (w q * tensor_liouville_eq_lem D w c) (max (w 2 * tensor_liouville_eq_lem D w c) (absDef w c * tensor_liouville_eq_lem D w c))) := by
    rw [← hwy]
    refine le_trans h_step_hyp_37882 (max_le (le_max_left _ _) (max_le ?_ ?_))
    · rw [hwz]; exact le_max_of_le_right (le_max_left _ _)
    · refine le_trans hy ?_
      have hm : max (w (2 * ((c 2 / c 3) ^ 2 - 1))) (max (w 4) (absDef w c)) ≤ max (w 2) (absDef w c) :=
        max_le (le_max_of_le_left h_step_hyp_13280) (max_le (le_max_of_le_left h_le_hyp_5228) (le_max_right _ _))
      rcases le_max_iff.mp hm with h' | h'
      · calc _ ≤ tensor_liouville_eq_lem D w c * w 2 := mul_le_mul_of_nonneg_left h' zero_le
          _ = w 2 * tensor_liouville_eq_lem D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · calc _ ≤ tensor_liouville_eq_lem D w c * absDef w c := mul_le_mul_of_nonneg_left h' zero_le
          _ = absDef w c * tensor_liouville_eq_lem D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hmn : mvpolyPolySumDef_62 D w δ c 0 ≤ max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3))) (w 8 * tensor_liouville_eq_lem D w c) := by
    have hm := (artin_galois_exists_of_submodule_matrix_lem c coeff_ne_zero_of_val_lem).1
    rw [mvpolyPolySumDef_62, div_le_iff₀ (h_lt_hyp_628 3)]
    calc w (polynomial_rings_eq_lem D δ c 0) ≤ _ := hm
      _ = max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
          (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) *
          norm_le_lem w c ^ 3 := by
        rw [map_mul, map_mul, hc 1, hc 2, hc 3, mul_comm]; congr 1; rw [pow_three, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (max_le_max le_rfl
          (mul_le_mul_of_nonneg_left (max_le hdb.le h_step_hyp_38314) zero_le)) zero_le
  have hmn' : mvpolyPolySumDef_62 D w δ c 0 ≤
      max (w x) (max (w q * tensor_liouville_eq_lem D w c) (max (w 2 * tensor_liouville_eq_lem D w c) (absDef w c * tensor_liouville_eq_lem D w c))) :=
    hmn.trans (max_le hS (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left
      (mul_le_mul_of_nonneg_right h_step_hyp_35968 zero_le)))))
  have hpos : coreArithmeticDef D w c = tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 / max (absDef w c) (w 4) := by
    rw [coreArithmeticDef, hem]; simp only [one_pow, one_mul, mul_one]
  have h_ne_zero_hyp_1982 : absDef w c ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr h_le_hyp_4588) (pow_ne_zero 8 val_fld_4070)
  have h_lt_hyp_1640 : 0 < max (absDef w c) (w 4) := lt_of_lt_of_le (zero_lt_iff.mpr h_ne_zero_hyp_1982) (le_max_left _ _)
  have h_step_hyp_12286 : max (absDef w c) (w 4) ≤ 1 := max_le hnb.le h_le_hyp_2964
  refine artin_galois_le_lem_3364 hmn' ?_ ?_ ?_ ?_
  · rw [← h_step_hyp_22772]; exact le_max_of_le_left (le_max_left _ _)
  · rcases le_or_gt (w q) (w 2) with norm_le_lem_540 | norm_le_lem_540
    · refine le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right norm_le_lem_540 zero_le) zero_le) 2) ?_
      refine le_max_of_le_right (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have h_step_hyp_62604 : w (q + 2) = w q := w.map_add_eq_of_lt_left norm_le_lem_540
      have hqb : absDef w c = w q ^ 2 := by
        rw [← h_step_hyp_32704, show (c 2 / c 3) ^ 8 - 1 = q * (q + 2) by rw [hq]; ring, map_mul, h_step_hyp_62604, sq]
      have h4 : w 4 < absDef w c := by rw [h_step_hyp_21354, hqb]; exact pow_lt_pow_left₀ norm_le_lem_540 zero_le two_ne_zero
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hpos, max_eq_left h4.le, hqb, eq_div_iff (pow_ne_zero 2 (zero_le.trans_lt norm_le_lem_540).ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_right (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, le_div_iff₀ h_lt_hyp_1640]
    calc _ ≤ (tensor_liouville_eq_lem D w c * (absDef w c * tensor_liouville_eq_lem D w c)) ^ 2 * 1 := mul_le_mul_of_nonneg_left h_step_hyp_12286 zero_le
      _ = _ := by simp only [mul_one, pow_succ, pow_zero, one_mul]; ac_rfl

theorem artin_galois_le_lem_2534 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (h d : F) (hh : w (δ h - d) ≤ w 2 * w h) :
    w (δ (h ^ 2) - 2 * h * d) ≤ w 2 * w h ^ 2 := by
  have e : δ (h ^ 2) - 2 * h * d = (δ (h * h) - h * δ h - h * δ h) + 2 * h * (δ h - d) := by
    rw [pow_two]; ring
  rw [e]
  apply Valuation.map_add_le
  · have hm := hap.mul h h
    push_cast at hm
    rw [pow_two]; exact hm
  · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
    calc w 2 * w h * w (δ h - d) ≤ w 2 * w h * (w 2 * w h) := mul_le_mul_right hh _
      _ = w 2 * (w h * w h) * w 2 := by simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w 2 * (w h * w h) := mul_le_of_le_one_right' h2.le

theorem artin_galois_le_lem_2776 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (b : F) :
    w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 := by
  have s1 := artin_galois_le_lem_2534 w δ h2 hap b (δ b) (by simp)
  have s2 := artin_galois_le_lem_2534 w δ h2 hap (b ^ 2) (2 * b * δ b) (by
    rw [Valuation.map_pow]; exact s1)
  have witt_subspace_eq_lem_2272 := artin_galois_le_lem_2534 w δ h2 hap (b ^ 4) (2 * b ^ 2 * (2 * b * δ b)) (by
    have e1 : b ^ 4 = (b ^ 2) ^ 2 := by ring
    rw [e1, Valuation.map_pow w (b ^ 2) 2]; exact s2)
  have e2 : (8 : F) * b ^ 7 * δ b = 2 * b ^ 4 * (2 * b ^ 2 * (2 * b * δ b)) := by ring
  have matrix_linear_eq_lem_9940 : b ^ 8 = (b ^ 4) ^ 2 := by ring
  have matrix_linear_eq_lem_662 : w b ^ 8 = w (b ^ 4) ^ 2 := by rw [Valuation.map_pow, ← pow_mul]
  rw [matrix_linear_eq_lem_662, e2, matrix_linear_eq_lem_9940]
  exact witt_subspace_eq_lem_2272

theorem artin_galois_le_lem_2672 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (al b : F) (matrix_linear_ne_zero_lem_686 : al ≠ 0) (hb : b ≠ 0) :
    w (symbol D δ (b ^ 8 * al) b - symbol D δ al b) ≤ w 2 * w (D b / b) := by
  have key : symbol D δ (b ^ 8 * al) b - symbol D δ al b =
      (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) / b ^ 8 / al * (D b / b) := by
    simp only [symbol, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    generalize δ (b ^ 8 * al) = d1
    generalize δ al = d2
    generalize δ b = d3
    generalize D b = core_arithmetic_le_lem_3474
    generalize D al = combinatorics_graph_eq_lem_3330
    field_simp
    ring
  have hE : w (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) ≤
      w 2 * (w b ^ 8 * w al) := by
    have e : δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b) =
        (δ (b ^ 8 * al) - b ^ 8 * δ al - al * δ (b ^ 8)) + al * (δ (b ^ 8) - 8 * b ^ 7 * δ b) := by
      ring
    rw [e]
    apply Valuation.map_add_le
    · have hm := hap.mul (b ^ 8) al
      push_cast at hm
      rwa [Valuation.map_pow] at hm
    · rw [Valuation.map_mul]
      calc w al * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w al * (w 2 * w b ^ 8) :=
            mul_le_mul_right (artin_galois_le_lem_2776 w δ h2 hap b) _
        _ = w 2 * (w b ^ 8 * w al) := by simp only [mul_comm, mul_left_comm, mul_assoc]
  have h_eq_hyp_462 : w b ^ 8 * w al ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff w).mpr hb))
      ((Valuation.ne_zero_iff w).mpr matrix_linear_ne_zero_lem_686)
  rw [key, Valuation.map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_pow]
  apply mul_le_mul_left
  rw [div_div, div_le_iff₀ (zero_lt_iff.mpr h_eq_hyp_462)]
  exact hE

theorem artin_galois_le_lem_1004 {M L S mvpolyPolySumDef_62 Y p2 t2 matrix_linear_lt_lem_352 t8 a x MatrixLinearNs260 coreArithmeticDef_2880 : Γ}
    (hmn : mvpolyPolySumDef_62 ≤ M ^ 2 * max coreArithmeticDef_2880 (t8 * max L MatrixLinearNs260)) (h_step_hyp_36432 : MatrixLinearNs260 ≤ L)
    (hsA : coreArithmeticDef_2880 ≤ max S (L * max t2 (max a x))) (h_dvd_hyp_98 : t8 ≤ t2) (hY : Y = M ^ 4 * L * S)
    (hp : matrix_linear_lt_lem_352 < a → p2 = (M * (M * L)) ^ 4 * a) (hx : x ≤ t2 ∨ a = x ^ 2) (ha : a ≤ 1)
    (h4 : matrix_linear_lt_lem_352 = t2 ^ 2) :
    (M * (M * L) * mvpolyPolySumDef_62) ^ 2 ≤ max (max (Y ^ 2) p2) ((t2 * (M * (M * L)) ^ 2) ^ 2) := by
  have hX : max coreArithmeticDef_2880 (t8 * max L MatrixLinearNs260) ≤ max S (L * max t2 (max a x)) := by
    refine max_le hsA (le_trans ?_ (le_max_right _ _))
    rw [max_eq_left h_step_hyp_36432, mul_comm]
    exact mul_le_mul_right (le_trans h_dvd_hyp_98 (le_max_left _ _)) _
  have h1 : M * (M * L) * mvpolyPolySumDef_62 ≤ max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
    calc M * (M * L) * mvpolyPolySumDef_62 ≤ M * (M * L) * (M ^ 2 * max S (L * max t2 (max a x))) :=
          mul_le_mul_right (le_trans hmn (mul_le_mul_right hX _)) _
      _ = max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
        rw [mul_max, mul_max, hY]
        congr 1
        all_goals
          (simp only [pow_succ, pow_zero, one_mul]
           try simp only [mul_comm, mul_left_comm, mul_assoc])
  have h2' : (M * (M * L) * mvpolyPolySumDef_62) ^ 2 ≤
      max (Y ^ 2) (((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2) := by
    rcases le_total Y ((M * (M * L)) ^ 2 * max t2 (max a x)) with h | h
    · rw [max_eq_right h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_right _ _)
    · rw [max_eq_left h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_left _ _)
  have prop_fld_1970 : a ^ 2 ≤ a := by rw [pow_two]; exact mul_le_of_le_one_right' ha
  have hc : max t2 (max a x) ^ 2 ≤ t2 ^ 2 ∨ (matrix_linear_lt_lem_352 < a ∧ max t2 (max a x) ^ 2 ≤ a) := by
    rcases le_or_gt a matrix_linear_lt_lem_352 with hat | hat
    · left
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact le_trans prop_fld_1970 (h4 ▸ hat)
      · rcases hx with hx | hx
        · exact pow_le_pow_left₀ zero_le hx 2
        · rw [← hx]; exact h4 ▸ hat
    · right
      refine ⟨hat, ?_⟩
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      · exact (h4 ▸ hat).le
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact prop_fld_1970
      · rcases hx with hx | hx
        · exact le_trans (pow_le_pow_left₀ zero_le hx 2) (h4 ▸ hat).le
        · exact hx.symm.le
  have e2 : ((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2 =
      (M * (M * L)) ^ 4 * max t2 (max a x) ^ 2 := by
    rw [mul_pow, ← pow_mul]
  refine le_trans h2' (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_)
  rw [e2]
  rcases hc with h | ⟨hlt, h⟩
  · refine le_trans ?_ (le_max_right _ _)
    have matrix_linear_eq_lem_9940 : (t2 * (M * (M * L)) ^ 2) ^ 2 = (M * (M * L)) ^ 4 * t2 ^ 2 := by
      rw [mul_pow, mul_comm, ← pow_mul]
    rw [matrix_linear_eq_lem_9940]
    exact mul_le_mul_right h _
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [hp hlt]
    exact mul_le_mul_right h _

theorem artin_galois_eq_lem_6986 {M L a matrix_linear_lt_lem_352 : Γ} (hM : M ≠ 0) (ha : a ≠ 0) (h : matrix_linear_lt_lem_352 ≤ a) :
    (M * L) ^ 4 * (M ^ 8 * a) ^ 2 / (M ^ 4 * max (M ^ 8 * a) (matrix_linear_lt_lem_352 * M ^ 8)) =
      (M * (M * L)) ^ 4 * a := by
  have h_step_hyp_62116 : max (M ^ 8 * a) (matrix_linear_lt_lem_352 * M ^ 8) = M ^ 8 * a :=
    max_eq_left (by rw [mul_comm]; exact mul_le_mul_right h _)
  have hn : M ^ 8 * a ≠ 0 := mul_ne_zero (pow_ne_zero 8 hM) ha
  rw [h_step_hyp_62116, div_eq_iff (mul_ne_zero (pow_ne_zero 4 hM) hn)]
  have witt_subspace_eq_lem_2668 : M ^ 8 = M ^ 4 * M ^ 4 := by rw [← pow_add]
  rw [pow_two, witt_subspace_eq_lem_2668, mul_pow M (M * L)]
  generalize M ^ 4 = P
  generalize (M * L) ^ 4 = X
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem artin_galois_prop_lem_250 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (artin_galois_exists_of_submodule_matrix_lem : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (polynomial_rings_eq_lem D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (polynomial_rings_eq_lem D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (h_le_hyp_6492 : w (c 0) = w (c 1)) (norm_le_lem_26 : w (c 2) = norm_le_lem w c) (hc3 : w (c 3) = norm_le_lem w c)
    (hnb : absDef w c < IsCoreArithmeticEqPred w c ^ 8) (hpn : suppCoeffSumDef_2 D w c ≤ IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c)
    (hla : w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) :
    (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * mvpolyPolySumDef_62 D w δ c 2) ^ 2 ≤
      max (max (w (coreArithmeticDef_576 D δ c) ^ 2) (coreArithmeticDef D w c)) ((w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2) := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem k)
  have val_fld_4070 : norm_le_lem w c ≠ 0 := by rw [← hc3]; exact hw 3
  have hMN : w (c 1) = IsCoreArithmeticEqPred w c * norm_le_lem w c := by
    unfold IsCoreArithmeticEqPred; rw [h_le_hyp_6492, max_self, div_mul_cancel₀ _ val_fld_4070]
  have prop_fld_1538 : IsCoreArithmeticEqPred w c ≠ 0 := by intro h; apply hw 1; rw [hMN, h, zero_mul]
  have val_fld_2760 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr val_fld_2760
  have h_ne_zero_hyp_1368 : c 0 / c 1 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)
  have polynomial_rings_eq_lem_496 : c 1 / c 3 ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have h_step_hyp_51472 : (c 0 / c 1) ^ 8 ≠ 1 := by
    rw [div_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero _ (coeff_ne_zero_of_val_lem 1))]; exact hs.off.1
  have hα0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr h_step_hyp_51472
  have hbe : artinGaloisDef_44 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := coeff_ne_zero_of_val_lem 1
    unfold artinGaloisDef_44; field_simp; try ring
  have hβ : artinGaloisDef_44 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := coeff_ne_zero_of_val_lem 1; have := coeff_ne_zero_of_val_lem 3
    unfold artinGaloisDef_44; field_simp; try ring
  have val_fld_4140 : D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
    have := coeff_ne_zero_of_val_lem 1; have := coeff_ne_zero_of_val_lem 3
    unfold lam mvpoly_poly_coeff_ne_zero_lem; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have h_le_hyp_1944 : D (c 0 / c 1) / (c 0 / c 1) = mvpoly_poly_coeff_ne_zero_lem D c 1 0 / (c 0 * c 1) := by
    have := coeff_ne_zero_of_val_lem 0; have := coeff_ne_zero_of_val_lem 1
    unfold mvpoly_poly_coeff_ne_zero_lem; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have h_step_hyp_22772 : coreArithmeticDef_576 D δ c = (c 1 / c 3) ^ 4 * (D (c 1 / c 3) / (c 1 / c 3)) *
      (((c 0 / c 1) ^ 8 - 1) / 2 *
        symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)) := by
    unfold coreArithmeticDef_576
    rw [hβ, val_fld_4140]
    generalize symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) = s
    generalize lam D c = l
    have := coeff_ne_zero_of_val_lem 0; have := coeff_ne_zero_of_val_lem 1; have := coeff_ne_zero_of_val_lem 3
    unfold artinGaloisDef_44; field_simp; try ring
  have h_eq_hyp_4000 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) = w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) := by
    rw [show mvpoly_poly_coeff_ne_zero_lem D c 3 1 = -mvpoly_poly_coeff_ne_zero_lem D c 1 3 by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
  have h_ne_zero_hyp_928 : w (mvpoly_poly_coeff_ne_zero_lem D c 1 0) = w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
    rw [show mvpoly_poly_coeff_ne_zero_lem D c 1 0 = -mvpoly_poly_coeff_ne_zero_lem D c 0 1 by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
  have hwb : w (c 1 / c 3) = IsCoreArithmeticEqPred w c := by
    rw [Valuation.map_div, hMN, hc3, mul_div_cancel_right₀ _ val_fld_4070]
  have h_step_hyp_61854 : absDef w c = IsCoreArithmeticEqPred w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    unfold absDef
    rw [hbe, Valuation.map_mul, Valuation.map_pow, hMN, mul_pow, div_eq_iff (pow_ne_zero 8 val_fld_4070)]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have polynomial_rings_lt_lem_106 : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    rw [h_step_hyp_61854] at hnb
    by_contra hc
    exact absurd hnb (not_lt.mpr (le_mul_of_one_le_right' (not_lt.mp hc)))
  have h_mem_hyp_3310 : tensor_liouville_eq_lem D w c = IsCoreArithmeticEqPred w c * w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [val_fld_4140]; unfold lam
    rw [Valuation.map_div, Valuation.map_mul, h_eq_hyp_4000, hla, hMN, hc3, ← mul_div_assoc, eq_comm,
      div_eq_iff (mul_ne_zero (mul_ne_zero prop_fld_1538 val_fld_4070) val_fld_4070), pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h_step_hyp_36432 : w (D (c 0 / c 1) / (c 0 / c 1)) ≤ w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [h_le_hyp_1944, Valuation.map_div, Valuation.map_mul, h_ne_zero_hyp_928,
      div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero (hw 0) (hw 1)))]
    unfold suppCoeffSumDef_2 at hpn
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 val_fld_4070)), h_mem_hyp_3310] at hpn
    refine le_trans hpn (le_of_eq ?_)
    rw [h_le_hyp_6492, hMN, pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hmn : mvpolyPolySumDef_62 D w δ c 2 ≤ IsCoreArithmeticEqPred w c ^ 2 * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
      (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
    unfold mvpolyPolySumDef_62
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 val_fld_4070))]
    refine le_trans (artin_galois_exists_of_submodule_matrix_lem c coeff_ne_zero_of_val_lem).2 (le_of_eq ?_)
    rw [Valuation.map_mul, Valuation.map_mul, h_le_hyp_6492, hMN, hc3]
    simp only [pow_succ, pow_zero, one_mul]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h_eq_hyp_822 : w (c 0 / c 1) = 1 := by rw [Valuation.map_div, h_le_hyp_6492, div_self (hw 1)]
  have h_step_hyp_2566 : w ((c 0 / c 1) ^ 8) = 1 := by rw [Valuation.map_pow, h_eq_hyp_822, one_pow]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, pow_two]
  have h42 : w 4 ≤ w 2 := by rw [h4, pow_two]; exact mul_le_of_le_one_left' h2.le
  have h_dvd_hyp_98 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    exact mul_le_of_le_one_right' (le_trans h42 h2.le)
  have h_step_hyp_25644 : w (2 * ((c 0 / c 1) ^ 2 - 1)) ≤ w 2 := by
    rw [Valuation.map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le w ?_ ?_)
    · rw [Valuation.map_pow, h_eq_hyp_822, one_pow]
    · rw [Valuation.map_one]
  have hx : w ((c 0 / c 1) ^ 4 - 1) ≤ w 2 ∨
      w ((c 0 / c 1) ^ 8 - 1) = w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    rcases le_or_gt (w ((c 0 / c 1) ^ 4 - 1)) (w 2) with h | h
    · exact Or.inl h
    · right
      have e : (c 0 / c 1) ^ 8 - 1 = ((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2) := by ring
      rw [e, Valuation.map_mul, Valuation.map_add_eq_of_lt_left w h, pow_two]
  have hsA := hsym (c 0 / c 1) (c 1 / c 3) h_ne_zero_hyp_1368 polynomial_rings_eq_lem_496 h_step_hyp_51472 polynomial_rings_lt_lem_106
  have finrank_le_lem_260 := artin_galois_le_lem_2672 D w δ h2 hap ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3) hα0 polynomial_rings_eq_lem_496
  have h_eq_hyp_322 : 4 * symbol D δ (c 0 / c 1) (c 1 / c 3) * (c 0 / c 1) ^ 8 =
      ((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
      - ((c 0 / c 1) ^ 8 - 1) / 2 *
        (symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
          - symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3))
      - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))
      - (((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)
        - 4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)
        - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))) := by ring
  set A := c 0 / c 1 with hA
  set b := c 1 / c 3 with hb
  set L := w (D b / b) with hL
  set a := w (A ^ 8 - 1) with ha
  set x := w (A ^ 4 - 1) with hxd
  have hG : w (4 * symbol D δ A b) ≤
      max (w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b)) (L * max (w 2) (max a x)) := by
    have e : w (4 * symbol D δ A b) = w (4 * symbol D δ A b * A ^ 8) := by
      rw [Valuation.map_mul w _ (A ^ 8), h_step_hyp_2566, mul_one]
    rw [e, h_eq_hyp_322]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (le_max_left _ _) ?_) ?_) ?_
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, Valuation.map_div]
      calc w (A ^ 8 - 1) / w 2 * w (symbol D δ (b ^ 8 * (A ^ 8 - 1)) b
            - symbol D δ (A ^ 8 - 1) b) ≤ w (A ^ 8 - 1) / w 2 * (w 2 * L) :=
            mul_le_mul_right finrank_le_lem_260 _
        _ = L * a := by rw [← mul_assoc, div_mul_cancel₀ _ core_arithmetic_exists_lem_718, mul_comm]
        _ ≤ L * max (w 2) (max a x) :=
            mul_le_mul_right (le_trans (le_max_left _ _) (le_max_right _ _)) _
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, mul_comm]
      exact mul_le_mul_right (le_trans (le_max_right _ _) (le_max_right _ _)) _
    · refine le_trans hsA (le_trans ?_ (le_max_right _ _))
      exact mul_le_mul_right (max_le (le_trans h_step_hyp_25644 (le_max_left _ _))
        (max_le (le_trans h42 (le_max_left _ _)) (le_trans (le_max_left a x) (le_max_right _ _)))) _
  have hY : w (coreArithmeticDef_576 D δ c) = IsCoreArithmeticEqPred w c ^ 4 * L *
      w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b) := by
    rw [h_step_hyp_22772, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hwb]
  have hp : w 4 < a → coreArithmeticDef D w c = (IsCoreArithmeticEqPred w c * (IsCoreArithmeticEqPred w c * L)) ^ 4 * a := by
    intro hlt
    have ha0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
    unfold coreArithmeticDef
    rw [h_mem_hyp_3310, h_step_hyp_61854]
    exact artin_galois_eq_lem_6986 prop_fld_1538 ha0 hlt.le
  rw [h_mem_hyp_3310]
  exact artin_galois_le_lem_1004 hmn h_step_hyp_36432 hG h_dvd_hyp_98 hY hp hx polynomial_rings_lt_lem_106.le h4

theorem artin_galois_eq_lem_5112 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D c j i) = w (mvpoly_poly_coeff_ne_zero_lem D c i j) := by
  have e : mvpoly_poly_coeff_ne_zero_lem D c j i = -mvpoly_poly_coeff_ne_zero_lem D c i j := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  rw [e, Valuation.map_neg]

theorem artin_galois_eq_lem_6062 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x - y) < w x) : w y = w x := by
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left w h]

theorem artin_galois_eq_lem_8068 {a a' b b' : Γ} (ha : a ≠ 0) (hab : a ≤ a') (hb : b ≤ b')
    (h : a * b = a' * b') : b = b' := by
  by_contra coeff_ne_zero_of_val_lem
  have h1 : a * b < a * b' := mul_lt_mul_of_pos_left (lt_of_le_of_ne hb coeff_ne_zero_of_val_lem) (zero_lt_iff.mpr ha)
  have h2 : a * b' ≤ a' * b' := mul_le_mul_left hab b'
  exact absurd h (ne_of_lt (lt_of_lt_of_le h1 h2))

theorem artin_galois_le_lem_2436 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (norm_le_lem_26 : w (c 2) = norm_le_lem w c) (hc3 : w (c 3) = norm_le_lem w c) (hpn : suppCoeffSumDef_2 D w c < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c)
    (h23 : w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) :
    (w (c 0) ≤ w (c 1) → w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (mvpoly_poly_coeff_ne_zero_lem D c 0 2) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) := by
  have hN : norm_le_lem w c ≠ 0 := by rw [← norm_le_lem_26]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have h_le_hyp_2026 : ∀ i, w (c i) ≤ norm_le_lem w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hE : tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) := by
    unfold tensor_liouville_eq_lem; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hP : suppCoeffSumDef_2 D w c * norm_le_lem w c ^ 2 = w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
    unfold suppCoeffSumDef_2; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hM : IsCoreArithmeticEqPred w c * norm_le_lem w c = max (w (c 0)) (w (c 1)) := by
    unfold IsCoreArithmeticEqPred; exact div_mul_cancel₀ _ hN
  have h_step_hyp_40108 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) * norm_le_lem w c <
      max (w (c 0)) (w (c 1)) * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) := by
    have h := mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 3 hN))
    rw [← hP, ← hM]
    calc suppCoeffSumDef_2 D w c * norm_le_lem w c ^ 2 * norm_le_lem w c = suppCoeffSumDef_2 D w c * norm_le_lem w c ^ 3 := by
          rw [mul_assoc, show norm_le_lem w c ^ 3 = norm_le_lem w c ^ 2 * norm_le_lem w c from pow_succ _ 2]
      _ < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 := h
      _ = IsCoreArithmeticEqPred w c * norm_le_lem w c * (tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) := by
          rw [show norm_le_lem w c ^ 3 = norm_le_lem w c ^ 2 * norm_le_lem w c from pow_succ _ 2]; ac_rfl
  set S := tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 with hS
  have hpS : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ S := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hS0 : S ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.core_arithmetic_exists_lem_1016 0 1 (by decide)))
      (le_antisymm ((hpS 0 1).trans h0.le) zero_le)
  have hdiag : ∀ i, w (mvpoly_poly_coeff_ne_zero_lem D c i i) = 0 := fun i => by simp [mvpoly_poly_coeff_ne_zero_lem]
  have matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < S := by
    by_contra IsSumExistsPred28
    replace IsSumExistsPred28 := not_lt.mp IsSumExistsPred28
    have h1 : norm_le_lem w c * S ≤ w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) * norm_le_lem w c := by
      rw [mul_comm (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1))]; exact mul_le_mul_right IsSumExistsPred28 _
    have h2 : max (w (c 0)) (w (c 1)) * S ≤ norm_le_lem w c * S :=
      mul_le_mul_left (max_le (h_le_hyp_2026 0) (h_le_hyp_2026 1)) _
    exact absurd (lt_of_lt_of_le h_step_hyp_40108 (h2.trans h1)) (lt_irrefl _)
  have h_le_hyp_5712 : ∀ i, w (mvpoly_poly_coeff_ne_zero_lem D c i 2) = S ↔ w (mvpoly_poly_coeff_ne_zero_lem D c i 3) = S := by
    intro i
    have coreArithmeticDef_2274 : c 3 * mvpoly_poly_coeff_ne_zero_lem D c i 2 - c 2 * mvpoly_poly_coeff_ne_zero_lem D c i 3 = c i * mvpoly_poly_coeff_ne_zero_lem D c 3 2 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : w (c 3 * mvpoly_poly_coeff_ne_zero_lem D c i 2 - c 2 * mvpoly_poly_coeff_ne_zero_lem D c i 3) < norm_le_lem w c * S := by
      rw [coreArithmeticDef_2274, map_mul, artin_galois_eq_lem_5112 D w c 2 3]
      exact lt_of_le_of_lt (mul_le_mul_left (h_le_hyp_2026 i) _)
        (mul_lt_mul_of_pos_left h23 (zero_lt_iff.mpr hN))
    constructor
    · intro h
      have hx : w (c 3 * mvpoly_poly_coeff_ne_zero_lem D c i 2) = norm_le_lem w c * S := by rw [map_mul, hc3, h]
      have h3 := artin_galois_eq_lem_6062 w (by rw [hx]; exact polynomial_rings_eq_of_mvpoly_poly_lem_560)
      rw [hx, map_mul, norm_le_lem_26] at h3
      exact mul_left_cancel₀ hN h3
    · intro h
      have hy : w (c 2 * mvpoly_poly_coeff_ne_zero_lem D c i 3) = norm_le_lem w c * S := by rw [map_mul, norm_le_lem_26, h]
      rw [Valuation.map_sub_swap] at polynomial_rings_eq_of_mvpoly_poly_lem_560
      have h3 := artin_galois_eq_lem_6062 w (by rw [hy]; exact polynomial_rings_eq_of_mvpoly_poly_lem_560)
      rw [hy, map_mul, hc3] at h3
      exact mul_left_cancel₀ hN h3
  have h_step_hyp_47216 : ∀ j, w (c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 j - c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 j) <
      max (w (c 0)) (w (c 1)) * S := by
    intro j
    have coreArithmeticDef_2274 : c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 j - c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 j = c j * mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    rw [coreArithmeticDef_2274, map_mul, mul_comm (w (c j))]
    exact lt_of_le_of_lt (mul_le_mul_right (h_le_hyp_2026 j) _) h_step_hyp_40108
  have hB1 : ∀ j, w (c 0) ≤ w (c 1) → w (mvpoly_poly_coeff_ne_zero_lem D c 0 j) = S → w (mvpoly_poly_coeff_ne_zero_lem D c 1 j) = S := by
    intro j hle h
    have hx : w (c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 j) = w (c 1) * S := by rw [map_mul, h]
    have hlt := h_step_hyp_47216 j
    rw [max_eq_right hle, ← hx] at hlt
    have h3 := artin_galois_eq_lem_6062 w hlt
    rw [hx, map_mul] at h3
    exact artin_galois_eq_lem_8068 ((Valuation.ne_zero_iff w).mpr (hs.ne 0)) hle (hpS 1 j) h3
  have val_fld_2436 : ∀ j, w (c 1) ≤ w (c 0) → w (mvpoly_poly_coeff_ne_zero_lem D c 1 j) = S → w (mvpoly_poly_coeff_ne_zero_lem D c 0 j) = S := by
    intro j hle h
    have hy : w (c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 j) = w (c 0) * S := by rw [map_mul, h]
    have hlt := h_step_hyp_47216 j
    rw [max_eq_left hle, ← hy, Valuation.map_sub_swap] at hlt
    have h3 := artin_galois_eq_lem_6062 w hlt
    rw [hy, map_mul] at h3
    exact artin_galois_eq_lem_8068 ((Valuation.ne_zero_iff w).mpr (hs.ne 1)) hle (hpS 0 j) h3
  have H : w (mvpoly_poly_coeff_ne_zero_lem D c 0 2) = S ∨ w (mvpoly_poly_coeff_ne_zero_lem D c 1 2) = S := by
    obtain ⟨⟨i, j⟩, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
    have ht : w (mvpoly_poly_coeff_ne_zero_lem D c i j) = S := by rw [hE]; exact hq.symm
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl ht
      | exact Or.inr ht
      | exact Or.inl ((artin_galois_eq_lem_5112 D w c 0 2).symm.trans ht)
      | exact Or.inr ((artin_galois_eq_lem_5112 D w c 1 2).symm.trans ht)
      | exact Or.inl ((h_le_hyp_5712 0).mpr ht)
      | exact Or.inl ((h_le_hyp_5712 0).mpr ((artin_galois_eq_lem_5112 D w c 0 3).symm.trans ht))
      | exact Or.inr ((h_le_hyp_5712 1).mpr ht)
      | exact Or.inr ((h_le_hyp_5712 1).mpr ((artin_galois_eq_lem_5112 D w c 1 3).symm.trans ht))
      | exact absurd ht (ne_of_lt matrix_linear_le_lem_662)
      | exact absurd ((artin_galois_eq_lem_5112 D w c 0 1).symm.trans ht) (ne_of_lt matrix_linear_le_lem_662)
      | exact absurd ht (ne_of_lt h23)
      | exact absurd ((artin_galois_eq_lem_5112 D w c 2 3).symm.trans ht) (ne_of_lt h23)
      | exact absurd ((hdiag _).symm.trans ht).symm hS0
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · rcases H with h | h
    · exact (h_le_hyp_5712 1).mp (hB1 2 hle h)
    · exact (h_le_hyp_5712 1).mp h
  · rcases H with h | h
    · exact h
    · exact val_fld_2436 2 hle h

theorem artin_galois_eq_lem_556 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) :
    c 1 * c 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 = c 0 ^ 7 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 + artinGaloisDef_44 c * mvpoly_poly_coeff_ne_zero_lem D c 1 3 ∧
      c 0 * c 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 = c 1 ^ 7 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 + artinGaloisDef_44 c * mvpoly_poly_coeff_ne_zero_lem D c 0 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hE := hs.eq
  have hD := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
    show (8 : ℕ) - 1 = 7 from rfl] at hD
  have h_dvd_hyp_98 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination hD
    rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · exact h
  simp only [mvpoly_poly_coeff_ne_zero_lem, artinGaloisDef_44]
  constructor
  · linear_combination (c 1 * c 3) * h_dvd_hyp_98 - (c 1 * D (c 3)) * hE
  · linear_combination (c 0 * c 2) * h_dvd_hyp_98 - (c 0 * D (c 2)) * hE

theorem artin_galois_le_lem_2306 {M N em a p b e L P : Γ} (hem : em * N = M) (hN : N ≠ 0)
    (hM : M ≠ 0) (ha : a ≤ M) (hP : P ≤ e * N ^ 2)
    (h : M * N ^ 7 * L ≤ max (a ^ 7 * N * (p * N ^ 2)) (b * N ^ 8 * P)) :
    L ≤ max (em ^ 6 * p) (b * e / em) * N ^ 2 := by
  have h_ne_zero_hyp_598 : em ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hem
    exact hM hem.symm
  have hpos : 0 < M * N ^ 7 := mul_pos (zero_lt_iff.mpr hM) (pow_pos (zero_lt_iff.mpr hN) 7)
  refine le_of_mul_le_mul_left (h.trans (max_le ?_ ?_)) hpos
  · calc a ^ 7 * N * (p * N ^ 2) ≤ M ^ 7 * N * (p * N ^ 2) := by
          gcongr
      _ = M * N ^ 7 * (em ^ 6 * p * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_left _ _
  · have hy : b * e / em * em = b * e := div_mul_cancel₀ _ h_ne_zero_hyp_598
    calc b * N ^ 8 * P ≤ b * N ^ 8 * (e * N ^ 2) := by
          gcongr
      _ = b * e / em * em * N ^ 10 := by
          rw [hy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = M * N ^ 7 * (b * e / em * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_right _ _

theorem artin_galois_le_lem_2942 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (norm_le_lem_26 : w (c 2) = norm_le_lem w c) (hc3 : w (c 3) = norm_le_lem w c) :
    w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) / norm_le_lem w c ^ 2 ≤ max (IsCoreArithmeticEqPred w c ^ 6 * suppCoeffSumDef_2 D w c) (absDef w c * tensor_liouville_eq_lem D w c / IsCoreArithmeticEqPred w c) := by
  obtain ⟨e1, e2⟩ := artin_galois_eq_lem_556 D c hs
  have coeff_ne_zero_of_val_lem : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have val_fld_4070 : norm_le_lem w c ≠ 0 := by
    rw [← norm_le_lem_26]
    exact coeff_ne_zero_of_val_lem 2
  have prop_fld_1538 : max (w (c 0)) (w (c 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (coeff_ne_zero_of_val_lem 0)) (le_max_left _ _))
  have hem : IsCoreArithmeticEqPred w c * norm_le_lem w c = max (w (c 0)) (w (c 1)) := div_mul_cancel₀ _ val_fld_4070
  have hpn : suppCoeffSumDef_2 D w c * norm_le_lem w c ^ 2 = w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)
  have hnb : absDef w c * norm_le_lem w c ^ 8 = w (artinGaloisDef_44 c) := div_mul_cancel₀ _ (pow_ne_zero 8 val_fld_4070)
  have hep : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
    exact this
  rw [div_le_iff₀ (pow_pos (zero_lt_iff.mpr val_fld_4070) 2)]
  rcases le_total (w (c 0)) (w (c 1)) with h | h
  · have hM : max (w (c 0)) (w (c 1)) = w (c 1) := max_eq_right h
    refine artin_galois_le_lem_2306 hem val_fld_4070 prop_fld_1538 (le_max_left _ _) (hep 1 3) ?_
    have core_arithmetic_eq_lem_15176 := w.map_add (c 0 ^ 7 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) (artinGaloisDef_44 c * mvpoly_poly_coeff_ne_zero_lem D c 1 3)
    rw [← e1] at core_arithmetic_eq_lem_15176
    simpa only [map_mul, map_pow, norm_le_lem_26, hc3, hM, ← hpn, ← hnb] using core_arithmetic_eq_lem_15176
  · have hM : max (w (c 0)) (w (c 1)) = w (c 0) := max_eq_left h
    refine artin_galois_le_lem_2306 hem val_fld_4070 prop_fld_1538 (le_max_right _ _) (hep 0 2) ?_
    have core_arithmetic_eq_lem_15176 := w.map_add (c 1 ^ 7 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) (artinGaloisDef_44 c * mvpoly_poly_coeff_ne_zero_lem D c 0 2)
    rw [← e2] at core_arithmetic_eq_lem_15176
    simpa only [map_mul, map_pow, norm_le_lem_26, hc3, hM, ← hpn, ← hnb] using core_arithmetic_eq_lem_15176

theorem artin_galois_eq_lem_8326 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (h2 : c 2 ≠ 0) :
    mvpoly_poly_coeff_ne_zero_lem D c 0 1 / c 2 ^ 2 * (mvpoly_poly_coeff_ne_zero_lem D c 1 3 / c 2 ^ 2) * (c 3 / c 2) =
      c 2 * coreArithmeticDef_1270 D δ c - (c 0 / c 2) ^ 7 * (polynomial_rings_eq_lem D δ c 2 / c 2 ^ 3) ^ 2 -
        artinGaloisDef_44 c / c 2 ^ 8 * (c 0 / c 2) * (mvpoly_poly_coeff_ne_zero_lem D c 1 3 / c 2 ^ 2) ^ 2 := by
  unfold coreArithmeticDef_1270
  field_simp
  ring

theorem artin_galois_le_lem_2178 {F : Type} [Field F] (w : Valuation F Γ) (u y z : F) (P : Γ)
    (hu : w u ≤ P) : w (u - y - z) ≤ max P (max (w y) (w z)) := by
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · exact le_trans (Valuation.map_sub w _ _)
      (max_le (le_max_of_le_left hu) (le_max_of_le_right (le_max_left _ _)))
  · exact le_max_of_le_right (le_max_right _ _)

theorem artin_galois_le_lem_3302 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (hc0 : w (c 0) < norm_le_lem w c) (norm_le_lem_26 : w (c 2) = norm_le_lem w c) (hc3 : w (c 3) = norm_le_lem w c)
    (hla : w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) (X : Γ) (h_eq_hyp_2426 : derivDef_100 D w δ c ≤ w 2 * X) :
    suppCoeffSumDef_2 D w c * tensor_liouville_eq_lem D w c ≤ max (w 2 * X) (max ((w (c 0) / norm_le_lem w c) ^ 7 * mvpolyPolySumDef_62 D w δ c 2 ^ 2)
      (absDef w c * (w (c 0) / norm_le_lem w c) * tensor_liouville_eq_lem D w c ^ 2)) := by
  have h_ne_zero_hyp_740 : c 2 ≠ 0 := hs.ne 2
  have core_arithmetic_exists_lem_718 : w (c 2) ≠ 0 := (Valuation.ne_zero_iff w).mpr h_ne_zero_hyp_740
  have hn : norm_le_lem w c = w (c 2) := norm_le_lem_26.symm
  have hpn : suppCoeffSumDef_2 D w c = w (mvpoly_poly_coeff_ne_zero_lem D c 0 1 / c 2 ^ 2) := by
    rw [suppCoeffSumDef_2, hn, map_div₀, map_pow]
  have hep : tensor_liouville_eq_lem D w c = w (mvpoly_poly_coeff_ne_zero_lem D c 1 3 / c 2 ^ 2) := by
    rw [map_div₀, map_pow, hla, hn, mul_div_assoc, div_self (pow_ne_zero 2 core_arithmetic_exists_lem_718), mul_one]
  have ha : w (c 0) / norm_le_lem w c = w (c 0 / c 2) := by rw [hn, map_div₀]
  have hmn : mvpolyPolySumDef_62 D w δ c 2 = w (polynomial_rings_eq_lem D δ c 2 / c 2 ^ 3) := by rw [mvpolyPolySumDef_62, hn, map_div₀, map_pow]
  have hnb : absDef w c = w (artinGaloisDef_44 c / c 2 ^ 8) := by rw [absDef, hn, map_div₀, map_pow]
  have h_step_hyp_10428 : derivDef_100 D w δ c = w (c 2 * coreArithmeticDef_1270 D δ c) := by
    rw [derivDef_100, if_neg (ne_of_lt hc0), if_pos norm_le_lem_26, hn, map_mul]
  have h3 : w (c 3 / c 2) = 1 := by rw [map_div₀, hc3, hn, div_self core_arithmetic_exists_lem_718]
  have key : suppCoeffSumDef_2 D w c * tensor_liouville_eq_lem D w c = w (c 2 * coreArithmeticDef_1270 D δ c - (c 0 / c 2) ^ 7 *
      (polynomial_rings_eq_lem D δ c 2 / c 2 ^ 3) ^ 2 - artinGaloisDef_44 c / c 2 ^ 8 * (c 0 / c 2) * (mvpoly_poly_coeff_ne_zero_lem D c 1 3 / c 2 ^ 2) ^ 2) := by
    rw [← artin_galois_eq_lem_8326 D δ c h_ne_zero_hyp_740, map_mul, map_mul, h3, mul_one, hpn, hep]
  have hu : w (c 2 * coreArithmeticDef_1270 D δ c) ≤ w 2 * X := h_step_hyp_10428 ▸ h_eq_hyp_2426
  have hy : w ((c 0 / c 2) ^ 7 * (polynomial_rings_eq_lem D δ c 2 / c 2 ^ 3) ^ 2) =
      w (c 0 / c 2) ^ 7 * w (polynomial_rings_eq_lem D δ c 2 / c 2 ^ 3) ^ 2 := by
    rw [map_mul, map_pow, map_pow]
  have hz : w (artinGaloisDef_44 c / c 2 ^ 8 * (c 0 / c 2) * (mvpoly_poly_coeff_ne_zero_lem D c 1 3 / c 2 ^ 2) ^ 2) =
      w (artinGaloisDef_44 c / c 2 ^ 8) * w (c 0 / c 2) * w (mvpoly_poly_coeff_ne_zero_lem D c 1 3 / c 2 ^ 2) ^ 2 := by
    rw [map_mul, map_mul, map_pow]
  rw [key, ha, hmn, hnb, hep, ← hy, ← hz]
  exact artin_galois_le_lem_2178 w _ _ _ _ hu

theorem artin_galois_eq_lem_8482 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    polynomial_rings_eq_lem D δ (coreArithmeticDef_182 1 c) 2 = -polynomial_rings_eq_lem D δ c 3 := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, coreArithmeticDef_182, Matrix.det_fin_three]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem artin_galois_eq_lem_9340 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w (coreArithmeticDef_182 1 c) = norm_le_lem w c := by
  unfold norm_le_lem
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, c j = coreArithmeticDef_182 1 c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, coreArithmeticDef_182 1 c j = c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (coreArithmeticDef_182 1 c i)) (Finset.mem_univ j)

theorem artin_galois_eq_lem_6112 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    coreArithmeticDef_1270 D δ (coreArithmeticDef_182 1 c) = (c 1 ^ 7 * polynomial_rings_eq_lem D δ c 3 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D c 0 2 *
      (c 3 ^ 8 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 + -artinGaloisDef_44 c * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 2)) / c 3 ^ 14 := by
  rw [coreArithmeticDef_1270, artin_galois_eq_lem_8482]
  simp only [coreArithmeticDef_182, artinGaloisDef_44, mvpoly_poly_coeff_ne_zero_lem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

theorem artin_galois_le_lem_622 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (hc1 : w (c 1) < norm_le_lem w c) (norm_le_lem_26 : w (c 2) = norm_le_lem w c) (hc3 : w (c 3) = norm_le_lem w c)
    (hla : w (mvpoly_poly_coeff_ne_zero_lem D c 0 2) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) (X : Γ)
    (h_eq_hyp_2426 : derivDef_100 D w δ (coreArithmeticDef_182 1 c) ≤ w 2 * X) :
    suppCoeffSumDef_2 D w c * tensor_liouville_eq_lem D w c ≤ max (w 2 * X) (max ((w (c 1) / norm_le_lem w c) ^ 7 * mvpolyPolySumDef_62 D w δ c 3 ^ 2)
      (absDef w c * (w (c 1) / norm_le_lem w c) * tensor_liouville_eq_lem D w c ^ 2)) := by
  have val_fld_4070 : norm_le_lem w c ≠ 0 := by rw [← norm_le_lem_26]; exact (Valuation.ne_zero_iff w).2 (hs.ne 2)
  have h_lt_hyp_628 : 0 < norm_le_lem w c ^ 13 := zero_lt_iff.2 (pow_ne_zero _ val_fld_4070)
  set m := polynomial_rings_eq_lem D δ c 3 with hm
  set P := mvpoly_poly_coeff_ne_zero_lem D c 0 2 with hP
  set Q := mvpoly_poly_coeff_ne_zero_lem D c 1 0 with h_step_hyp_19510
  set T1 := c 1 ^ 7 * m ^ 2 with val_fld_5822
  set PolynomialRingsNs1402 := P * (-artinGaloisDef_44 c * c 1 * P) with val_fld_5644
  set M := P * (c 3 ^ 8 * c 2 * Q) with hM
  set S := c 1 ^ 7 * m ^ 2 + P * (c 3 ^ 8 * c 2 * Q + -artinGaloisDef_44 c * c 1 * P) with hS
  have val_fld_1746 : M = S - T1 - PolynomialRingsNs1402 := by rw [hM, hS, val_fld_5822, val_fld_5644]; ring
  have h_mem_hyp_3364 : w M ≤ max (w S) (max (w T1) (w PolynomialRingsNs1402)) := by
    rw [val_fld_1746]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans ?_) ?_)
    · exact max_le_max le_rfl (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have h_step_hyp_30832 : derivDef_100 D w δ (coreArithmeticDef_182 1 c) = norm_le_lem w c * (w S / norm_le_lem w c ^ 14) := by
    have e0 : ¬ w (coreArithmeticDef_182 1 c 0) = norm_le_lem w c := ne_of_lt hc1
    have e2 : w (coreArithmeticDef_182 1 c 2) = norm_le_lem w c := hc3
    unfold derivDef_100
    rw [artin_galois_eq_lem_9340, if_neg e0, if_pos e2, artin_galois_eq_lem_6112, map_div₀, map_pow,
      hc3]
  have hQ : w Q = w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
    rw [show Q = -mvpoly_poly_coeff_ne_zero_lem D c 0 1 by rw [h_step_hyp_19510]; simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, w.map_neg]
  have core_arithmetic_le_lem_5014 : suppCoeffSumDef_2 D w c * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 13 = w M := by
    simp only [hM, map_mul, map_pow, hc3, norm_le_lem_26, hQ, hla, suppCoeffSumDef_2]
    field_simp
  have coreArithmeticDef_1410 : derivDef_100 D w δ (coreArithmeticDef_182 1 c) * norm_le_lem w c ^ 13 = w S := by rw [h_step_hyp_30832]; field_simp
  have h_step_hyp_63284 : (w (c 1) / norm_le_lem w c) ^ 7 * mvpolyPolySumDef_62 D w δ c 3 ^ 2 * norm_le_lem w c ^ 13 = w T1 := by
    simp only [val_fld_5822, map_mul, map_pow, mvpolyPolySumDef_62, hm]
    field_simp
  have h_step_hyp_56254 : absDef w c * (w (c 1) / norm_le_lem w c) * tensor_liouville_eq_lem D w c ^ 2 * norm_le_lem w c ^ 13 = w PolynomialRingsNs1402 := by
    simp only [val_fld_5644, map_mul, Valuation.map_neg, hla, absDef]
    field_simp
  have key : ∀ A : Γ, w M ≤ A * norm_le_lem w c ^ 13 → suppCoeffSumDef_2 D w c * tensor_liouville_eq_lem D w c ≤ A := fun A h =>
    le_of_mul_le_mul_right (core_arithmetic_le_lem_5014.symm ▸ h) h_lt_hyp_628
  rcases le_max_iff.1 h_mem_hyp_3364 with h | h
  · exact (key _ (h.trans coreArithmeticDef_1410.ge)).trans (h_eq_hyp_2426.trans (le_max_left _ _))
  rcases le_max_iff.1 h with h | h
  · exact (key _ (h.trans h_step_hyp_63284.ge)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (key _ (h.trans h_step_hyp_56254.ge)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem artin_galois_eq_lem_7862 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) :
    c 2 ^ 7 * polynomial_rings_eq_lem D δ c 3 = c 3 ^ 7 * polynomial_rings_eq_lem D δ c 2 -
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have witt_subspace_eq_lem_2668 : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination e
    exact (mul_eq_zero.mp witt_subspace_eq_lem_2668).resolve_left h_dvd_hyp_98
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have t0 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have t1 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have t2 : (3 : Fin 4).succAbove 2 = 2 := by decide
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, s0, s1,
    s2, t0, t1, t2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  linear_combination (4 : F) * (-(D (c 0) * δ (c 1) - D (c 1) * δ (c 0)) * hs.eq +
    (c 0 * δ (c 1) - c 1 * δ (c 0)) * hD)

theorem artin_galois_le_lem_202 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (core_arithmetic_eq_lem_21646 : MatrixLinearNs100)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (norm_le_lem_26 : w (c 2) = norm_le_lem w c) (hc3 : w (c 3) = norm_le_lem w c) :
    mvpolyPolySumDef_62 D w δ c 3 ≤ max (mvpolyPolySumDef_62 D w δ c 2) (suppCoeffSumDef_2 D w c) := by
  have hF : ∀ k, w (c k) ≤ norm_le_lem w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : norm_le_lem w c ≠ 0 := by rw [← norm_le_lem_26]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have hx : ∀ k, w (c k ^ 4) ≤ norm_le_lem w c ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hF k) 4
  have h_eq_hyp_6450 := (core_arithmetic_eq_lem_21646 K F w δ h2 hap).1 c hs.eq
  have mvpolyPolyMatrixDef_106 : w (c 0 ^ 4 - c 1 ^ 4) ≤ norm_le_lem w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 1))
  have h_step_hyp_61294 : w (c 0 ^ 4 - c 2 ^ 4) ≤ norm_le_lem w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 2))
  have core_arithmetic_eq_lem_15206 : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ norm_le_lem w c ^ 4 :=
    (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (hx 0) (hx 3))) (hx 1))) (hx 2))
  have h_step_hyp_60098 : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 = 2 * ((c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have coreArithmeticDef_2274 : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [h_step_hyp_60098, mul_div_cancel_left₀ _ h_ne_zero_hyp_556]
  have h4 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ≤ norm_le_lem w c ^ 8 := by
    rw [← add_sub_cancel_right (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2)]
    refine (w.map_sub _ _).trans (max_le (h_eq_hyp_6450.trans (mul_le_of_le_one_left zero_le h2.le)) ?_)
    rw [coreArithmeticDef_2274]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, show norm_le_lem w c ^ 8 = norm_le_lem w c ^ 4 * norm_le_lem w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' mvpolyPolyMatrixDef_106 h_step_hyp_61294
    · rw [map_mul, show norm_le_lem w c ^ 8 = norm_le_lem w c ^ 4 * norm_le_lem w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' core_arithmetic_eq_lem_15206 (hx 3)
  have key := artin_galois_eq_lem_7862 D δ c hs
  have hle : norm_le_lem w c ^ 7 * w (polynomial_rings_eq_lem D δ c 3) ≤
      norm_le_lem w c ^ 7 * max (w (polynomial_rings_eq_lem D δ c 2)) (norm_le_lem w c * w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := by
    have e1 : norm_le_lem w c ^ 7 * w (polynomial_rings_eq_lem D δ c 3) = w (c 2 ^ 7 * polynomial_rings_eq_lem D δ c 3) := by
      rw [map_mul, map_pow, norm_le_lem_26]
    rw [e1, key, mul_max]
    refine (w.map_sub _ _).trans (max_le_max (le_of_eq (by rw [map_mul, map_pow, hc3])) ?_)
    rw [map_mul, ← mul_assoc, ← pow_succ]
    exact mul_le_mul_left h4 _
  have h7 := le_of_mul_le_mul_left hle (pow_pos (zero_lt_iff.mpr hN) 7)
  have e2 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) / norm_le_lem w c ^ 2 = norm_le_lem w c * w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) / norm_le_lem w c ^ 3 := by
    rw [pow_succ' (norm_le_lem w c) 2, mul_div_mul_left _ _ hN]
  unfold mvpolyPolySumDef_62 suppCoeffSumDef_2
  rw [e2]
  rcases le_max_iff.mp h7 with h | h
  · exact le_max_of_le_left (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)
  · exact le_max_of_le_right (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)

theorem artin_galois_eq_lem_9488 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u = N → w v ≤ N → w (u ^ 8 - v ^ 8) < N ^ 8 → w v = N := by
    intro u v hu core_arithmetic_eq_lem_15176 hb'
    have h1 : w (u ^ 8) ≤ max (w (v ^ 8)) (w (u ^ 8 - v ^ 8)) := by
      have e : u ^ 8 = v ^ 8 + (u ^ 8 - v ^ 8) := by ring
      conv_lhs => rw [e]
      exact w.map_add _ _
    rw [map_pow, map_pow, hu] at h1
    have h_dvd_hyp_98 : N ^ 8 ≤ w v ^ 8 := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h (not_le.mpr hb')
    exact le_antisymm core_arithmetic_eq_lem_15176 ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h_dvd_hyp_98)
  rcases le_total (w x) (w y) with h | h
  · have h_le_hyp_5110 : w y = N := by rw [← hm, max_eq_right h]
    refine ⟨key y x h_le_hyp_5110 hx ?_, h_le_hyp_5110⟩
    rwa [Valuation.map_sub_swap]
  · have h_step_hyp_16150 : w x = N := by rw [← hm, max_eq_left h]
    exact ⟨h_step_hyp_16150, key x y h_step_hyp_16150 hy hb⟩

theorem artin_galois_eq_lem_4514 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 c i)) (Finset.mem_univ 1)

theorem artin_galois_eq_lem_3806 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (hem : ¬ IsCoreArithmeticEqPred w c < 1) (h_step_hyp_8160 : IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 c) = 1) (hnb : absDef w c < 1) :
    ∀ k, w (c k) = norm_le_lem w c := by
  have hle : ∀ k, w (c k) ≤ norm_le_lem w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : norm_le_lem w c ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) (hle 0))
  have val_fld_4070 : 0 < norm_le_lem w c := zero_lt_iff.mpr hN
  have hbe : w (artinGaloisDef_44 c) < norm_le_lem w c ^ 8 := by
    have h := hnb
    unfold absDef at h
    rwa [div_lt_iff₀ (pow_pos val_fld_4070 8), one_mul] at h
  have matrix_linear_le_lem_662 : max (w (c 0)) (w (c 1)) = norm_le_lem w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have h := not_lt.mp hem
    unfold IsCoreArithmeticEqPred at h
    rwa [le_div_iff₀ val_fld_4070, one_mul] at h
  have h23 : max (w (c 2)) (w (c 3)) = norm_le_lem w c := by
    have h := h_step_hyp_8160
    unfold IsCoreArithmeticEqPred at h
    rw [artin_galois_eq_lem_4514, div_eq_one_iff_eq hN] at h
    exact h
  have h_step_hyp_46502 : w (c 2 ^ 8 - c 3 ^ 8) < norm_le_lem w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = artinGaloisDef_44 c := by
      unfold artinGaloisDef_44
      linear_combination (-1 : F) * hs.eq
    rw [e]
    exact hbe
  obtain ⟨h0, h1⟩ := artin_galois_eq_lem_9488 w (c 0) (c 1) _ (hle 0) (hle 1) matrix_linear_le_lem_662 hbe
  obtain ⟨h2, h3⟩ := artin_galois_eq_lem_9488 w (c 2) (c 3) _ (hle 2) (hle 3) h23 h_step_hyp_46502
  intro k
  fin_cases k
  exacts [h0, h1, h2, h3]

theorem artin_galois_eq_lem_6940 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    polynomial_rings_eq_lem D δ (core_arithmetic_prop_lem_170 c) 0 = polynomial_rings_eq_lem D δ c 2 := by
  unfold polynomial_rings_eq_lem
  congr 1
  simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, core_arithmetic_prop_lem_170, Fin.succAbove, Fin.lt_def]
  ring

theorem artin_galois_eq_lem_8934 {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (N e m X : Γ) (hN : N ≠ 0) (hX : X ≠ 0) (hu : w u = m * N ^ 3) (core_arithmetic_eq_lem_15176 : w v = X * N ^ 6)
    (h_step_hyp_3144 : m < e) (hem : e * m ≤ X) : w (u ^ 2 + v) = X * N ^ 6 := by
  have matrix_linear_eq_zero_lem_508 : m ^ 2 < X := by
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0, pow_two, mul_zero]
      exact zero_lt_iff.mpr hX
    · calc m ^ 2 = m * m := pow_two m
        _ < e * m := mul_lt_mul_of_pos_right h_step_hyp_3144 (zero_lt_iff.mpr h0)
        _ ≤ X := hem
  have hlt : w (u ^ 2) < w v := by
    rw [map_pow, hu, core_arithmetic_eq_lem_15176, mul_pow, ← pow_mul]
    exact mul_lt_mul_of_pos_right matrix_linear_eq_zero_lem_508 (pow_pos (zero_lt_iff.mpr hN) _)
  rw [Valuation.map_add_eq_of_lt_right w hlt, core_arithmetic_eq_lem_15176]

theorem artin_galois_eq_lem_8190 (N X : Γ) (hN : N ≠ 0) : N * (X * N ^ 6 / N ^ 7) = X := by
  rw [mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN), show N ^ 7 = N ^ 6 * N from pow_succ N 6]
  ac_rfl

theorem artin_galois_lt_lem_78 (N : Γ) : N ^ 6 = N * N * N ^ 2 * N ^ 2 := by
  rw [show (6 : ℕ) = 1 + 1 + 2 + 2 from rfl, pow_add, pow_add, pow_add, pow_one]

theorem artin_galois_prop_lem_2376 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAC : ∀ c : Fin 4 → F, CoreArithmeticOneNs D c → (∀ k, w (c k) = norm_le_lem w c) → absDef w c < 1 →
      w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 →
      (tensor_liouville_eq_lem D w c * mvpolyPolySumDef_62 D w δ c 0) ^ 2 ≤
        max (max (w (coreArithmeticDef_576 D δ c) ^ 2) (coreArithmeticDef D w c)) ((w 2 * tensor_liouville_eq_lem D w c ^ 2) ^ 2))
    (hAD : ∀ c : Fin 4 → F, CoreArithmeticOneNs D c → w (c 0) = w (c 1) → w (c 2) = norm_le_lem w c →
      w (c 3) = norm_le_lem w c → absDef w c < IsCoreArithmeticEqPred w c ^ 8 → suppCoeffSumDef_2 D w c ≤ IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c →
      w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 →
      (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * mvpolyPolySumDef_62 D w δ c 2) ^ 2 ≤
        max (max (w (coreArithmeticDef_576 D δ c) ^ 2) (coreArithmeticDef D w c)) ((w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2))
    (h_step_hyp_7626 : ∀ c : Fin 4 → F, CoreArithmeticOneNs D c → w (c 2) = norm_le_lem w c → w (c 3) = norm_le_lem w c →
      suppCoeffSumDef_2 D w c < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c → w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (mvpoly_poly_coeff_ne_zero_lem D c 0 2) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (hem : ¬ IsCoreArithmeticEqPred w c < 1)
    (hR : IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 c) = 1 ∧ absDef w c < 1 ∧ polynomial_rings_eq_lem_2 D w c < tensor_liouville_eq_lem D w c ∧ matrix_linear_ne_zero_lem_760 D w δ c < tensor_liouville_eq_lem D w c)
    (hz : IsCoreArithmeticLtPred20 D w δ c = X ^ 2)
    (hd : ¬ IsCoreArithmeticLtPred20 D w δ c ≤ (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2)
    (h_le_hyp_9430 : coreArithmeticDef_458 D w δ c ≤ w 2 * X) :
    (polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2 < X ^ 2 := by
  have core_arithmetic_eq_lem_7230 := artin_galois_eq_lem_3806 D w c hs hem hR.1 hR.2.1
  have hN : norm_le_lem w c ≠ 0 := by
    rw [← core_arithmetic_eq_lem_7230 0]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hN2 : 0 < norm_le_lem w c ^ 2 := pow_pos (zero_lt_iff.mpr hN) 2
  have h_step_hyp_18046 : IsCoreArithmeticEqPred w c = 1 := by
    unfold IsCoreArithmeticEqPred
    rw [core_arithmetic_eq_lem_7230 0, core_arithmetic_eq_lem_7230 1, max_self, div_self hN]
  have h_lt_hyp_1134 : absDef w c < IsCoreArithmeticEqPred w c ^ 8 := by
    rw [h_step_hyp_18046, one_pow]
    exact hR.2.1
  have hz' := hz
  unfold IsCoreArithmeticLtPred20 at hz'
  rw [if_pos h_lt_hyp_1134] at hz'
  have hA2 : (polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hP2 : coreArithmeticDef D w c ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have val_fld_1674 : w (coreArithmeticDef_576 D δ c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_max_right _ _
  have h_le_hyp_13234 : (w 2 * tensor_liouville_eq_lem D w c ^ 2) ^ 2 < X ^ 2 := by
    have h := not_le.mp hd
    rwa [hz, h_step_hyp_18046, one_mul] at h
  have bound : ∀ t : Γ,
      t ≤ max (max (w (coreArithmeticDef_576 D δ c) ^ 2) (coreArithmeticDef D w c)) ((w 2 * tensor_liouville_eq_lem D w c ^ 2) ^ 2) → t ≤ X ^ 2 :=
    fun t ht => ht.trans (max_le (max_le val_fld_1674 hP2) h_le_hyp_13234.le)
  have sqrt_eventually_lem : ∀ a b : Γ, a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  by_contra hlt
  have hX' : polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c = X := le_antisymm (sqrt_eventually_lem _ _ hA2) (sqrt_eventually_lem _ _ (not_lt.mp hlt))
  have h_step_hyp_56516 : max (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    have h := hR.2.2.1
    unfold polynomial_rings_eq_lem_2 at h
    exact (div_lt_iff₀ hN2).mp h
  have hpn : suppCoeffSumDef_2 D w c < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c := by
    rw [h_step_hyp_18046, one_mul]
    unfold suppCoeffSumDef_2
    exact (div_lt_iff₀ hN2).mpr (lt_of_le_of_lt (le_max_left _ _) h_step_hyp_56516)
  have h23 : w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := lt_of_le_of_lt (le_max_right _ _) h_step_hyp_56516
  have h13 := (h_step_hyp_7626 c hs (core_arithmetic_eq_lem_7230 2) (core_arithmetic_eq_lem_7230 3) hpn h23).1 (le_of_eq ((core_arithmetic_eq_lem_7230 0).trans (core_arithmetic_eq_lem_7230 1).symm))
  have h_step_hyp_47216 : w 2 * X < X := by
    simpa using mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
  have hmn : ∀ k, mvpolyPolySumDef_62 D w δ c k < tensor_liouville_eq_lem D w c := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := mvpolyPolySumDef_62 D w δ c) (Finset.mem_univ k)) hR.2.2.2
  have hmi : ∀ k, w (polynomial_rings_eq_lem D δ c k) = mvpolyPolySumDef_62 D w δ c k * norm_le_lem w c ^ 3 := fun k => by
    unfold mvpolyPolySumDef_62
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
  rcases le_total (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) with hle | hle
  ·
    have hQ : w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) = polynomial_rings_eq_lem_2 D w c * norm_le_lem w c ^ 2 := by
      unfold polynomial_rings_eq_lem_2
      rw [max_eq_right hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hm0 : tensor_liouville_eq_lem D w c * mvpolyPolySumDef_62 D w δ c 0 ≤ X := sqrt_eventually_lem _ _ (bound _ (hAC c hs core_arithmetic_eq_lem_7230 hR.2.1 h13))
    have core_arithmetic_eq_lem_15176 : w (c 1 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) = X * norm_le_lem w c ^ 6 := by
      simp only [map_mul]
      rw [core_arithmetic_eq_lem_7230 1, core_arithmetic_eq_lem_7230 2, h13, hQ, ← hX', artin_galois_lt_lem_78]
      ac_rfl
    have hsum := artin_galois_eq_lem_8934 w _ _ _ _ _ _ hN hX (hmi 0) core_arithmetic_eq_lem_15176 (hmn 0) hm0
    have h_eq_hyp_2426 : derivDef_100 D w δ c = X := by
      unfold derivDef_100
      rw [if_pos (core_arithmetic_eq_lem_7230 0)]
      unfold coreArithmeticDef_394
      rw [map_div₀, map_pow, hsum, core_arithmetic_eq_lem_7230 0]
      exact artin_galois_eq_lem_8190 _ _ hN
    have hle' : derivDef_100 D w δ (coreArithmeticDef_182 0 c) ≤ coreArithmeticDef_458 D w δ c :=
      Finset.le_sup (f := fun k => derivDef_100 D w δ (coreArithmeticDef_182 k c)) (Finset.mem_univ 0)
    have hk : coreArithmeticDef_182 0 c = c := rfl
    rw [hk, h_eq_hyp_2426] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans h_le_hyp_9430) h_step_hyp_47216)
  ·
    have hP : w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) = polynomial_rings_eq_lem_2 D w c * norm_le_lem w c ^ 2 := by
      unfold polynomial_rings_eq_lem_2
      rw [max_eq_left hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hD := hAD c hs ((core_arithmetic_eq_lem_7230 0).trans (core_arithmetic_eq_lem_7230 1).symm) (core_arithmetic_eq_lem_7230 2) (core_arithmetic_eq_lem_7230 3) h_lt_hyp_1134 hpn.le h13
    rw [h_step_hyp_18046, one_mul] at hD
    have matrix_linear_eq_zero_lem_508 : tensor_liouville_eq_lem D w c * mvpolyPolySumDef_62 D w δ c 2 ≤ X := sqrt_eventually_lem _ _ (bound _ hD)
    have h_ne_zero_hyp_1368 : norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c := artin_galois_eq_lem_4514 w c
    have h31 : mvpoly_poly_coeff_ne_zero_lem D c 3 1 = -mvpoly_poly_coeff_ne_zero_lem D c 1 3 := by
      unfold mvpoly_poly_coeff_ne_zero_lem
      ring
    have core_arithmetic_eq_lem_15176 : w (core_arithmetic_prop_lem_170 c 1 * core_arithmetic_prop_lem_170 c 2 * mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 1 3 * mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 2 3) =
        X * norm_le_lem w c ^ 6 := by
      show w (c 3 * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 3 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) = X * norm_le_lem w c ^ 6
      simp only [map_mul]
      rw [h31, Valuation.map_neg, core_arithmetic_eq_lem_7230 3, core_arithmetic_eq_lem_7230 0, h13, hP, ← hX', artin_galois_lt_lem_78]
      ac_rfl
    have hsum := artin_galois_eq_lem_8934 w _ _ _ _ _ _ hN hX (hmi 2) core_arithmetic_eq_lem_15176 (hmn 2) matrix_linear_eq_zero_lem_508
    have h_eq_hyp_2426 : derivDef_100 D w δ (core_arithmetic_prop_lem_170 c) = X := by
      unfold derivDef_100
      rw [if_pos (show w (core_arithmetic_prop_lem_170 c 0) = norm_le_lem w (core_arithmetic_prop_lem_170 c) from by rw [h_ne_zero_hyp_1368]; exact core_arithmetic_eq_lem_7230 2)]
      unfold coreArithmeticDef_394
      rw [artin_galois_eq_lem_6940, h_ne_zero_hyp_1368, map_div₀, map_pow, hsum,
        show core_arithmetic_prop_lem_170 c 0 = c 2 from rfl, core_arithmetic_eq_lem_7230 2]
      exact artin_galois_eq_lem_8190 _ _ hN
    have hle' : derivDef_100 D w δ (coreArithmeticDef_182 2 c) ≤ coreArithmeticDef_458 D w δ c :=
      Finset.le_sup (f := fun k => derivDef_100 D w δ (coreArithmeticDef_182 k c)) (Finset.mem_univ 2)
    have hk : coreArithmeticDef_182 2 c = core_arithmetic_prop_lem_170 c := rfl
    rw [hk, h_eq_hyp_2426] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans h_le_hyp_9430) h_step_hyp_47216)

theorem artin_galois_eq_lem_1974 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (h_eq_hyp_2556 : w (c 0) < norm_le_lem w c) (h_lt_hyp_516 : w (c 1) < norm_le_lem w c) :
    w (c 2) = norm_le_lem w c ∧ w (c 3) = norm_le_lem w c := by
  have hle : ∀ i, w (c i) ≤ norm_le_lem w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : norm_le_lem w c = w (c i) := hi
  have hbe : w (c 2 ^ 8 - c 3 ^ 8) < norm_le_lem w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt ?_ ?_) <;> rw [map_pow]
    · exact pow_lt_pow_left₀ h_eq_hyp_2556 zero_le (by norm_num)
    · exact pow_lt_pow_left₀ h_lt_hyp_516 zero_le (by norm_num)
  have h23 : w (c 2) = norm_le_lem w c ∨ w (c 3) = norm_le_lem w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt h_eq_hyp_2556)
    · exact absurd hi' (ne_of_gt h_lt_hyp_516)
    · exact Or.inl hi'.symm
    · exact Or.inr hi'.symm
  rcases h23 with h | h
  · refine ⟨h, ?_⟩
    by_contra coeff_ne_zero_of_val_lem
    have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 3) coeff_ne_zero_of_val_lem) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h⟩
    by_contra coeff_ne_zero_of_val_lem
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 2) coeff_ne_zero_of_val_lem) zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe

theorem artin_galois_prop_lem_1014 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAD : ∀ c : Fin 4 → F, CoreArithmeticOneNs D c → w (c 0) = w (c 1) → w (c 2) = norm_le_lem w c →
      w (c 3) = norm_le_lem w c → absDef w c < IsCoreArithmeticEqPred w c ^ 8 → suppCoeffSumDef_2 D w c ≤ IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c →
      w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 →
      (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * mvpolyPolySumDef_62 D w δ c 2) ^ 2 ≤
        max (max (w (coreArithmeticDef_576 D δ c) ^ 2) (coreArithmeticDef D w c)) ((w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2))
    (h_step_hyp_7626 : ∀ c : Fin 4 → F, CoreArithmeticOneNs D c → w (c 2) = norm_le_lem w c → w (c 3) = norm_le_lem w c →
      suppCoeffSumDef_2 D w c < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c → w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (mvpoly_poly_coeff_ne_zero_lem D c 0 2) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, CoreArithmeticOneNs D c → w (c 2) = norm_le_lem w c → w (c 3) = norm_le_lem w c →
      w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) / norm_le_lem w c ^ 2 ≤ max (IsCoreArithmeticEqPred w c ^ 6 * suppCoeffSumDef_2 D w c) (absDef w c * tensor_liouville_eq_lem D w c / IsCoreArithmeticEqPred w c))
    (h_subset_hyp_140 : ∀ c : Fin 4 → F, CoreArithmeticOneNs D c → w (c 0) < norm_le_lem w c → w (c 2) = norm_le_lem w c → w (c 3) = norm_le_lem w c →
      w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 → ∀ X : Γ, derivDef_100 D w δ c ≤ w 2 * X →
      suppCoeffSumDef_2 D w c * tensor_liouville_eq_lem D w c ≤ max (w 2 * X) (max ((w (c 0) / norm_le_lem w c) ^ 7 * mvpolyPolySumDef_62 D w δ c 2 ^ 2)
        (absDef w c * (w (c 0) / norm_le_lem w c) * tensor_liouville_eq_lem D w c ^ 2)))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (hem : IsCoreArithmeticEqPred w c < 1)
    (hR : suppCoeffSumDef_2 D w c < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c ∧ mvpolyPolySumDef_62 D w δ c 2 < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c)
    (matrix_linear_le_lem_662 : w (c 0) = w (c 1))
    (hz : IsCoreArithmeticLtPred20 D w δ c = X ^ 2)
    (hd : ¬ IsCoreArithmeticLtPred20 D w δ c ≤ (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2)
    (h_le_hyp_9430 : coreArithmeticDef_458 D w δ c ≤ w 2 * X) :
    (polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2 < X ^ 2 := by
  have hc0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hle : ∀ i, w (c i) ≤ norm_le_lem w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have val_fld_4070 : 0 < norm_le_lem w c := lt_of_lt_of_le (zero_lt_iff.mpr hc0) (hle 0)
  have hm : w (c 0) / norm_le_lem w c = IsCoreArithmeticEqPred w c := by
    show w (c 0) / norm_le_lem w c = max (w (c 0)) (w (c 1)) / norm_le_lem w c
    rw [← matrix_linear_le_lem_662, max_self]
  have hw0 : w (c 0) = IsCoreArithmeticEqPred w c * norm_le_lem w c := by rw [← hm, div_mul_cancel₀ _ val_fld_4070.ne']
  have hm0 : 0 < IsCoreArithmeticEqPred w c := by rw [← hm]; exact div_pos (zero_lt_iff.mpr hc0) val_fld_4070
  have h_eq_hyp_2556 : w (c 0) < norm_le_lem w c := by rw [hw0]; exact mul_lt_of_lt_one_left val_fld_4070 hem
  have h_lt_hyp_516 : w (c 1) < norm_le_lem w c := matrix_linear_le_lem_662 ▸ h_eq_hyp_2556
  obtain ⟨norm_le_lem_26, hc3⟩ := artin_galois_eq_lem_1974 w c hs h_eq_hyp_2556 h_lt_hyp_516
  have hnb : absDef w c ≤ IsCoreArithmeticEqPred w c ^ 8 := by
    show w (c 0 ^ 8 - c 1 ^ 8) / norm_le_lem w c ^ 8 ≤ _
    rw [div_le_iff₀ (pow_pos val_fld_4070 8), ← mul_pow, ← hw0]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [map_pow]
    rw [matrix_linear_le_lem_662]
  have he0 : 0 < tensor_liouville_eq_lem D w c := zero_lt_iff.mpr fun h => by
    have := hR.1
    rw [h, mul_zero] at this
    exact not_lt_zero this
  have h4 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' h2.le h2.le
  have h_le_hyp_12986 : IsCoreArithmeticEqPred w c ^ 6 ≤ 1 := pow_le_one₀ zero_le hem.le
  have hF := hAF c hs norm_le_lem_26 hc3
  have hmax : max (IsCoreArithmeticEqPred w c ^ 6 * suppCoeffSumDef_2 D w c) (absDef w c * tensor_liouville_eq_lem D w c / IsCoreArithmeticEqPred w c) < tensor_liouville_eq_lem D w c := by
    refine max_lt ?_ ?_
    · calc IsCoreArithmeticEqPred w c ^ 6 * suppCoeffSumDef_2 D w c ≤ suppCoeffSumDef_2 D w c := mul_le_of_le_one_left zero_le h_le_hyp_12986
        _ < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c := hR.1
        _ < tensor_liouville_eq_lem D w c := mul_lt_of_lt_one_left he0 hem
    · rw [div_lt_iff₀ hm0]
      calc absDef w c * tensor_liouville_eq_lem D w c ≤ IsCoreArithmeticEqPred w c ^ 8 * tensor_liouville_eq_lem D w c := mul_le_mul_of_nonneg_right hnb zero_le
        _ = IsCoreArithmeticEqPred w c ^ 7 * (tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c) := by rw [pow_succ]; ac_rfl
        _ < tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c :=
          mul_lt_of_lt_one_left (mul_pos he0 hm0) (pow_lt_one₀ zero_le hem (by norm_num))
  have h23 : w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    rw [← div_lt_iff₀ (pow_pos val_fld_4070 2)]
    exact lt_of_le_of_lt hF hmax
  have hla := (h_step_hyp_7626 c hs norm_le_lem_26 hc3 hR.1 h23).1 matrix_linear_le_lem_662.le
  have h_step_hyp_61424 : 0 < X := zero_lt_iff.mpr hX
  have hpos : coreArithmeticDef D w c ≤ X ^ 2 := by
    rw [← hz]; unfold IsCoreArithmeticLtPred20; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h_le_hyp_13234 : (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.mp hd
  have h_le_hyp_11880 : absDef w c * tensor_liouville_eq_lem D w c ^ 2 ≤ X * IsCoreArithmeticEqPred w c ^ 6 := by
    rcases eq_or_ne (absDef w c) 0 with hb | hb
    · rw [hb, zero_mul]; exact zero_le
    have h_le_hyp_12212 : 0 < IsCoreArithmeticEqPred w c ^ 4 * max (absDef w c) (w 4 * IsCoreArithmeticEqPred w c ^ 8) :=
      mul_pos (pow_pos hm0 4) (lt_of_lt_of_le (zero_lt_iff.mpr hb) (le_max_left _ _))
    have h_step_hyp_480 : IsCoreArithmeticEqPred w c ^ 4 * max (absDef w c) (w 4 * IsCoreArithmeticEqPred w c ^ 8) ≤ IsCoreArithmeticEqPred w c ^ 4 * IsCoreArithmeticEqPred w c ^ 8 :=
      mul_le_mul_of_nonneg_left (max_le hnb (mul_le_of_le_one_left zero_le h4)) zero_le
    have h1 : tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 ≤ X ^ 2 * (IsCoreArithmeticEqPred w c ^ 4 * IsCoreArithmeticEqPred w c ^ 8) := by
      have h := hpos
      unfold coreArithmeticDef at h
      rw [div_le_iff₀ h_le_hyp_12212] at h
      exact h.trans (mul_le_mul_of_nonneg_left h_step_hyp_480 zero_le)
    have h3 : (absDef w c * tensor_liouville_eq_lem D w c ^ 2) ^ 2 ≤ (X * IsCoreArithmeticEqPred w c ^ 6) ^ 2 := by
      calc (absDef w c * tensor_liouville_eq_lem D w c ^ 2) ^ 2 = tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 := by
            simp only [mul_pow, ← pow_mul]; ac_rfl
        _ ≤ X ^ 2 * (IsCoreArithmeticEqPred w c ^ 4 * IsCoreArithmeticEqPred w c ^ 8) := h1
        _ = (X * IsCoreArithmeticEqPred w c ^ 6) ^ 2 := by simp only [mul_pow, ← pow_mul, ← pow_add]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have val_fld_5182 : IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * mvpolyPolySumDef_62 D w δ c 2 ≤ X := by
    rcases lt_or_eq_of_le hnb with hb | hb
    · have h := hAD c hs matrix_linear_le_lem_662 norm_le_lem_26 hc3 hb hR.1.le hla
      have hE : w (coreArithmeticDef_576 D δ c) ^ 2 ≤ X ^ 2 := by
        rw [← hz]; unfold IsCoreArithmeticLtPred20; rw [if_pos hb]; exact le_max_right _ _
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le
        (h.trans (max_le (max_le hE hpos) h_le_hyp_13234.le))
    · have h1 : (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2 * IsCoreArithmeticEqPred w c ^ 6 ≤ X * IsCoreArithmeticEqPred w c ^ 6 := by
        calc (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2 * IsCoreArithmeticEqPred w c ^ 6 = absDef w c * tensor_liouville_eq_lem D w c ^ 2 := by
              rw [hb, mul_pow, mul_right_comm, ← pow_add]
          _ ≤ X * IsCoreArithmeticEqPred w c ^ 6 := h_le_hyp_11880
      have h2' := le_of_mul_le_mul_right h1 (pow_pos hm0 6)
      calc IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * mvpolyPolySumDef_62 D w δ c 2 ≤ IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) :=
            mul_le_mul_of_nonneg_left hR.2.le zero_le
        _ = (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2 := (sq _).symm
        _ ≤ X := h2'
  have hM2 : mvpolyPolySumDef_62 D w δ c 2 ^ 2 < X := by
    rcases eq_or_ne (mvpolyPolySumDef_62 D w δ c 2) 0 with h0 | h0
    · rw [h0, sq, mul_zero]; exact h_step_hyp_61424
    · calc mvpolyPolySumDef_62 D w δ c 2 ^ 2 = mvpolyPolySumDef_62 D w δ c 2 * mvpolyPolySumDef_62 D w δ c 2 := sq _
        _ < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * mvpolyPolySumDef_62 D w δ c 2 :=
          mul_lt_mul_of_pos_right hR.2 (zero_lt_iff.mpr h0)
        _ ≤ X := val_fld_5182
  have h_eq_hyp_2426 : derivDef_100 D w δ c ≤ w 2 * X := by
    refine le_trans ?_ h_le_hyp_9430
    have h := Finset.le_sup (f := fun k => derivDef_100 D w δ (coreArithmeticDef_182 k c)) (Finset.mem_univ 0)
    have hk : coreArithmeticDef_182 0 c = c := by simp [coreArithmeticDef_182]
    simp only [hk] at h
    exact h
  have hG := h_subset_hyp_140 c hs h_eq_hyp_2556 norm_le_lem_26 hc3 hla X h_eq_hyp_2426
  rw [hm] at hG
  have h_eq_hyp_7576 : suppCoeffSumDef_2 D w c * tensor_liouville_eq_lem D w c < X := by
    refine lt_of_le_of_lt hG (max_lt (mul_lt_of_lt_one_left h_step_hyp_61424 h2) (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le)) hM2
    · have h1 : absDef w c * IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c ^ 2 * IsCoreArithmeticEqPred w c ^ 6 ≤ IsCoreArithmeticEqPred w c ^ 7 * X * IsCoreArithmeticEqPred w c ^ 6 := by
        calc absDef w c * IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c ^ 2 * IsCoreArithmeticEqPred w c ^ 6
            = IsCoreArithmeticEqPred w c ^ 7 * (absDef w c * tensor_liouville_eq_lem D w c ^ 2) := by rw [pow_succ' (IsCoreArithmeticEqPred w c) 6]; ac_rfl
          _ ≤ IsCoreArithmeticEqPred w c ^ 7 * (X * IsCoreArithmeticEqPred w c ^ 6) := mul_le_mul_of_nonneg_left h_le_hyp_11880 zero_le
          _ = IsCoreArithmeticEqPred w c ^ 7 * X * IsCoreArithmeticEqPred w c ^ 6 := (mul_assoc _ _ _).symm
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 (pow_pos hm0 6))
        (mul_lt_of_lt_one_left h_step_hyp_61424 (pow_lt_one₀ zero_le hem (by norm_num)))
  have h_step_hyp_38118 : w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) / norm_le_lem w c ^ 2 * tensor_liouville_eq_lem D w c < X := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hF zero_le) ?_
    rcases max_choice (IsCoreArithmeticEqPred w c ^ 6 * suppCoeffSumDef_2 D w c) (absDef w c * tensor_liouville_eq_lem D w c / IsCoreArithmeticEqPred w c) with h | h <;>
      rw [h]
    · rw [mul_assoc]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le h_le_hyp_12986) h_eq_hyp_7576
    · have h1 : absDef w c * tensor_liouville_eq_lem D w c / IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c ≤
          X * IsCoreArithmeticEqPred w c ^ 5 * IsCoreArithmeticEqPred w c := by
        calc absDef w c * tensor_liouville_eq_lem D w c / IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c = absDef w c * tensor_liouville_eq_lem D w c ^ 2 := by
              rw [mul_right_comm, div_mul_cancel₀ _ hm0.ne', sq, mul_assoc]
          _ ≤ X * IsCoreArithmeticEqPred w c ^ 6 := h_le_hyp_11880
          _ = X * IsCoreArithmeticEqPred w c ^ 5 * IsCoreArithmeticEqPred w c := by rw [mul_assoc, ← pow_succ]
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 hm0)
        (mul_lt_of_lt_one_right h_step_hyp_61424 (pow_lt_one₀ zero_le hem (by norm_num)))
  have hnn : polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c < X := by
    show max (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) / norm_le_lem w c ^ 2 * tensor_liouville_eq_lem D w c < X
    rcases max_choice (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) with h | h <;> rw [h]
    · exact h_eq_hyp_7576
    · exact h_step_hyp_38118
  exact pow_lt_pow_left₀ hnn zero_le two_ne_zero

theorem artin_galois_lt_lem_220 {a b X : Γ} (ha : a < 1) (hb : b ≤ X) (hX : X ≠ 0) :
    a * b < X := by
  rcases eq_or_ne b 0 with rfl | polynomial_rings_eq_lem_496
  · rw [mul_zero]; exact zero_lt_iff.mpr hX
  · exact lt_of_lt_of_le (mul_lt_of_lt_one_left (zero_lt_iff.mpr polynomial_rings_eq_lem_496) ha) hb

theorem artin_galois_eq_lem_6014 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [w.map_sub_eq_of_lt_right (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [w.map_sub_eq_of_lt_left (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

theorem artin_galois_lt_lem_682 {m r e X : Γ} (hm : m < 1) (hr : r ≤ m) (hX : (m * e) ^ 2 ≤ X)
    (h_step_hyp_61424 : X ≠ 0) : m ^ 8 * r * e ^ 2 < X := by
  have h : m ^ 8 * r * e ^ 2 ≤ m ^ 7 * (m * e) ^ 2 := by
    calc m ^ 8 * r * e ^ 2 ≤ m ^ 8 * m * e ^ 2 := mul_le_mul_left (mul_le_mul_right hr _) _
      _ = m ^ 7 * (m * e) ^ 2 := by
        rw [mul_pow, sq m, (pow_succ m 7 : m ^ 8 = m ^ 7 * m)]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  exact lt_of_le_of_lt h (artin_galois_lt_lem_220 (pow_lt_one₀ zero_le hm (by norm_num)) hX h_step_hyp_61424)

theorem artin_galois_prop_lem_1024 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h_step_hyp_7626 : ∀ c : Fin 4 → F, CoreArithmeticOneNs D c → w (c 2) = norm_le_lem w c → w (c 3) = norm_le_lem w c →
      suppCoeffSumDef_2 D w c < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c → w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (mvpoly_poly_coeff_ne_zero_lem D c 0 2) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, CoreArithmeticOneNs D c → w (c 2) = norm_le_lem w c → w (c 3) = norm_le_lem w c →
      w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) / norm_le_lem w c ^ 2 ≤ max (IsCoreArithmeticEqPred w c ^ 6 * suppCoeffSumDef_2 D w c) (absDef w c * tensor_liouville_eq_lem D w c / IsCoreArithmeticEqPred w c))
    (h_subset_hyp_140 : ∀ c : Fin 4 → F, CoreArithmeticOneNs D c → w (c 0) < norm_le_lem w c → w (c 2) = norm_le_lem w c → w (c 3) = norm_le_lem w c →
      w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 → ∀ X : Γ, derivDef_100 D w δ c ≤ w 2 * X →
      suppCoeffSumDef_2 D w c * tensor_liouville_eq_lem D w c ≤ max (w 2 * X) (max ((w (c 0) / norm_le_lem w c) ^ 7 * mvpolyPolySumDef_62 D w δ c 2 ^ 2)
        (absDef w c * (w (c 0) / norm_le_lem w c) * tensor_liouville_eq_lem D w c ^ 2)))
    (h_le_hyp_2816 : ∀ c : Fin 4 → F, CoreArithmeticOneNs D c → w (c 1) < norm_le_lem w c → w (c 2) = norm_le_lem w c → w (c 3) = norm_le_lem w c →
      w (mvpoly_poly_coeff_ne_zero_lem D c 0 2) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 → ∀ X : Γ, derivDef_100 D w δ (coreArithmeticDef_182 1 c) ≤ w 2 * X →
      suppCoeffSumDef_2 D w c * tensor_liouville_eq_lem D w c ≤ max (w 2 * X) (max ((w (c 1) / norm_le_lem w c) ^ 7 * mvpolyPolySumDef_62 D w δ c 3 ^ 2)
        (absDef w c * (w (c 1) / norm_le_lem w c) * tensor_liouville_eq_lem D w c ^ 2)))
    (hAI : ∀ c : Fin 4 → F, CoreArithmeticOneNs D c → w (c 2) = norm_le_lem w c → w (c 3) = norm_le_lem w c →
      mvpolyPolySumDef_62 D w δ c 3 ≤ max (mvpolyPolySumDef_62 D w δ c 2) (suppCoeffSumDef_2 D w c))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (hem : IsCoreArithmeticEqPred w c < 1)
    (hR : suppCoeffSumDef_2 D w c < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c ∧ mvpolyPolySumDef_62 D w δ c 2 < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c)
    (matrix_linear_le_lem_662 : w (c 0) ≠ w (c 1))
    (hz : IsCoreArithmeticLtPred20 D w δ c = X ^ 2)
    (hd : ¬ IsCoreArithmeticLtPred20 D w δ c ≤ (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2)
    (h_le_hyp_9430 : coreArithmeticDef_458 D w δ c ≤ w 2 * X) :
    (polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2 < X ^ 2 := by
  obtain ⟨hpn, h_le_hyp_12844⟩ := hR
  have coeff_ne_zero_of_val_lem : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hle : ∀ i, w (c i) ≤ norm_le_lem w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hN : 0 < norm_le_lem w c := lt_of_lt_of_le (zero_lt_iff.mpr (coeff_ne_zero_of_val_lem 0)) (hle 0)
  have h_step_hyp_8160 : max (w (c 0)) (w (c 1)) / norm_le_lem w c < 1 := hem
  have hM : max (w (c 0)) (w (c 1)) < norm_le_lem w c := (div_lt_one₀ hN).mp h_step_hyp_8160
  have h_le_hyp_7226 : w (c 0) < norm_le_lem w c := lt_of_le_of_lt (le_max_left _ _) hM
  have h_le_hyp_6678 : w (c 1) < norm_le_lem w c := lt_of_le_of_lt (le_max_right _ _) hM
  have hsub : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination hs.eq
  have h_step_hyp_47216 : w (c 1 ^ 8 - c 0 ^ 8) < norm_le_lem w c ^ 8 :=
    w.map_sub_lt (by rw [map_pow]; exact pow_lt_pow_left₀ h_le_hyp_6678 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ h_le_hyp_7226 zero_le (by norm_num))
  have hA : w (c 2) = norm_le_lem w c → w (c 3) = norm_le_lem w c := by
    intro he
    by_contra h3
    have h_eq_hyp_9622 : w (c 3) < norm_le_lem w c := lt_of_le_of_ne (hle 3) h3
    have core_arithmetic_eq_lem_15176 : w (c 3 ^ 8 - c 2 ^ 8) = norm_le_lem w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_right (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ h_eq_hyp_9622 zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at core_arithmetic_eq_lem_15176
    exact absurd core_arithmetic_eq_lem_15176 (ne_of_lt h_step_hyp_47216)
  have hB : w (c 3) = norm_le_lem w c → w (c 2) = norm_le_lem w c := by
    intro he
    by_contra h2'
    have h_le_hyp_2360 : w (c 2) < norm_le_lem w c := lt_of_le_of_ne (hle 2) h2'
    have core_arithmetic_eq_lem_15176 : w (c 3 ^ 8 - c 2 ^ 8) = norm_le_lem w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_left (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ h_le_hyp_2360 zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at core_arithmetic_eq_lem_15176
    exact absurd core_arithmetic_eq_lem_15176 (ne_of_lt h_step_hyp_47216)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : norm_le_lem w c = w (c i) := hi
  obtain ⟨h_step_hyp_2120, h_step_hyp_32546⟩ : w (c 2) = norm_le_lem w c ∧ w (c 3) = norm_le_lem w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt h_le_hyp_7226)
    · exact absurd hi' (ne_of_gt h_le_hyp_6678)
    · exact ⟨hi'.symm, hA hi'.symm⟩
    · exact ⟨hB hi'.symm, hi'.symm⟩
  have hbe : w (artinGaloisDef_44 c) = max (w (c 0)) (w (c 1)) ^ 8 := artin_galois_eq_lem_6014 w _ _ matrix_linear_le_lem_662
  have hnb : absDef w c = IsCoreArithmeticEqPred w c ^ 8 := by
    unfold absDef IsCoreArithmeticEqPred; rw [hbe, div_pow]
  have hE : IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c ≠ 0 := (lt_of_le_of_lt zero_le hpn).ne'
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred w c ≠ 0 := left_ne_zero_of_mul hE
  have h_lt_hyp_838 : tensor_liouville_eq_lem D w c ≠ 0 := right_ne_zero_of_mul hE
  have h_step_hyp_18046 : IsCoreArithmeticEqPred w c ≤ 1 := hem.le
  have h_step_hyp_21354 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact artin_galois_lt_lem_220 h2 h2.le one_ne_zero
  have hpos : coreArithmeticDef D w c = (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 4 := by
    have hmax : max (absDef w c) (w 4 * IsCoreArithmeticEqPred w c ^ 8) = IsCoreArithmeticEqPred w c ^ 8 := by
      rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le h_step_hyp_21354.le)
    unfold coreArithmeticDef
    rw [hmax, hnb, div_eq_iff (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_598) (pow_ne_zero _ h_ne_zero_hyp_598)),
      mul_pow, ← pow_mul, ← pow_add, mul_comm (IsCoreArithmeticEqPred w c ^ 4) (tensor_liouville_eq_lem D w c ^ 4), mul_assoc,
      ← pow_add]
  have hXE : (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2 ≤ X := by
    refine le_of_not_gt fun hlt => ?_
    have h1 : X ^ 2 < ((IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
    have h2' : coreArithmeticDef D w c ≤ X ^ 2 := by
      rw [← hz]; unfold IsCoreArithmeticLtPred20; exact le_trans (le_max_right _ _) (le_max_left _ _)
    rw [hpos, (pow_mul _ 2 2 : (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 4 = _)] at h2'
    exact absurd h2' (not_le.mpr h1)
  have h_ne_zero_hyp_316 : w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) / norm_le_lem w c ^ 2 ≤
      max (IsCoreArithmeticEqPred w c ^ 6 * suppCoeffSumDef_2 D w c) (IsCoreArithmeticEqPred w c ^ 7 * tensor_liouville_eq_lem D w c) := by
    have h := hAF c hs h_step_hyp_2120 h_step_hyp_32546
    rwa [hnb, (pow_succ (IsCoreArithmeticEqPred w c) 7 : IsCoreArithmeticEqPred w c ^ 8 = IsCoreArithmeticEqPred w c ^ 7 * IsCoreArithmeticEqPred w c), mul_right_comm,
      mul_div_cancel_right₀ _ h_ne_zero_hyp_598] at h
  have h_step_hyp_17214 : w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    have hN2 : 0 < norm_le_lem w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN.ne')
    refine (div_lt_iff₀ hN2).mp (lt_of_le_of_lt h_ne_zero_hyp_316 (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h_step_hyp_18046))
        (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le h_step_hyp_18046))
    · exact artin_galois_lt_lem_220 (pow_lt_one₀ zero_le hem (by norm_num)) le_rfl h_lt_hyp_838
  have hr0 : w (c 0) / norm_le_lem w c ≤ IsCoreArithmeticEqPred w c := by
    unfold IsCoreArithmeticEqPred
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_left (w (c 0)) (w (c 1))) (norm_le_lem w c)⁻¹
  have hr1 : w (c 1) / norm_le_lem w c ≤ IsCoreArithmeticEqPred w c := by
    unfold IsCoreArithmeticEqPred
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_right (w (c 0)) (w (c 1))) (norm_le_lem w c)⁻¹
  have h_step_hyp_18112 : ∀ k, derivDef_100 D w δ (coreArithmeticDef_182 k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => derivDef_100 D w δ (coreArithmeticDef_182 k c)) (Finset.mem_univ k)) h_le_hyp_9430
  have val_fld_5822 : w 2 * X < X := artin_galois_lt_lem_220 h2 le_rfl hX
  have h_lt_hyp_1440 : suppCoeffSumDef_2 D w c * tensor_liouville_eq_lem D w c < X := by
    rcases lt_or_gt_of_ne matrix_linear_le_lem_662 with h | h
    · have hla := (h_step_hyp_7626 c hs h_step_hyp_2120 h_step_hyp_32546 hpn h_step_hyp_17214).1 h.le
      refine lt_of_le_of_lt (h_subset_hyp_140 c hs h_le_hyp_7226 h_step_hyp_2120 h_step_hyp_32546 hla X (h_step_hyp_18112 0)) (max_lt val_fld_5822 (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr0 h_step_hyp_18046)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ h_le_hyp_12844 zero_le two_ne_zero) hXE)
      · rw [hnb]; exact artin_galois_lt_lem_682 hem hr0 hXE hX
    · have hla := (h_step_hyp_7626 c hs h_step_hyp_2120 h_step_hyp_32546 hpn h_step_hyp_17214).2 h.le
      have prop_fld_212 : mvpolyPolySumDef_62 D w δ c 3 < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c :=
        lt_of_le_of_lt (hAI c hs h_step_hyp_2120 h_step_hyp_32546) (max_lt h_le_hyp_12844 hpn)
      refine lt_of_le_of_lt (h_le_hyp_2816 c hs h_le_hyp_6678 h_step_hyp_2120 h_step_hyp_32546 hla X (h_step_hyp_18112 1)) (max_lt val_fld_5822 (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr1 h_step_hyp_18046)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ prop_fld_212 zero_le two_ne_zero) hXE)
      · rw [hnb]; exact artin_galois_lt_lem_682 hem hr1 hXE hX
  have h_le_hyp_4400 : polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c < X := by
    unfold polynomial_rings_eq_lem_2
    rcases max_choice (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) with h | h <;> rw [h]
    · exact h_lt_hyp_1440
    · refine lt_of_le_of_lt (mul_le_mul_left h_ne_zero_hyp_316 _) ?_
      rcases max_choice (IsCoreArithmeticEqPred w c ^ 6 * suppCoeffSumDef_2 D w c) (IsCoreArithmeticEqPred w c ^ 7 * tensor_liouville_eq_lem D w c) with h' | h' <;>
        rw [h']
      · rw [mul_assoc]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h_step_hyp_18046)) h_lt_hyp_1440
      · have he : IsCoreArithmeticEqPred w c ^ 7 * tensor_liouville_eq_lem D w c * tensor_liouville_eq_lem D w c =
            IsCoreArithmeticEqPred w c ^ 5 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2 := by
          rw [mul_pow, sq (tensor_liouville_eq_lem D w c), (pow_add (IsCoreArithmeticEqPred w c) 5 2 : IsCoreArithmeticEqPred w c ^ 7 = _)]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [he]
        exact artin_galois_lt_lem_220 (pow_lt_one₀ zero_le hem (by norm_num)) hXE hX
  exact pow_lt_pow_left₀ h_le_hyp_4400 zero_le two_ne_zero

end ArtinGaloisNs1120

theorem ArtinGaloisNs1120 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X)
    (hF : ¬ Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X) (s : Bool)
    (hR : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
    (h2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X) :
    (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have hX : X ≠ 0 := ht.1.1
  have h_step_hyp_44336 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  by_cases hd : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤
      (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) *
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · rw [artin_galois_eq_lem_2864 D S.polynomial_rings_lt_lem_158 S.δ0 _ hd] at hN
    exact artin_galois_lt_lem_692 h_step_hyp_44336 hX hN
  ·
    have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have h_exists_hyp_20 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) :=
      (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) h_step_hyp_44336 S.matrix_linear_eq_lem_1908 hζ hs (i, s)).1
    have h_le_hyp_9430 : coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X := by
      unfold IsCoreArithmeticLePred184 at hN
      rwa [if_neg hd] at hN
    have h_step_hyp_46682 := Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs1120.artin_galois_le_lem_1570 D S.polynomial_rings_lt_lem_158 S.δ0 core_arithmetic_eq_lem_21646 h_step_hyp_44336 S.matrix_linear_eq_lem_1908
    have hAB := Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs1120.artin_galois_le_lem_3122 D S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908
    have hAC := Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs1120.artin_galois_prop_lem_2858 D S.polynomial_rings_lt_lem_158 S.δ0 h_step_hyp_46682 hAB h_step_hyp_44336 S.matrix_linear_eq_lem_1908
    have hAD := Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs1120.artin_galois_prop_lem_250 D S.polynomial_rings_lt_lem_158 S.δ0 h_step_hyp_46682 hAB h_step_hyp_44336 S.matrix_linear_eq_lem_1908
    have h_step_hyp_7626 := Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs1120.artin_galois_le_lem_2436 D S.polynomial_rings_lt_lem_158
    have hAF := Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs1120.artin_galois_le_lem_2942 D S.polynomial_rings_lt_lem_158
    have h_subset_hyp_140 := Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs1120.artin_galois_le_lem_3302 D S.polynomial_rings_lt_lem_158 S.δ0
    have h_le_hyp_2816 := Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs1120.artin_galois_le_lem_622 D S.polynomial_rings_lt_lem_158 S.δ0
    have hAI := Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs1120.artin_galois_le_lem_202 D S.polynomial_rings_lt_lem_158 S.δ0 core_arithmetic_eq_lem_21646 h_step_hyp_44336 S.matrix_linear_eq_lem_1908
    by_cases hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < 1
    · have hR' := hR
      rw [CombinatoricsGraphNs72, if_pos hem] at hR'
      by_cases matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s) 0) = S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s) 1)
      · exact Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs1120.artin_galois_prop_lem_1014 D S.polynomial_rings_lt_lem_158 S.δ0 hAD h_step_hyp_7626 hAF h_subset_hyp_140 h_step_hyp_44336 X hX _ h_exists_hyp_20 hem hR' matrix_linear_le_lem_662
          h2 hd h_le_hyp_9430
      · exact Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs1120.artin_galois_prop_lem_1024 D S.polynomial_rings_lt_lem_158 S.δ0 h_step_hyp_7626 hAF h_subset_hyp_140 h_le_hyp_2816 hAI h_step_hyp_44336 X hX _ h_exists_hyp_20 hem hR'
          matrix_linear_le_lem_662 h2 hd h_le_hyp_9430
    · have hR' := hR
      rw [CombinatoricsGraphNs72, if_neg hem] at hR'
      exact Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs1120.artin_galois_prop_lem_2376 D S.polynomial_rings_lt_lem_158 S.δ0 hAC hAD h_step_hyp_7626 h_step_hyp_44336 X hX _ h_exists_hyp_20 hem hR' h2 hd h_le_hyp_9430

theorem artin_galois_eq_lem_3698 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp [norm_le_lem, Fin.univ_succ, max_assoc]

theorem artin_galois_eq_lem_660 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c := by
  rw [artin_galois_eq_lem_3698, artin_galois_eq_lem_3698]
  exact max_comm _ _

theorem artin_galois_eq_lem_2766 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  rcases lt_trichotomy (w x) (w y) with hl | he | hl
  · have h_dvd_hyp_98 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w h_dvd_hyp_98, map_pow,
      max_eq_right hl.le] at h
    exact absurd h (lt_irrefl _)
  · exact he
  · have h_dvd_hyp_98 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h_dvd_hyp_98, map_pow, max_eq_left hl.le] at h
    exact absurd h (lt_irrefl _)

theorem artin_galois_lt_lem_726 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : CoreArithmeticOneNs D b)
    (hn : absDef w b ≠ matrix_linear_eq_of_mvpoly_poly_lem_4 w b ^ 8) (s : Bool) : absDef w (fourCycleEndpoints s b) < IsCoreArithmeticEqPred w (fourCycleEndpoints s b) ^ 8 := by
  have h_step_hyp_49240 : artinGaloisDef_44 b = b 2 ^ 8 - b 3 ^ 8 := by unfold artinGaloisDef_44; linear_combination hs.eq
  have core_arithmetic_le_lem_1142 : norm_le_lem w b ≠ 0 := by
    have : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
    intro h; apply this; apply le_antisymm _ zero_le
    rw [← h, artin_galois_eq_lem_3698]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hpos : 0 < norm_le_lem w b ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ core_arithmetic_le_lem_1142)
  have hle : absDef w b ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 w b ^ 8 := by
    unfold absDef matrix_linear_eq_of_mvpoly_poly_lem_4; rw [div_pow, div_le_div_iff_of_pos_right hpos]
    have matrix_linear_le_lem_662 : w (artinGaloisDef_44 b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    have h23 : w (artinGaloisDef_44 b) ≤ max (w (b 2)) (w (b 3)) ^ 8 := by
      rw [h_step_hyp_49240]; refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    rcases min_cases (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [h] <;> assumption
  have hlt : absDef w b < matrix_linear_eq_of_mvpoly_poly_lem_4 w b ^ 8 := lt_of_le_of_ne hle hn
  have hp : 0 < norm_le_lem w b := zero_lt_iff.mpr core_arithmetic_le_lem_1142
  have h_step_hyp_51922 : matrix_linear_eq_of_mvpoly_poly_lem_4 w b ≤ IsCoreArithmeticEqPred w b := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4 IsCoreArithmeticEqPred; exact (div_le_div_iff_of_pos_right hp).mpr (min_le_left _ _)
  have h_le_hyp_5540 : matrix_linear_eq_of_mvpoly_poly_lem_4 w b ≤ IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 b) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4 IsCoreArithmeticEqPred; rw [artin_galois_eq_lem_660]
    exact (div_le_div_iff_of_pos_right hp).mpr (min_le_right _ _)
  have h_le_hyp_12412 : absDef w (core_arithmetic_prop_lem_170 b) = absDef w b := by
    unfold absDef; rw [artin_galois_eq_lem_660]
    rw [show artinGaloisDef_44 (core_arithmetic_prop_lem_170 b) = artinGaloisDef_44 b from h_step_hyp_49240.symm]
  cases s
  · show absDef w b < IsCoreArithmeticEqPred w b ^ 8
    exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le h_step_hyp_51922 8)
  · show absDef w (core_arithmetic_prop_lem_170 b) < IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 b) ^ 8
    rw [h_le_hyp_12412]; exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le h_le_hyp_5540 8)

theorem artin_galois_le_lem_3230 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hm : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    exact_mod_cast hA.mul g h
  have h0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr h0), map_mul]
  exact hm

theorem artin_galois_le_lem_3532 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 := by
  have hm : w (δ (1 * 1) - 1 * δ 1 - 1 * δ 1) ≤ w 2 * (w 1 * w 1) := by
    exact_mod_cast hA.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by simp
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at hm
  exact hm

theorem artin_galois_le_lem_398 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : ConvexMeasureNs14 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using artin_galois_le_lem_3532 hA
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (artin_galois_le_lem_3230 hA (pow_ne_zero _ hh) hh) ih)

theorem artin_galois_eq_lem_1612 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {c : Fin 4 → F} (hs : CoreArithmeticOneNs D c) (two : (2 : F) ≠ 0) :
    coreArithmeticDef_576 D δ c - coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) =
      card_iff_lem_12 D c * (δ (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (artinGaloisDef_44 c / c 1 ^ 8) / (artinGaloisDef_44 c / c 1 ^ 8)) -
      (4 * artinGaloisDef_664 D c + 8 * card_iff_lem_12 D c) *
        (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hba : artinGaloisDef_44 (core_arithmetic_prop_lem_170 c) = artinGaloisDef_44 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have hla : lam D (core_arithmetic_prop_lem_170 c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp; ring
  have polynomial_rings_lt_lem_106 : core_arithmetic_prop_lem_170 c 1 = c 3 := rfl
  have polynomial_rings_eq_lem_5864 : core_arithmetic_prop_lem_170 c 3 = c 1 := rfl
  unfold coreArithmeticDef_576
  rw [hba, hla, polynomial_rings_lt_lem_106, polynomial_rings_eq_lem_5864]
  unfold symbol
  generalize δ (artinGaloisDef_44 c / c 3 ^ 8) = x1
  generalize δ (artinGaloisDef_44 c / c 1 ^ 8) = core_arithmetic_le_lem_5742
  generalize δ (c 1 / c 3) = core_arithmetic_le_lem_1694
  generalize δ (c 3 / c 1) = y2
  simp only [card_iff_lem_12, artinGaloisDef_664, lam, mvpoly_poly_coeff_ne_zero_lem, artinGaloisDef_44, Derivation.leibniz_div, Derivation.leibniz_pow, map_sub,
    smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem artin_galois_lt_lem_706 {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (s t e1 e2 : F)
    (core_arithmetic_exists_lem_718 : w 2 < 1) (he1 : w e1 ≤ w 2) (matrix_linear_eq_lem_6442 : w e2 ≤ w 2) (hE : w (2 * s) < X)
    (hT : w t < X) : w (s * e1 - (4 * t + 8 * s) * e2) < X := by
  have h_eq_hyp_2336 : w 2 ≤ 1 := core_arithmetic_exists_lem_718.le
  have h_step_hyp_21354 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact le_trans (mul_le_mul' le_rfl h_eq_hyp_2336) (by rw [mul_one]; exact h_eq_hyp_2336)
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc w s * w e1 ≤ w s * w 2 := mul_le_mul' le_rfl he1
      _ = w (2 * s) := by rw [map_mul, mul_comm]
      _ < X := hE
  · rw [show 4 * t + 8 * s = 4 * (t + 2 * s) by ring, map_mul, map_mul]
    calc w 4 * w (t + 2 * s) * w e2 ≤ 1 * w (t + 2 * s) * 1 :=
          mul_le_mul' (mul_le_mul' h_step_hyp_21354 le_rfl) (le_trans matrix_linear_eq_lem_6442 h_eq_hyp_2336)
      _ = w (t + 2 * s) := by rw [one_mul, mul_one]
      _ < X := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hT hE)

theorem artin_galois_lt_lem_864 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (core_arithmetic_exists_lem_718 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (two : (2 : F) ≠ 0) (hs : CoreArithmeticOneNs D c)
    (hE : w (2 * card_iff_lem_12 D c) < X) (hT : w (artinGaloisDef_664 D c) < X) :
    w (coreArithmeticDef_576 D δ c - coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c)) < X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : artinGaloisDef_44 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hg1 : artinGaloisDef_44 c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have h_log_height_hyp : c 3 / c 1 ≠ 0 := div_ne_zero h3 h1
  have h_step_hyp_26740 : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : artinGaloisDef_44 c / c 1 ^ 8 = artinGaloisDef_44 c / c 3 ^ 8 * (c 3 / c 1) ^ 8 := by field_simp
  have he1 : w (δ (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
      δ (artinGaloisDef_44 c / c 1 ^ 8) / (artinGaloisDef_44 c / c 1 ^ 8)) ≤ w 2 := by
    rw [key]
    have hm := artin_galois_le_lem_3230 hA hg1 (pow_ne_zero 8 h_log_height_hyp)
    have hp := artin_galois_le_lem_398 hA h_log_height_hyp 8
    push_cast at hp
    have e : δ (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (artinGaloisDef_44 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) =
        -((δ (artinGaloisDef_44 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) -
          δ (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8) - δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8) +
          (δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8 - 8 * (δ (c 3 / c 1) / (c 3 / c 1)))) := by
      ring
    rw [e, Valuation.map_neg]
    exact le_trans (Valuation.map_add _ _ _) (max_le hm hp)
  have matrix_linear_eq_lem_6442 : w (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) ≤ w 2 := by
    have hm := artin_galois_le_lem_3230 hA h_step_hyp_26740 h_log_height_hyp
    have h_step_hyp_13094 : c 1 / c 3 * (c 3 / c 1) = 1 := by field_simp
    rw [h_step_hyp_13094, div_one] at hm
    have e : δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1) =
        δ 1 - (δ 1 - δ (c 1 / c 3) / (c 1 / c 3) - δ (c 3 / c 1) / (c 3 / c 1)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (artin_galois_le_lem_3532 hA) hm)
  rw [artin_galois_eq_lem_1612 D δ hs two]
  exact artin_galois_lt_lem_706 w X _ _ _ _ core_arithmetic_exists_lem_718 he1 matrix_linear_eq_lem_6442 hE hT

theorem artin_galois_lt_lem_506 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (core_arithmetic_exists_lem_718 : w 2 < 1) (two : (2 : F) ≠ 0) (hs : CoreArithmeticOneNs D c) (hR : CombinatoricsGraphNs72 D w δ c)
    (h2 : IsCoreArithmeticLtPred20 D w δ c = X ^ 2) (hX : X ≠ 0) (hA : (polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2 < X ^ 2)
    (hnb : absDef w c < IsCoreArithmeticEqPred w c ^ 8) : w (2 * card_iff_lem_12 D c) < X ∧ w (artinGaloisDef_664 D c) < X := by
  have hc : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : artinGaloisDef_44 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hn := artin_galois_eq_lem_3698 w c
  have core_arithmetic_le_lem_1142 : norm_le_lem w c ≠ 0 := by
    intro h; apply hc 0; apply le_antisymm _ zero_le
    rw [← h, hn]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnpos : 0 < norm_le_lem w c := zero_lt_iff.mpr core_arithmetic_le_lem_1142
  have h_step_hyp_46502 : w (artinGaloisDef_44 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold absDef IsCoreArithmeticEqPred at hnb
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ core_arithmetic_le_lem_1142))] at hnb
  have matrix_linear_le_lem_662 : w (c 0) = w (c 1) := artin_galois_eq_lem_2766 w h_step_hyp_46502
  have h_step_hyp_19550 : max (w (c 0)) (w (c 1)) = w (c 1) := by rw [matrix_linear_le_lem_662, max_self]
  have h23 : max (w (c 2)) (w (c 3)) = norm_le_lem w c := by
    unfold CombinatoricsGraphNs72 at hR
    split_ifs at hR with hem
    · have hlt : max (w (c 0)) (w (c 1)) < norm_le_lem w c := by
        unfold IsCoreArithmeticEqPred at hem; rwa [div_lt_iff₀ hnpos, one_mul] at hem
      rw [hn] at hlt ⊢
      rcases max_cases (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact h.symm
    · have he := hR.1
      unfold IsCoreArithmeticEqPred at he
      rw [artin_galois_eq_lem_660, div_eq_iff core_arithmetic_le_lem_1142, one_mul] at he
      exact he
  have h_step_hyp_49240 : artinGaloisDef_44 c = c 2 ^ 8 - c 3 ^ 8 := by unfold artinGaloisDef_44; linear_combination hs.eq
  have h_eq_hyp_7186 : w (c 2 ^ 8 - c 3 ^ 8) < max (w (c 2)) (w (c 3)) ^ 8 := by
    rw [← h_step_hyp_49240, h23]
    exact h_step_hyp_46502.trans_le (pow_le_pow_left₀ zero_le (hn ▸ le_max_left _ _) 8)
  have hc3 : w (c 3) = norm_le_lem w c := by rw [← h23, artin_galois_eq_lem_2766 w h_eq_hyp_7186, max_self]
  have hem : IsCoreArithmeticEqPred w c = w (c 1 / c 3) := by unfold IsCoreArithmeticEqPred; rw [h_step_hyp_19550, map_div₀, hc3]
  have h_step_hyp_32704 : absDef w c = w (artinGaloisDef_44 c / c 3 ^ 8) := by unfold absDef; rw [map_div₀, map_pow, hc3]
  have h_le_hyp_14430 : IsCoreArithmeticEqPred w c ≤ 1 := by
    unfold IsCoreArithmeticEqPred; rw [div_le_iff₀ hnpos, one_mul, hn]; exact le_max_left _ _
  have hn2 : 0 < norm_le_lem w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ core_arithmetic_le_lem_1142)
  have hep : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2) ≤ tensor_liouville_eq_lem D w c := by
    unfold tensor_liouville_eq_lem; rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right hn2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have h_eq_hyp_9798 : w (mvpoly_poly_coeff_ne_zero_lem D c 1 0 / c 3 ^ 2) ≤ polynomial_rings_eq_lem_2 D w c := by
    unfold polynomial_rings_eq_lem_2; rw [map_div₀, map_pow, hc3]
    have : w (mvpoly_poly_coeff_ne_zero_lem D c 1 0) = w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
      rw [show mvpoly_poly_coeff_ne_zero_lem D c 1 0 = -mvpoly_poly_coeff_ne_zero_lem D c 0 1 by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
    rw [this]; exact (div_le_div_iff_of_pos_right hn2).mpr (le_max_left _ _)
  have h_le_hyp_3698 : polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c < X := lt_of_pow_lt_pow_left' 2 hA
  constructor
  swap
  · have coreArithmeticDef_2274 : artinGaloisDef_664 D c = (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2) * (mvpoly_poly_coeff_ne_zero_lem D c 1 0 / c 3 ^ 2) * (c 1 / c 3) *
        (c 0 / c 1) ^ 7 := by
      unfold artinGaloisDef_664 lam; field_simp
    have h_step_hyp_50438 : w (c 0 / c 1) = 1 := by rw [map_div₀, matrix_linear_le_lem_662, div_self (hc 1)]
    rw [coreArithmeticDef_2274, map_mul, map_mul, map_mul, map_pow, h_step_hyp_50438, one_pow, mul_one, ← hem]
    calc _ ≤ tensor_liouville_eq_lem D w c * polynomial_rings_eq_lem_2 D w c * 1 := mul_le_mul' (mul_le_mul' hep h_eq_hyp_9798) h_le_hyp_14430
      _ = polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c := by rw [mul_one, mul_comm]
      _ < X := h_le_hyp_3698
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
    have h_abs_le_hyp_186 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) ≤ w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
        (Finset.mem_univ (3, 1))
    have h_step_hyp_34850 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.core_arithmetic_exists_lem_1016 3 1 (by decide))
    have h_lt_hyp_200 : 0 < w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) := lt_of_lt_of_le (zero_lt_iff.mpr h_step_hyp_34850) h_abs_le_hyp_186
    have h_step_hyp_1450 : mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff w).mp h_lt_hyp_200.ne'
    have h_step_hyp_52362 : tensor_liouville_eq_lem D w c = w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2 / c 3 ^ 2) := by
      unfold tensor_liouville_eq_lem; rw [hq, map_div₀, map_pow, hc3]
    have hU : w (c 1 / c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (div_ne_zero h1 h3)
    have h_step_hyp_21354 : w 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl core_arithmetic_exists_lem_718.le) (by rw [mul_one]; exact core_arithmetic_exists_lem_718)
    have hMf : ∃ Mf : F, Mf ≠ 0 ∧ max (absDef w c) (w 4 * IsCoreArithmeticEqPred w c ^ 8) = w Mf := by
      rcases le_total (absDef w c) (w 4 * IsCoreArithmeticEqPred w c ^ 8) with h | h
      · refine ⟨4 * (c 1 / c 3) ^ 8, ?_, ?_⟩
        · have h4 : (4 : F) ≠ 0 := by
            rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero two two
          exact mul_ne_zero h4 (pow_ne_zero _ (div_ne_zero h1 h3))
        · rw [max_eq_right h, hem, map_mul, map_pow]
      · exact ⟨artinGaloisDef_44 c / c 3 ^ 8, div_ne_zero hbe (pow_ne_zero _ h3), by rw [max_eq_left h, h_step_hyp_32704]⟩
    obtain ⟨Mf, h_le_hyp_4990, h_step_hyp_61964⟩ := hMf
    have h_le_hyp_3390 : w Mf < w (c 1 / c 3) ^ 8 := by
      rw [← h_step_hyp_61964, ← hem]
      refine max_lt hnb (mul_lt_of_lt_one_left ?_ h_step_hyp_21354)
      rw [hem]; exact zero_lt_iff.mpr (pow_ne_zero _ hU)
    have hpos : coreArithmeticDef D w c = w ((mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2 / c 3 ^ 2) ^ 4 * (artinGaloisDef_44 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * Mf)) := by
      unfold coreArithmeticDef; rw [h_step_hyp_61964, h_step_hyp_52362, h_step_hyp_32704, hem]; simp only [map_div₀, map_mul, map_pow]
    have h_step_hyp_52390 : coreArithmeticDef D w c ≤ X ^ 2 := by
      rw [← h2]; unfold IsCoreArithmeticLtPred20; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have h_step_hyp_35234 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) ≤ 1 := by
      rw [map_div₀, div_le_iff₀ h_lt_hyp_200, one_mul]; exact h_abs_le_hyp_186
    have h_step_hyp_60098 : (2 * card_iff_lem_12 D c) ^ 2 * (c 1 / c 3) ^ 8 =
        (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2 / c 3 ^ 2) ^ 4 * (artinGaloisDef_44 c / c 3 ^ 8) ^ 2 / ((c 1 / c 3) ^ 4 * Mf) * Mf *
          (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) ^ 4 := by
      unfold card_iff_lem_12 lam; field_simp
    have e : w (2 * card_iff_lem_12 D c) ^ 2 * w (c 1 / c 3) ^ 8 =
        coreArithmeticDef D w c * w Mf * w (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) ^ 4 := by
      rw [hpos]; simp only [← map_pow, ← map_mul]; exact congrArg w h_step_hyp_60098
    have hX2 : 0 < X ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hX)
    have key : w (2 * card_iff_lem_12 D c) ^ 2 * w (c 1 / c 3) ^ 8 < X ^ 2 * w (c 1 / c 3) ^ 8 := by
      rw [e]
      calc coreArithmeticDef D w c * w Mf * w (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) ^ 4 ≤ X ^ 2 * w Mf * 1 :=
            mul_le_mul' (mul_le_mul' h_step_hyp_52390 le_rfl) (pow_le_one₀ zero_le h_step_hyp_35234)
        _ = X ^ 2 * w Mf := mul_one _
        _ < X ^ 2 * w (c 1 / c 3) ^ 8 := mul_lt_mul_of_pos_left h_le_hyp_3390 hX2
    exact lt_of_pow_lt_pow_left' 2 (lt_of_mul_lt_mul_right' key)

theorem artin_galois_prop_lem_2618 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X)
    (hF : ¬ Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X) (s : Bool)
    (hR : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
    (h2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X) :
    absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  have h_step_hyp_12176 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have two : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have h_compact_hyp_6 := h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 h_step_hyp_12176 hs (i, s)
  have h_nat_deg_hyp_62 : CoreArithmeticOneNs D (lin_indep_exists_lem (algebraMap K F z) i a) :=
    (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 h_step_hyp_12176 hs (i, false)).1
  have hSc := h_compact_hyp_6.1
  obtain ⟨h_ne_zero_hyp_980, heF⟩ := artin_galois_ne_lem_142 IsConvexMeasureExistsPred82 hF
  have hX : X ≠ 0 := ht.1.1
  have hnb : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) <
      IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8 := artin_galois_lt_lem_726 h_nat_deg_hyp_62 h_ne_zero_hyp_980 s
  refine ⟨hnb, ?_⟩
  have hle : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 ≤ X ^ 2 := by
    rw [← h2]; unfold IsCoreArithmeticLtPred20; rw [if_pos hnb]; exact le_max_right _ _
  have hle' : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have coeff_ne_zero_of_val_lem : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≠ X := by
    cases s
    · exact heF
    · have hA := ArtinGaloisNs1120 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF true hR h2 hN
      obtain ⟨hE, hT⟩ := artin_galois_lt_lem_506 D S.polynomial_rings_lt_lem_158 S.δ0 _ X core_arithmetic_exists_lem_718 two hSc hR h2 hX hA hnb
      have hd := artin_galois_lt_lem_864 D S.polynomial_rings_lt_lem_158 S.δ0 _ X core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 two hSc hE hT
      have h_step_hyp_34094 : core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, true)) = lin_indep_exists_lem (algebraMap K F z) i a := by
        funext k; fin_cases k <;> rfl
      rw [h_step_hyp_34094] at hd
      intro heq
      apply heF
      have e : coreArithmeticDef_576 D S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) =
          coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, true)) -
            (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, true)) -
              coreArithmeticDef_576 D S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [heq]; exact hd)]
      exact heq
  exact pow_lt_pow_left₀ (lt_of_le_of_ne hle' coeff_ne_zero_of_val_lem) zero_le two_ne_zero

theorem artin_galois_le_lem_2440 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (hpos : coreArithmeticDef D w c = X ^ 2) (hem : IsCoreArithmeticEqPred w c ≠ 0)
    (hd : X ^ 2 ≤ (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2) :
    absDef w c ≤ w 4 * IsCoreArithmeticEqPred w c ^ 8 := by
  by_contra hlt
  rw [not_le] at hlt
  have hnb : 0 < absDef w c := lt_of_le_of_lt zero_le hlt
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, sq]
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have hep : tensor_liouville_eq_lem D w c ≠ 0 := by
    intro h0
    apply hX2
    rw [← hpos]
    simp [coreArithmeticDef, h0]
  have hmax : max (absDef w c) (w 4 * IsCoreArithmeticEqPred w c ^ 8) = absDef w c := max_eq_left hlt.le
  have hden : 0 < IsCoreArithmeticEqPred w c ^ 4 * absDef w c := mul_pos (pow_pos (zero_lt_iff.mpr hem) 4) hnb
  have heq : tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 = X ^ 2 * (IsCoreArithmeticEqPred w c ^ 4 * absDef w c) := by
    have h := hpos
    unfold coreArithmeticDef at h
    rw [hmax, div_eq_iff hden.ne'] at h
    exact h
  have hle : tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 ≤
      (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2 * (IsCoreArithmeticEqPred w c ^ 4 * absDef w c) := by
    rw [heq]
    gcongr
  have hq : 0 < tensor_liouville_eq_lem D w c ^ 4 * absDef w c := mul_pos (pow_pos (zero_lt_iff.mpr hep) 4) hnb
  have e1 : tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 = (tensor_liouville_eq_lem D w c ^ 4 * absDef w c) * absDef w c := by
    rw [sq, mul_assoc]
  have e2 : (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2 * (IsCoreArithmeticEqPred w c ^ 4 * absDef w c) =
      (tensor_liouville_eq_lem D w c ^ 4 * absDef w c) * (w 4 * IsCoreArithmeticEqPred w c ^ 8) := by
    rw [h4, show IsCoreArithmeticEqPred w c ^ 8 = IsCoreArithmeticEqPred w c ^ 4 * IsCoreArithmeticEqPred w c ^ 4 by rw [← pow_add]]
    simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    simp only [mul_comm, mul_assoc, mul_left_comm]
  rw [e1, e2, mul_le_mul_iff_right₀ hq] at hle
  exact absurd hle (not_le.mpr hlt)

namespace ArtinGaloisNs2214

theorem artin_galois_eq_lem_4098 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    mvpolyPolyMvpolyDef D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      mvpoly_poly_coeff_ne_zero_lem D g 3 1 * (δ (g 2 / g 3 * g 3) - g 2 / g 3 * δ (g 3) - g 3 * δ (g 2 / g 3)) -
      (δ (g 1 / g 3 * g 3) - g 1 / g 3 * δ (g 3) - g 3 * δ (g 1 / g 3)) * mvpoly_poly_coeff_ne_zero_lem D g 3 2 := by
  rw [div_mul_cancel₀ _ h3, div_mul_cancel₀ _ h3]
  simp only [mvpolyPolyMvpolyDef, symbol, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Derivation.leibniz_div, smul_eq_mul, Fin.succAbove_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  have matrix_linear_eq_lem_9940 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [matrix_linear_eq_lem_9940]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

theorem artin_galois_le_lem_2448 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (hap : ConvexMeasureNs14 2 w δ)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    w (mvpolyPolyMvpolyDef D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (mvpoly_poly_coeff_ne_zero_lem D g 3 1) * w (g 2)) (w (g 1) * w (mvpoly_poly_coeff_ne_zero_lem D g 3 2)) := by
  have hB := hap.mul (g 2 / g 3) (g 3)
  have hb := hap.mul (g 1 / g 3) (g 3)
  rw [show w (g 2 / g 3) * w (g 3) = w (g 2) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hB
  rw [show w (g 1 / g 3) * w (g 3) = w (g 1) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hb
  simp only [Nat.cast_ofNat] at hB hb
  rw [artin_galois_eq_lem_4098 D δ g h1 h2 h3]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (mvpoly_poly_coeff_ne_zero_lem D g 3 1) * (w 2 * w (g 2)) := by gcongr
      _ = w 2 * (w (mvpoly_poly_coeff_ne_zero_lem D g 3 1) * w (g 2)) := mul_left_comm _ _ _
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ (w 2 * w (g 1)) * w (mvpoly_poly_coeff_ne_zero_lem D g 3 2) := by gcongr
      _ = w 2 * (w (g 1) * w (mvpoly_poly_coeff_ne_zero_lem D g 3 2)) := mul_assoc _ _ _
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem artin_galois_le_lem_1038 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem artin_galois_le_lem_2010 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (u v : F) (hu : u ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have hw : w (u * v) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hu core_arithmetic_eq_lem_15176)
  rw [← Valuation.map_mul] at h
  rw [e, map_div₀]
  calc w (δ (u * v) - u * δ v - v * δ u) / w (u * v)
      ≤ w 2 * w (u * v) / w (u * v) := by gcongr; exact zero_le
    _ = w 2 := mul_div_cancel_right₀ _ hw

theorem artin_galois_eq_of_abs_lem_18 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (y : F) (hy : y ≠ 0) :
    ∀ n : ℕ, w (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) ≤ w 2
  | 0 => by simpa using artin_galois_le_lem_1038 w δ hap
  | n + 1 => by
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) := by
      rw [pow_succ]
      push_cast
      ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le
      (artin_galois_le_lem_2010 w δ hap _ _ (pow_ne_zero _ hy) hy)
      (artin_galois_eq_of_abs_lem_18 w δ hap y hy n))

theorem artin_galois_le_lem_3550 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have h_step_hyp_40502 : y ^ 8 ≠ 0 := pow_ne_zero _ hy
    have hq : x / y ^ 8 ≠ 0 := div_ne_zero hx h_step_hyp_40502
    have h1 := artin_galois_le_lem_2010 w δ hap (x / y ^ 8) (y ^ 8) hq h_step_hyp_40502
    rw [div_mul_cancel₀ x h_step_hyp_40502] at h1
    have h2 := artin_galois_eq_of_abs_lem_18 w δ hap y hy 8
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h := artin_galois_le_lem_2010 w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy, div_one] at h
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 - (δ 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (artin_galois_le_lem_1038 w δ hap) h)

theorem artin_galois_lt_lem_52 {F : Type} [Field F] (w : Valuation F Γ) (Y a R E P : F)
    (h2 : w 2 < 1) (hY : w (Y - 1) < 1) (h_val_hyp_214 : w 2 < w (Y ^ 4 - 1))
    (hR : w (R - (Y ^ 4 - 1)) ≤ max (w (2 * (Y ^ 2 - 1))) (max (w 4) (w (Y ^ 8 - 1))))
    (hE : w E < w P * w (Y ^ 4 - 1)) (h_step_hyp_12922 : E = P * (Y ^ 8 * a + R)) :
    w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1) := by
  set d := w (Y ^ 4 - 1) with hd
  have h_le_hyp_11368 : w Y = 1 := by
    have e : Y = 1 + (Y - 1) := by ring
    rw [e, Valuation.map_one_add_of_lt _ hY]
  have prop_fld_1074 : ∀ n : ℕ, w (Y ^ n) = 1 := fun n => by rw [map_pow, h_le_hyp_11368, one_pow]
  have core_arithmetic_exists_lem_828 : 0 < d := lt_of_le_of_lt zero_le' h_val_hyp_214
  have core_arithmetic_eq_lem_3242 : d < 1 := by
    have e : Y ^ 4 - 1 = (Y - 1) * (Y ^ 3 + Y ^ 2 + Y + 1) := by ring
    have hq : w (Y ^ 3 + Y ^ 2 + Y + 1) ≤ 1 :=
      Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ (prop_fld_1074 3).le
        (prop_fld_1074 2).le) h_le_hyp_11368.le) (map_one w).le
    rw [hd, e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hY
  have h_dvd_hyp_98 : w (Y ^ 8 - 1) = d ^ 2 := by
    have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ h_val_hyp_214, sq]
  have h_diff_on_diff_hyp_6 : d ^ 2 < d := by rw [sq]; exact mul_lt_of_lt_one_left core_arithmetic_exists_lem_828 core_arithmetic_eq_lem_3242
  have has_deriv_eq_lem_62 : 0 < d ^ 2 := pow_pos core_arithmetic_exists_lem_828 2
  have h_step_hyp_33862 : w (R - (Y ^ 4 - 1)) < d := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ (by rw [h_dvd_hyp_98]; exact h_diff_on_diff_hyp_6)))
    · have hq : w (Y ^ 2 - 1) ≤ 1 := Valuation.map_sub_le _ (prop_fld_1074 2).le (map_one w).le
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) h_val_hyp_214
    · have e : (4 : F) = 2 * 2 := by norm_num
      rw [e, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h_val_hyp_214
  have hP : 0 < w P := by
    rcases eq_or_lt_of_le (zero_le' : (0 : Γ) ≤ w P) with h | h
    · rw [← h, zero_mul] at hE
      exact absurd hE (not_lt.mpr zero_le')
    · exact h
  have hS : w (Y ^ 8 * a + R) < d := by
    rw [h_step_hyp_12922, map_mul, mul_lt_mul_iff_right₀ hP] at hE
    exact hE
  set u := Y ^ 8 * a + (Y ^ 4 - 1) with h_step_hyp_27284
  have hu : w u < d := by
    have e : u = (Y ^ 8 * a + R) - (R - (Y ^ 4 - 1)) := by rw [h_step_hyp_27284]; ring
    rw [e]
    exact Valuation.map_sub_lt _ hS h_step_hyp_33862
  have key : Y ^ 16 * (a ^ 2 - (Y ^ 8 - 1)) =
      (Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2 := by
    rw [h_step_hyp_27284]; ring
  have hw : w (a ^ 2 - (Y ^ 8 - 1)) =
      w ((Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2) := by
    rw [← key, map_mul, prop_fld_1074, one_mul]
  rw [hw, h_dvd_hyp_98]
  have t1 : w ((Y ^ 8 - 1) * (1 - Y ^ 16)) < d ^ 2 := by
    have e : 1 - Y ^ 16 = -((Y ^ 8 - 1) * (Y ^ 8 + 1)) := by ring
    have hq : w (Y ^ 8 + 1) ≤ 1 := Valuation.map_add_le _ (prop_fld_1074 8).le (map_one w).le
    have h_norm_lt_hyp_22 : w (1 - Y ^ 16) < 1 := by
      rw [e, Valuation.map_neg, map_mul, h_dvd_hyp_98]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) (lt_trans h_diff_on_diff_hyp_6 core_arithmetic_eq_lem_3242)
    rw [map_mul, h_dvd_hyp_98]
    exact mul_lt_of_lt_one_right has_deriv_eq_lem_62 h_norm_lt_hyp_22
  have t2 : w (2 * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, ← hd, sq]
    exact mul_lt_mul_of_pos_right h_val_hyp_214 core_arithmetic_exists_lem_828
  have matrix_linear_le_lem_2088 : w (2 * u * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, map_mul, ← hd, sq]
    refine mul_lt_mul_of_pos_right ?_ core_arithmetic_exists_lem_828
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hu
  have matrix_linear_lt_lem_352 : w (u ^ 2) < d ^ 2 := by
    rw [map_pow, sq, sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le zero_le')
      (mul_lt_mul_of_pos_right hu core_arithmetic_exists_lem_828)
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) matrix_linear_le_lem_2088) matrix_linear_lt_lem_352

theorem artin_galois_eq_lem_6612 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hb : w (x ^ 8 - y ^ 8) < N ^ 8) (hm : max (w x) (w y) = N) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have h_dvd_hyp_98 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_dvd_hyp_98, map_pow, ← hm, max_eq_right h.le] at hb
    exact absurd hb (lt_irrefl _)
  · rw [← h, max_self] at hm
    exact ⟨hm, h ▸ hm⟩
  · have h_dvd_hyp_98 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_dvd_hyp_98, map_pow, ← hm, max_eq_left h.le] at hb
    exact absurd hb (lt_irrefl _)

theorem artin_galois_eq_lem_5482 {F : Type} [Field F] (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ)
    (h : ∀ k, w (g k) = N) : norm_le_lem w g = N := by
  unfold norm_le_lem
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem artin_galois_eq_lem_5816 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) = 1) : w (x ^ 2 - 1) = 1 := by
  have hp : w (x + 1) = 1 := by
    rw [show x + 1 = (x - 1) + 2 by ring,
      Valuation.map_add_eq_of_lt_left _ (by rw [hx]; exact h2), hx]
  rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, map_mul, hx, hp, one_mul]

theorem artin_galois_lt_lem_240 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hle : w (x - 1) ≤ 1) (h_dvd_hyp_98 : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine lt_of_le_of_ne hle fun h => ?_
  have a := artin_galois_eq_lem_5816 w h2 x h
  have b := artin_galois_eq_lem_5816 w h2 (x ^ 2) a
  have c := artin_galois_eq_lem_5816 w h2 ((x ^ 2) ^ 2) b
  rw [show x ^ 8 = ((x ^ 2) ^ 2) ^ 2 by ring, c] at h_dvd_hyp_98
  exact lt_irrefl _ h_dvd_hyp_98

theorem artin_galois_eq_lem_5638 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ) (h2 : w 2 < 1)
    (hg : ∀ k, g k ≠ 0) (hN : ∀ k, w (g k) = N) (hb : w (g 2 ^ 8 - g 3 ^ 8) < N ^ 8)
    (matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D g 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D g q.1 q.2))
    (h23 : w (mvpoly_poly_coeff_ne_zero_lem D g 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D g q.1 q.2)) :
    (∀ k, w (g k) = norm_le_lem w g) ∧ w (g 2 / g 3 - 1) < 1 ∧ w (lam D g) = tensor_liouville_eq_lem D w g := by
  have hnA := artin_galois_eq_lem_5482 w g N hN
  have val_fld_4070 : N ≠ 0 := by rw [← hN 0]; exact (map_ne_zero w).mpr (hg 0)
  have h_lt_hyp_628 : 0 < N := zero_lt_iff.mpr val_fld_4070
  refine ⟨fun k => by rw [hnA, hN], ?_, ?_⟩
  · apply artin_galois_lt_lem_240 w h2
    · rw [show g 2 / g 3 - 1 = (g 2 - g 3) / g 3 by field_simp [hg 3], map_div₀, hN 3,
        div_le_one₀ h_lt_hyp_628]
      exact Valuation.map_sub_le _ (hN 2).le (hN 3).le
    · rw [show (g 2 / g 3) ^ 8 - 1 = (g 2 ^ 8 - g 3 ^ 8) / g 3 ^ 8 by field_simp [hg 3],
        map_div₀, map_pow, hN 3, div_lt_one₀ (pow_pos h_lt_hyp_628 8)]
      exact hb
  · set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D g q.1 q.2) with hM
    set u : Fin 4 → F := fun k => g 1 * g 3 * (D (g k) / g k) with hu
    have hNN : N * N ≠ 0 := mul_ne_zero val_fld_4070 val_fld_4070
    have key : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D g i j) = w (u j - u i) := by
      intro i j
      have e : mvpoly_poly_coeff_ne_zero_lem D g i j * (g 1 * g 3) = g i * g j * (u j - u i) := by
        simp only [mvpoly_poly_coeff_ne_zero_lem, hu]
        field_simp [hg i, hg j]
      have e' := congrArg w e
      rw [map_mul, map_mul, map_mul, map_mul, hN, hN, hN, hN] at e'
      exact mul_right_cancel₀ hNN (by rw [e', mul_comm])
    have prop_fld_1538 : 0 < M := lt_of_le_of_lt zero_le matrix_linear_le_lem_662
    have h31 : w (mvpoly_poly_coeff_ne_zero_lem D g 3 1) = M := by
      refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D g q.1 q.2))
        (Finset.mem_univ (3, 1))) (not_lt.mp fun hlt => ?_)
      have hd : ∀ k, w (u k - u 1) < M := by
        intro k
        fin_cases k
        · show w (u 0 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact matrix_linear_le_lem_662
        · show w (u 1 - u 1) < M
          simp [prop_fld_1538]
        · show w (u 2 - u 1) < M
          rw [show u 2 - u 1 = (u 3 - u 1) - (u 3 - u 2) by ring]
          refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_sub_swap, ← key]; exact hlt
          · rw [← key]; exact h23
        · show w (u 3 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact hlt
      have core_arithmetic_eq_lem_7230 : M < M := by
        rw [Finset.sup_lt_iff (by simpa using prop_fld_1538)]
        intro q _
        rw [key, show u q.2 - u q.1 = (u q.2 - u 1) - (u q.1 - u 1) by ring]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd _) (hd _))
      exact lt_irrefl _ core_arithmetic_eq_lem_7230
    rw [lam, map_div₀, map_mul, h31, hN, hN, tensor_liouville_eq_lem, hnA, sq]

theorem artin_galois_lt_lem_496 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (h2 : w 2 < 1) (hem : ¬ IsCoreArithmeticEqPred w c < 1)
    (hR : IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 c) = 1 ∧ absDef w c < 1 ∧ polynomial_rings_eq_lem_2 D w c < tensor_liouville_eq_lem D w c ∧ matrix_linear_ne_zero_lem_760 D w δ c < tensor_liouville_eq_lem D w c) :
    ∀ g ∈ ({c, core_arithmetic_prop_lem_170 c} : Set (Fin 4 → F)), (∀ k, w (g k) = norm_le_lem w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = tensor_liouville_eq_lem D w g := by
  have coeff_ne_zero_of_val_lem := hs.ne
  set N := norm_le_lem w c with h_step_hyp_57466
  have hc0 : 0 < w (c 0) := (Valuation.pos_iff w).mpr (coeff_ne_zero_of_val_lem 0)
  have hle : ∀ k, w (c k) ≤ N := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have h_lt_hyp_628 : 0 < N := lt_of_lt_of_le hc0 (hle 0)
  have val_fld_4070 : N ≠ 0 := h_lt_hyp_628.ne'
  have hbe : artinGaloisDef_44 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold artinGaloisDef_44
    linear_combination hs.eq
  have hb : w (artinGaloisDef_44 c) < N ^ 8 := by
    have h := hR.2.1
    unfold absDef at h
    rwa [div_lt_one₀ (pow_pos h_lt_hyp_628 8)] at h
  have h_step_hyp_58120 : max (w (c 0)) (w (c 1)) = N := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => hem ?_)
    unfold IsCoreArithmeticEqPred
    rw [div_lt_one₀ h_lt_hyp_628]
    exact hlt
  obtain ⟨h0, h1⟩ := artin_galois_eq_lem_6612 w (c 0) (c 1) N (by unfold artinGaloisDef_44 at hb; exact hb) h_step_hyp_58120
  have hac : ∀ i, core_arithmetic_prop_lem_170 c (i + 2) = c i := by
    intro i
    fin_cases i <;> rfl
  have h_le_hyp_10670 : max (w (c 2)) (w (c 3)) = N := by
    have h := hR.1
    unfold IsCoreArithmeticEqPred at h
    have h_step_hyp_62530 : 0 < norm_le_lem w (core_arithmetic_prop_lem_170 c) := lt_of_lt_of_le hc0
      (by rw [← hac 0]; exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 c i)) (Finset.mem_univ _))
    rw [div_eq_one_iff_eq h_step_hyp_62530.ne'] at h
    change max (w (c 2)) (w (c 3)) = norm_le_lem w (core_arithmetic_prop_lem_170 c) at h
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    rw [h, ← h0, ← hac 0]
    exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 c i)) (Finset.mem_univ _)
  obtain ⟨h2', h3⟩ := artin_galois_eq_lem_6612 w (c 2) (c 3) N (by rw [← hbe]; exact hb) h_le_hyp_10670
  have hN : ∀ k, w (c k) = N := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2'
    · exact h3
  have hnn := hR.2.2.1
  unfold polynomial_rings_eq_lem_2 tensor_liouville_eq_lem at hnn
  rw [div_lt_div_iff_of_pos_right (pow_pos h_lt_hyp_628 2)] at hnn
  have hpa : ∀ i j, mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) (i + 2) (j + 2) = mvpoly_poly_coeff_ne_zero_lem D c i j := by
    intro i j
    simp only [mvpoly_poly_coeff_ne_zero_lem, hac]
  have h_le_hyp_6800 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) q.1 q.2) := by
    refine Finset.sup_le fun q _ => ?_
    rw [← hpa]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  intro g hg
  rcases hg with rfl | rfl
  · exact artin_galois_eq_lem_5638 D w g N h2 coeff_ne_zero_of_val_lem hN (by rw [← hbe]; exact hb)
      (lt_of_le_of_lt (le_max_left _ _) hnn) (lt_of_le_of_lt (le_max_right _ _) hnn)
  · have h_eq_hyp_6922 : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 0 1 = mvpoly_poly_coeff_ne_zero_lem D c 2 3 := hpa 2 3
    have h_sum_mem_hyp_66 : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 2 3 = mvpoly_poly_coeff_ne_zero_lem D c 0 1 := hpa 0 1
    refine artin_galois_eq_lem_5638 D w (core_arithmetic_prop_lem_170 c) N h2 (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · fin_cases k <;> exact coeff_ne_zero_of_val_lem _
    · fin_cases k
      · exact h2'
      · exact h3
      · exact h0
      · exact h1
    · show w (c 0 ^ 8 - c 1 ^ 8) < N ^ 8
      unfold artinGaloisDef_44 at hb
      exact hb
    · rw [h_eq_hyp_6922]
      exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hnn h_le_hyp_6800)
    · rw [h_sum_mem_hyp_66]
      exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hnn h_le_hyp_6800)

theorem artin_galois_lt_lem_278 {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (h : w 4 < w (Y ^ 8 - 1)) : w 2 < w (Y ^ 4 - 1) ∧ w (Y ^ 8 - 1) = w (Y ^ 4 - 1) ^ 2 := by
  have h4 : w 4 = w 2 * w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
  have hlt : w 2 < w (Y ^ 4 - 1) := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : w ((Y ^ 4 - 1) + 2) ≤ w 2 := Valuation.map_add_le w hle le_rfl
    have h_dvd_hyp_98 : w (Y ^ 8 - 1) ≤ w 4 := by
      rw [e, map_mul, h4]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr h_dvd_hyp_98)
  refine ⟨hlt, ?_⟩
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left w hlt, sq]

theorem artin_galois_lt_lem_696 {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (hY : w (Y - 1) < 1) : w (Y ^ 4 - 1) < 1 := by
  have h_le_hyp_11368 : w Y ≤ 1 := by
    have e : Y = (Y - 1) + 1 := by ring
    rw [e]
    exact Valuation.map_add_le w hY.le (by rw [map_one])
  have hk : ∀ k : ℕ, w (Y ^ k) ≤ 1 := fun k => by rw [map_pow]; exact pow_le_one' h_le_hyp_11368 k
  have hs : w (((Y ^ 3 + Y ^ 2) + Y) + 1) ≤ 1 :=
    Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w (hk 3) (hk 2)) h_le_hyp_11368)
      (by rw [map_one])
  have e : Y ^ 4 - 1 = (Y - 1) * (((Y ^ 3 + Y ^ 2) + Y) + 1) := by ring
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) hY

theorem artin_galois_prop_lem_2742 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : CoreArithmeticOneNs D c)
    (h2 : w 2 < 1) (hem : ¬ IsCoreArithmeticEqPred w c < 1)
    (hu : ∀ g ∈ ({c, core_arithmetic_prop_lem_170 c} : Set (Fin 4 → F)), (∀ k, w (g k) = norm_le_lem w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = tensor_liouville_eq_lem D w g)
    (hpos : coreArithmeticDef D w c = X ^ 2) (hlt : w 4 * IsCoreArithmeticEqPred w c ^ 8 < absDef w c)
    (val_fld_2436 : w (coreArithmeticDef_576 D δ c) ^ 2 < X ^ 2)
    (hcc : w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c) ≤ w 2 * max (w (card_iff_lem_12 D c))
      (w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8)) -
        8 * card_iff_lem_12 D c))) :
    ∀ g ∈ ({c, core_arithmetic_prop_lem_170 c} : Set (Fin 4 → F)), w 2 < w ((g 2 / g 3) ^ 4 - 1) ∧
      X = tensor_liouville_eq_lem D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1) ∧
      w (coreArithmeticDef_576 D δ g) < w ((g 3 / g 1) ^ 4 * lam D g ^ 2) * w ((g 2 / g 3) ^ 4 - 1) := by
  have coeff_ne_zero_of_val_lem := hs.ne
  obtain ⟨hu0, h_exists_hyp_348, h_ne_zero_hyp_608⟩ := hu c (Set.mem_insert _ _)
  obtain ⟨-, -, h_step_hyp_25724⟩ := hu (core_arithmetic_prop_lem_170 c) (Set.mem_insert_of_mem _ rfl)
  have hnA : norm_le_lem w c ≠ 0 := by rw [← hu0 0]; exact (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0)
  have h_ne_zero_hyp_894 : 0 < norm_le_lem w c := zero_lt_iff.mpr hnA
  have h_step_hyp_18046 : IsCoreArithmeticEqPred w c = 1 := by
    unfold IsCoreArithmeticEqPred
    rw [hu0 0, hu0 1, max_self, div_self hnA]
  rw [h_step_hyp_18046, one_pow, mul_one] at hlt
  have h_step_hyp_54530 : artinGaloisDef_44 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    have h3 := coeff_ne_zero_of_val_lem 3
    unfold artinGaloisDef_44
    rw [div_pow]
    field_simp
    linear_combination hs.eq
  have h_step_hyp_30908 : artinGaloisDef_44 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have h1 := coeff_ne_zero_of_val_lem 1
    unfold artinGaloisDef_44
    rw [div_pow]
    field_simp
  have h_step_hyp_42792 : absDef w c = w ((c 2 / c 3) ^ 8 - 1) := by
    unfold absDef
    rw [h_step_hyp_54530, map_mul, map_pow, hu0 3, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  have h_le_hyp_12412 : absDef w c = w ((c 0 / c 1) ^ 8 - 1) := by
    unfold absDef
    rw [h_step_hyp_30908, map_mul, map_pow, hu0 1, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  obtain ⟨val_fld_3474, h_step_hyp_54350⟩ := artin_galois_lt_lem_278 w (c 2 / c 3) (h_step_hyp_42792 ▸ hlt)
  obtain ⟨val_fld_5760, h_step_hyp_51472⟩ := artin_galois_lt_lem_278 w (c 0 / c 1) (h_le_hyp_12412 ▸ hlt)
  have h_mem_hyp_2990 : w ((c 0 / c 1) ^ 4 - 1) = w ((c 2 / c 3) ^ 4 - 1) := by
    rw [← pow_left_inj₀ zero_le zero_le two_ne_zero, ← h_step_hyp_51472, ← h_le_hyp_12412, h_step_hyp_42792, h_step_hyp_54350]
  have core_arithmetic_eq_lem_3242 : w ((c 2 / c 3) ^ 4 - 1) < 1 := artin_galois_lt_lem_696 w _ h_exists_hyp_348
  have core_arithmetic_exists_lem_828 : 0 < w ((c 2 / c 3) ^ 4 - 1) := lt_of_le_of_lt zero_le val_fld_3474
  have h_ne_zero_hyp_1982 : absDef w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  have h_le_hyp_11608 : lam D c ≠ 0 :=
    div_ne_zero (hs.core_arithmetic_exists_lem_1016 3 1 (by decide)) (mul_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
  have h_lt_hyp_838 : 0 < tensor_liouville_eq_lem D w c := by
    rw [← h_ne_zero_hyp_608]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h_le_hyp_11608)
  have h_lt_hyp_2282 : 0 < tensor_liouville_eq_lem D w c ^ 2 := pow_pos h_lt_hyp_838 2
  have h_le_hyp_1944 : lam D (core_arithmetic_prop_lem_170 c) = - lam D c := by
    unfold lam mvpoly_poly_coeff_ne_zero_lem core_arithmetic_prop_lem_170
    simp only [Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_zero]
    ring
  have h_step_hyp_7208 : tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 c) = tensor_liouville_eq_lem D w c := by
    rw [← h_step_hyp_25724, h_le_hyp_1944, Valuation.map_neg, h_ne_zero_hyp_608]
  have hX : X = tensor_liouville_eq_lem D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1) := by
    have hp : coreArithmeticDef D w c = tensor_liouville_eq_lem D w c ^ 4 * absDef w c := by
      unfold coreArithmeticDef
      simp only [h_step_hyp_18046, one_pow, one_mul, mul_one]
      rw [max_eq_left hlt.le, sq, mul_div_assoc, mul_div_cancel_right₀ _ h_ne_zero_hyp_1982]
    rw [hp, h_step_hyp_42792, h_step_hyp_54350] at hpos
    have e : X ^ 2 = (tensor_liouville_eq_lem D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1)) ^ 2 := by
      rw [← hpos]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp e
  have h_step_hyp_61424 : 0 < X := by rw [hX]; exact mul_pos h_lt_hyp_2282 core_arithmetic_exists_lem_828
  have h_closed_hyp_24 : w (coreArithmeticDef_576 D δ c) < X := (sq_lt_sq₀ zero_le zero_le).mp val_fld_2436
  have h_step_hyp_35968 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * (2 * 2) by norm_num, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)
  have h_le_hyp_3964 : w 8 ≤ 1 := le_trans h_step_hyp_35968 h2.le
  have hdiff : w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c) < X := by
    by_cases h_ne_zero_hyp_556 : (2 : F) = 0
    · rw [h_ne_zero_hyp_556, map_zero, zero_mul] at hcc
      exact lt_of_le_of_lt hcc h_step_hyp_61424
    have h1 := coeff_ne_zero_of_val_lem 1
    have h3 := coeff_ne_zero_of_val_lem 3
    have h_le_hyp_4588 : artinGaloisDef_44 c ≠ 0 := sub_ne_zero.mpr hs.off.1
    have h_step_hyp_27116 : w (artinGaloisDef_44 c) = absDef w c * norm_le_lem w c ^ 8 := by
      unfold absDef
      rw [div_mul_cancel₀ _ (pow_ne_zero 8 hnA)]
    have deriv_sum_eq_of_diff_lem_2 : w 2 * w (card_iff_lem_12 D c) = tensor_liouville_eq_lem D w c ^ 2 * absDef w c := by
      have e : card_iff_lem_12 D c * (2 * c 1 ^ 4 * c 3 ^ 4) = lam D c ^ 2 * artinGaloisDef_44 c := by
        unfold card_iff_lem_12
        field_simp
      have e1 := congrArg w e
      simp only [map_mul, map_pow, hu0 1, hu0 3, h_ne_zero_hyp_608, h_step_hyp_27116] at e1
      apply mul_right_cancel₀ (pow_ne_zero 8 hnA)
      calc w 2 * w (card_iff_lem_12 D c) * norm_le_lem w c ^ 8 = w (card_iff_lem_12 D c) * (w 2 * norm_le_lem w c ^ 4 * norm_le_lem w c ^ 4) := by
            rw [show w 2 * norm_le_lem w c ^ 4 * norm_le_lem w c ^ 4 = w 2 * norm_le_lem w c ^ 8 by
              rw [mul_assoc, ← pow_add]]
            ac_rfl
        _ = tensor_liouville_eq_lem D w c ^ 2 * (absDef w c * norm_le_lem w c ^ 8) := e1
        _ = tensor_liouville_eq_lem D w c ^ 2 * absDef w c * norm_le_lem w c ^ 8 := by rw [mul_assoc]
    have hG : artinGaloisDef_44 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [h_step_hyp_54530]
      field_simp
    have h_step_hyp_40508 : D (c 2 / c 3) * c 3 ^ 2 = mvpoly_poly_coeff_ne_zero_lem D c 3 2 := by
      unfold mvpoly_poly_coeff_ne_zero_lem
      rw [Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    have h_le_hyp_8456 : D (artinGaloisDef_44 c / c 3 ^ 8) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [hG, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub]
      ring
    have hwB : w (c 2 / c 3) = 1 := by
      rw [map_div₀, hu0 2, hu0 3, div_self hnA]
    have h_step_hyp_57222 : w (D (c 2 / c 3)) ≤ tensor_liouville_eq_lem D w c := by
      have e := congrArg w h_step_hyp_40508
      rw [map_mul, map_pow, hu0 3] at e
      have hle : w (mvpoly_poly_coeff_ne_zero_lem D c 3 2) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
        unfold tensor_liouville_eq_lem
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
        exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
          (Finset.mem_univ (3, 2))
      rw [← e] at hle
      exact (mul_le_mul_iff_left₀ (pow_pos h_ne_zero_hyp_894 2)).mp hle
    set T := artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8))
      with h_step_hyp_60652
    have eT : T * (2 * c 1 ^ 4) = lam D c * c 3 ^ 4 * D (artinGaloisDef_44 c / c 3 ^ 8) := by
      rw [h_step_hyp_60652]
      field_simp
    have hT : w 2 * w T ≤ w 8 * tensor_liouville_eq_lem D w c ^ 2 := by
      have e1 := congrArg w eT
      simp only [map_mul, map_pow, hu0 1, hu0 3, h_ne_zero_hyp_608] at e1
      have e2 : w 2 * w T = tensor_liouville_eq_lem D w c * w (D (artinGaloisDef_44 c / c 3 ^ 8)) := by
        apply mul_right_cancel₀ (pow_ne_zero 4 hnA)
        calc w 2 * w T * norm_le_lem w c ^ 4 = w T * (w 2 * norm_le_lem w c ^ 4) := by ac_rfl
          _ = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 4 * w (D (artinGaloisDef_44 c / c 3 ^ 8)) := e1
          _ = _ := by ac_rfl
      rw [e2, h_le_hyp_8456, map_mul, map_mul, map_pow, hwB, one_pow, mul_one, sq]
      calc tensor_liouville_eq_lem D w c * (w 8 * w (D (c 2 / c 3))) ≤ tensor_liouville_eq_lem D w c * (w 8 * tensor_liouville_eq_lem D w c) := by
            gcongr
        _ = w 8 * (tensor_liouville_eq_lem D w c * tensor_liouville_eq_lem D w c) := by ac_rfl
    have h_eq_hyp_6258 : w 2 * w (card_iff_lem_12 D c) < X := by
      rw [deriv_sum_eq_of_diff_lem_2, hX, h_step_hyp_42792, h_step_hyp_54350]
      apply mul_lt_mul_of_pos_left _ h_lt_hyp_2282
      calc w ((c 2 / c 3) ^ 4 - 1) ^ 2 < w ((c 2 / c 3) ^ 4 - 1) * 1 := by
            rw [sq]
            exact mul_lt_mul_of_pos_left core_arithmetic_eq_lem_3242 core_arithmetic_exists_lem_828
        _ = _ := mul_one _
    have h_step_hyp_6868 : w 2 * w T < X := by
      refine lt_of_le_of_lt hT ?_
      rw [hX, mul_comm]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt h_step_hyp_35968 val_fld_3474) h_lt_hyp_2282
    have hL : w (T - 8 * card_iff_lem_12 D c) ≤ max (w T) (w (card_iff_lem_12 D c)) :=
      Valuation.map_sub_le w (le_max_left _ _)
        (by rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h_le_hyp_3964) (le_max_right _ _))
    have hmax : ∀ a b : Γ, w 2 * a < X → w 2 * b < X → w 2 * max a b < X := by
      intro a b ha hb
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact hb
      · rw [max_eq_left h]; exact ha
    refine lt_of_le_of_lt hcc (hmax _ _ h_eq_hyp_6258 ?_)
    exact lt_of_le_of_lt (by gcongr) (hmax _ _ h_step_hyp_6868 h_eq_hyp_6258)
  have h_step_hyp_8266 : w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c)) < X := by
    have e : coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) = (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c) + coreArithmeticDef_576 D δ c := by ring
    rw [e]
    exact Valuation.map_add_lt w hdiff h_closed_hyp_24
  have h_step_hyp_42296 : w ((c 3 / c 1) ^ 4 * lam D c ^ 2) = tensor_liouville_eq_lem D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, h_ne_zero_hyp_608]
  have h_step_hyp_32490 : w ((c 1 / c 3) ^ 4 * lam D (core_arithmetic_prop_lem_170 c) ^ 2) = tensor_liouville_eq_lem D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, h_step_hyp_25724,
      h_step_hyp_7208]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro g (rfl | rfl)
  · refine ⟨val_fld_3474, hX, ?_⟩
    rw [h_step_hyp_42296, ← hX]
    exact h_closed_hyp_24
  · show w 2 < w ((c 0 / c 1) ^ 4 - 1) ∧ X = tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ∧
      w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c)) < w ((c 1 / c 3) ^ 4 * lam D (core_arithmetic_prop_lem_170 c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1)
    rw [h_step_hyp_7208, h_step_hyp_32490, h_mem_hyp_2990, ← hX]
    exact ⟨val_fld_3474, rfl, h_step_hyp_8266⟩

theorem artin_galois_eq_lem_4192 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0) :
    coreArithmeticDef_394 D δ g = (g 1 * g 2 * g 3) ^ 2 * ((4 * mvpolyPolyMvpolyDef D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) / g 0 ^ 7 := by
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  have h3 := hg 3
  unfold coreArithmeticDef_394 polynomial_rings_eq_lem lam mvpoly_poly_coeff_ne_zero_lem
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem artin_galois_eq_lem_1502 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = norm_le_lem w g) :
    derivDef_100 D w δ g = w ((4 * mvpolyPolyMvpolyDef D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) := by
  have hN : norm_le_lem w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  unfold derivDef_100
  rw [if_pos (hu 0), artin_galois_eq_lem_4192 D δ g hg, map_div₀, map_mul, map_pow, map_pow,
    map_mul, map_mul, hu 0, hu 1, hu 2, hu 3, mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN)]
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem artin_galois_le_lem_2618 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = norm_le_lem w g)
    (hm : w (mvpolyPolyMvpolyDef D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (mvpoly_poly_coeff_ne_zero_lem D g 3 1) * w (g 2)) (w (g 1) * w (mvpoly_poly_coeff_ne_zero_lem D g 3 2))) :
    w (4 * mvpolyPolyMvpolyDef D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * w 2 * w 2 * tensor_liouville_eq_lem D w g := by
  have hN : norm_le_lem w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  have hP : g 1 * g 2 * g 3 ≠ 0 := mul_ne_zero (mul_ne_zero (hg 1) (hg 2)) (hg 3)
  have hsup : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D g i j) ≤ tensor_liouville_eq_lem D w g * norm_le_lem w g ^ 2 := by
    intro i j
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D g q.1 q.2)) (Finset.mem_univ (i, j))
  have e1 : 4 * mvpolyPolyMvpolyDef D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      2 * 2 * (mvpolyPolyMvpolyDef D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) /
        (g 1 * g 2 * g 3) := by
    have h1 := hg 1
    have h2 := hg 2
    have h3 := hg 3
    field_simp
    ring
  have hmax : max (w (mvpoly_poly_coeff_ne_zero_lem D g 3 1) * w (g 2)) (w (g 1) * w (mvpoly_poly_coeff_ne_zero_lem D g 3 2)) ≤
      tensor_liouville_eq_lem D w g * norm_le_lem w g ^ 2 * norm_le_lem w g := by
    rw [hu 1, hu 2]
    refine max_le ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hsup 3 1) zero_le'
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hsup 3 2) zero_le'
  have hpos : 0 < norm_le_lem w g * norm_le_lem w g * norm_le_lem w g := by
    have := zero_lt_iff.mpr hN
    positivity
  rw [e1, map_div₀, map_mul, map_mul, map_mul, map_mul, hu 1, hu 2, hu 3, div_le_iff₀ hpos]
  calc w 2 * w 2 * w (mvpolyPolyMvpolyDef D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3))
      ≤ w 2 * w 2 * (w 2 * (tensor_liouville_eq_lem D w g * norm_le_lem w g ^ 2 * norm_le_lem w g)) :=
        mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hmax zero_le'))
          zero_le'
    _ = w 2 * w 2 * w 2 * tensor_liouville_eq_lem D w g * (norm_le_lem w g * norm_le_lem w g * norm_le_lem w g) := by
        simp only [sq]; ac_rfl

theorem artin_galois_lt_lem_256 {F : Type} [Field F] (w : Valuation F Γ) (Y L μ m a : F)
    (e : Γ) (h2 : w 2 < 1) (hL : w L = e) (he : e ≠ 0) (hd : w 2 < w (Y ^ 4 - 1))
    (hQ : w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * w (Y ^ 4 - 1)))
    (hε : w (m - a * L) ≤ w 2 * w 2 * w 2 * e)
    (ha : w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1)) :
    w (μ + (Y ^ 8 - 1) * L) < w ((Y ^ 8 - 1) * L) := by
  set d := w (Y ^ 4 - 1) with h_abs_hyp_130
  have core_arithmetic_exists_lem_828 : 0 < d := lt_of_le_of_lt zero_le' hd
  have he0 : 0 < e := zero_lt_iff.mpr he
  have hV : w (Y ^ 8 - 1) = d * d := by
    have e1 : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e1, map_mul, Valuation.map_add_eq_of_lt_left _ hd]
  have hwa : w a ≤ d := by
    have h := Valuation.map_eq_of_sub_lt w ha
    rw [map_pow, hV, sq] at h
    by_contra hc
    rw [not_le] at hc
    have h' := mul_self_lt_mul_self (zero_le') hc
    rw [h] at h'
    exact lt_irrefl _ h'
  have h_dvd_hyp_98 : w 2 * w 2 * w 2 < d := by
    have h1 : w 2 * w 2 ≤ 1 := mul_le_one' h2.le h2.le
    calc w 2 * w 2 * w 2 ≤ 1 * w 2 := mul_le_mul_of_nonneg_right h1 zero_le'
      _ = w 2 := one_mul _
      _ < d := hd
  have hR : w (L * ((Y ^ 8 - 1) * L)) = d * d * (e * e) := by
    rw [map_mul, map_mul, hV, hL]; ac_rfl
  have hT : L * (μ + (Y ^ 8 - 1) * L) = (m ^ 2 + L * μ) - (a ^ 2 - (Y ^ 8 - 1)) * L ^ 2 -
      2 * a * L * (m - a * L) - (m - a * L) ^ 2 := by ring
  have hee : 0 < e * e := mul_pos he0 he0
  have t1 : w (m ^ 2 + L * μ) < d * d * (e * e) := by
    calc w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * d) := hQ
      _ < d * (e ^ 2 * d) := mul_lt_mul_of_pos_right hd (mul_pos (pow_pos he0 2) core_arithmetic_exists_lem_828)
      _ = d * d * (e * e) := by simp only [sq]; ac_rfl
  have t2 : w ((a ^ 2 - (Y ^ 8 - 1)) * L ^ 2) < d * d * (e * e) := by
    rw [map_mul, map_pow, hL, ← hV, ← sq e]
    exact mul_lt_mul_of_pos_right ha (pow_pos he0 2)
  have matrix_linear_le_lem_2088 : w (2 * a * L * (m - a * L)) < d * d * (e * e) := by
    rw [map_mul, map_mul, map_mul, hL]
    calc w 2 * w a * e * w (m - a * L) ≤ w 2 * d * e * (w 2 * w 2 * w 2 * e) := by gcongr
      _ = (w 2 * w 2 * w 2 * w 2) * (d * (e * e)) := by ac_rfl
      _ ≤ (w 2 * w 2 * w 2) * (d * (e * e)) := by
          gcongr
          exact mul_le_of_le_one_right' h2.le
      _ < d * (d * (e * e)) := mul_lt_mul_of_pos_right h_dvd_hyp_98 (mul_pos core_arithmetic_exists_lem_828 hee)
      _ = d * d * (e * e) := by ac_rfl
  have matrix_linear_lt_lem_352 : w ((m - a * L) ^ 2) < d * d * (e * e) := by
    rw [map_pow, sq]
    calc w (m - a * L) * w (m - a * L) ≤ (w 2 * w 2 * w 2 * e) * (w 2 * w 2 * w 2 * e) :=
          mul_le_mul' hε hε
      _ = ((w 2 * w 2 * w 2) * (w 2 * w 2 * w 2)) * (e * e) := by ac_rfl
      _ < (d * d) * (e * e) :=
          mul_lt_mul_of_pos_right (mul_self_lt_mul_self zero_le' h_dvd_hyp_98) hee
  have hlt : w (L * (μ + (Y ^ 8 - 1) * L)) < w (L * ((Y ^ 8 - 1) * L)) := by
    rw [hR, hT]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ matrix_linear_lt_lem_352)
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ matrix_linear_le_lem_2088)
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt t1 t2)
  rw [map_mul, map_mul w L ((Y ^ 8 - 1) * L), hL] at hlt
  exact (mul_lt_mul_iff_right₀ he0).mp hlt

theorem artin_galois_prop_lem_2992 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (X : Γ)
    (h2 : w 2 < 1) (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = norm_le_lem w g)
    (hla : w (lam D g) = tensor_liouville_eq_lem D w g) (h_ne_zero_hyp_608 : lam D g ≠ 0) (h_val_hyp_214 : w 2 < w ((g 2 / g 3) ^ 4 - 1))
    (hX : X = tensor_liouville_eq_lem D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1)) (h_eq_hyp_2426 : derivDef_100 D w δ g ≤ w 2 * X)
    (hm : w (mvpolyPolyMvpolyDef D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (mvpoly_poly_coeff_ne_zero_lem D g 3 1) * w (g 2)) (w (g 1) * w (mvpoly_poly_coeff_ne_zero_lem D g 3 2)))
    (ha : w ((4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) ^ 2 - ((g 2 / g 3) ^ 8 - 1)) <
      w ((g 2 / g 3) ^ 8 - 1)) :
    w (D (g 2 / g 3) / (g 2 / g 3) + ((g 2 / g 3) ^ 8 - 1) * lam D g) <
      w (((g 2 / g 3) ^ 8 - 1) * lam D g) := by
  have hQ := artin_galois_eq_lem_1502 D w δ g hg hu
  rw [hQ, hX] at h_eq_hyp_2426
  have hε := artin_galois_le_lem_2618 D w δ g hg hu hm
  have hL : 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g * lam D g =
      4 * symbol D δ (g 2 / g 3) (g 1 / g 3) := div_mul_cancel₀ _ h_ne_zero_hyp_608
  refine artin_galois_lt_lem_256 w (g 2 / g 3) (lam D g) (D (g 2 / g 3) / (g 2 / g 3))
    (4 * mvpolyPolyMvpolyDef D g (δ ∘ g) 0 / (g 1 * g 2 * g 3))
    (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) (tensor_liouville_eq_lem D w g) h2 hla ?_ h_val_hyp_214 h_eq_hyp_2426 ?_ ha
  · rw [← hla]; exact (Valuation.ne_zero_iff w).mpr h_ne_zero_hyp_608
  · rw [hL]; exact hε

theorem artin_galois_eq_lem_6906 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem artin_galois_lt_lem_162 {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : w (x - 1) < 1) : w x = 1 ∧ w (x ^ 8 - 1) < 1 := by
  have h1 : w x = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  refine ⟨h1, ?_⟩
  rw [← geom_sum_mul x 8, map_mul]
  have hs : w (∑ i ∈ Finset.range 8, x ^ i) ≤ 1 := by
    apply Valuation.map_sum_le
    intro i _
    rw [map_pow, h1, one_pow]
  calc w (∑ i ∈ Finset.range 8, x ^ i) * w (x - 1) ≤ 1 * w (x - 1) := by gcongr
    _ < 1 := by rwa [one_mul]

theorem artin_galois_eq_lem_2804 {F : Type} [Field F] (c0 c1 c2 matrix_linear_eq_lem_12938 h_eq_hyp_7516 L1 L2 ArtinGaloisNs1838 : F)
    (h : c0 ^ 8 + matrix_linear_eq_lem_12938 ^ 8 = c1 ^ 8 + c2 ^ 8)
    (hD : c0 ^ 8 * h_eq_hyp_7516 + matrix_linear_eq_lem_12938 ^ 8 * ArtinGaloisNs1838 = c1 ^ 8 * L1 + c2 ^ 8 * L2) :
    c2 ^ 8 * (L2 - ArtinGaloisNs1838) - c0 ^ 8 * (h_eq_hyp_7516 - L1) = (c0 ^ 8 - c1 ^ 8) * (L1 - ArtinGaloisNs1838) := by
  linear_combination (-1 : F) * hD + ArtinGaloisNs1838 * h

theorem artin_galois_eq_zero_lem_344 {F : Type} [Field F] (c0 c1 c2 matrix_linear_eq_lem_12938 d0 d1 d2 d3 : F)
    (h2 : (2 : F) = 0) (hc3 : matrix_linear_eq_lem_12938 = -(c0 + c1 + c2)) (h_poly_hyp_102 : d3 = -(d0 + d1 + d2)) :
    (matrix_linear_eq_lem_12938 * d1 - c1 * d3) * (c2 - matrix_linear_eq_lem_12938) * (c0 - c1) - c1 * (matrix_linear_eq_lem_12938 * d2 - c2 * d3) * (c0 - c1) +
      matrix_linear_eq_lem_12938 * (c1 * d0 - c0 * d1) * (c2 - matrix_linear_eq_lem_12938) = 0 := by
  subst hc3 h_poly_hyp_102
  linear_combination
    c1 * (c0 + c1 + c2) * (c0 * d1 + c0 * d2 - c1 * d0 - c1 * d2 - c2 * d0 + c2 * d1) * h2

theorem artin_galois_prop_lem_882 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (h2 : w 2 < 1)
    (hB : w (c 2 / c 3 - 1) < 1) (hA : w (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3 - 1) < 1)
    (h_step_hyp_18696 : w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) <
      w (((c 2 / c 3) ^ 8 - 1) * lam D c))
    (h_le_hyp_3174 : w (D (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) / (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) +
        ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 8 - 1) * lam D (core_arithmetic_prop_lem_170 c)) <
      w (((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 8 - 1) * lam D (core_arithmetic_prop_lem_170 c))) :
    False := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have hc0 := coeff_ne_zero_of_val_lem 0
  have hc1 := coeff_ne_zero_of_val_lem 1
  have norm_le_lem_26 := coeff_ne_zero_of_val_lem 2
  have hc3 := coeff_ne_zero_of_val_lem 3
  have hac : core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3 = c 0 / c 1 := by simp [core_arithmetic_prop_lem_170]
  have h_step_hyp_3380 : lam D (core_arithmetic_prop_lem_170 c) = - lam D c := by
    simp only [lam, mvpoly_poly_coeff_ne_zero_lem, core_arithmetic_prop_lem_170]
    simp
    ring
  rw [hac, h_step_hyp_3380] at h_le_hyp_3174
  rw [hac] at hA
  have val_fld_4140 : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam mvpoly_poly_coeff_ne_zero_lem
    field_simp
  obtain ⟨hB1, h_step_hyp_54350⟩ := artin_galois_lt_lem_162 w (c 2 / c 3) hB
  obtain ⟨hA1, h_step_hyp_51472⟩ := artin_galois_lt_lem_162 w (c 0 / c 1) hA
  by_cases h_eq_hyp_3140 : (2 : F) = 0
  · have hsq : ∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      linear_combination x * y * h_eq_hyp_3140
    have h_eq_hyp_8048 : ∀ x y : F, (x + y) ^ 8 = x ^ 8 + y ^ 8 := fun x y => by
      have e : (x + y) ^ 8 = (((x + y) ^ 2) ^ 2) ^ 2 := by ring
      rw [e, hsq, hsq, hsq]
      ring
    have h_le_hyp_11532 : (c 0 + c 1 + c 2 + c 3) ^ 8 = 0 := by
      rw [h_eq_hyp_8048, h_eq_hyp_8048, h_eq_hyp_8048]
      linear_combination hs.eq + (c 1 ^ 8 + c 2 ^ 8) * h_eq_hyp_3140
    have hs0 : c 0 + c 1 + c 2 + c 3 = 0 := pow_eq_zero_iff (n := 8) (by norm_num) |>.1 h_le_hyp_11532
    have h_step_hyp_60610 : c 3 = -(c 0 + c 1 + c 2) := by linear_combination hs0
    have hDs : D (c 3) = -(D (c 0) + D (c 1) + D (c 2)) := by
      have h := congrArg D hs0
      simp only [map_add, map_zero] at h
      linear_combination h
    have hP := artin_galois_eq_zero_lem_344 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
      (D (c 3)) h_eq_hyp_3140 h_step_hyp_60610 hDs
    have coreArithmeticDef_2274 : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) =
        D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
          -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) := by
      have e : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) -
          (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
            -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1))) =
          ((c 3 * D (c 1) - c 1 * D (c 3)) * (c 2 - c 3) * (c 0 - c 1) -
            c 1 * (c 3 * D (c 2) - c 2 * D (c 3)) * (c 0 - c 1) +
            c 3 * (c 1 * D (c 0) - c 0 * D (c 1)) * (c 2 - c 3)) / (c 1 * c 3) ^ 2 := by
        rw [val_fld_4140, artin_galois_eq_lem_6906 D _ _ norm_le_lem_26 hc3, artin_galois_eq_lem_6906 D _ _ hc0 hc1]
        field_simp
        ring
      rw [hP, zero_div] at e
      exact sub_eq_zero.mp e
    have h_eq_hyp_5184 : (c 2 / c 3) ^ 8 - 1 = (c 2 / c 3 - 1) ^ 8 := by
      have h := h_eq_hyp_8048 (c 2 / c 3) (-1)
      linear_combination (-1 : F) * h - h_eq_hyp_3140
    have h_eq_hyp_8670 : (c 0 / c 1) ^ 8 - 1 = (c 0 / c 1 - 1) ^ 8 := by
      have h := h_eq_hyp_8048 (c 0 / c 1) (-1)
      linear_combination (-1 : F) * h - h_eq_hyp_3140
    rw [h_eq_hyp_5184] at h_step_hyp_18696
    rw [h_eq_hyp_8670] at h_le_hyp_3174
    have h_eq_hyp_9392 : w (D (c 2 / c 3) / (c 2 / c 3)) = w ((c 2 / c 3 - 1) ^ 8 * lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 2 / c 3 - 1) ^ 8 * lam D c))
        (y := D (c 2 / c 3) / (c 2 / c 3)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact h_step_hyp_18696)
      rwa [Valuation.map_neg] at h
    have h_eq_hyp_2426 : w (D (c 0 / c 1) / (c 0 / c 1)) = w ((c 0 / c 1 - 1) ^ 8 * -lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 0 / c 1 - 1) ^ 8 * -lam D c))
        (y := D (c 0 / c 1) / (c 0 / c 1)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact h_le_hyp_3174)
      rwa [Valuation.map_neg] at h
    have h_le_hyp_1588 : (c 2 / c 3 - 1) ^ 8 * lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' h_step_hyp_18696)
    have h_poly_hyp_12 : (c 0 / c 1 - 1) ^ 8 * -lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' h_le_hyp_3174)
    have h_mem_hyp_2608 : c 2 / c 3 - 1 ≠ 0 := fun h => h_le_hyp_1588 (by rw [h]; ring)
    have h_step_hyp_61424 : c 0 / c 1 - 1 ≠ 0 := fun h => h_poly_hyp_12 (by rw [h]; ring)
    have h_ne_zero_hyp_608 : lam D c ≠ 0 := fun h => h_le_hyp_1588 (by rw [h]; ring)
    have IsConvexMeasureExistsPred82 : 0 < w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) :=
      (Valuation.pos_iff w).2 (mul_ne_zero (mul_ne_zero h_ne_zero_hyp_608 h_mem_hyp_2608) h_step_hyp_61424)
    have h_step_hyp_11512 : w (c 2 / c 3 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hB (by norm_num)
    have h_le_hyp_6192 : w (c 0 / c 1 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hA (by norm_num)
    have t1 : w (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1)) =
        w (c 2 / c 3 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, h_eq_hyp_9392, hB1, map_mul, map_pow, map_mul, map_mul, pow_succ, mul_one]
      ac_rfl
    have t2 : w (D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) =
        w (c 0 / c 1 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, h_eq_hyp_2426, hA1, map_mul, map_pow, Valuation.map_neg, map_mul, map_mul,
        pow_succ, mul_one]
      ac_rfl
    have hlt : w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) <
        w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      conv_lhs => rw [coreArithmeticDef_2274]
      refine Valuation.map_add_lt w ?_ ?_
      · rw [t1]
        exact mul_lt_of_lt_one_left IsConvexMeasureExistsPred82 h_step_hyp_11512
      · rw [Valuation.map_neg, t2]
        exact mul_lt_of_lt_one_left IsConvexMeasureExistsPred82 h_le_hyp_6192
    exact lt_irrefl _ hlt
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h_eq_hyp_3140
  have hI : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) - c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1)) =
      artinGaloisDef_44 c * lam D c := by
    rw [artin_galois_eq_lem_6906 D _ _ (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3),
      artin_galois_eq_lem_6906 D _ _ (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1), val_fld_4140]
    unfold artinGaloisDef_44
    apply artin_galois_eq_lem_2804 _ _ _ _ _ _ _ _ hs.eq
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    have e : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := fun i => by
      field_simp [coeff_ne_zero_of_val_lem i]
    rw [e, e, e, e]
    apply mul_left_cancel₀ h_dvd_hyp_98
    norm_num at hD
    linear_combination hD
  have hbe : artinGaloisDef_44 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold artinGaloisDef_44
    linear_combination hs.eq
  have h_eq_hyp_5226 : c 2 ^ 8 * ((c 2 / c 3) ^ 8 - 1) = (c 2 / c 3) ^ 8 * artinGaloisDef_44 c := by
    rw [hbe]
    field_simp
  have h_step_hyp_61688 : c 0 ^ 8 * ((c 0 / c 1) ^ 8 - 1) = (c 0 / c 1) ^ 8 * artinGaloisDef_44 c := by
    unfold artinGaloisDef_44
    field_simp
  have eB : c 2 ^ 8 * (((c 2 / c 3) ^ 8 - 1) * lam D c) = (c 2 / c 3) ^ 8 * (artinGaloisDef_44 c * lam D c) := by
    linear_combination lam D c * h_eq_hyp_5226
  have eA : c 0 ^ 8 * (((c 0 / c 1) ^ 8 - 1) * -lam D c) =
      -((c 0 / c 1) ^ 8 * (artinGaloisDef_44 c * lam D c)) := by
    linear_combination -lam D c * h_step_hyp_61688
  have hp2 : 0 < w (c 2 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (coeff_ne_zero_of_val_lem 2))
  have hp0 : 0 < w (c 0 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (coeff_ne_zero_of_val_lem 0))
  have hw1 : w (c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c)) <
      w (artinGaloisDef_44 c * lam D c) := by
    calc _ = w (c 2 ^ 8) * w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) :=
          map_mul _ _ _
      _ < w (c 2 ^ 8) * w (((c 2 / c 3) ^ 8 - 1) * lam D c) := mul_lt_mul_of_pos_left h_step_hyp_18696 hp2
      _ = w (artinGaloisDef_44 c * lam D c) := by
          rw [← map_mul, eB, map_mul, map_pow, hB1, one_pow, one_mul]
  have core_arithmetic_exists_lem_718 : w (c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) <
      w (artinGaloisDef_44 c * lam D c) := by
    calc _ = w (c 0 ^ 8) * w (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c) :=
          map_mul _ _ _
      _ < w (c 0 ^ 8) * w (((c 0 / c 1) ^ 8 - 1) * -lam D c) := mul_lt_mul_of_pos_left h_le_hyp_3174 hp0
      _ = w (artinGaloisDef_44 c * lam D c) := by
          rw [← map_mul, eA, Valuation.map_neg, map_mul, map_pow, hA1, one_pow, one_mul]
  have key : artinGaloisDef_44 c * lam D c =
      c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) +
      -(c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) +
      -((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (artinGaloisDef_44 c * lam D c)) := by
    linear_combination (-1 : F) * hI - lam D c * h_eq_hyp_5226 - lam D c * h_step_hyp_61688
  have hpos : 0 < w (artinGaloisDef_44 c * lam D c) := lt_of_le_of_lt zero_le' hw1
  have hsum : w (2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) < 1 :=
    Valuation.map_add_lt w (Valuation.map_add_lt w h2 h_step_hyp_51472) h_step_hyp_54350
  have h3 : w ((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (artinGaloisDef_44 c * lam D c)) <
      w (artinGaloisDef_44 c * lam D c) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left hpos hsum
  have hlt : w (artinGaloisDef_44 c * lam D c) < w (artinGaloisDef_44 c * lam D c) := by
    conv_lhs => rw [key]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w hw1 ?_) ?_
    · rwa [Valuation.map_neg]
    · rwa [Valuation.map_neg]
  exact lt_irrefl _ hlt

theorem artin_galois_eq_lem_1872 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (M : Γ)
    (hx : w x = M) (hy : w y ≤ M) (h : w (x ^ 8 - y ^ 8) < M ^ 8) : w y = M := by
  by_contra coeff_ne_zero_of_val_lem
  have hlt : w y < M := lt_of_le_of_ne hy coeff_ne_zero_of_val_lem
  have h_dvd_hyp_98 : w (y ^ 8) < w (x ^ 8) := by
    rw [map_pow, map_pow, hx]
    exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  rw [Valuation.map_sub_eq_of_lt_left w h_dvd_hyp_98, map_pow, hx] at h
  exact lt_irrefl _ h

theorem artin_galois_le_lem_1614 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (hx : 1 ≤ w x) (hy : w y < 1) : 1 ≤ w (x + y) := by
  rw [Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le hy hx)]
  exact hx

theorem artin_galois_lt_lem_188 {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h2 : w 2 < 1) (hA : w A = 1) (h_dvd_hyp_98 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have t2 : ∀ k : ℕ, w (-(2 * A ^ k)) < 1 := by
    intro k
    rw [Valuation.map_neg, map_mul, map_pow, hA, one_pow, mul_one]
    exact h2
  have h1 : 1 ≤ w (A + 1) := by
    have := artin_galois_le_lem_1614 w (A - 1) 2 hc h2
    rwa [show A - 1 + 2 = A + 1 by ring] at this
  have h_eq_hyp_8490 : 1 ≤ w ((A + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ h1
  have hq : 1 ≤ w (A ^ 2 + 1) := by
    have := artin_galois_le_lem_1614 w _ _ h_eq_hyp_8490 (t2 1)
    rwa [show (A + 1) ^ 2 + -(2 * A ^ 1) = A ^ 2 + 1 by ring] at this
  have hq' : 1 ≤ w ((A ^ 2 + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ hq
  have ho : 1 ≤ w (A ^ 4 + 1) := by
    have := artin_galois_le_lem_1614 w _ _ hq' (t2 2)
    rwa [show (A ^ 2 + 1) ^ 2 + -(2 * A ^ 2) = A ^ 4 + 1 by ring] at this
  have e : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) * (A ^ 4 + 1) := by ring
  rw [e, map_mul, map_mul, map_mul] at h_dvd_hyp_98
  exact absurd h_dvd_hyp_98 (not_lt.mpr (one_le_mul (one_le_mul (one_le_mul hc h1) hq) ho))

theorem artin_galois_lt_lem_618 {F : Type} [Field F] (w : Valuation F Γ) (m e : Γ) (x y : F)
    (hx : w x * m < e) (hy : w y * m < e) : w (x + y) * m < e := by
  rcases le_total (w x) (w y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w h le_rfl) zero_le) hy
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w le_rfl h) zero_le) hx


theorem artin_galois_lt_lem_732 {K F : Type} [Field K] [Field F] [Algebra K F] (h_dvd_hyp_98 : (2 : F) ≠ 0)
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (h2 : w 2 < 1)
    (hem : IsCoreArithmeticEqPred w c < 1) (hpn : suppCoeffSumDef_2 D w c < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) (hB1 : absDef w c < IsCoreArithmeticEqPred w c ^ 8) :
    w (c 0) = IsCoreArithmeticEqPred w c * norm_le_lem w c ∧ w (c 1) = IsCoreArithmeticEqPred w c * norm_le_lem w c ∧ w (c 2) = norm_le_lem w c ∧
      w (c 3) = norm_le_lem w c ∧ w (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3 - 1) < 1 ∧
      w (lam D c) * IsCoreArithmeticEqPred w c = tensor_liouville_eq_lem D w c ∧
      w (D (c 2 / c 3) / (c 2 / c 3)) < IsCoreArithmeticEqPred w c ^ 7 * tensor_liouville_eq_lem D w c := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have hpos : ∀ i, 0 < w (c i) := fun i =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem i))
  have hle : ∀ i, w (c i) ≤ norm_le_lem w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have val_fld_4070 : 0 < norm_le_lem w c := lt_of_lt_of_le (hpos 2) (hle 2)
  have hMN : max (w (c 0)) (w (c 1)) = IsCoreArithmeticEqPred w c * norm_le_lem w c := by
    unfold IsCoreArithmeticEqPred
    rw [div_mul_cancel₀ _ val_fld_4070.ne']
  have h_le_hyp_3390 : max (w (c 0)) (w (c 1)) < norm_le_lem w c := by
    have h := hem
    unfold IsCoreArithmeticEqPred at h
    have := (div_lt_iff₀ val_fld_4070).mp h
    rwa [one_mul] at this
  have hbe : w (artinGaloisDef_44 c) < (IsCoreArithmeticEqPred w c * norm_le_lem w c) ^ 8 := by
    have h := hB1
    unfold absDef at h
    rw [mul_pow]
    exact (div_lt_iff₀ (pow_pos val_fld_4070 8)).mp h
  have h_step_hyp_49240 : artinGaloisDef_44 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold artinGaloisDef_44
    linear_combination hs.eq
  have h_step_hyp_7454 : w (artinGaloisDef_44 c) < norm_le_lem w c ^ 8 := by
    refine lt_trans hbe (pow_lt_pow_left₀ ?_ zero_le (by norm_num))
    rw [← hMN]
    exact h_le_hyp_3390
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (c i))
  have hk' : norm_le_lem w c = w (c k) := hk
  have h23 : w (c 2) = norm_le_lem w c ∧ w (c 3) = norm_le_lem w c := by
    rcases h4 k with rfl | rfl | rfl | rfl
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) h_le_hyp_3390))
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) h_le_hyp_3390))
    · refine ⟨hk'.symm, artin_galois_eq_lem_1872 w (c 2) (c 3) _ hk'.symm (hle 3) ?_⟩
      rw [← h_step_hyp_49240]
      exact h_step_hyp_7454
    · refine ⟨artin_galois_eq_lem_1872 w (c 3) (c 2) _ hk'.symm (hle 2) ?_, hk'.symm⟩
      rw [Valuation.map_sub_swap, ← h_step_hyp_49240]
      exact h_step_hyp_7454
  have matrix_linear_le_lem_662 : w (c 0) = IsCoreArithmeticEqPred w c * norm_le_lem w c ∧ w (c 1) = IsCoreArithmeticEqPred w c * norm_le_lem w c := by
    have hb' : w (c 0 ^ 8 - c 1 ^ 8) < (IsCoreArithmeticEqPred w c * norm_le_lem w c) ^ 8 := hbe
    rcases le_total (w (c 0)) (w (c 1)) with h | h
    · have e1 : w (c 1) = IsCoreArithmeticEqPred w c * norm_le_lem w c := by rw [← hMN, max_eq_right h]
      refine ⟨artin_galois_eq_lem_1872 w (c 1) (c 0)                        _ e1 (by rw [← e1]; exact h) ?_, e1⟩
      rw [Valuation.map_sub_swap]
      exact hb'
    · have e0 : w (c 0) = IsCoreArithmeticEqPred w c * norm_le_lem w c := by rw [← hMN, max_eq_left h]
      exact ⟨e0, artin_galois_eq_lem_1872 w (c 0) (c                        1) _ e0 (by rw [← e0]; exact h) hb'⟩
  have prop_fld_1538 : 0 < IsCoreArithmeticEqPred w c * norm_le_lem w c := by
    rw [← matrix_linear_le_lem_662.1]
    exact hpos 0
  have hA : w (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3 - 1) < 1 := by
    have hac : core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3 = c 0 / c 1 := rfl
    rw [hac]
    apply artin_galois_lt_lem_188 w _ h2
    · rw [map_div₀, matrix_linear_le_lem_662.1, matrix_linear_le_lem_662.2, div_self prop_fld_1538.ne']
    · have witt_subspace_eq_lem_2668 : (c 0 / c 1) ^ 8 - 1 = artinGaloisDef_44 c / c 1 ^ 8 := by
        unfold artinGaloisDef_44
        have := coeff_ne_zero_of_val_lem 1
        field_simp
      rw [witt_subspace_eq_lem_2668, map_div₀, map_pow, matrix_linear_le_lem_662.2, div_lt_iff₀ (pow_pos prop_fld_1538 8), one_mul]
      exact hbe
  have matrix_linear_eq_lem_8968 : ∀ i j, mvpoly_poly_coeff_ne_zero_lem D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
    intro i j
    have := coeff_ne_zero_of_val_lem i
    have := coeff_ne_zero_of_val_lem j
    unfold mvpoly_poly_coeff_ne_zero_lem
    field_simp
  have val_fld_4140 : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam
    rw [matrix_linear_eq_lem_8968]
    have := coeff_ne_zero_of_val_lem 1
    have := coeff_ne_zero_of_val_lem 3
    field_simp
  have h_eq_hyp_9392 : D (c 2 / c 3) / (c 2 / c 3) = D (c 2) / c 2 - D (c 3) / c 3 := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    have := coeff_ne_zero_of_val_lem 2
    have := coeff_ne_zero_of_val_lem 3
    field_simp
  have h_eq_hyp_8048 : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero (mul_ne_zero h_dvd_hyp_98 h_dvd_hyp_98) h_dvd_hyp_98
  have polynomial_rings_eq_lem_148 : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := by
    intro i
    have := coeff_ne_zero_of_val_lem i
    field_simp
  have hI : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    norm_num at hD
    rw [polynomial_rings_eq_lem_148, polynomial_rings_eq_lem_148, polynomial_rings_eq_lem_148, polynomial_rings_eq_lem_148]
    apply mul_left_cancel₀ h_eq_hyp_8048
    linear_combination hD
  have hI2 : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) =
      c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1) + artinGaloisDef_44 c * lam D c := by
    rw [h_eq_hyp_9392, val_fld_4140]
    unfold artinGaloisDef_44
    linear_combination (-1 : F) * hI + (D (c 3) / c 3) * hs.eq
  obtain ⟨norm_le_lem_26, hc3⟩ := h23
  obtain ⟨hc0, hc1⟩ := matrix_linear_le_lem_662
  have hN2 : 0 < norm_le_lem w c ^ 2 := pow_pos val_fld_4070 2
  have hm0 : 0 < IsCoreArithmeticEqPred w c := by
    refine zero_lt_iff.mpr (fun h0 => ?_)
    rw [h0, zero_mul] at prop_fld_1538
    exact lt_irrefl _ prop_fld_1538
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) =
      tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ hN2.ne']
  have h_step_hyp_43140 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := fun i j => by
    rw [← hS]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_norm_lt_hyp_6 : w (lam D c) * IsCoreArithmeticEqPred w c * norm_le_lem w c ^ 2 = w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) := by
    rw [matrix_linear_eq_lem_8968, map_mul, map_mul, hc3, hc1, ← val_fld_4140, sq]
    ac_rfl
  have h_log_supp_eq_hyp : w (lam D c) * IsCoreArithmeticEqPred w c ≤ tensor_liouville_eq_lem D w c := by
    have := h_step_hyp_43140 3 1
    rw [← h_norm_lt_hyp_6, mul_le_mul_iff_left₀ hN2] at this
    exact this
  have h_le_hyp_4022 : 0 < w (lam D c) := by
    refine zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ?_)
    unfold lam
    exact div_ne_zero (hs.core_arithmetic_exists_lem_1016 3 1 (by decide)) (mul_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
  have h_eq_hyp_2426 : w (D (c 0) / c 0 - D (c 1) / c 1) * IsCoreArithmeticEqPred w c < tensor_liouville_eq_lem D w c := by
    have h := hpn
    unfold suppCoeffSumDef_2 at h
    rw [div_lt_iff₀ hN2, matrix_linear_eq_lem_8968, map_mul, map_mul, hc0, hc1, Valuation.map_sub_swap] at h
    have e1 : IsCoreArithmeticEqPred w c * norm_le_lem w c * (IsCoreArithmeticEqPred w c * norm_le_lem w c) * w (D (c 0) / c 0 - D (c 1) / c 1) =
        (w (D (c 0) / c 0 - D (c 1) / c 1) * IsCoreArithmeticEqPred w c) * (IsCoreArithmeticEqPred w c * norm_le_lem w c ^ 2) := by
      rw [sq]
      ac_rfl
    have e2 : IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 = tensor_liouville_eq_lem D w c * (IsCoreArithmeticEqPred w c * norm_le_lem w c ^ 2) := by ac_rfl
    rw [e1, e2, mul_lt_mul_iff_left₀ (mul_pos hm0 hN2)] at h
    exact h
  have h_le_hyp_6836 : ∀ x : Γ, x ^ 8 = x * x ^ 7 := fun x => pow_succ' x 7
  have h_step_hyp_31350 : w (D (c 2 / c 3) / (c 2 / c 3)) < IsCoreArithmeticEqPred w c ^ 7 * tensor_liouville_eq_lem D w c := by
    have T1 : w (c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1)) <
        IsCoreArithmeticEqPred w c ^ 7 * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 8 := by
      rw [map_mul, map_pow, hc0]
      have e1 : (IsCoreArithmeticEqPred w c * norm_le_lem w c) ^ 8 * w (D (c 0) / c 0 - D (c 1) / c 1) =
          (w (D (c 0) / c 0 - D (c 1) / c 1) * IsCoreArithmeticEqPred w c) * (IsCoreArithmeticEqPred w c ^ 7 * norm_le_lem w c ^ 8) := by
        rw [mul_pow, h_le_hyp_6836 (IsCoreArithmeticEqPred w c)]
        simp only [mul_comm, mul_left_comm, mul_assoc]
      have e2 : IsCoreArithmeticEqPred w c ^ 7 * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 8 =
          tensor_liouville_eq_lem D w c * (IsCoreArithmeticEqPred w c ^ 7 * norm_le_lem w c ^ 8) := by ac_rfl
      rw [e1, e2]
      exact mul_lt_mul_of_pos_right h_eq_hyp_2426 (mul_pos (pow_pos hm0 7) (pow_pos val_fld_4070 8))
    have MatrixLinearNs352 : w (artinGaloisDef_44 c * lam D c) < IsCoreArithmeticEqPred w c ^ 7 * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 8 := by
      rw [map_mul]
      calc w (artinGaloisDef_44 c) * w (lam D c) < (IsCoreArithmeticEqPred w c * norm_le_lem w c) ^ 8 * w (lam D c) :=
            mul_lt_mul_of_pos_right hbe h_le_hyp_4022
        _ = (w (lam D c) * IsCoreArithmeticEqPred w c) * (IsCoreArithmeticEqPred w c ^ 7 * norm_le_lem w c ^ 8) := by
            rw [mul_pow, h_le_hyp_6836 (IsCoreArithmeticEqPred w c)]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ tensor_liouville_eq_lem D w c * (IsCoreArithmeticEqPred w c ^ 7 * norm_le_lem w c ^ 8) := mul_le_mul_of_nonneg_right h_log_supp_eq_hyp zero_le
        _ = IsCoreArithmeticEqPred w c ^ 7 * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 8 := by ac_rfl
    have h := Valuation.map_add_lt w T1 MatrixLinearNs352
    rw [← hI2, map_mul, map_pow, norm_le_lem_26] at h
    have matrix_linear_eq_lem_9940 : IsCoreArithmeticEqPred w c ^ 7 * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 8 = norm_le_lem w c ^ 8 * (IsCoreArithmeticEqPred w c ^ 7 * tensor_liouville_eq_lem D w c) := by
      ac_rfl
    rw [matrix_linear_eq_lem_9940, mul_lt_mul_iff_right₀ (pow_pos val_fld_4070 8)] at h
    exact h
  have hla : w (lam D c) * IsCoreArithmeticEqPred w c = tensor_liouville_eq_lem D w c := by
    refine le_antisymm h_log_supp_eq_hyp (not_lt.mp fun hlt => ?_)
    have he0 : 0 < tensor_liouville_eq_lem D w c := lt_of_le_of_lt zero_le hlt
    have h_le_hyp_8766 : w (D (c 2 / c 3) / (c 2 / c 3)) < tensor_liouville_eq_lem D w c :=
      lt_of_lt_of_le h_step_hyp_31350 (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le))
    have hrep : ∀ i, ∃ x, D (c i) / c i = D (c 3) / c 3 + x ∧ w x * IsCoreArithmeticEqPred w c < tensor_liouville_eq_lem D w c := by
      intro i
      rcases h4 i with rfl | rfl | rfl | rfl
      · refine ⟨lam D c + (D (c 0) / c 0 - D (c 1) / c 1), by rw [val_fld_4140]; ring, ?_⟩
        exact artin_galois_lt_lem_618 w _ _ _ _ hlt h_eq_hyp_2426
      · exact ⟨lam D c, by rw [val_fld_4140]; ring, hlt⟩
      · refine ⟨D (c 2 / c 3) / (c 2 / c 3), by rw [h_eq_hyp_9392]; ring, ?_⟩
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hem.le) h_le_hyp_8766
      · refine ⟨0, by ring, ?_⟩
        rw [map_zero, zero_mul]
        exact he0
    have hd : ∀ i j, w (D (c j) / c j - D (c i) / c i) * IsCoreArithmeticEqPred w c < tensor_liouville_eq_lem D w c := by
      intro i j
      obtain ⟨x, hx, hxw⟩ := hrep i
      obtain ⟨y, hy, hyw⟩ := hrep j
      rw [hx, hy, show D (c 3) / c 3 + y - (D (c 3) / c 3 + x) = y + -x by ring]
      exact artin_galois_lt_lem_618 w _ _ _ _ hyw (by rwa [Valuation.map_neg])
    have hA1 : ∀ i j, (i = 0 ∨ i = 1) → w (mvpoly_poly_coeff_ne_zero_lem D c i j) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
      intro i j hi
      have hci : w (c i) = IsCoreArithmeticEqPred w c * norm_le_lem w c := by
        rcases hi with rfl | rfl <;> assumption
      rw [matrix_linear_eq_lem_8968, map_mul, map_mul, hci]
      calc IsCoreArithmeticEqPred w c * norm_le_lem w c * w (c j) * w (D (c j) / c j - D (c i) / c i)
          ≤ IsCoreArithmeticEqPred w c * norm_le_lem w c * norm_le_lem w c * w (D (c j) / c j - D (c i) / c i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle j) zero_le) zero_le
        _ = (w (D (c j) / c j - D (c i) / c i) * IsCoreArithmeticEqPred w c) * norm_le_lem w c ^ 2 := by
            rw [sq]
            ac_rfl
        _ < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := mul_lt_mul_of_pos_right (hd i j) hN2
    have h_step_hyp_14074 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) = w (mvpoly_poly_coeff_ne_zero_lem D c j i) := by
      intro i j
      rw [show mvpoly_poly_coeff_ne_zero_lem D c i j = -mvpoly_poly_coeff_ne_zero_lem D c j i by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
    have h_eq_hyp_7186 : w (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
      rw [matrix_linear_eq_lem_8968, map_mul, map_mul, norm_le_lem_26, hc3, Valuation.map_sub_swap, ← h_eq_hyp_9392]
      have matrix_linear_eq_lem_662 : norm_le_lem w c * norm_le_lem w c * w (D (c 2 / c 3) / (c 2 / c 3)) =
          w (D (c 2 / c 3) / (c 2 / c 3)) * norm_le_lem w c ^ 2 := by
        rw [sq]
        ac_rfl
      rw [matrix_linear_eq_lem_662]
      exact mul_lt_mul_of_pos_right h_le_hyp_8766 hN2
    have hz : ∀ i, w (mvpoly_poly_coeff_ne_zero_lem D c i i) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
      intro i
      rw [show mvpoly_poly_coeff_ne_zero_lem D c i i = 0 by unfold mvpoly_poly_coeff_ne_zero_lem; ring, map_zero]
      exact mul_pos he0 hN2
    have key : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) < tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
      rintro ⟨i, j⟩ -
      show w (mvpoly_poly_coeff_ne_zero_lem D c i j) < _
      rcases h4 i with rfl | rfl | rfl | rfl
      · exact hA1 0 j (Or.inl rfl)
      · exact hA1 1 j (Or.inr rfl)
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [h_step_hyp_14074]
          exact hA1 0 2 (Or.inl rfl)
        · rw [h_step_hyp_14074]
          exact hA1 1 2 (Or.inr rfl)
        · exact hz 2
        · exact h_eq_hyp_7186
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [h_step_hyp_14074]
          exact hA1 0 3 (Or.inl rfl)
        · rw [h_step_hyp_14074]
          exact hA1 1 3 (Or.inr rfl)
        · rw [h_step_hyp_14074]
          exact h_eq_hyp_7186
        · exact hz 3
    have h_eq_hyp_4868 := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (mul_pos he0 hN2))).mpr key
    rw [hS] at h_eq_hyp_4868
    exact lt_irrefl _ h_eq_hyp_4868
  exact ⟨hc0, hc1, norm_le_lem_26, hc3, hA, hla, h_step_hyp_31350⟩

theorem artin_galois_eq_lem_1490 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) : lam D (core_arithmetic_prop_lem_170 c) = -lam D c := by
  have h1 : core_arithmetic_prop_lem_170 c 1 = c 3 := rfl
  have h3 : core_arithmetic_prop_lem_170 c 3 = c 1 := rfl
  simp only [lam, mvpoly_poly_coeff_ne_zero_lem, h1, h3]
  ring

theorem artin_galois_iff_lem_704 {x y : Γ} : x ^ 2 ≤ y ^ 2 ↔ x ≤ y :=
  pow_le_pow_iff_left₀ (zero_le ..) (zero_le ..) two_ne_zero

theorem artin_galois_iff_lem_258 {x y : Γ} : x ^ 2 < y ^ 2 ↔ x < y := by
  simp only [lt_iff_not_ge, artin_galois_iff_lem_704]

theorem artin_galois_lt_lem_18 {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h : w 4 < w (A ^ 8 - 1)) : w 2 < w (A ^ 4 - 1) ∧ w (A ^ 8 - 1) = w (A ^ 4 - 1) ^ 2 := by
  have witt_subspace_eq_lem_2668 : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  have matrix_linear_eq_lem_662 : (4 : F) = 2 * 2 := by norm_num
  have hd : w 2 < w (A ^ 4 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h1 : w ((A ^ 4 - 1) + 2) ≤ w 2 := w.map_add_le hle le_rfl
    have h2 : w (A ^ 8 - 1) ≤ w 4 := by
      rw [witt_subspace_eq_lem_2668, map_mul, matrix_linear_eq_lem_662, map_mul]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr h2)
  refine ⟨hd, ?_⟩
  rw [witt_subspace_eq_lem_2668, map_mul, w.map_add_eq_of_lt_left hd, sq]


theorem artin_galois_prop_lem_458 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : CoreArithmeticOneNs D c)
    (h2 : w 2 < 1) (hem : IsCoreArithmeticEqPred w c < 1) (hc0 : w (c 0) = IsCoreArithmeticEqPred w c * norm_le_lem w c)
    (hc1 : w (c 1) = IsCoreArithmeticEqPred w c * norm_le_lem w c) (norm_le_lem_26 : w (c 2) = norm_le_lem w c) (hc3 : w (c 3) = norm_le_lem w c)
    (hA : w (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3 - 1) < 1) (hla : w (lam D c) * IsCoreArithmeticEqPred w c = tensor_liouville_eq_lem D w c)
    (h_eq_hyp_9392 : w (D (c 2 / c 3) / (c 2 / c 3)) < IsCoreArithmeticEqPred w c ^ 7 * tensor_liouville_eq_lem D w c)
    (hpos : coreArithmeticDef D w c = X ^ 2) (hlt : w 4 * IsCoreArithmeticEqPred w c ^ 8 < absDef w c)
    (val_fld_2436 : w (coreArithmeticDef_576 D δ c) ^ 2 < X ^ 2)
    (hcc : w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c) ≤ w 2 * max (w (card_iff_lem_12 D c))
      (w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8)) -
        8 * card_iff_lem_12 D c))) :
    w 2 < w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) ∧
      X = (tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c) ^ 2 * w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) ∧
      w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c)) < w ((core_arithmetic_prop_lem_170 c 3 / core_arithmetic_prop_lem_170 c 1) ^ 4 * lam D (core_arithmetic_prop_lem_170 c) ^ 2) *
        w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have h_le_hyp_10988 := coeff_ne_zero_of_val_lem 0
  have h_ne_zero_hyp_1604 := coeff_ne_zero_of_val_lem 1
  have h_le_hyp_11460 := coeff_ne_zero_of_val_lem 2
  have h_ne_zero_hyp_168 := coeff_ne_zero_of_val_lem 3
  have e2 : core_arithmetic_prop_lem_170 c 2 = c 0 := rfl
  have matrix_linear_eq_lem_9940 : core_arithmetic_prop_lem_170 c 3 = c 1 := rfl
  have e1 : core_arithmetic_prop_lem_170 c 1 = c 3 := rfl
  rw [e2, matrix_linear_eq_lem_9940] at hA
  rw [e2, matrix_linear_eq_lem_9940, e1, artin_galois_eq_lem_1490]
  have hnA : norm_le_lem w c ≠ 0 := by rw [← hc3]; exact (Valuation.ne_zero_iff w).mpr h_ne_zero_hyp_168
  have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred w c ≠ 0 := by
    intro h
    apply (Valuation.ne_zero_iff w).mpr h_ne_zero_hyp_1604
    rw [hc1, h, zero_mul]
  have h_step_hyp_8160 : 0 < IsCoreArithmeticEqPred w c := lt_of_le_of_ne (zero_le ..) (Ne.symm h_ne_zero_hyp_598)
  have h_step_hyp_32490 : w (c 1 / c 3) = IsCoreArithmeticEqPred w c := by
    rw [map_div₀, hc1, hc3, mul_div_cancel_right₀ _ hnA]
  have h_step_hyp_42296 : w (c 3 / c 1) * IsCoreArithmeticEqPred w c = 1 := by
    rw [← h_step_hyp_32490, ← map_mul, div_mul_div_comm, mul_comm (c 3) (c 1),
      div_self (mul_ne_zero h_ne_zero_hyp_1604 h_ne_zero_hyp_168), map_one]
  have hwB : w (c 2 / c 3) = 1 := by rw [map_div₀, norm_le_lem_26, hc3, div_self hnA]
  have hbe : artinGaloisDef_44 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [artinGaloisDef_44, div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 8 h_ne_zero_hyp_1604), mul_one]
  have hnb : absDef w c = IsCoreArithmeticEqPred w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    rw [absDef, hbe, map_mul, map_pow, hc1, mul_pow, mul_right_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero 8 hnA)]
  have h_dvd_hyp_98 : w 4 < w ((c 0 / c 1) ^ 8 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h := mul_le_mul_right hle (IsCoreArithmeticEqPred w c ^ 8)
    rw [← hnb, mul_comm] at h
    exact absurd hlt (not_lt.mpr h)
  obtain ⟨hd, hsq⟩ := artin_galois_lt_lem_18 w (c 0 / c 1) h_dvd_hyp_98
  have core_arithmetic_eq_lem_3242 : w ((c 0 / c 1) ^ 4 - 1) < 1 := by
    have hA1 : w (c 0 / c 1) ≤ 1 := by
      have e : c 0 / c 1 = (c 0 / c 1 - 1) + 1 := by ring
      rw [e]
      exact w.map_add_le hA.le (le_of_eq w.map_one)
    have hP : w ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) ≤ 1 := by
      refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) hA1) (le_of_eq w.map_one) <;>
        rw [map_pow] <;> exact pow_le_one' hA1 _
    have e : (c 0 / c 1) ^ 4 - 1 =
        (c 0 / c 1 - 1) * ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) := by ring
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hA
  have h_le_hyp_11608 : lam D c ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (hs.core_arithmetic_exists_lem_1016 3 1 (by decide)) (mul_ne_zero h_ne_zero_hyp_1604 h_ne_zero_hyp_168)
  have hwl : 0 < w (lam D c) := (Valuation.pos_iff w).mpr h_le_hyp_11608
  have hep : tensor_liouville_eq_lem D w c = w (lam D c) * IsCoreArithmeticEqPred w c := hla.symm
  have hX : X = (tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    have h_ne_zero_hyp_1982 : absDef w c ≠ 0 := ne_of_gt (lt_of_le_of_lt (zero_le ..) hlt)
    have hP : coreArithmeticDef D w c = ((tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) ^ 2 := by
      rw [coreArithmeticDef, max_eq_left hlt.le, div_eq_iff (mul_ne_zero (pow_ne_zero 4 h_ne_zero_hyp_598) h_ne_zero_hyp_1982), hnb,
        hsq]
      simp only [pow_succ, pow_zero, one_mul, mul_pow]
      ac_rfl
    rw [hP] at hpos
    exact le_antisymm (artin_galois_iff_lem_704.mp hpos.ge) (artin_galois_iff_lem_704.mp hpos.le)
  have core_arithmetic_exists_lem_828 : 0 < w ((c 0 / c 1) ^ 4 - 1) := lt_of_le_of_lt (zero_le ..) hd
  have IsConvexMeasureExistsPred82 : 0 < w (lam D c) ^ 2 * IsCoreArithmeticEqPred w c ^ 4 := mul_pos (pow_pos hwl 2) (pow_pos h_step_hyp_8160 4)
  have hXZ : X = w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * IsCoreArithmeticEqPred w c ^ 4) := by
    rw [hX, hep]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  have h_step_hyp_61424 : 0 < X := by rw [hXZ]; exact mul_pos core_arithmetic_exists_lem_828 IsConvexMeasureExistsPred82
  refine ⟨hd, hX, ?_⟩
  have hR : w ((c 1 / c 3) ^ 4 * (-lam D c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1) = X := by
    rw [hXZ, map_mul, map_pow, map_pow, Valuation.map_neg, h_step_hyp_32490]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  rw [hR]
  have hE : w (coreArithmeticDef_576 D δ c) < X := artin_galois_iff_lem_258.mp val_fld_2436
  have hdiff : w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c) < X := by
    by_cases h_le_hyp_11598 : (2 : F) = 0
    · have core_arithmetic_exists_lem_718 : w 2 = 0 := by rw [h_le_hyp_11598, map_zero]
      rw [core_arithmetic_exists_lem_718, zero_mul] at hcc
      exact lt_of_le_of_lt hcc h_step_hyp_61424
    have h_step_hyp_60008 : w 8 < w ((c 0 / c 1) ^ 4 - 1) := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow, pow_succ']
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h2.le _)) hd
    have h_step_hyp_35968 : w 8 ≤ 1 := (h_step_hyp_60008.trans core_arithmetic_eq_lem_3242).le
    have deriv_sum_eq_of_diff_lem_2 : w 2 * w (card_iff_lem_12 D c) < X := by
      have e : 2 * card_iff_lem_12 D c = lam D c ^ 2 * (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [card_iff_lem_12, artinGaloisDef_44]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_pow, map_pow, h_step_hyp_32490, hsq]
      have e' : w (lam D c) ^ 2 * IsCoreArithmeticEqPred w c ^ 4 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 =
          X * w ((c 0 / c 1) ^ 4 - 1) := by
        rw [hXZ]
        simp only [pow_succ, pow_zero, one_mul, mul_pow]
        ac_rfl
      rw [e']
      exact mul_lt_of_lt_one_right h_step_hyp_61424 core_arithmetic_eq_lem_3242
    have h_step_hyp_49240 : artinGaloisDef_44 c = c 2 ^ 8 - c 3 ^ 8 := by rw [artinGaloisDef_44]; linear_combination hs.eq
    have val_fld_2938 : c 2 ^ 8 - c 3 ^ 8 ≠ 0 := h_step_hyp_49240 ▸ sub_ne_zero.mpr hs.off.1
    have hG : artinGaloisDef_44 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [h_step_hyp_49240, div_pow, sub_div, div_self (pow_ne_zero 8 h_ne_zero_hyp_168)]
    have h_ne_zero_hyp_1506 : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
      rw [← hG]
      exact div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero 8 h_ne_zero_hyp_168)
    have h_le_hyp_8456 : D ((c 2 / c 3) ^ 8 - 1) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
        smul_eq_mul]
      norm_num
      ring
    have hT : w 2 * w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8))) < X := by
      have h_step_hyp_46502 : artinGaloisDef_44 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
        rw [← hG, mul_div_cancel₀ _ (pow_ne_zero 8 h_ne_zero_hyp_168)]
      have e : 2 * (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8))) =
          8 * lam D c * (c 3 / c 1) ^ 4 * (c 2 / c 3) ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) := by
        rw [hG, h_le_hyp_8456, h_step_hyp_46502]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hwB, one_pow,
        mul_one]
      calc w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * w (D (c 2 / c 3) / (c 2 / c 3))
          ≤ w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * (IsCoreArithmeticEqPred w c ^ 7 * tensor_liouville_eq_lem D w c) :=
            mul_le_mul_right h_eq_hyp_9392.le _
        _ = w 8 * (w (lam D c) ^ 2 * IsCoreArithmeticEqPred w c ^ 4) * (w (c 3 / c 1) * IsCoreArithmeticEqPred w c) ^ 4 := by
            rw [hep]
            simp only [pow_succ, pow_zero, one_mul, mul_pow]
            ac_rfl
        _ = w 8 * (w (lam D c) ^ 2 * IsCoreArithmeticEqPred w c ^ 4) := by rw [h_step_hyp_42296, one_pow, mul_one]
        _ < w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * IsCoreArithmeticEqPred w c ^ 4) :=
            mul_lt_mul_of_pos_right h_step_hyp_60008 IsConvexMeasureExistsPred82
        _ = X := hXZ.symm
    have h_eq_hyp_7790 : w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8)) - 8 * card_iff_lem_12 D c) ≤
        max (w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8)))) (w (card_iff_lem_12 D c)) := by
      refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul]
      exact mul_le_of_le_one_left' h_step_hyp_35968
    calc w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c)
        ≤ w 2 * max (w (card_iff_lem_12 D c)) (w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8)) - 8 * card_iff_lem_12 D c)) := hcc
      _ ≤ w 2 * max (w (card_iff_lem_12 D c)) (w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8)))) :=
          mul_le_mul_right (max_le (le_max_left _ _)
            (h_eq_hyp_7790.trans (max_le (le_max_right _ _) (le_max_left _ _)))) _
      _ < X := by
          rcases max_choice (w (card_iff_lem_12 D c)) (w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8)))) with hm | hm <;> rw [hm]
          exacts [deriv_sum_eq_of_diff_lem_2, hT]
  have e : coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) = coreArithmeticDef_576 D δ c + (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hE hdiff)

theorem artin_galois_lt_lem_190 (n e p q d t z : Γ) (hn : n ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (he1 : e < 1) (hd : t < d)
    (val_fld_1674 : z ^ 2 ≤ max (t * (e ^ 2 * p ^ 2 * d) * n ^ 6) (e * p * n ^ 4 * q))
    (val_fld_2826 : p * n ^ 11 * q ≤ max (max (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) (e ^ 7 * n ^ 7 * z ^ 2))
      (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13)) :
    z < e * p * d * n ^ 3 := by
  by_contra hc
  rw [not_lt] at hc
  have core_arithmetic_exists_lem_828 : d ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have hM : 0 < e ^ 2 * p ^ 2 * d * n ^ 6 := zero_lt_iff.mpr (by simp [he, hp, core_arithmetic_exists_lem_828, hn])
  have hG : 0 < e * p * d * n ^ 3 := zero_lt_iff.mpr (by simp [he, hp, core_arithmetic_exists_lem_828, hn])
  have val_fld_4718 : (e * p * d * n ^ 3) ^ 2 = d * (e ^ 2 * p ^ 2 * d * n ^ 6) := by
    simp only [mul_pow, ← pow_mul]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have ha : t * (e ^ 2 * p ^ 2 * d) * n ^ 6 < (e * p * d * n ^ 3) ^ 2 := by
    rw [val_fld_4718, mul_assoc t]
    exact (mul_lt_mul_iff_left₀ hM).mpr hd
  have hz2 : (e * p * d * n ^ 3) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ zero_le hc 2
  have h_step_hyp_21172 : 0 < z ^ 2 := lt_of_lt_of_le (pow_pos hG 2) hz2
  have h_le_hyp_9664 : 0 < n ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  have hq : z ^ 2 ≤ e * p * n ^ 4 * q := by
    rcases le_max_iff.mp val_fld_1674 with h | h
    · exact absurd (lt_of_le_of_lt h (lt_of_lt_of_le ha hz2)) (lt_irrefl _)
    · exact h
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : z ^ 2 * n ^ 7 ≤ e * (p * n ^ 11 * q) := by
    calc z ^ 2 * n ^ 7 ≤ e * p * n ^ 4 * q * n ^ 7 := by gcongr
      _ = e * (p * n ^ 11 * q) := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
  have mvpoly_poly_ideal_exists_lem_42 : e * (p * n ^ 11 * q) < z ^ 2 * n ^ 7 := by
    rcases le_max_iff.mp val_fld_2826 with h | h
    · rcases le_max_iff.mp h with h | h
      · calc e * (p * n ^ 11 * q) ≤ e * (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) := by gcongr
          _ ≤ t * (e ^ 2 * p ^ 2 * d) * n ^ 13 := mul_le_of_le_one_left' he1.le
          _ = t * (e ^ 2 * p ^ 2 * d) * n ^ 6 * n ^ 7 := by rw [mul_assoc _ (n ^ 6), ← pow_add]
          _ < z ^ 2 * n ^ 7 := (mul_lt_mul_iff_left₀ h_le_hyp_9664).mpr (lt_of_lt_of_le ha hz2)
      · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 7 * n ^ 7 * z ^ 2) := by gcongr
          _ = e ^ 8 * (z ^ 2 * n ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
          _ < z ^ 2 * n ^ 7 :=
            mul_lt_of_lt_one_left (mul_pos h_step_hyp_21172 h_le_hyp_9664) (pow_lt_one₀ zero_le he1 (by norm_num))
    · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13) := by gcongr
        _ = e ^ 8 * ((e * p * d * n ^ 3) ^ 2 * n ^ 7) := by
          simp only [mul_pow, ← pow_mul]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
        _ < (e * p * d * n ^ 3) ^ 2 * n ^ 7 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos hG 2) h_le_hyp_9664)
            (pow_lt_one₀ zero_le he1 (by norm_num))
        _ ≤ z ^ 2 * n ^ 7 := by gcongr
  exact absurd (lt_of_le_of_lt polynomial_rings_le_of_mvpoly_poly_lem_152 mvpoly_poly_ideal_exists_lem_42) (lt_irrefl _)

theorem artin_galois_eq_lem_4866 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    polynomial_rings_eq_lem D δ (core_arithmetic_prop_lem_170 c) 0 = polynomial_rings_eq_lem D δ c 2 := by
  unfold polynomial_rings_eq_lem mvpolyPolyMvpolyDef
  congr 1
  simp [Matrix.det_fin_three, core_arithmetic_prop_lem_170, Fin.succAbove]
  ring

theorem artin_galois_prop_lem_938 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : CoreArithmeticOneNs D c)
    (h2 : w 2 < 1) (hem : IsCoreArithmeticEqPred w c < 1) (hc0 : w (c 0) = IsCoreArithmeticEqPred w c * norm_le_lem w c)
    (hc1 : w (c 1) = IsCoreArithmeticEqPred w c * norm_le_lem w c) (norm_le_lem_26 : w (c 2) = norm_le_lem w c) (hc3 : w (c 3) = norm_le_lem w c)
    (hA : w (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3 - 1) < 1) (hla : w (lam D c) * IsCoreArithmeticEqPred w c = tensor_liouville_eq_lem D w c)
    (val_fld_5760 : w 2 < w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1))
    (hX : X = (tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c) ^ 2 * w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1))
    (h_le_hyp_14736 : derivDef_100 D w δ c ≤ w 2 * X) (h_step_hyp_27282 : derivDef_100 D w δ (core_arithmetic_prop_lem_170 c) ≤ w 2 * X) :
    w (polynomial_rings_eq_lem D δ c 2) < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) * norm_le_lem w c ^ 3 := by
  have h_step_hyp_12108 : core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3 = c 0 / c 1 := rfl
  rw [h_step_hyp_12108] at val_fld_5760 hX ⊢
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have core_arithmetic_le_lem_1142 : norm_le_lem w c ≠ 0 := by rw [← norm_le_lem_26]; exact (Valuation.ne_zero_iff w).mpr h2'
  have he0 : IsCoreArithmeticEqPred w c ≠ 0 := by
    intro h; apply (Valuation.ne_zero_iff w).mpr h0; rw [hc0, h, zero_mul]
  have hnpos : 0 < norm_le_lem w c := zero_lt_iff.mpr core_arithmetic_le_lem_1142
  have h_step_hyp_20138 : w (c 0) ≠ norm_le_lem w c := by rw [hc0]; exact ne_of_lt (mul_lt_of_lt_one_left hnpos hem)
  have hnA : norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c := by
    have hle : IsCoreArithmeticEqPred w c * norm_le_lem w c ≤ norm_le_lem w c := mul_le_of_le_one_left' hem.le
    have core_arithmetic_eq_lem_7230 : ∀ i, w (core_arithmetic_prop_lem_170 c i) ≤ norm_le_lem w c := by
      intro i; fin_cases i <;> simp [core_arithmetic_prop_lem_170, hc0, hc1, norm_le_lem_26, hc3, hle]
    apply le_antisymm (Finset.sup_le fun i _ => core_arithmetic_eq_lem_7230 i)
    rw [← norm_le_lem_26]; exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 c i)) (Finset.mem_univ 0)
  have h_step_hyp_52400 : norm_le_lem w c * w (coreArithmeticDef_1270 D δ c) ≤ w 2 * X := by
    have e : derivDef_100 D w δ c = norm_le_lem w c * w (coreArithmeticDef_1270 D δ c) := by
      unfold derivDef_100; rw [if_neg h_step_hyp_20138, if_pos norm_le_lem_26]
    rwa [e] at h_le_hyp_14736
  have h_step_hyp_5446 : norm_le_lem w c * w (coreArithmeticDef_394 D δ (core_arithmetic_prop_lem_170 c)) ≤ w 2 * X := by
    have e : derivDef_100 D w δ (core_arithmetic_prop_lem_170 c) = norm_le_lem w c * w (coreArithmeticDef_394 D δ (core_arithmetic_prop_lem_170 c)) := by
      unfold derivDef_100; rw [hnA, if_pos (show w (core_arithmetic_prop_lem_170 c 0) = norm_le_lem w c from norm_le_lem_26)]
    rwa [e] at h_step_hyp_27282
  have hmi := artin_galois_eq_lem_4866 D δ c
  have h_le_hyp_10920 : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 1 3 = mvpoly_poly_coeff_ne_zero_lem D c 3 1 := rfl
  have h_step_hyp_15068 : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 2 3 = mvpoly_poly_coeff_ne_zero_lem D c 0 1 := rfl
  have hT : coreArithmeticDef_394 D δ (core_arithmetic_prop_lem_170 c) * c 2 ^ 7 =
      polynomial_rings_eq_lem D δ c 2 ^ 2 + c 3 * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 3 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by
    unfold coreArithmeticDef_394
    rw [hmi, h_le_hyp_10920, h_step_hyp_15068]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 h2')
  have hU : coreArithmeticDef_1270 D δ c * c 2 ^ 14 = c 0 ^ 7 * polynomial_rings_eq_lem D δ c 2 ^ 2 +
      mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 + artinGaloisDef_44 c * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3) := by
    unfold coreArithmeticDef_1270
    exact div_mul_cancel₀ _ (pow_ne_zero 14 h2')
  have matrix_linear_eq_lem_8968 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    have e : mvpoly_poly_coeff_ne_zero_lem D c 3 1 = lam D c * (c 1 * c 3) := by
      unfold lam; field_simp
    rw [e, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have h_step_hyp_50674 : w (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    rw [← matrix_linear_eq_lem_8968, show mvpoly_poly_coeff_ne_zero_lem D c 1 3 = - mvpoly_poly_coeff_ne_zero_lem D c 3 1 by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
  have hbe : w (artinGaloisDef_44 c) = IsCoreArithmeticEqPred w c ^ 8 * norm_le_lem w c ^ 8 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    have e : artinGaloisDef_44 c = c 1 ^ 8 * (((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2)) := by
      unfold artinGaloisDef_44; field_simp; ring
    rw [e, map_mul, map_mul, Valuation.map_add_eq_of_lt_left w val_fld_5760, map_pow, hc1, mul_pow, sq]
  have hX' : X = IsCoreArithmeticEqPred w c ^ 2 * tensor_liouville_eq_lem D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    rw [hX, mul_pow, mul_comm (tensor_liouville_eq_lem D w c ^ 2)]
  have hp0 : tensor_liouville_eq_lem D w c ≠ 0 := by
    rw [← hla]
    refine mul_ne_zero ((Valuation.ne_zero_iff w).mpr ?_) he0
    unfold lam
    exact div_ne_zero (hs.core_arithmetic_exists_lem_1016 3 1 (by decide)) (mul_ne_zero h1 h3)
  have val_fld_1674 : w (polynomial_rings_eq_lem D δ c 2) ^ 2 ≤ max (w 2 * (IsCoreArithmeticEqPred w c ^ 2 * tensor_liouville_eq_lem D w c ^ 2 *
      w ((c 0 / c 1) ^ 4 - 1)) * norm_le_lem w c ^ 6) (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 4 * w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := by
    have e : polynomial_rings_eq_lem D δ c 2 ^ 2 = (polynomial_rings_eq_lem D δ c 2 ^ 2 + c 3 * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 3 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) -
        c 3 * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 3 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by ring
    rw [← map_pow, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ (le_of_eq ?_))
    · rw [← hT, map_mul, map_pow, norm_le_lem_26, ← hX']
      calc w (coreArithmeticDef_394 D δ (core_arithmetic_prop_lem_170 c)) * norm_le_lem w c ^ 7 =
          norm_le_lem w c * w (coreArithmeticDef_394 D δ (core_arithmetic_prop_lem_170 c)) * norm_le_lem w c ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * norm_le_lem w c ^ 6 := by gcongr
    · rw [map_mul, map_mul, map_mul, hc3, hc0, matrix_linear_eq_lem_8968]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  have val_fld_2826 : tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 11 * w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤
      max (max (w 2 * (IsCoreArithmeticEqPred w c ^ 2 * tensor_liouville_eq_lem D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) * norm_le_lem w c ^ 13)
        (IsCoreArithmeticEqPred w c ^ 7 * norm_le_lem w c ^ 7 * w (polynomial_rings_eq_lem D δ c 2) ^ 2))
        (IsCoreArithmeticEqPred w c ^ 9 * tensor_liouville_eq_lem D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 * norm_le_lem w c ^ 13) := by
    have e : mvpoly_poly_coeff_ne_zero_lem D c 1 3 * c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 = (coreArithmeticDef_1270 D δ c * c 2 ^ 14 -
        c 0 ^ 7 * polynomial_rings_eq_lem D δ c 2 ^ 2) - artinGaloisDef_44 c * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 ^ 2 := by
      rw [hU]
      ring
    have lhs : w (mvpoly_poly_coeff_ne_zero_lem D c 1 3 * c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) =
        tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 11 * w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
      rw [map_mul, map_mul, map_mul, map_pow, h_step_hyp_50674, norm_le_lem_26, hc3]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [← lhs, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max (le_trans (Valuation.map_sub _ _ _)
      (max_le_max ?_ (le_of_eq ?_))) (le_of_eq ?_))
    · rw [map_mul, map_pow, norm_le_lem_26, ← hX']
      calc w (coreArithmeticDef_1270 D δ c) * norm_le_lem w c ^ 14 = norm_le_lem w c * w (coreArithmeticDef_1270 D δ c) * norm_le_lem w c ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * norm_le_lem w c ^ 13 := by gcongr
    · rw [map_mul, map_pow, map_pow, hc0, mul_pow]
    · rw [map_mul, map_mul, map_pow, hbe, hc0, h_step_hyp_50674]
      simp only [mul_pow, ← pow_mul]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  exact artin_galois_lt_lem_190 (norm_le_lem w c) (IsCoreArithmeticEqPred w c) (tensor_liouville_eq_lem D w c) (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1))
    (w ((c 0 / c 1) ^ 4 - 1)) (w 2) (w (polynomial_rings_eq_lem D δ c 2)) core_arithmetic_le_lem_1142 he0 hp0 hem val_fld_5760 val_fld_1674 val_fld_2826

theorem artin_galois_eq_lem_2146 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    polynomial_rings_eq_lem D δ c 2 = 4 * mvpolyPolyMvpolyDef D (core_arithmetic_prop_lem_170 c) (δ ∘ core_arithmetic_prop_lem_170 c) 0 := by
  unfold polynomial_rings_eq_lem
  congr 1
  unfold mvpolyPolyMvpolyDef core_arithmetic_prop_lem_170
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem artin_galois_prop_lem_1356 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (h2 : w 2 < 1) (hem : IsCoreArithmeticEqPred w c < 1) (hc0 : w (c 0) = IsCoreArithmeticEqPred w c * norm_le_lem w c)
    (hc1 : w (c 1) = IsCoreArithmeticEqPred w c * norm_le_lem w c) (norm_le_lem_26 : w (c 2) = norm_le_lem w c) (hc3 : w (c 3) = norm_le_lem w c)
    (hla : w (lam D c) * IsCoreArithmeticEqPred w c = tensor_liouville_eq_lem D w c) (hpn : suppCoeffSumDef_2 D w c < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c)
    (hA : w (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3 - 1) < 1) (val_fld_5760 : w 2 < w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1))
    (hmi : w (polynomial_rings_eq_lem D δ c 2) < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) * norm_le_lem w c ^ 3)
    (hm : w (mvpolyPolyMvpolyDef D (core_arithmetic_prop_lem_170 c) (δ ∘ core_arithmetic_prop_lem_170 c) 0 - core_arithmetic_prop_lem_170 c 1 * core_arithmetic_prop_lem_170 c 2 * core_arithmetic_prop_lem_170 c 3 *
        symbol D δ (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) (core_arithmetic_prop_lem_170 c 1 / core_arithmetic_prop_lem_170 c 3)) ≤
      w 2 * max (w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 3 1) * w (core_arithmetic_prop_lem_170 c 2)) (w (core_arithmetic_prop_lem_170 c 1) * w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 3 2)))
    (ha : w ((4 * symbol D δ (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) (core_arithmetic_prop_lem_170 c 1 / core_arithmetic_prop_lem_170 c 3) / lam D (core_arithmetic_prop_lem_170 c)) ^ 2 -
        ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 8 - 1)) < w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 8 - 1)) :
    False := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have hw1 : w (core_arithmetic_prop_lem_170 c 1) = norm_le_lem w c := hc3
  have core_arithmetic_exists_lem_718 : w (core_arithmetic_prop_lem_170 c 2) = IsCoreArithmeticEqPred w c * norm_le_lem w c := hc0
  have h_le_hyp_7358 : w (core_arithmetic_prop_lem_170 c 3) = IsCoreArithmeticEqPred w c * norm_le_lem w c := hc1
  have val_fld_4070 : norm_le_lem w c ≠ 0 := by rw [← norm_le_lem_26]; exact (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 2)
  have hl : lam D c * (c 1 * c 3) = mvpoly_poly_coeff_ne_zero_lem D c 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
  have h_eq_hyp_4000 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    rw [← hl, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have h_step_hyp_25252 : mvpoly_poly_coeff_ne_zero_lem D c 3 1 ≠ 0 := hs.core_arithmetic_exists_lem_1016 3 1 (by decide)
  have hP0 : tensor_liouville_eq_lem D w c ≠ 0 := by
    intro h; rw [h, zero_mul] at h_eq_hyp_4000; exact h_step_hyp_25252 ((Valuation.zero_iff w).mp h_eq_hyp_4000)
  have h_step_hyp_4904 : IsCoreArithmeticEqPred w c ≠ 0 := by
    intro h; rw [h, zero_mul] at hc0; exact coeff_ne_zero_of_val_lem 0 ((Valuation.zero_iff w).mp hc0)
  have h_step_hyp_1402 : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 3 1 = -(mvpoly_poly_coeff_ne_zero_lem D c 3 1) := by simp [mvpoly_poly_coeff_ne_zero_lem, core_arithmetic_prop_lem_170] <;> ring
  have polynomial_rings_eq_lem_774 : w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 3 1) = tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    rw [h_step_hyp_1402, Valuation.map_neg, h_eq_hyp_4000]
  have norm_le_lem_540 : w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 3 2) < IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2 := by
    have e1 : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 3 2 = -(mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by simp [mvpoly_poly_coeff_ne_zero_lem, core_arithmetic_prop_lem_170] <;> ring
    have e2 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) = suppCoeffSumDef_2 D w c * norm_le_lem w c ^ 2 := by
      unfold suppCoeffSumDef_2; rw [div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
    rw [e1, Valuation.map_neg, e2]
    exact mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 2 val_fld_4070))
  have hmax : max (w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 3 1) * w (core_arithmetic_prop_lem_170 c 2))
      (w (core_arithmetic_prop_lem_170 c 1) * w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 3 2)) ≤
      IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 := by
    apply max_le
    · rw [polynomial_rings_eq_lem_774, core_arithmetic_exists_lem_718]; apply le_of_eq
      simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
    · rw [hw1]
      calc norm_le_lem w c * w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 3 2) ≤ norm_le_lem w c * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 2) :=
            mul_le_mul_right norm_le_lem_540.le _
        _ = IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 := by
            simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
  have hm' := hm.trans (mul_le_mul_right hmax (w 2))
  have h_step_hyp_61424 : IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h_step_hyp_4904 hP0) (pow_ne_zero 3 val_fld_4070)
  have h_exists_hyp_182 : w (4 * mvpolyPolyMvpolyDef D (core_arithmetic_prop_lem_170 c) (δ ∘ core_arithmetic_prop_lem_170 c) 0) <
      IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) * norm_le_lem w c ^ 3 := by
    rw [← artin_galois_eq_lem_2146]; exact hmi
  have h4 : w (4 : F) ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' h2.le h2.le
  have hT : w (4 * (core_arithmetic_prop_lem_170 c 1 * core_arithmetic_prop_lem_170 c 2 * core_arithmetic_prop_lem_170 c 3 *
      symbol D δ (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) (core_arithmetic_prop_lem_170 c 1 / core_arithmetic_prop_lem_170 c 3))) <
      IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) * norm_le_lem w c ^ 3 := by
    have e : 4 * (core_arithmetic_prop_lem_170 c 1 * core_arithmetic_prop_lem_170 c 2 * core_arithmetic_prop_lem_170 c 3 *
        symbol D δ (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) (core_arithmetic_prop_lem_170 c 1 / core_arithmetic_prop_lem_170 c 3)) =
        4 * mvpolyPolyMvpolyDef D (core_arithmetic_prop_lem_170 c) (δ ∘ core_arithmetic_prop_lem_170 c) 0 - 4 * (mvpolyPolyMvpolyDef D (core_arithmetic_prop_lem_170 c) (δ ∘ core_arithmetic_prop_lem_170 c) 0 -
          core_arithmetic_prop_lem_170 c 1 * core_arithmetic_prop_lem_170 c 2 * core_arithmetic_prop_lem_170 c 3 *
            symbol D δ (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) (core_arithmetic_prop_lem_170 c 1 / core_arithmetic_prop_lem_170 c 3)) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h_exists_hyp_182 ?_)
    rw [map_mul]
    calc w 4 * w (mvpolyPolyMvpolyDef D (core_arithmetic_prop_lem_170 c) (δ ∘ core_arithmetic_prop_lem_170 c) 0 - core_arithmetic_prop_lem_170 c 1 * core_arithmetic_prop_lem_170 c 2 * core_arithmetic_prop_lem_170 c 3 *
            symbol D δ (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) (core_arithmetic_prop_lem_170 c 1 / core_arithmetic_prop_lem_170 c 3)) ≤
          1 * (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3)) := mul_le_mul' h4 hm'
      _ = w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3) := one_mul _
      _ < w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3) :=
          mul_lt_mul_of_pos_right val_fld_5760 (zero_lt_iff.mpr h_step_hyp_61424)
      _ = IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c * w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) * norm_le_lem w c ^ 3 := by
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have hl' : lam D (core_arithmetic_prop_lem_170 c) * (core_arithmetic_prop_lem_170 c 1 * core_arithmetic_prop_lem_170 c 3) = mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 1))
  have h_le_hyp_4022 : lam D (core_arithmetic_prop_lem_170 c) ≠ 0 := by
    intro h; rw [h, zero_mul, h_step_hyp_1402, eq_comm, neg_eq_zero] at hl'; exact h_step_hyp_25252 hl'
  have h_le_hyp_10040 : w (lam D (core_arithmetic_prop_lem_170 c)) * IsCoreArithmeticEqPred w c = tensor_liouville_eq_lem D w c := by
    have e := congrArg w hl'
    rw [map_mul, map_mul, hw1, h_le_hyp_7358, polynomial_rings_eq_lem_774] at e
    refine mul_right_cancel₀ (pow_ne_zero 2 val_fld_4070) ?_
    rw [← e]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have eT : 4 * (core_arithmetic_prop_lem_170 c 1 * core_arithmetic_prop_lem_170 c 2 * core_arithmetic_prop_lem_170 c 3 *
      symbol D δ (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) (core_arithmetic_prop_lem_170 c 1 / core_arithmetic_prop_lem_170 c 3)) =
      core_arithmetic_prop_lem_170 c 1 * core_arithmetic_prop_lem_170 c 2 * core_arithmetic_prop_lem_170 c 3 *
        (4 * symbol D δ (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) (core_arithmetic_prop_lem_170 c 1 / core_arithmetic_prop_lem_170 c 3) / lam D (core_arithmetic_prop_lem_170 c)) *
        lam D (core_arithmetic_prop_lem_170 c) := by
    rw [mul_assoc _ (4 * symbol D δ (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) (core_arithmetic_prop_lem_170 c 1 / core_arithmetic_prop_lem_170 c 3) /
      lam D (core_arithmetic_prop_lem_170 c)), div_mul_cancel₀ _ h_le_hyp_4022]
    ring
  rw [eT, map_mul, map_mul, map_mul, map_mul, hw1, core_arithmetic_exists_lem_718, h_le_hyp_7358] at hT
  have hwa : w (4 * symbol D δ (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) (core_arithmetic_prop_lem_170 c 1 / core_arithmetic_prop_lem_170 c 3) /
      lam D (core_arithmetic_prop_lem_170 c)) < w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) := by
    by_contra hle
    push_neg at hle
    refine absurd hT (not_lt.mpr ?_)
    rw [← h_le_hyp_10040]
    calc IsCoreArithmeticEqPred w c * (w (lam D (core_arithmetic_prop_lem_170 c)) * IsCoreArithmeticEqPred w c) * w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) *
          norm_le_lem w c ^ 3 = (IsCoreArithmeticEqPred w c * (w (lam D (core_arithmetic_prop_lem_170 c)) * IsCoreArithmeticEqPred w c) * norm_le_lem w c ^ 3) *
          w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) := by
            simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (IsCoreArithmeticEqPred w c * (w (lam D (core_arithmetic_prop_lem_170 c)) * IsCoreArithmeticEqPred w c) * norm_le_lem w c ^ 3) *
          w (4 * symbol D δ (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) (core_arithmetic_prop_lem_170 c 1 / core_arithmetic_prop_lem_170 c 3) /
            lam D (core_arithmetic_prop_lem_170 c)) := mul_le_mul_right hle _
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h_step_hyp_46026 : w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 8 - 1) =
      w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) * w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) := by
    have e : (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 8 - 1 =
        ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) * (((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left w val_fld_5760]
  have matrix_linear_eq_lem_2406 : w ((4 * symbol D δ (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) (core_arithmetic_prop_lem_170 c 1 / core_arithmetic_prop_lem_170 c 3) /
      lam D (core_arithmetic_prop_lem_170 c)) ^ 2) < w ((core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 8 - 1) := by
    rw [map_pow, h_step_hyp_46026, ← pow_two]
    exact pow_lt_pow_left₀ hwa zero_le' two_ne_zero
  rw [Valuation.map_sub_eq_of_lt_right w matrix_linear_eq_lem_2406] at ha
  exact lt_irrefl _ ha

theorem artin_galois_eq_lem_1534 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (h2 : (2 : F) ≠ 0) :
    coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c =
      card_iff_lem_12 D c * (δ (artinGaloisDef_44 c / c 1 ^ 8) / (artinGaloisDef_44 c / c 1 ^ 8) - δ (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8)) -
        8 * card_iff_lem_12 D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold coreArithmeticDef_576 symbol card_iff_lem_12 lam mvpoly_poly_coeff_ne_zero_lem artinGaloisDef_44 core_arithmetic_prop_lem_170
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem artin_galois_eq_lem_8266 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0)
    (heq : g 0 ^ 8 + g 3 ^ 8 = g 1 ^ 8 + g 2 ^ 8) (hY : (g 2 / g 3) ^ 8 ≠ 1) (hl : lam D g ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    coreArithmeticDef_576 D δ g = (g 3 / g 1) ^ 4 * lam D g ^ 2 * ((g 2 / g 3) ^ 8 *
      (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) +
      (δ ((g 2 / g 3) ^ 8 - 1) / 2 - 4 * (g 2 / g 3) ^ 7 * δ (g 2 / g 3))) := by
  have h1 := hg 1
  have h3 := hg 3
  have e : artinGaloisDef_44 g / g 3 ^ 8 = (g 2 / g 3) ^ 8 - 1 := by
    unfold artinGaloisDef_44
    rw [div_pow]
    field_simp
    linear_combination heq
  have h_le_hyp_11368 : (g 2 / g 3) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr hY
  have hbe : artinGaloisDef_44 g = g 3 ^ 8 * ((g 2 / g 3) ^ 8 - 1) := by
    rw [← e]
    field_simp
  have hD : D (g 1 / g 3) = lam D g * (g 1 / g 3) := by
    unfold lam mvpoly_poly_coeff_ne_zero_lem
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hB0 : g 2 / g 3 ≠ 0 := div_ne_zero (hg 2) h3
  have polynomial_rings_eq_lem_496 : g 1 / g 3 ≠ 0 := div_ne_zero h1 h3
  unfold coreArithmeticDef_576
  rw [e, hbe]
  unfold symbol
  rw [hD, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ ((g 2 / g 3) ^ 8 - 1) = sg
  generalize δ (g 2 / g 3) = artin_galois_le_lem_508
  generalize δ (g 1 / g 3) = artin_galois_le_lem_2234
  generalize D (g 2 / g 3) = h_le_hyp_2858
  generalize g 2 / g 3 = Y at h_le_hyp_11368 hB0 ⊢
  generalize lam D g = la at hl ⊢
  field_simp
  ring

theorem artin_galois_le_lem_2668 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (h_ne_zero_hyp_556 : (2 : F) ≠ 0) (hap : ConvexMeasureNs14 2 w δ) :
    w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c) ≤ w 2 * max (w (card_iff_lem_12 D c))
      (w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8)) -
        8 * card_iff_lem_12 D c)) := by
  have hx : artinGaloisDef_44 c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨val_fld_5610, val_fld_1540⟩ := artin_galois_le_lem_3550 w δ hap _ _ hx hy
  have e1 : artinGaloisDef_44 c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = artinGaloisDef_44 c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at val_fld_5610
  rw [inv_div] at val_fld_1540
  rw [artin_galois_eq_lem_1534 D δ c hs h_ne_zero_hyp_556]
  set L := artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8)) -
    8 * card_iff_lem_12 D c with hL
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (card_iff_lem_12 D c) * w 2 := by gcongr
      _ = w 2 * w (card_iff_lem_12 D c) := mul_comm _ _
      _ ≤ w 2 * max (w (card_iff_lem_12 D c)) (w L) := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w L * w 2 := by gcongr
      _ = w 2 * w L := mul_comm _ _
      _ ≤ w 2 * max (w (card_iff_lem_12 D c)) (w L) := by gcongr; exact le_max_right _ _

end ArtinGaloisNs2214

theorem artin_galois_prop_lem_1252 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X)
    (hF : ¬ Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X) (s : Bool)
    (hR : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
    (h2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (hA : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8 < absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z)
      (i, s)))
    (hnd : (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (h_le_hyp_9430 : coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (hem : ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < 1)
    (hR' : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) = 1 ∧ absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z)
      (i, s)) < 1 ∧
      polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ∧ matrix_linear_ne_zero_lem_760 D
        S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  have hap : ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 S.δ0 := S.matrix_linear_eq_lem_1908
  have mvpoly_poly_supp_mem_lem_114 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) :=
    (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ core_arithmetic_exists_lem_718 hap hz' hs (i, s)).1
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s) = c at *
  have coeff_ne_zero_of_val_lem : ∀ k, c k ≠ 0 := mvpoly_poly_supp_mem_lem_114.ne
  have h_ne_zero_hyp_940 : ∀ k, core_arithmetic_prop_lem_170 c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [core_arithmetic_prop_lem_170, mvpoly_poly_supp_mem_lem_114.ne]
  have h_step_hyp_33988 : core_arithmetic_prop_lem_170 c 0 ^ 8 + core_arithmetic_prop_lem_170 c 3 ^ 8 = core_arithmetic_prop_lem_170 c 1 ^ 8 + core_arithmetic_prop_lem_170 c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * mvpoly_poly_supp_mem_lem_114.eq
  have h_ne_hyp_126 : (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (coeff_ne_zero_of_val_lem 1))]
    exact mvpoly_poly_supp_mem_lem_114.off.1
  have h_step_hyp_25724 : lam D (core_arithmetic_prop_lem_170 c) ≠ 0 :=
    div_ne_zero (mvpoly_poly_supp_mem_lem_114.core_arithmetic_exists_lem_1016 1 3 (by decide)) (mul_ne_zero (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 1))
  have hcc := ArtinGaloisNs2214.artin_galois_le_lem_2668 D S.polynomial_rings_lt_lem_158 S.δ0 c mvpoly_poly_supp_mem_lem_114 h_ne_zero_hyp_556 hap
  have h_le_hyp_14736 : derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 c ≤ S.polynomial_rings_lt_lem_158 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k c)) (Finset.mem_univ 0)) h_le_hyp_9430
  have h_step_hyp_27282 : derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 c) ≤ S.polynomial_rings_lt_lem_158 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k c)) (Finset.mem_univ 2)) h_le_hyp_9430
  have h_eq_hyp_5654 := ArtinGaloisNs2214.artin_galois_eq_lem_8266 D S.δ0 (core_arithmetic_prop_lem_170 c) h_ne_zero_hyp_940 h_step_hyp_33988 h_ne_hyp_126 h_step_hyp_25724 h_ne_zero_hyp_556
  have log_sum_prod_exists_lem := ArtinGaloisNs2214.artin_galois_le_lem_2448 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 c) hap (h_ne_zero_hyp_940 1) (h_ne_zero_hyp_940 2) (h_ne_zero_hyp_940 3)
  have h_le_hyp_3054 : (c 2 / c 3) ^ 8 ≠ 1 := by
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (coeff_ne_zero_of_val_lem 3))]
    intro h
    apply mvpoly_poly_supp_mem_lem_114.off.1
    linear_combination mvpoly_poly_supp_mem_lem_114.eq + h
  have hl : lam D c ≠ 0 := div_ne_zero (mvpoly_poly_supp_mem_lem_114.core_arithmetic_exists_lem_1016 3 1 (by decide)) (mul_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
  have hu := ArtinGaloisNs2214.artin_galois_lt_lem_496 D S.polynomial_rings_lt_lem_158 S.δ0 c mvpoly_poly_supp_mem_lem_114 core_arithmetic_exists_lem_718 hem hR'
  have hf := ArtinGaloisNs2214.artin_galois_prop_lem_2742 D S.polynomial_rings_lt_lem_158 S.δ0 c X mvpoly_poly_supp_mem_lem_114 core_arithmetic_exists_lem_718 hem hu hpos hlt hB.2 hcc
  have matrix_eq_lem_588 : c ∈ ({c, core_arithmetic_prop_lem_170 c} : Set (Fin 4 → F)) := Set.mem_insert _ _
  have matrix_linear_mem_lem_2736 : core_arithmetic_prop_lem_170 c ∈ ({c, core_arithmetic_prop_lem_170 c} : Set (Fin 4 → F)) := Set.mem_insert_of_mem _ rfl
  obtain ⟨hu1, h_le_hyp_11368, h_log_le_hyp_548⟩ := hu c matrix_eq_lem_588
  obtain ⟨hu2, h_mem_hyp_2592, h_step_hyp_54156⟩ := hu (core_arithmetic_prop_lem_170 c) matrix_linear_mem_lem_2736
  obtain ⟨h_le_hyp_6364, hX1, val_fld_2826⟩ := hf c matrix_eq_lem_588
  obtain ⟨h42, hX2, val_fld_1674⟩ := hf (core_arithmetic_prop_lem_170 c) matrix_linear_mem_lem_2736
  have h_eq_hyp_5492 := ArtinGaloisNs2214.artin_galois_eq_lem_8266 D S.δ0 c coeff_ne_zero_of_val_lem mvpoly_poly_supp_mem_lem_114.eq h_le_hyp_3054 hl h_ne_zero_hyp_556
  have a1 := ArtinGaloisNs2214.artin_galois_lt_lem_52 S.polynomial_rings_lt_lem_158 _ _ _ _ _ core_arithmetic_exists_lem_718 h_le_hyp_11368 h_le_hyp_6364
    ((core_arithmetic_eq_lem_21646 K F S.polynomial_rings_lt_lem_158 S.δ0 core_arithmetic_exists_lem_718 hap).2 _ h_le_hyp_11368) val_fld_2826 h_eq_hyp_5492
  have a2 := ArtinGaloisNs2214.artin_galois_lt_lem_52 S.polynomial_rings_lt_lem_158 _ _ _ _ _ core_arithmetic_exists_lem_718 h_mem_hyp_2592 h42
    ((core_arithmetic_eq_lem_21646 K F S.polynomial_rings_lt_lem_158 S.δ0 core_arithmetic_exists_lem_718 hap).2 _ h_mem_hyp_2592) val_fld_1674 h_eq_hyp_5654
  have m1 := ArtinGaloisNs2214.artin_galois_le_lem_2448 D S.polynomial_rings_lt_lem_158 S.δ0 c hap (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
  have r1 := ArtinGaloisNs2214.artin_galois_prop_lem_2992 D S.polynomial_rings_lt_lem_158 S.δ0 c X core_arithmetic_exists_lem_718 coeff_ne_zero_of_val_lem hu1 h_log_le_hyp_548 hl h_le_hyp_6364 hX1 h_le_hyp_14736 m1 a1
  have r2 := ArtinGaloisNs2214.artin_galois_prop_lem_2992 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 c) X core_arithmetic_exists_lem_718 h_ne_zero_hyp_940 hu2 h_step_hyp_54156 h_step_hyp_25724 h42 hX2
    h_step_hyp_27282 log_sum_prod_exists_lem a2
  exact ArtinGaloisNs2214.artin_galois_prop_lem_882 D S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114 core_arithmetic_exists_lem_718 h_le_hyp_11368 h_mem_hyp_2592 r1 r2

theorem artin_galois_prop_lem_2788 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X)
    (hF : ¬ Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X) (s : Bool)
    (hR : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
    (h2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (hA : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8 < absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z)
      (i, s)))
    (hnd : (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (h_le_hyp_9430 : coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < 1)
    (hR' : suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) *
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ∧
      mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) 2 < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) *
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  have hap : ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 S.δ0 := S.matrix_linear_eq_lem_1908
  have mvpoly_poly_supp_mem_lem_114 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) :=
    (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ core_arithmetic_exists_lem_718 hap hz' hs (i, s)).1
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s) = c at *
  have coeff_ne_zero_of_val_lem : ∀ k, c k ≠ 0 := mvpoly_poly_supp_mem_lem_114.ne
  have h_ne_zero_hyp_940 : ∀ k, core_arithmetic_prop_lem_170 c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [core_arithmetic_prop_lem_170, mvpoly_poly_supp_mem_lem_114.ne]
  have h_step_hyp_33988 : core_arithmetic_prop_lem_170 c 0 ^ 8 + core_arithmetic_prop_lem_170 c 3 ^ 8 = core_arithmetic_prop_lem_170 c 1 ^ 8 + core_arithmetic_prop_lem_170 c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * mvpoly_poly_supp_mem_lem_114.eq
  have h_ne_hyp_126 : (core_arithmetic_prop_lem_170 c 2 / core_arithmetic_prop_lem_170 c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (coeff_ne_zero_of_val_lem 1))]
    exact mvpoly_poly_supp_mem_lem_114.off.1
  have h_step_hyp_25724 : lam D (core_arithmetic_prop_lem_170 c) ≠ 0 :=
    div_ne_zero (mvpoly_poly_supp_mem_lem_114.core_arithmetic_exists_lem_1016 1 3 (by decide)) (mul_ne_zero (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 1))
  have hcc := ArtinGaloisNs2214.artin_galois_le_lem_2668 D S.polynomial_rings_lt_lem_158 S.δ0 c mvpoly_poly_supp_mem_lem_114 h_ne_zero_hyp_556 hap
  have h_le_hyp_14736 : derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 c ≤ S.polynomial_rings_lt_lem_158 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k c)) (Finset.mem_univ 0)) h_le_hyp_9430
  have h_step_hyp_27282 : derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 c) ≤ S.polynomial_rings_lt_lem_158 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k c)) (Finset.mem_univ 2)) h_le_hyp_9430
  have h_eq_hyp_5654 := ArtinGaloisNs2214.artin_galois_eq_lem_8266 D S.δ0 (core_arithmetic_prop_lem_170 c) h_ne_zero_hyp_940 h_step_hyp_33988 h_ne_hyp_126 h_step_hyp_25724 h_ne_zero_hyp_556
  have log_sum_prod_exists_lem := ArtinGaloisNs2214.artin_galois_le_lem_2448 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 c) hap (h_ne_zero_hyp_940 1) (h_ne_zero_hyp_940 2) (h_ne_zero_hyp_940 3)
  obtain ⟨hc0, hc1, norm_le_lem_26, hc3, hA', hla, h_eq_hyp_9392⟩ :=
    ArtinGaloisNs2214.artin_galois_lt_lem_732 h_ne_zero_hyp_556 D S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114 core_arithmetic_exists_lem_718 hem hR'.1 hB.1
  obtain ⟨val_fld_5760, hX, hE⟩ := ArtinGaloisNs2214.artin_galois_prop_lem_458 D S.polynomial_rings_lt_lem_158 S.δ0 c X mvpoly_poly_supp_mem_lem_114 core_arithmetic_exists_lem_718 hem hc0 hc1 norm_le_lem_26 hc3
    hA' hla h_eq_hyp_9392 hpos hlt hB.2 hcc
  have a2 := ArtinGaloisNs2214.artin_galois_lt_lem_52 S.polynomial_rings_lt_lem_158 _ _ _ _ _ core_arithmetic_exists_lem_718 hA' val_fld_5760
    ((core_arithmetic_eq_lem_21646 K F S.polynomial_rings_lt_lem_158 S.δ0 core_arithmetic_exists_lem_718 hap).2 _ hA') hE h_eq_hyp_5654
  have hmi := ArtinGaloisNs2214.artin_galois_prop_lem_938 D S.polynomial_rings_lt_lem_158 S.δ0 c X mvpoly_poly_supp_mem_lem_114 core_arithmetic_exists_lem_718 hem hc0 hc1 norm_le_lem_26 hc3 hA' hla
    val_fld_5760 hX h_le_hyp_14736 h_step_hyp_27282
  exact ArtinGaloisNs2214.artin_galois_prop_lem_1356 D S.polynomial_rings_lt_lem_158 S.δ0 c mvpoly_poly_supp_mem_lem_114 core_arithmetic_exists_lem_718 hem hc0 hc1 norm_le_lem_26 hc3 hla hR'.1 hA' val_fld_5760
    hmi log_sum_prod_exists_lem a2

theorem ArtinGaloisNs2214 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X)
    (hF : ¬ Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X) (s : Bool)
    (hR : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
    (h2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (hA : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2) :
    absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8
      := by
  have hX : X ≠ 0 := by
    rintro rfl
    exact absurd hB.2 (by simp)
  have hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≠ 0 := by
    intro h0
    have := hB.1
    rw [h0] at this
    simp at this
  by_cases hd : X ^ 2 ≤ (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a
    (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · exact artin_galois_le_lem_2440 D S.polynomial_rings_lt_lem_158 _ X hX hpos hem hd
  by_contra hlt
  rw [not_le] at hlt hd
  have h_le_hyp_9430 : coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X := by
    have e : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap
      K F z) (i, s)) := by
      unfold IsCoreArithmeticLePred184
      rw [h2, if_neg (not_le.mpr hd)]
    rw [← e]
    exact hN
  have h_step_hyp_14068 := hR
  unfold CombinatoricsGraphNs72 at h_step_hyp_14068
  split_ifs at h_step_hyp_14068 with h1
  · exact artin_galois_prop_lem_2788 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN hA hB hpos hlt hd
      h_le_hyp_9430 h1 h_step_hyp_14068
  · exact artin_galois_prop_lem_1252 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN hA hB hpos hlt hd
      h_le_hyp_9430 h1 h_step_hyp_14068

theorem artin_galois_eq_lem_5186 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_le_lem w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  simp [norm_le_lem, Finset.sup, Fin.univ_succ, max_assoc]

theorem artin_galois_eq_lem_624 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra coeff_ne_zero_of_val_lem
  have hm : StrictMonoOn (fun g : Γ => g ^ 8) {g | 0 ≤ g} := pow_left_strictMonoOn₀ (by norm_num)
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hl | hl
  · have h_dvd_hyp_98 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w x from zero_le) (show (0:Γ) ≤ w y from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_right _ h_dvd_hyp_98, map_pow, max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have h_dvd_hyp_98 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w y from zero_le) (show (0:Γ) ≤ w x from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_left _ h_dvd_hyp_98, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem artin_galois_eq_lem_2844 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j k : Fin 4) : b k * mvpoly_poly_coeff_ne_zero_lem D b i j = b j * mvpoly_poly_coeff_ne_zero_lem D b i k - b i * mvpoly_poly_coeff_ne_zero_lem D b j k := by
  unfold mvpoly_poly_coeff_ne_zero_lem; ring

theorem artin_galois_eq_lem_8618 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hs : CoreArithmeticOneNs D b) :
    b 0 * b 1 * b 2 ^ 8 * mvpoly_poly_coeff_ne_zero_lem D b 3 2 =
      b 2 * b 3 * b 0 ^ 8 * mvpoly_poly_coeff_ne_zero_lem D b 1 0 + b 0 * b 2 * artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 3 1 := by
  have h_dvd_hyp_98 := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h_dvd_hyp_98
  have hR : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h80 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h80
    push_cast at h_dvd_hyp_98
    linear_combination h_dvd_hyp_98
  unfold mvpoly_poly_coeff_ne_zero_lem artinGaloisDef_44
  linear_combination (-(b 0 * b 1 * b 2 * b 3)) * hR + (b 0 * b 1 * b 2 * D (b 3)) * hs.eq

theorem artin_galois_eq_lem_9670 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} (core_arithmetic_exists_lem_718 : w 2 < 1) (hs : CoreArithmeticOneNs D b)
    (hR : CombinatoricsGraphNs72 D w δ b) (h_le_hyp_13234 : absDef w b ≤ w 4 * IsCoreArithmeticEqPred w b ^ 8) :
    w (b 0) = w (b 1) ∧ w (b 2) = norm_le_lem w b ∧ w (b 3) = norm_le_lem w b ∧ w (b 1) ≤ norm_le_lem w b ∧
      w (artinGaloisDef_44 b) ≤ w 4 * w (b 1) ^ 8 ∧ w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * norm_le_lem w b <
        w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hN := artin_galois_eq_lem_5186 w b
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) with hE
  set N := norm_le_lem w b with h_step_hyp_57466
  have h_ne_zero_hyp_1684 : 0 < N := by
    rw [hN]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_hyp_21354 : w 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_718.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := core_arithmetic_exists_lem_718
  have h_step_hyp_51668 : max (w (b 0)) (w (b 1)) ≤ N := by rw [hN]; exact le_max_left _ _
  have h_ne_zero_hyp_1564 : 0 < max (w (b 0)) (w (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_max_left _ _)
  have hbe : w (artinGaloisDef_44 b) ≤ w 4 * max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold absDef IsCoreArithmeticEqPred at h_le_hyp_13234
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos h_ne_zero_hyp_1684 8)] at h_le_hyp_13234
    exact h_le_hyp_13234
  have h_step_hyp_18446 : w (b 0 ^ 8 - b 1 ^ 8) < max (w (b 0)) (w (b 1)) ^ 8 :=
    lt_of_le_of_lt hbe (mul_lt_of_lt_one_left (pow_pos h_ne_zero_hyp_1564 8) h_step_hyp_21354)
  have matrix_linear_le_lem_662 := artin_galois_eq_lem_624 w h_step_hyp_18446
  rw [matrix_linear_le_lem_662, max_self] at hbe h_step_hyp_51668 h_ne_zero_hyp_1564
  have h_step_hyp_4904 : 0 < E := by
    have coeff_ne_zero_of_val_lem : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.core_arithmetic_exists_lem_1016 0 1 (by decide))
    exact lt_of_lt_of_le (zero_lt_iff.mpr coeff_ne_zero_of_val_lem)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) (Finset.mem_univ (0, 1)))
  have key : max (w (b 2)) (w (b 3)) = N ∧ w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * N < w (b 1) * E := by
    unfold CombinatoricsGraphNs72 at hR
    split_ifs at hR with hem
    · unfold IsCoreArithmeticEqPred at hem
      rw [matrix_linear_le_lem_662, max_self] at hem
      have hlt : w (b 1) < N := by
        rw [← div_lt_div_iff_of_pos_right h_ne_zero_hyp_1684, div_self h_ne_zero_hyp_1684.ne']; exact hem
      refine ⟨?_, ?_⟩
      · rw [hN, matrix_linear_le_lem_662, max_self] at *
        rcases le_total (w (b 1)) (max (w (b 2)) (w (b 3))) with h | h
        · exact (max_eq_right h).symm ▸ rfl
        · exact absurd (max_eq_left h ▸ hlt) (lt_irrefl _)
      · have h1 := hR.1
        unfold suppCoeffSumDef_2 IsCoreArithmeticEqPred tensor_liouville_eq_lem at h1
        rw [matrix_linear_le_lem_662, max_self] at h1
        have h3 := mul_lt_mul_of_pos_right h1 (pow_pos h_ne_zero_hyp_1684 3)
        have e1 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) / N ^ 2 * N ^ 3 = w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * N := by field_simp
        have e2 : w (b 1) / N * (E / N ^ 2) * N ^ 3 = w (b 1) * E := by field_simp
        rw [e1, e2] at h3
        exact h3
    · have h_le_hyp_6678 : w (b 1) = N := by
        apply le_antisymm h_step_hyp_51668
        unfold IsCoreArithmeticEqPred at hem
        rw [matrix_linear_le_lem_662, max_self, ← h_step_hyp_57466, not_lt, le_div_iff₀ h_ne_zero_hyp_1684, one_mul] at hem
        exact hem
      refine ⟨?_, ?_⟩
      · have h1 := hR.1
        unfold IsCoreArithmeticEqPred at h1
        rw [artin_galois_eq_lem_5186] at h1
        simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
        have hden : max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hb 0))
            (le_trans (le_max_left _ _) (le_max_right _ _)))
        rw [div_eq_one_iff_eq hden] at h1
        have hle : w (b 1) ≤ max (w (b 2)) (w (b 3)) := by
          rw [h1, ← matrix_linear_le_lem_662]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        rw [hN, matrix_linear_le_lem_662, max_self, max_eq_right hle]
      · have h1 := hR.2.2.1
        unfold polynomial_rings_eq_lem_2 tensor_liouville_eq_lem at h1
        rw [div_lt_div_iff_of_pos_right (pow_pos h_ne_zero_hyp_1684 2)] at h1
        have h2 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < E := lt_of_le_of_lt (le_max_left _ _) h1
        rw [h_le_hyp_6678, mul_comm N E]
        exact mul_lt_mul_of_pos_right h2 h_ne_zero_hyp_1684
  obtain ⟨hmax, matrix_linear_eq_lem_8968⟩ := key
  have h_step_hyp_1680 : artinGaloisDef_44 b = b 2 ^ 8 - b 3 ^ 8 := by unfold artinGaloisDef_44; linear_combination hs.eq
  have h_step_hyp_27724 : w (b 2 ^ 8 - b 3 ^ 8) < max (w (b 2)) (w (b 3)) ^ 8 := by
    rw [← h_step_hyp_1680, hmax]
    calc w (artinGaloisDef_44 b) ≤ w 4 * w (b 1) ^ 8 := hbe
      _ < w (b 1) ^ 8 := mul_lt_of_lt_one_left (pow_pos h_ne_zero_hyp_1564 8) h_step_hyp_21354
      _ ≤ N ^ 8 := pow_le_pow_left₀ zero_le h_step_hyp_51668 8
  have h23 := artin_galois_eq_lem_624 w h_step_hyp_27724
  rw [h23, max_self] at hmax
  exact ⟨matrix_linear_le_lem_662, h23.trans hmax, hmax, h_step_hyp_51668, hbe, matrix_linear_eq_lem_8968⟩

theorem artin_galois_prop_lem_2256 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : CoreArithmeticOneNs D b) (h_step_hyp_21354 : w 4 < 1)
    (matrix_linear_le_lem_662 : w (b 0) = w (b 1)) (h2 : w (b 2) = w (b 3)) (hMN : w (b 1) ≤ w (b 3))
    (hbe : w (artinGaloisDef_44 b) ≤ w 4 * w (b 1) ^ 8)
    (matrix_linear_eq_lem_8968 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) :
    w (mvpoly_poly_coeff_ne_zero_lem D b 3 1) = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) := by
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) with hE
  set M := w (b 1) with hM
  set N := w (b 3) with h_tot_deg_le_hyp_6
  have hb : ∀ i, 0 < w (b i) := fun i => zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne i))
  have prop_fld_1538 : 0 < M := hb 1
  have val_fld_4070 : 0 < N := hb 3
  have hle : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ E := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) (Finset.mem_univ (i, j))
  have h_step_hyp_14074 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) = w (mvpoly_poly_coeff_ne_zero_lem D b j i) := by
    intro i j; rw [show mvpoly_poly_coeff_ne_zero_lem D b i j = -mvpoly_poly_coeff_ne_zero_lem D b j i by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
  have h_step_hyp_4904 : 0 < E := lt_of_lt_of_le (zero_lt_iff.mpr
    ((Valuation.ne_zero_iff w).mpr (hs.core_arithmetic_exists_lem_1016 0 1 (by decide)))) (hle 0 1)
  by_contra coeff_ne_zero_of_val_lem
  have h31 : w (mvpoly_poly_coeff_ne_zero_lem D b 3 1) < E := lt_of_le_of_ne (hle 3 1) coeff_ne_zero_of_val_lem
  have h_le_hyp_2344 : M ^ 7 ≤ N ^ 7 := pow_le_pow_left₀ zero_le hMN 7
  have h_step_hyp_34590 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < E := by
    apply lt_of_mul_lt_mul_right (a := N) _ zero_le
    calc w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * N < M * E := matrix_linear_eq_lem_8968
      _ ≤ N * E := mul_le_mul_of_nonneg_right hMN zero_le
      _ = E * N := mul_comm _ _
  have h_step_hyp_51480 : w (mvpoly_poly_coeff_ne_zero_lem D b 3 2) < E := by
    have coreArithmeticDef_2274 := artin_galois_eq_lem_8618 D hs
    have hlhs : w (b 0 * b 1 * b 2 ^ 8 * mvpoly_poly_coeff_ne_zero_lem D b 3 2) = M * M * N ^ 8 * w (mvpoly_poly_coeff_ne_zero_lem D b 3 2) := by
      simp only [map_mul, map_pow]; rw [matrix_linear_le_lem_662, h2]
    have core_arithmetic_eq_lem_1284 : w (b 2 * b 3 * b 0 ^ 8 * mvpoly_poly_coeff_ne_zero_lem D b 1 0) < M * M * N ^ 8 * E := by
      simp only [map_mul, map_pow]; rw [matrix_linear_le_lem_662, h2, h_step_hyp_14074 1 0]
      calc N * N * M ^ 8 * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) = N * M ^ 8 * (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * N) := by field_simp
        _ < N * M ^ 8 * (M * E) := mul_lt_mul_of_pos_left matrix_linear_eq_lem_8968 (mul_pos val_fld_4070 (pow_pos   prop_fld_1538 8))
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left h_le_hyp_2344 zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have polynomial_rings_eq_lem_2624 : w (b 0 * b 2 * artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 3 1) < M * M * N ^ 8 * E := by
      simp only [map_mul]; rw [matrix_linear_le_lem_662, h2]
      calc M * N * w (artinGaloisDef_44 b) * w (mvpoly_poly_coeff_ne_zero_lem D b 3 1) ≤ M * N * w (artinGaloisDef_44 b) * E :=
            mul_le_mul_of_nonneg_left (hle 3 1) zero_le
        _ ≤ M * N * (w 4 * M ^ 8) * E :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbe zero_le) zero_le
        _ < M * N * M ^ 8 * E := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
            (mul_lt_of_lt_one_left (pow_pos prop_fld_1538 8) h_step_hyp_21354) (mul_pos prop_fld_1538 val_fld_4070)) h_step_hyp_4904
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left h_le_hyp_2344 zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have h := lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt core_arithmetic_eq_lem_1284 polynomial_rings_eq_lem_2624)
    rw [← coreArithmeticDef_2274, hlhs] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_step_hyp_51962 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < E := by rw [h_step_hyp_14074]; exact h_step_hyp_51480
  have h_step_hyp_12856 : w (mvpoly_poly_coeff_ne_zero_lem D b 3 0) < E := by
    have hc := congrArg w (artin_galois_eq_lem_2844 D b 3 0 1)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1) < M * E by
        rw [map_mul, matrix_linear_le_lem_662]; exact mul_lt_mul_of_pos_left h31 prop_fld_1538)
      (show w (b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) < M * E by
        rw [map_mul, mul_comm]; exact matrix_linear_eq_lem_8968))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_step_hyp_9318 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 1) < E := by
    have hc := congrArg w (artin_galois_eq_lem_2844 D b 2 1 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) < N * E by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left h_step_hyp_51962 val_fld_4070))
      (show w (b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) < N * E by
        rw [map_mul, h2, h_step_hyp_14074]; exact mul_lt_mul_of_pos_left h31 val_fld_4070))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_step_hyp_30516 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 0) < E := by
    have hc := congrArg w (artin_galois_eq_lem_2844 D b 2 0 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) < N * E by
        rw [map_mul, matrix_linear_le_lem_662]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left h_step_hyp_51962 val_fld_4070))
      (show w (b 2 * mvpoly_poly_coeff_ne_zero_lem D b 0 3) < N * E by
        rw [map_mul, h2, h_step_hyp_14074]; exact mul_lt_mul_of_pos_left h_step_hyp_12856 val_fld_4070))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have core_arithmetic_eq_lem_7230 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) < E := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact h_step_hyp_34590 | exact h_step_hyp_51962 | exact h_step_hyp_51480 | exact h_step_hyp_12856 | exact h_step_hyp_9318 | exact h_step_hyp_30516
      | (rw [h_step_hyp_14074]; first | exact h_step_hyp_34590 | exact h_step_hyp_12856 | exact h_step_hyp_9318 | exact h_step_hyp_30516 | exact h31)
      | (simp [mvpoly_poly_coeff_ne_zero_lem]; exact h_step_hyp_4904)
      | exact h31
  have hbot : (⊥ : Γ) < E := lt_of_le_of_lt bot_le h_step_hyp_4904
  exact lt_irrefl E ((Finset.sup_lt_iff hbot).mpr fun q _ => core_arithmetic_eq_lem_7230 q.1 q.2)

theorem artin_galois_eq_lem_10270 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ}
    (core_arithmetic_exists_lem_718 : w 2 < 1) (hs : CoreArithmeticOneNs D b) (hR : CombinatoricsGraphNs72 D w δ b) (hpos : coreArithmeticDef D w b = X ^ 2)
    (h_le_hyp_13234 : absDef w b ≤ w 4 * IsCoreArithmeticEqPred w b ^ 8) : w (card_iff_lem_12 D b) = X := by
  obtain ⟨matrix_linear_le_lem_662, h_step_hyp_18246, h_step_hyp_5782, hMN, hbe, matrix_linear_eq_lem_8968⟩ := artin_galois_eq_lem_9670 core_arithmetic_exists_lem_718 hs hR h_le_hyp_13234
  have matrix_linear_eq_lem_662 : w 4 = w 2 * w 2 := by rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have h_step_hyp_21354 : w 4 < 1 := by
    rw [matrix_linear_eq_lem_662]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_718.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := core_arithmetic_exists_lem_718
  have h_le_hyp_7792 : w (b 1) ≤ w (b 3) := by rw [h_step_hyp_5782]; exact hMN
  have h_step_hyp_50674 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) := by
    rw [h_step_hyp_5782]; exact matrix_linear_eq_lem_8968
  have hE := artin_galois_prop_lem_2256 hs h_step_hyp_21354 matrix_linear_le_lem_662 (h_step_hyp_18246.trans h_step_hyp_5782.symm) h_le_hyp_7792 hbe h_step_hyp_50674
  have h_lt_hyp_1972 := hpos
  unfold coreArithmeticDef at h_lt_hyp_1972
  rw [max_eq_right h_le_hyp_13234] at h_lt_hyp_1972
  unfold tensor_liouville_eq_lem IsCoreArithmeticEqPred absDef at h_lt_hyp_1972
  rw [← hE, matrix_linear_le_lem_662, max_self, ← h_step_hyp_5782, matrix_linear_eq_lem_662] at h_lt_hyp_1972
  have prop_fld_1538 : w (b 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have val_fld_4070 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 3)
  have matrix_linear_exists_lem_1318 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hsq : w (card_iff_lem_12 D b) ^ 2 = X ^ 2 := by
    rw [← h_lt_hyp_1972]
    unfold card_iff_lem_12 lam
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  exact (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn
    (show (0 : Γ) ≤ w (card_iff_lem_12 D b) from zero_le) (show (0 : Γ) ≤ X from zero_le) hsq

theorem artin_galois_prop_lem_3086 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X)
    (hF : ¬ Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X) (s : Bool)
    (hR : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
    (h2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2) (h_le_hyp_13234 : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8) :
    S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) = X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_exists_hyp_20 := (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 hz' hs (i, s)).1
  exact artin_galois_eq_lem_10270 core_arithmetic_exists_lem_718 h_exists_hyp_20 hR hpos h_le_hyp_13234


theorem artin_galois_iff_lem_688 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ matrixLinearDef_900 γ < matrixLinearDef_900 γ' ∨ (matrixLinearDef_900 γ = matrixLinearDef_900 γ' ∧ IsPolynomialRingsIffPred48 γ' ≤ IsPolynomialRingsIffPred48 γ) := by
  have e : γ ≤ γ' ↔ toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ) ≤ toLex (matrixLinearDef_900 γ', -IsPolynomialRingsIffPred48 γ') := by
    conv_lhs => rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem artin_galois_le_lem_896 {γ γ' : Γ} (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') : γ < γ' := by
  by_contra hn
  have hle : γ' ≤ γ := le_of_not_gt hn
  have h0 : γ ≠ 0 := fun e => h' (le_antisymm (e ▸ hle) zero_le)
  rcases (artin_galois_iff_lem_688 h' h0).mp hle with h1 | ⟨h1, -⟩ <;> linarith

theorem artin_galois_lt_lem_544 {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ') :
    matrixLinearDef_900 γ < matrixLinearDef_900 γ' := by
  have h' : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  rcases (artin_galois_iff_lem_688 h h').mp hlt.le with h1 | ⟨h1, -⟩
  · exact h1
  · exact absurd (prime_spectrum_fin_place_log_height_ne_zero_lem h h' h1 ho) (ne_of_lt hlt)

theorem artin_galois_lt_lem_308 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {γ : Γ} (ho : IsPolynomialRingsIffPred48 γ = 0) (g : F)
    (h : γ < S.polynomial_rings_lt_lem_158 g) : γ < S.w d g := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp at h
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_iff.mpr hd
  apply artin_galois_le_lem_896 hd
  rw [S.size d g]
  exact artin_galois_lt_lem_544 h0 h (by rw [ho, S.prop_fld_810])

theorem artin_galois_lt_lem_924 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F}
    (hlt : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hlt
  have hd : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hd
  apply artin_galois_le_lem_896 hd
  rw [S.size d g, S.size d h]
  exact artin_galois_lt_lem_544 ((Valuation.ne_zero_iff _).mpr hg) hlt (by rw [S.prop_fld_810, S.prop_fld_810])

theorem artin_galois_eq_lem_6448 {F : Type} [Field F] {w : Valuation F Γ} {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hl | hl
  · have h_dvd_hyp_98 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ h_dvd_hyp_98, map_pow,
      max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have h_dvd_hyp_98 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_dvd_hyp_98, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem artin_galois_eq_lem_8404 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold norm_le_lem
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ _)

theorem artin_galois_eq_lem_2176 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, combinatorics_graph_eq_lem_1312 S d]

theorem artin_galois_le_lem_2188 {a b : Γ} (c : Γ) (h : a ≤ b) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem artin_galois_eq_lem_5716 {F : Type} (c : Fin 4 → F) :
    core_arithmetic_prop_lem_170 c 0 = c 2 ∧ core_arithmetic_prop_lem_170 c 1 = c 3 ∧ core_arithmetic_prop_lem_170 c 2 = c 0 ∧ core_arithmetic_prop_lem_170 c 3 = c 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem artin_galois_lt_lem_46 {F : Type} (c : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 c) = c := by
  funext j; fin_cases j <;> rfl

theorem artin_galois_eq_lem_6670 {F : Type} (s s' : Bool) (x : Fin 4 → F) :
    fourCycleEndpoints s' x = fourCycleEndpoints s x ∨ fourCycleEndpoints s' x = core_arithmetic_prop_lem_170 (fourCycleEndpoints s x) := by
  cases s <;> cases s' <;> simp [fourCycleEndpoints, artin_galois_lt_lem_46]

theorem artin_galois_eq_lem_8388 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c := by
  rw [artin_galois_eq_lem_8404, artin_galois_eq_lem_8404]; exact max_comm _ _

theorem artin_galois_eq_lem_8746 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (k l : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D c k l) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) q.1 q.2) := by
  have h : ∀ j : Fin 4, core_arithmetic_prop_lem_170 c (j + 2) = c j := by intro j; fin_cases j <;> rfl
  have e : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) (k + 2) (l + 2) = mvpoly_poly_coeff_ne_zero_lem D c k l := by simp only [mvpoly_poly_coeff_ne_zero_lem, h]
  exact Finset.le_sup_of_le (Finset.mem_univ (k + 2, l + 2)) (le_of_eq (by rw [← e]))

theorem artin_galois_eq_lem_848 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : CoreArithmeticOneNs D b) :
    IsArtinGaloisLtPred48 D b = artinGaloisDef_664 D b + 2 * card_iff_lem_12 D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  have hD := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have artin_galois_eq_lem_6348 :
      b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3) = 0 := by
    have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_dvd_hyp_98
    linear_combination (-1 : F) * hD
  have core_arithmetic_eq_of_matrix_lem_356 : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hb.eq
  have e1 : IsArtinGaloisLtPred48 D b - artinGaloisDef_664 D b - 2 * card_iff_lem_12 D b = lam D b / (b 1 ^ 4 * b 3 ^ 4) *
      ((b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3)) +
        D (b 3) / b 3 * (b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8)) := by
    unfold IsArtinGaloisLtPred48 artinGaloisDef_664 card_iff_lem_12 artinGaloisDef_44 lam mvpoly_poly_coeff_ne_zero_lem
    field_simp
    ring
  rw [artin_galois_eq_lem_6348, core_arithmetic_eq_of_matrix_lem_356] at e1
  linear_combination e1

theorem artin_galois_eq_lem_9702 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : CoreArithmeticOneNs D b) : card_iff_lem_12 D (core_arithmetic_prop_lem_170 b) = card_iff_lem_12 D b := by
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  have hbe : artinGaloisDef_44 (core_arithmetic_prop_lem_170 b) = artinGaloisDef_44 b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * hb.eq
  have val_fld_4140 : lam D (core_arithmetic_prop_lem_170 b) = - lam D b := by
    show mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 b) 3 1 / (b 3 * b 1) = -(mvpoly_poly_coeff_ne_zero_lem D b 3 1 / (b 1 * b 3))
    simp only [mvpoly_poly_coeff_ne_zero_lem, artin_galois_eq_lem_5716]
    field_simp
    ring
  unfold card_iff_lem_12
  rw [val_fld_4140, hbe]
  show (-lam D b) ^ 2 * artinGaloisDef_44 b / (2 * b 3 ^ 4 * b 1 ^ 4) =
    lam D b ^ 2 * artinGaloisDef_44 b / (2 * b 1 ^ 4 * b 3 ^ 4)
  ring

theorem artin_galois_eq_lem_2676 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : CoreArithmeticOneNs D b) : artinGaloisDef_664 D (core_arithmetic_prop_lem_170 b) = -IsArtinGaloisLtPred48 D b := by
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  unfold artinGaloisDef_664 IsArtinGaloisLtPred48 lam
  simp only [mvpoly_poly_coeff_ne_zero_lem, artin_galois_eq_lem_5716]
  field_simp
  ring

theorem artin_galois_eq_lem_4956 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : CoreArithmeticOneNs D b) : IsArtinGaloisLtPred48 D (core_arithmetic_prop_lem_170 b) = -artinGaloisDef_664 D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  unfold artinGaloisDef_664 IsArtinGaloisLtPred48 lam
  simp only [mvpoly_poly_coeff_ne_zero_lem, artin_galois_eq_lem_5716]
  field_simp
  ring

theorem artin_galois_le_lem_1982 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb1 : b 1 ≠ 0)
    (matrix_linear_le_lem_662 : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hR : CombinatoricsGraphNs72 D w δ b) :
    w (b 1) ≤ w (b 3) := by
  by_contra hlt
  push_neg at hlt
  have hP : w (b 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb1
  have hN : norm_le_lem w b = w (b 1) := by
    rw [artin_galois_eq_lem_8404, matrix_linear_le_lem_662, h23, max_self, max_self, max_eq_left hlt.le]
  have hem : IsCoreArithmeticEqPred w b = 1 := by rw [IsCoreArithmeticEqPred, matrix_linear_le_lem_662, max_self, hN, div_self hP]
  unfold CombinatoricsGraphNs72 at hR
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)] at hR
  have he := hR.1
  rw [IsCoreArithmeticEqPred, artin_galois_eq_lem_8388, hN, div_eq_one_iff_eq hP] at he
  have matrix_linear_eq_zero_lem_1192 : max (w (b 2)) (w (b 3)) = w (b 1) := he
  rw [h23, max_self] at matrix_linear_eq_zero_lem_1192
  exact absurd matrix_linear_eq_zero_lem_1192 (ne_of_lt hlt)

theorem artin_galois_prop_lem_66 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ) (g : F)
    (hb : CoreArithmeticOneNs D b) (hX : X ≠ 0)
    (matrix_linear_le_lem_662 : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hPQ : w (b 1) ≤ w (b 3))
    (h_le_hyp_13234 : w (artinGaloisDef_44 b) < w (4 * b 1 ^ 8))
    (hg : w g ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
    (hG : X ^ 2 < w ((2 * (b 1 / b 3 * (g / b 3 ^ 2)) ^ 2) ^ 2))
    (hx : IsCoreArithmeticLtPred20 D w δ b ≤ X ^ 2) (hN : IsCoreArithmeticLePred184 D w δ b ≤ w 2 * X) :
    w (card_iff_lem_12 D b) ≤ X ∧ w (artinGaloisDef_664 D b) ≤ w 2 * X ∧ w (IsArtinGaloisLtPred48 D b) ≤ w 2 * X ∧
      (w (b 1) < w (b 3) → w (artinGaloisDef_664 D b) < w 2 * X) := by
  have polynomial_rings_eq_lem_496 := hb.ne 0
  have hb1 := hb.ne 1
  have h_mem_hyp_4052 := hb.ne 3
  have hQ : w (b 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_mem_hyp_4052
  have h_ne_zero_hyp_740 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN' : norm_le_lem w b = w (b 3) := by
    rw [artin_galois_eq_lem_8404, matrix_linear_le_lem_662, h23, max_self, max_self, max_eq_right hPQ]
  have hem : IsCoreArithmeticEqPred w b = w (b 1 / b 3) := by
    rw [IsCoreArithmeticEqPred, matrix_linear_le_lem_662, max_self, hN', map_div₀]
  have hep : tensor_liouville_eq_lem D w b = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) /
      w (b 3) ^ 2 := by rw [tensor_liouville_eq_lem, hN']
  have h_step_hyp_31328 : ∀ x : F, w x ≤ (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) →
      w (x / b 3 ^ 2) ≤ tensor_liouville_eq_lem D w b := by
    intro x hx'
    rw [hep, map_div₀, map_pow]
    exact artin_galois_le_lem_2188 _ hx'
  have h_step_hyp_61830 : w (mvpoly_poly_coeff_ne_zero_lem D b 3 1 / b 3 ^ 2) ≤ tensor_liouville_eq_lem D w b :=
    h_step_hyp_31328 _ (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (3, 1)))
  have hnb : absDef w b = w (artinGaloisDef_44 b / b 3 ^ 8) := by rw [absDef, hN', map_div₀, map_pow]
  have h_step_hyp_57720 : w 4 * IsCoreArithmeticEqPred w b ^ 8 = w (4 * (b 1 / b 3) ^ 8) := by rw [hem, map_mul, map_pow]
  have h4 : (4 : F) ≠ 0 := by norm_num
  have hr : w (artinGaloisDef_44 b / (4 * b 1 ^ 8)) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le h_le_hyp_13234)).mpr h_le_hyp_13234
  have h_lt_hyp_1688 : absDef w b < w 4 * IsCoreArithmeticEqPred w b ^ 8 := by
    have e : artinGaloisDef_44 b / b 3 ^ 8 = 4 * (b 1 / b 3) ^ 8 * (artinGaloisDef_44 b / (4 * b 1 ^ 8)) := by
      field_simp
    rw [hnb, h_step_hyp_57720, e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ?_) hr
    exact (Valuation.ne_zero_iff _).mpr (by simp [hb1, h_mem_hyp_4052, h4])
  have h_step_hyp_30634 : w (card_iff_lem_12 D b) ^ 2 ≤ coreArithmeticDef D w b := by
    rw [coreArithmeticDef, max_eq_right h_lt_hyp_1688.le]
    have coreArithmeticDef_222 : card_iff_lem_12 D b ^ 2 = (mvpoly_poly_coeff_ne_zero_lem D b 3 1 / b 3 ^ 2) ^ 4 * (artinGaloisDef_44 b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8)) := by
      unfold card_iff_lem_12 lam
      field_simp
      ring
    have h_step_hyp_40694 : w ((mvpoly_poly_coeff_ne_zero_lem D b 3 1 / b 3 ^ 2) ^ 4 * (artinGaloisDef_44 b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8))) = w (mvpoly_poly_coeff_ne_zero_lem D b 3 1 / b 3 ^ 2) ^ 4 * absDef w b ^ 2 /
        (IsCoreArithmeticEqPred w b ^ 4 * (w 4 * IsCoreArithmeticEqPred w b ^ 8)) := by
      rw [hnb, hem]
      simp only [map_mul, map_div₀, map_pow]
    rw [← map_pow, coreArithmeticDef_222, h_step_hyp_40694]
    exact artin_galois_le_lem_2188 _ (mul_le_mul_left (pow_le_pow_left' h_step_hyp_61830 4) _)
  have h_norm_lt_hyp_2 : coreArithmeticDef D w b ≤ IsCoreArithmeticLtPred20 D w δ b := le_max_of_le_left (le_max_right _ _)
  have deriv_sum_eq_of_diff_lem_2 : w (card_iff_lem_12 D b) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ((h_step_hyp_30634.trans h_norm_lt_hyp_2).trans hx)
  have h_step_hyp_47926 : IsCoreArithmeticLtPred20 D w δ b ≤ (w 2 * (IsCoreArithmeticEqPred w b * tensor_liouville_eq_lem D w b) ^ 2) ^ 2 := by
    refine hx.trans (hG.le.trans ?_)
    rw [map_pow, map_mul, map_pow, map_mul, ← hem]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
      (mul_le_mul_right (h_step_hyp_31328 g hg) _) 2) _) 2
  have coeff_ne_zero_of_val_lem : polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b ≤ w 2 * X := by
    have e : IsCoreArithmeticLePred184 D w δ b = polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b := by rw [IsCoreArithmeticLePred184, if_pos h_step_hyp_47926]
    exact e ▸ hN
  have h_step_hyp_8436 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1 / b 3 ^ 2) ≤ polynomial_rings_eq_lem_2 D w b := by
    rw [polynomial_rings_eq_lem_2, hN', map_div₀, map_pow]
    exact artin_galois_le_lem_2188 _ (le_max_left _ _)
  have eT : artinGaloisDef_664 D b = mvpoly_poly_coeff_ne_zero_lem D b 0 1 / b 3 ^ 2 * (mvpoly_poly_coeff_ne_zero_lem D b 3 1 / b 3 ^ 2) * (b 0 / b 1) ^ 7 *
      (b 1 / b 3) * (-1) := by
    unfold artinGaloisDef_664 lam mvpoly_poly_coeff_ne_zero_lem
    field_simp
    ring
  have hT : w (artinGaloisDef_664 D b) ≤ w 2 * X * w (b 1 / b 3) := by
    have hb01 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, matrix_linear_le_lem_662, div_self ((Valuation.ne_zero_iff _).mpr hb1)]
    rw [eT, Valuation.map_mul, Valuation.map_neg, map_one, mul_one, Valuation.map_mul,
      Valuation.map_mul, map_pow, hb01, one_pow, mul_one, Valuation.map_mul]
    exact mul_le_mul_left ((mul_le_mul' h_step_hyp_8436 h_step_hyp_61830).trans coeff_ne_zero_of_val_lem) _
  have polynomial_rings_eq_lem_774 : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hQ)).mpr hPQ
  have h_lt_hyp_736 : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero h_ne_zero_hyp_740 hX)
  have h12 : w (artinGaloisDef_664 D b) ≤ w 2 * X := hT.trans (mul_le_of_le_one_right' polynomial_rings_eq_lem_774)
  refine ⟨deriv_sum_eq_of_diff_lem_2, h12, ?_, fun hlt => hT.trans_lt (mul_lt_of_lt_one_right h_lt_hyp_736 ?_)⟩
  · rw [artin_galois_eq_lem_848 D b hb]
    refine (Valuation.map_add _ _ _).trans (max_le h12 ?_)
    rw [map_mul]
    exact mul_le_mul_right deriv_sum_eq_of_diff_lem_2 _
  · rw [map_div₀]; exact (div_lt_one₀ (zero_lt_iff.mpr hQ)).mpr hlt

theorem artin_galois_prop_lem_112 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X)
    (hF : ¬ Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X) (s : Bool)
    (hR : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
    (h2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (hA : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2) (h_le_hyp_13234 : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) = X)
    (hlt : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (card_iff_lem_12 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (artinGaloisDef_664 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ S.polynomial_rings_lt_lem_158 2 * X ∧
      S.w d (IsArtinGaloisLtPred48 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ S.polynomial_rings_lt_lem_158 2 * X ∧
      (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < 1 → S.w d (artinGaloisDef_664 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < S.polynomial_rings_lt_lem_158 2 * X) ∧
      (IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (IsArtinGaloisLtPred48 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < S.polynomial_rings_lt_lem_158 2 * X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set ζ := algebraMap K F z with hζ
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  set c := complex_analytic_eq_lem_4 a ζ (i, s) with hc
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  have mvpoly_poly_supp_mem_lem_114 : CoreArithmeticOneNs D c := (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a ζ h_le_hyp_11598 S.matrix_linear_eq_lem_1908 hz' hs (i, s)).1
  have hc0 := mvpoly_poly_supp_mem_lem_114.ne 0
  have hc1 := mvpoly_poly_supp_mem_lem_114.ne 1
  have hc3 := mvpoly_poly_supp_mem_lem_114.ne 3
  have hX : X ≠ 0 := ht.1.1
  have hbe : c 2 ^ 8 - c 3 ^ 8 = artinGaloisDef_44 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * mvpoly_poly_supp_mem_lem_114.eq
  have h4 : ∀ w : Valuation F Γ, w 2 < 1 → w 4 ≤ 1 := by
    intro w hw
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  have h_ne_zero_hyp_894 := artin_galois_eq_lem_8404 S.polynomial_rings_lt_lem_158 c
  have h_ne_zero_hyp_106 : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158).mpr hc0)) ?_)
    rw [h_ne_zero_hyp_894]; exact le_max_of_le_left (le_max_left _ _)
  have hlt' : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) < S.polynomial_rings_lt_lem_158 4 * max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) ^ 8 := by
    have h := hlt
    unfold absDef IsCoreArithmeticEqPred at h
    rwa [div_pow, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 8 h_ne_zero_hyp_106))] at h
  have h_eq_hyp_6922 : S.polynomial_rings_lt_lem_158 (c 0) = S.polynomial_rings_lt_lem_158 (c 1) :=
    artin_galois_eq_lem_6448 (lt_of_lt_of_le hlt' (mul_le_of_le_one_left' (h4 _ h_le_hyp_11598)))
  have prop_fld_1538 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) = S.polynomial_rings_lt_lem_158 (c 1) := by rw [h_eq_hyp_6922, max_self]
  have h_step_hyp_17922 : max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    have hR' := hR
    unfold CombinatoricsGraphNs72 at hR'
    split_ifs at hR' with hem
    · unfold IsCoreArithmeticEqPred at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr h_ne_zero_hyp_106)] at hem
      rw [h_ne_zero_hyp_894] at hem ⊢
      rcases le_total (max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1))) (max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hem; exact absurd hem (lt_irrefl _)
    · have he := hR'.1
      rw [IsCoreArithmeticEqPred, artin_galois_eq_lem_8388, div_eq_one_iff_eq h_ne_zero_hyp_106] at he
      exact he
  have h_sum_mem_hyp_66 : S.polynomial_rings_lt_lem_158 (c 2) = S.polynomial_rings_lt_lem_158 (c 3) := by
    apply artin_galois_eq_lem_6448
    rw [hbe, h_step_hyp_17922]
    refine lt_of_lt_of_le hlt' ((mul_le_of_le_one_left' (h4 _ h_le_hyp_11598)).trans
      (pow_le_pow_left' ?_ 8))
    rw [h_ne_zero_hyp_894]; exact le_max_left _ _
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 c = S.polynomial_rings_lt_lem_158 (c 3) := by rw [← h_step_hyp_17922, h_sum_mem_hyp_66, max_self]
  have h13 : S.polynomial_rings_lt_lem_158 (c 1) ≤ S.polynomial_rings_lt_lem_158 (c 3) := by
    rw [← val_fld_4070, h_ne_zero_hyp_894]; exact le_max_of_le_left (le_max_right _ _)
  have core_arithmetic_eq_lem_3242 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) < S.polynomial_rings_lt_lem_158 (4 * c 1 ^ 8) := by rw [map_mul, map_pow, ← prop_fld_1538]; exact hlt'
  have h_poly_hyp_102 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) < S.polynomial_rings_lt_lem_158 (4 * c 3 ^ 8) := lt_of_lt_of_le core_arithmetic_eq_lem_3242 (by
    rw [map_mul, map_pow, map_mul, map_pow]; exact mul_le_mul_right (pow_le_pow_left' h13 8) _)
  obtain ⟨q0, -, polynomial_rings_eq_lem_1442⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
  have hg0 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q0.1 q0.2) ≠ 0 := by
    rw [← polynomial_rings_eq_lem_1442]
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158).mpr
      (mvpoly_poly_supp_mem_lem_114.core_arithmetic_exists_lem_1016 0 1 (by decide)))) ?_)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hgne : mvpoly_poly_coeff_ne_zero_lem D c q0.1 q0.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hg0
  have h_eq_hyp_1560 : X ^ 2 < S.polynomial_rings_lt_lem_158 ((2 * (c 1 / c 3 * (mvpoly_poly_coeff_ne_zero_lem D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2) := by
    have h_ne_zero_hyp_598 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = S.polynomial_rings_lt_lem_158 (c 1 / c 3) := by rw [IsCoreArithmeticEqPred, prop_fld_1538, val_fld_4070, map_div₀]
    have h_lt_hyp_838 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c = S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q0.1 q0.2 / c 3 ^ 2) := by
      rw [tensor_liouville_eq_lem, polynomial_rings_eq_lem_1442, val_fld_4070, map_div₀, map_pow]
    have h_ne_zero_hyp_1982 : absDef S.polynomial_rings_lt_lem_158 c = S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c / c 3 ^ 8) := by rw [absDef, val_fld_4070, map_div₀, map_pow]
    rw [← hpos, coreArithmeticDef, max_eq_right hlt.le, h_ne_zero_hyp_598, h_lt_hyp_838, h_ne_zero_hyp_1982]
    have e : (mvpoly_poly_coeff_ne_zero_lem D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (artinGaloisDef_44 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8)) =
        (2 * (c 1 / c 3 * (mvpoly_poly_coeff_ne_zero_lem D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (artinGaloisDef_44 c / (4 * c 1 ^ 8)) ^ 2 := by
      field_simp
      ring
    have e' : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c / c 3 ^ 8) ^ 2 /
        (S.polynomial_rings_lt_lem_158 (c 1 / c 3) ^ 4 * (S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 (c 1 / c 3) ^ 8)) =
        S.polynomial_rings_lt_lem_158 ((mvpoly_poly_coeff_ne_zero_lem D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (artinGaloisDef_44 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8))) := by
      simp only [map_mul, map_div₀, map_pow]
    rw [e', e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
      (by simp [hc1, hc3, hgne]))) ?_
    rw [map_pow]
    refine pow_lt_one₀ zero_le ?_ two_ne_zero
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le core_arithmetic_eq_lem_3242)).mpr core_arithmetic_eq_lem_3242
  have h_le_hyp_4610 : X ^ 2 < S.polynomial_rings_lt_lem_158 ((2 * (c 3 / c 1 * (mvpoly_poly_coeff_ne_zero_lem D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2) := by
    refine lt_of_lt_of_le h_eq_hyp_1560 ?_
    have e : (2 * (c 3 / c 1 * (mvpoly_poly_coeff_ne_zero_lem D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2 =
        (2 * (c 1 / c 3 * (mvpoly_poly_coeff_ne_zero_lem D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (c 3 / c 1) ^ 16 := by
      field_simp
    rw [e, map_mul]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow]
    refine one_le_pow₀ ?_
    rw [map_div₀]
    exact (one_le_div₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc1))).mpr h13
  have h_le_hyp_14208 : IsPolynomialRingsIffPred48 (X ^ 2) = 0 := by rw [← hS0, ← map_pow]; exact S.prop_fld_810 _
  intro d
  have core_arithmetic_exists_lem_718 := artin_galois_eq_lem_2176 S d
  have h_step_hyp_43548 : S.w d 2 < 1 := core_arithmetic_exists_lem_718 ▸ h_le_hyp_11598
  have h_le_hyp_13298 := artin_galois_lt_lem_924 S d core_arithmetic_eq_lem_3242
  have h_le_hyp_5160 := artin_galois_lt_lem_924 S d h_poly_hyp_102
  have core_arithmetic_eq_zero_lem_560 : S.w d (c 0) = S.w d (c 1) := by
    apply artin_galois_eq_lem_6448
    refine lt_of_lt_of_le h_le_hyp_13298 ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ h_step_hyp_43548)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have h_step_hyp_56090 : S.w d (c 2) = S.w d (c 3) := by
    apply artin_galois_eq_lem_6448
    rw [hbe]
    refine lt_of_lt_of_le h_le_hyp_5160 ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ h_step_hyp_43548)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have h_step_hyp_23284 : norm_le_lem (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
    rw [artin_galois_eq_lem_8404, core_arithmetic_eq_zero_lem_560, h_step_hyp_56090, max_self, max_self]
  obtain ⟨s', hR'⟩ := ((h_eq_hyp_8192 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have hch := artin_galois_eq_lem_4748 h_card_hyp_78 S a ζ hz' hs d (i, s')
  have h_step_hyp_35390 := hch.1
  obtain ⟨hx', hN', -⟩ := hch.2 hR'
  have hxd : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ (i, s')) ≤ X ^ 2 := hx' ▸ ht.1.2.2.2 d
  have h_tot_deg_le_hyp_6 : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ (i, s')) ≤ S.w d 2 * X := hN' ▸ ht.2.2.2 d
  have hP : S.w d (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have hQ : S.w d (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc3
  rcases artin_galois_eq_lem_6670 s s' (lin_indep_exists_lem ζ i a) with hs' | hs'
  ·
    have hcc : complex_analytic_eq_lem_4 a ζ (i, s') = c := hs'
    rw [hcc] at hR' hxd h_tot_deg_le_hyp_6
    have hPQ := artin_galois_le_lem_1982 D (S.w d) (S.δ d) c hc1 core_arithmetic_eq_zero_lem_560 h_step_hyp_56090 hR'
    obtain ⟨h1, h2, h3, h_eq_hyp_1048⟩ := artin_galois_prop_lem_66 D (S.w d) (S.δ d) c X (mvpoly_poly_coeff_ne_zero_lem D c q0.1 q0.2) mvpoly_poly_supp_mem_lem_114
      hX core_arithmetic_eq_zero_lem_560 h_step_hyp_56090 hPQ h_le_hyp_13298 (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
        (Finset.mem_univ q0)) (artin_galois_lt_lem_308 S d h_le_hyp_14208 _ h_eq_hyp_1560) hxd h_tot_deg_le_hyp_6
    rw [core_arithmetic_exists_lem_718] at h2 h3 h_eq_hyp_1048
    refine ⟨h1, h2, h3, fun hem => h_eq_hyp_1048 ?_, fun hem => ?_⟩
    · by_contra hn
      have hle : S.w d (c 3) ≤ S.w d (c 1) := le_of_not_gt hn
      rw [IsCoreArithmeticEqPred, core_arithmetic_eq_zero_lem_560, max_self, h_step_hyp_23284, max_eq_left hle, div_self hP] at hem
      exact lt_irrefl _ hem
    · rw [IsCoreArithmeticEqPred, artin_galois_eq_lem_8388, h_step_hyp_23284, max_eq_right hPQ] at hem
      have h_step_hyp_8160 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [h_step_hyp_56090, max_self, div_self hQ] at h_step_hyp_8160
      exact absurd h_step_hyp_8160 (lt_irrefl _)
  ·
    have hcc : complex_analytic_eq_lem_4 a ζ (i, s') = core_arithmetic_prop_lem_170 c := hs'
    rw [hcc] at hR' hxd h_tot_deg_le_hyp_6 h_step_hyp_35390
    have hPQ := artin_galois_le_lem_1982 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 c) hc3 h_step_hyp_56090 core_arithmetic_eq_zero_lem_560 hR'
    have hPQ' : S.w d (c 3) ≤ S.w d (c 1) := hPQ
    have hbx : artinGaloisDef_44 (core_arithmetic_prop_lem_170 c) = artinGaloisDef_44 c := by rw [← hbe]; rfl
    obtain ⟨h1, h2, h3, h_eq_hyp_1048⟩ := artin_galois_prop_lem_66 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 c) X
      (mvpoly_poly_coeff_ne_zero_lem D c q0.1 q0.2) h_step_hyp_35390 hX h_step_hyp_56090 core_arithmetic_eq_zero_lem_560 hPQ (by rw [hbx]; exact h_le_hyp_5160)
      (artin_galois_eq_lem_8746 D (S.w d) c q0.1 q0.2)
      (artin_galois_lt_lem_308 S d h_le_hyp_14208 _ h_le_hyp_4610) hxd h_tot_deg_le_hyp_6
    rw [core_arithmetic_exists_lem_718, artin_galois_eq_lem_2676 D c mvpoly_poly_supp_mem_lem_114, Valuation.map_neg] at h2 h_eq_hyp_1048
    rw [core_arithmetic_exists_lem_718, artin_galois_eq_lem_4956 D c mvpoly_poly_supp_mem_lem_114, Valuation.map_neg] at h3
    rw [artin_galois_eq_lem_9702 D c mvpoly_poly_supp_mem_lem_114] at h1
    refine ⟨h1, h3, h2, fun hem => ?_, fun hem => h_eq_hyp_1048 ?_⟩
    · rw [IsCoreArithmeticEqPred, core_arithmetic_eq_zero_lem_560, max_self, h_step_hyp_23284, max_eq_left hPQ', div_self hP] at hem
      exact absurd hem (lt_irrefl _)
    · by_contra hn
      have hle : S.w d (c 1) ≤ S.w d (c 3) := le_of_not_gt hn
      rw [IsCoreArithmeticEqPred, artin_galois_eq_lem_8388, h_step_hyp_23284, max_eq_right hle] at hem
      have h_step_hyp_8160 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [h_step_hyp_56090, max_self, div_self hQ] at h_step_hyp_8160
      exact lt_irrefl _ h_step_hyp_8160

theorem artin_galois_eq_lem_8080 {F : Type} [Field F] {x y : F} (hx : x ≠ 0) :
    x ^ 8 * (y / x) = x ^ 7 * y := by
  field_simp

theorem artin_galois_eq_lem_8098 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j : Fin 4) (hi : c i ≠ 0) (hj : c j ≠ 0) :
    mvpoly_poly_coeff_ne_zero_lem D c i j / (c i * c j) = D (c j) / c j - D (c i) / c i := by
  unfold mvpoly_poly_coeff_ne_zero_lem
  field_simp

theorem artin_galois_eq_lem_4352 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F)
    (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 8 * (mvpoly_poly_coeff_ne_zero_lem D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (mvpoly_poly_coeff_ne_zero_lem D c 1 0 / (c 1 * c 0)) =
      mvpoly_poly_coeff_ne_zero_lem D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8) := by
  have h_dvd_hyp_98 := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h_dvd_hyp_98
  have hD : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    rw [artin_galois_eq_lem_8080 (coeff_ne_zero_of_val_lem 0), artin_galois_eq_lem_8080 (coeff_ne_zero_of_val_lem 1), artin_galois_eq_lem_8080 (coeff_ne_zero_of_val_lem 2),
      artin_galois_eq_lem_8080 (coeff_ne_zero_of_val_lem 3)]
    have h_eq_hyp_8048 : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1)
        - c 2 ^ 7 * D (c 2)) = 0 := by
      norm_num at h_dvd_hyp_98
      linear_combination h_dvd_hyp_98
    rcases mul_eq_zero.mp h_eq_hyp_8048 with h | h
    · exact absurd h (by norm_num)
    · linear_combination h
  rw [artin_galois_eq_lem_8098 D c 3 2 (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 2), artin_galois_eq_lem_8098 D c 1 0 (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 0),
    artin_galois_eq_lem_8098 D c 3 1 (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 1)]
  linear_combination (-1 : F) * hD + (D (c 3) / c 3) * heq

theorem artin_galois_eq_lem_392 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    IsArtinGaloisLtPred48 D c - artinGaloisDef_664 D c = 2 * card_iff_lem_12 D c := by
  have hk := artin_galois_eq_lem_4352 D c coeff_ne_zero_of_val_lem heq
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  calc IsArtinGaloisLtPred48 D c - artinGaloisDef_664 D c = lam D c / (c 1 ^ 4 * c 3 ^ 4) *
        (c 2 ^ 8 * (mvpoly_poly_coeff_ne_zero_lem D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (mvpoly_poly_coeff_ne_zero_lem D c 1 0 / (c 1 * c 0))) := by
        unfold IsArtinGaloisLtPred48 artinGaloisDef_664
        field_simp
    _ = lam D c / (c 1 ^ 4 * c 3 ^ 4) * (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8)) := by
        rw [hk]
    _ = 2 * card_iff_lem_12 D c := by
        unfold card_iff_lem_12 artinGaloisDef_44 lam
        field_simp

theorem artin_galois_le_lem_922 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (X : Γ)
    (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h12 : S.w d (artinGaloisDef_664 D c) ≤ S.polynomial_rings_lt_lem_158 2 * X) (complex_analytic_lt_lem_12 : S.w d (IsArtinGaloisLtPred48 D c) ≤ S.polynomial_rings_lt_lem_158 2 * X) :
    S.w d (card_iff_lem_12 D c) ≤ X := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have core_arithmetic_exists_lem_718 : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
    by_cases h2 : (2 : F) = 0
    · exact absurd h2 two_ne_zero
    have hK : (2 : K) ≠ 0 := by
      intro h
      apply h2
      rw [e, h, map_zero]
    have h0 : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr hK
    rw [e]
    exact prime_spectrum_fin_place_log_height_ne_zero_lem (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d 2, S.prop_fld_810])
  have hz : S.w d 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have hm : S.w d 2 * S.w d (card_iff_lem_12 D c) ≤ S.w d 2 * X := by
    rw [← map_mul, ← artin_galois_eq_lem_392 D c coeff_ne_zero_of_val_lem heq, core_arithmetic_exists_lem_718]
    exact le_trans (Valuation.map_sub _ _ _) (max_le complex_analytic_lt_lem_12 h12)
  calc S.w d (card_iff_lem_12 D c) = (S.w d 2)⁻¹ * (S.w d 2 * S.w d (card_iff_lem_12 D c)) := by
        rw [inv_mul_cancel_left₀ hz]
    _ ≤ (S.w d 2)⁻¹ * (S.w d 2 * X) := by gcongr
    _ = X := inv_mul_cancel_left₀ hz _

theorem artin_galois_eq_lem_6900 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) :
    artinGaloisDef_664 D (core_arithmetic_prop_lem_170 c) = - IsArtinGaloisLtPred48 D c := by
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  simp only [artinGaloisDef_664, IsArtinGaloisLtPred48, lam, mvpoly_poly_coeff_ne_zero_lem, core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem artin_galois_eq_lem_4094 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) :
    IsArtinGaloisLtPred48 D (core_arithmetic_prop_lem_170 c) = - artinGaloisDef_664 D c := by
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  simp only [artinGaloisDef_664, IsArtinGaloisLtPred48, lam, mvpoly_poly_coeff_ne_zero_lem, core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem artin_galois_eq_lem_3506 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    card_iff_lem_12 D (core_arithmetic_prop_lem_170 c) = card_iff_lem_12 D c := by
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -heq
  simp only [card_iff_lem_12, artinGaloisDef_44, lam, mvpoly_poly_coeff_ne_zero_lem, core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [hb]
  field_simp
  ring

def artinGaloisDef_1514 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem mono_eq_lem_110 : Monotone artinGaloisDef_1514 := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem artin_galois_eq_lem_1466 {γ : Γ} (h : γ ≠ 0) :
    artinGaloisDef_1514 γ =
      ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [coeff_eq_lem_156 h]
  unfold artinGaloisDef_1514
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem artin_galois_eq_zero_lem_448 {γ : Γ} (h : IsPolynomialRingsIffPred48 γ = 0) : artinGaloisDef_1514 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [artin_galois_eq_lem_1466 h0]
  conv_rhs => rw [coeff_eq_lem_156 h0, h, neg_zero]

theorem artin_galois_eq_lem_3766 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) :
    artinGaloisDef_1514 (S.w d g) = S.polynomial_rings_lt_lem_158 g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [artin_galois_eq_lem_1466 h1, S.size d g]
  conv_rhs => rw [coeff_eq_lem_156 h0, S.prop_fld_810 g, neg_zero]

theorem artin_galois_eq_lem_5804 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    artinGaloisDef_1514 (norm_le_lem (S.w d) b) = norm_le_lem S.polynomial_rings_lt_lem_158 b := by
  unfold norm_le_lem
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ mono_eq_lem_110 (map_zero _)]
  simp only [Function.comp_def, artin_galois_eq_lem_3766]

theorem artin_galois_eq_lem_4884 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    artinGaloisDef_1514 (IsCoreArithmeticEqPred (S.w d) b) = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b := by
  unfold IsCoreArithmeticEqPred
  rw [map_div₀, mono_eq_lem_110.map_max, artin_galois_eq_lem_3766, artin_galois_eq_lem_3766,
    artin_galois_eq_lem_5804]

theorem artin_galois_lt_lem_754 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) {Y : Γ} (hY : IsPolynomialRingsIffPred48 Y = 0)
    (h : S.polynomial_rings_lt_lem_158 g < Y) : S.w d g < Y := by
  by_contra hc
  have h1 := mono_eq_lem_110 (not_lt.mp hc)
  rw [artin_galois_eq_zero_lem_448 hY, artin_galois_eq_lem_3766] at h1
  exact absurd h (not_lt.mpr h1)

theorem artin_galois_eq_lem_9376 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, combinatorics_graph_eq_lem_1312 S d]

theorem artin_galois_prop_lem_2120 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 (S.δ d) := by
  have hp := fun x => artin_galois_eq_lem_3766 S d x
  obtain ⟨matrix_linear_le_lem_250, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := mono_eq_lem_110 (matrix_linear_le_lem_250 g h)
    rwa [map_mul, mono_eq_lem_110.map_max, hp, hp, hp, hp] at this
  · have := mono_eq_lem_110 (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := mono_eq_lem_110 hpr
    rwa [map_mul, hp, hp] at this

theorem artin_galois_lt_lem_134 {F : Type} (b : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 b) = b := by
  funext j
  fin_cases j <;> rfl

theorem artin_galois_eq_lem_1212 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    complex_analytic_eq_lem_4 a ζ (i, !s) = core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ (i, s)) := by
  cases s <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, artin_galois_lt_lem_134]

theorem artin_galois_eq_lem_6970 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 b) = norm_le_lem w b := by
  unfold norm_le_lem
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (core_arithmetic_prop_lem_170 b i)) (Finset.mem_univ 1)

theorem artin_galois_eq_lem_520 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F)
    (h : IsCoreArithmeticEqPred (S.w d) b = 1) : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 b = 1 := by
  rw [← artin_galois_eq_lem_4884 S d, h, map_one]

theorem artin_galois_eq_lem_4316 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    mvpolyPolyMvpolyDef D (core_arithmetic_prop_lem_170 c) (δ ∘ core_arithmetic_prop_lem_170 c) 0 = mvpolyPolyMvpolyDef D c (δ ∘ c) 2 := by
  unfold mvpolyPolyMvpolyDef
  simp [Matrix.det_fin_three, core_arithmetic_prop_lem_170, Fin.succAbove]
  ring

def artinGaloisDef_438 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) : F :=
  2 * (c 1 / c 3) ^ 4 * lam D c ^ 2

def artinGaloisDef_668 {F : Type} [Field F] (c : Fin 4 → F) : F := ((c 0 / c 1) ^ 4 - 1) / 2

def artinGaloisDef_228 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  2 * symbol D δ (c 0 / c 1) (c 1 / c 3) / lam D c

def artinGaloisDef_1428 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  c 2 * coreArithmeticDef_394 D δ (core_arithmetic_prop_lem_170 c) / 2 - artinGaloisDef_438 D c * artinGaloisDef_228 D δ c ^ 2 - artinGaloisDef_664 D c / 2

def IsArtinGaloisPropPred148 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (X : Γ) : Prop :=
  CoreArithmeticOneNs D c ∧ X ≠ 0 ∧ IsPolynomialRingsIffPred48 X = 0 ∧ CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 c ∧ S.polynomial_rings_lt_lem_158 (c 0) = S.polynomial_rings_lt_lem_158 (c 1) ∧
    S.polynomial_rings_lt_lem_158 (c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c ∧ S.polynomial_rings_lt_lem_158 (c 3) = norm_le_lem S.polynomial_rings_lt_lem_158 c ∧ absDef S.polynomial_rings_lt_lem_158 c = S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8 ∧
    X = S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 ∧ S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D c) = X ∧
    polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≤ S.polynomial_rings_lt_lem_158 2 * X ∧ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 c) < X

namespace ArtinGaloisNs1790

theorem artin_galois_eq_lem_4200 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hmax : max (w (c 2)) (w (c 3)) = norm_le_lem w c) (hlt : w (c 2 ^ 8 - c 3 ^ 8) < norm_le_lem w c ^ 8) :
    w (c 2) = norm_le_lem w c ∧ w (c 3) = norm_le_lem w c := by
  have h2 : w (c 2) ≤ norm_le_lem w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ norm_le_lem w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  rcases lt_or_eq_of_le h2 with sqrtNormIntegralDef | e2
  · exfalso
    have matrix_linear_eq_lem_9940 : w (c 3) = norm_le_lem w c := by
      rcases max_choice (w (c 2)) (w (c 3)) with h | h <;> rw [h] at hmax
      · exact absurd hmax (ne_of_lt sqrtNormIntegralDef)
      · exact hmax
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, matrix_linear_eq_lem_9940]
      exact pow_lt_pow_left₀ sqrtNormIntegralDef zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hl, map_pow, matrix_linear_eq_lem_9940] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨e2, ?_⟩
    rcases lt_or_eq_of_le h3 with core_arithmetic_le_lem_1308 | matrix_linear_eq_lem_9940
    · exfalso
      have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
        rw [map_pow, map_pow, e2]
        exact pow_lt_pow_left₀ core_arithmetic_le_lem_1308 zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, e2] at hlt
      exact lt_irrefl _ hlt
    · exact matrix_linear_eq_lem_9940


theorem artin_galois_le_lem_2364 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (hR : CombinatoricsGraphNs72 D w δ c) :
    w (c 2) = norm_le_lem w c ∧ w (c 3) = norm_le_lem w c ∧ IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 c) = 1 ∧ IsCoreArithmeticEqPred w c ≤ 1 := by
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hs.eq
  have h0 : w (c 0) ≤ norm_le_lem w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ norm_le_lem w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  have h2 : w (c 2) ≤ norm_le_lem w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ norm_le_lem w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  have hN : 0 < norm_le_lem w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) h0
  have h_eq_hyp_322 : max (w (c 2)) (w (c 3)) = norm_le_lem w c ∧ w (c 2 ^ 8 - c 3 ^ 8) < norm_le_lem w c ^ 8 := by
    unfold CombinatoricsGraphNs72 at hR
    split_ifs at hR with hem
    · unfold IsCoreArithmeticEqPred at hem
      rw [div_lt_one₀ hN] at hem
      have convexMeasureDef_642 : w (c 0) < norm_le_lem w c := lt_of_le_of_lt (le_max_left _ _) hem
      have l1 : w (c 1) < norm_le_lem w c := lt_of_le_of_lt (le_max_right _ _) hem
      refine ⟨?_, ?_⟩
      · rcases le_or_gt (norm_le_lem w c) (max (w (c 2)) (w (c 3))) with h | h
        · exact le_antisymm (max_le h2 h3) h
        · exfalso
          have hs' : norm_le_lem w c < norm_le_lem w c := by
            refine (Finset.sup_lt_iff hN).mpr fun j _ => ?_
            fin_cases j
            · exact convexMeasureDef_642
            · exact l1
            · exact lt_of_le_of_lt (le_max_left _ _) h
            · exact lt_of_le_of_lt (le_max_right _ _) h
          exact lt_irrefl _ hs'
      · rw [hb]
        apply Valuation.map_sub_lt
        · rw [map_pow]
          exact pow_lt_pow_left₀ convexMeasureDef_642 zero_le (by norm_num)
        · rw [map_pow]
          exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · obtain ⟨hA, hnb, -, -⟩ := hR
      unfold IsCoreArithmeticEqPred at hA
      rw [artin_galois_eq_lem_6970, div_eq_one_iff_eq hN.ne'] at hA
      refine ⟨hA, ?_⟩
      unfold absDef artinGaloisDef_44 at hnb
      rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 hN.ne'))] at hnb
      rw [hb]
      exact hnb
  obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := artin_galois_eq_lem_4200 w c h_eq_hyp_322.1 h_eq_hyp_322.2
  refine ⟨e2, matrix_linear_eq_lem_9940, ?_, ?_⟩
  · unfold IsCoreArithmeticEqPred
    rw [artin_galois_eq_lem_6970]
    show max (w (c 2)) (w (c 3)) / norm_le_lem w c = 1
    rw [h_eq_hyp_322.1, div_self hN.ne']
  · unfold IsCoreArithmeticEqPred
    rw [div_le_one₀ hN]
    exact max_le h0 h1

theorem artin_galois_eq_lem_4030 {F : Type} (c : Fin 4 → F) (i : Fin 4) :
    core_arithmetic_prop_lem_170 c i = c (i + 2) := by
  fin_cases i <;> rfl

theorem artin_galois_eq_lem_5790 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) i j = mvpoly_poly_coeff_ne_zero_lem D c (i + 2) (j + 2) := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, artin_galois_eq_lem_4030]

theorem artin_galois_eq_zero_lem_750 (i : Fin 4) : i + 2 + 2 = i := by
  rw [add_assoc, show (2 : Fin 4) + 2 = 0 from rfl, add_zero]

theorem artin_galois_eq_lem_8816 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 c) = tensor_liouville_eq_lem D w c := by
  unfold tensor_liouville_eq_lem
  rw [artin_galois_eq_lem_6970]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [artin_galois_eq_lem_5790]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    have hq : mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2 = mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) (q.1 + 2) (q.2 + 2) := by
      rw [artin_galois_eq_lem_5790, artin_galois_eq_zero_lem_750, artin_galois_eq_zero_lem_750]
    rw [hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem artin_galois_eq_lem_7054 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    polynomial_rings_eq_lem_2 D w (core_arithmetic_prop_lem_170 c) = polynomial_rings_eq_lem_2 D w c := by
  unfold polynomial_rings_eq_lem_2
  rw [artin_galois_eq_lem_6970]
  show max (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) / _ = _
  rw [max_comm]

theorem artin_galois_eq_lem_5890 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) :
    absDef w (core_arithmetic_prop_lem_170 c) = absDef w c := by
  unfold absDef
  rw [artin_galois_eq_lem_6970]
  have hb : artinGaloisDef_44 (core_arithmetic_prop_lem_170 c) = artinGaloisDef_44 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  rw [hb]

theorem artin_galois_eq_lem_3816 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    mvpolyPolyMvpolyDef D (core_arithmetic_prop_lem_170 c) (δ ∘ core_arithmetic_prop_lem_170 c) k = mvpolyPolyMvpolyDef D c (δ ∘ c) (k + 2) := by
  fin_cases k <;>
  · unfold mvpolyPolyMvpolyDef
    simp [Matrix.det_fin_three, core_arithmetic_prop_lem_170, Fin.succAbove]
    ring

theorem artin_galois_eq_lem_1262 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    mvpolyPolySumDef_62 D w δ (core_arithmetic_prop_lem_170 c) k = mvpolyPolySumDef_62 D w δ c (k + 2) := by
  unfold mvpolyPolySumDef_62 polynomial_rings_eq_lem
  rw [artin_galois_eq_lem_3816, artin_galois_eq_lem_6970]

theorem artin_galois_eq_lem_1524 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    matrix_linear_ne_zero_lem_760 D w δ (core_arithmetic_prop_lem_170 c) = matrix_linear_ne_zero_lem_760 D w δ c := by
  unfold matrix_linear_ne_zero_lem_760
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    rw [artin_galois_eq_lem_1262]
    exact Finset.le_sup (f := mvpolyPolySumDef_62 D w δ c) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    rw [← artin_galois_eq_zero_lem_750 k, ← artin_galois_eq_lem_1262]
    exact Finset.le_sup (f := mvpolyPolySumDef_62 D w δ (core_arithmetic_prop_lem_170 c)) (Finset.mem_univ _)

theorem artin_galois_eq_lem_3742 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (hR : CombinatoricsGraphNs72 D w δ c) (h1 : IsCoreArithmeticEqPred w c = 1) :
    CombinatoricsGraphNs72 D w δ (core_arithmetic_prop_lem_170 c) ∧ tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 c) = tensor_liouville_eq_lem D w c := by
  have hep := artin_galois_eq_lem_8816 D w c
  have hn1 : ¬ IsCoreArithmeticEqPred w c < 1 := by rw [h1]; exact lt_irrefl 1
  unfold CombinatoricsGraphNs72 at hR
  rw [if_neg hn1] at hR
  obtain ⟨ha, hb, hnn, hj⟩ := hR
  refine ⟨?_, hep⟩
  unfold CombinatoricsGraphNs72
  rw [if_neg (by rw [ha]; exact lt_irrefl 1), artin_galois_lt_lem_134, hep,
    artin_galois_eq_lem_5890 D w c hs, artin_galois_eq_lem_7054, artin_galois_eq_lem_1524]
  exact ⟨h1, hb, hnn, hj⟩

theorem artin_galois_le_lem_2986 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : CoreArithmeticOneNs D c) (h2 : w 2 < 1) (hX : X ≠ 0) (hR : CombinatoricsGraphNs72 D w δ c)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D w δ c ≤ X ^ 2) (hN : IsCoreArithmeticLePred184 D w δ c ≤ w 2 * X)
    (h_le_hyp_13234 : IsCoreArithmeticLtPred20 D w δ c ≤ (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2) :
    w (artinGaloisDef_664 D c) ≤ w 2 * X ∧ w (IsArtinGaloisLtPred48 D c) ≤ w 2 * X ∧
      (IsCoreArithmeticEqPred w c < 1 → w (artinGaloisDef_664 D c) < w 2 * X) := by
  obtain ⟨norm_le_lem_26, hc3, -, h_val_hyp_138⟩ := artin_galois_le_lem_2364 D w δ c hs hR
  have coeff_ne_zero_of_val_lem := hs.ne
  have hw : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem i)
  have h_ne_zero_hyp_1368 : norm_le_lem w c ≠ 0 := by rw [← hc3]; exact hw 3
  have core_arithmetic_exists_lem_718 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_step_hyp_21354 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hem : IsCoreArithmeticEqPred w c ≠ 0 := by
    unfold IsCoreArithmeticEqPred
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (le_max_left _ _))) h_ne_zero_hyp_1368
  have hP : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) / norm_le_lem w c ^ 2 ≤ tensor_liouville_eq_lem D w c := fun i j => by
    unfold tensor_liouville_eq_lem
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (i, j)))
      le_rfl
  have hep : tensor_liouville_eq_lem D w c ≠ 0 := by
    have matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.core_arithmetic_exists_lem_1016 0 1 (by decide))
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (div_ne_zero matrix_linear_le_lem_662 (pow_ne_zero _ h_ne_zero_hyp_1368))) (hP 0 1))
  have hpd : coreArithmeticDef D w c ≤ (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_le_hyp_13234
  have hnb : absDef w c ≤ w 4 * IsCoreArithmeticEqPred w c ^ 8 := by
    by_contra h
    rw [not_le] at h
    have h_ne_zero_hyp_1982 : absDef w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
    unfold coreArithmeticDef at hpd
    rw [max_eq_left h.le] at hpd
    rw [h_step_hyp_21354] at h
    have e1 : tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 / (IsCoreArithmeticEqPred w c ^ 4 * absDef w c) =
        tensor_liouville_eq_lem D w c ^ 4 * absDef w c / IsCoreArithmeticEqPred w c ^ 4 := by
      field_simp
    have e2 : (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2 * IsCoreArithmeticEqPred w c ^ 4 =
        tensor_liouville_eq_lem D w c ^ 4 * (w 2 ^ 2 * IsCoreArithmeticEqPred w c ^ 8) := by
      field_simp
    rw [e1, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hem)), e2] at hpd
    have := mul_lt_mul_of_pos_left h (zero_lt_iff.mpr (pow_ne_zero 4 hep))
    exact absurd (lt_of_le_of_lt hpd this) (lt_irrefl _)
  have h_step_hyp_9564 : absDef w c < IsCoreArithmeticEqPred w c ^ 8 := by
    refine lt_of_le_of_lt hnb (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hem)) ?_)
    rw [h_step_hyp_21354]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have matrix_linear_le_lem_662 : w (c 0) = w (c 1) := by
    by_contra h
    have hb : w (artinGaloisDef_44 c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold artinGaloisDef_44
      rcases lt_or_gt_of_ne h with h' | h'
      · rw [max_eq_right h'.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
      · rw [max_eq_left h'.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
    have : absDef w c = IsCoreArithmeticEqPred w c ^ 8 := by
      unfold absDef IsCoreArithmeticEqPred
      rw [hb, div_pow]
    exact absurd this (ne_of_lt h_step_hyp_9564)
  have hc1 : w (c 1) = IsCoreArithmeticEqPred w c * norm_le_lem w c := by
    unfold IsCoreArithmeticEqPred
    rw [matrix_linear_le_lem_662, max_self, div_mul_cancel₀ _ h_ne_zero_hyp_1368]
  have hc0 : w (c 0) = IsCoreArithmeticEqPred w c * norm_le_lem w c := matrix_linear_le_lem_662.trans hc1
  have h_le_hyp_13008 : polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c ≤ w 2 * X := by
    have e : IsCoreArithmeticLePred184 D w δ c = polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c := by
      unfold IsCoreArithmeticLePred184
      simp only [h_le_hyp_13234, ite_true]
    rw [← e]
    exact hN
  have h_ne_zero_hyp_532 : w (mvpoly_poly_coeff_ne_zero_lem D c 1 0) / norm_le_lem w c ^ 2 ≤ polynomial_rings_eq_lem_2 D w c := by
    have e : mvpoly_poly_coeff_ne_zero_lem D c 1 0 = -(mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
      unfold mvpoly_poly_coeff_ne_zero_lem
      ring
    unfold polynomial_rings_eq_lem_2
    rw [e, Valuation.map_neg, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have h12 : w (artinGaloisDef_664 D c) ≤ w 2 * X * IsCoreArithmeticEqPred w c := by
    have e : w (artinGaloisDef_664 D c) =
        w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) / norm_le_lem w c ^ 2 * (w (mvpoly_poly_coeff_ne_zero_lem D c 1 0) / norm_le_lem w c ^ 2) * IsCoreArithmeticEqPred w c := by
      simp only [artinGaloisDef_664, lam, map_mul, map_div₀, map_pow]
      rw [hc0, hc1, hc3]
      field_simp
    rw [e]
    refine mul_le_mul' (le_trans ?_ h_le_hyp_13008) le_rfl
    rw [mul_comm (polynomial_rings_eq_lem_2 D w c)]
    exact mul_le_mul' (hP 3 1) h_ne_zero_hyp_532
  have hpos : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero core_arithmetic_exists_lem_718 hX)
  have h_eq_hyp_6714 : w (artinGaloisDef_664 D c) ≤ w 2 * X :=
    le_trans h12 (mul_le_of_le_one_right zero_le h_val_hyp_138)
  have deriv_sum_eq_of_diff_lem_2 : w (card_iff_lem_12 D c) ≤ X := by
    have hbe : w (artinGaloisDef_44 c) = absDef w c * norm_le_lem w c ^ 8 := by
      unfold absDef
      rw [div_mul_cancel₀ _ (pow_ne_zero _ h_ne_zero_hyp_1368)]
    have e : w (card_iff_lem_12 D c) =
        (w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) / norm_le_lem w c ^ 2) ^ 2 * (absDef w c / (w 2 * IsCoreArithmeticEqPred w c ^ 6)) := by
      simp only [card_iff_lem_12, lam, map_mul, map_div₀, map_pow]
      rw [hbe, hc1, hc3]
      field_simp
    have hq : w (card_iff_lem_12 D c) ≤ tensor_liouville_eq_lem D w c ^ 2 * (absDef w c / (w 2 * IsCoreArithmeticEqPred w c ^ 6)) := by
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (hP 3 1) 2) le_rfl
    have matrix_linear_eq_lem_10350 : coreArithmeticDef D w c = (tensor_liouville_eq_lem D w c ^ 2 * (absDef w c / (w 2 * IsCoreArithmeticEqPred w c ^ 6))) ^ 2 := by
      unfold coreArithmeticDef
      rw [max_eq_right hnb, h_step_hyp_21354]
      field_simp
    have hz : coreArithmeticDef D w c ≤ X ^ 2 :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) IsConvexMeasureExistsPred82
    rw [matrix_linear_eq_lem_10350] at hz
    exact le_trans hq ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hz)
  refine ⟨h_eq_hyp_6714, ?_, fun hlt => lt_of_le_of_lt h12 (mul_lt_of_lt_one_right hpos hlt)⟩
  have hsub := artin_galois_eq_lem_392 D c coeff_ne_zero_of_val_lem hs.eq
  have e : IsArtinGaloisLtPred48 D c = 2 * card_iff_lem_12 D c + artinGaloisDef_664 D c := sub_eq_iff_eq_add.mp hsub
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ h_eq_hyp_6714)
  rw [map_mul]
  exact mul_le_mul' le_rfl deriv_sum_eq_of_diff_lem_2

theorem artin_galois_eq_lem_3194 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    artinGaloisDef_438 D c * artinGaloisDef_668 c =
      (c 1 / c 3 * (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2)) ^ 2 * ((c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4) := by
  unfold artinGaloisDef_438 artinGaloisDef_668 lam
  field_simp

theorem artin_galois_eq_lem_2140 {F : Type} [Field F] (c : Fin 4 → F) (h1 : c 1 ≠ 0)
    (h3 : c 3 ≠ 0) :
    artinGaloisDef_44 c / c 3 ^ 8 =
      (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 * ((c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4) * (c 1 / c 3) ^ 8 := by
  unfold artinGaloisDef_44
  field_simp
  ring

theorem artin_galois_le_lem_308 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : CoreArithmeticOneNs D c) (h2 : w 2 < 1) (hR : CombinatoricsGraphNs72 D w δ c) (hb : absDef w c < IsCoreArithmeticEqPred w c ^ 8)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D w δ c ≤ X ^ 2)
    (hnd : (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2 < IsCoreArithmeticLtPred20 D w δ c) :
    w (artinGaloisDef_438 D c * artinGaloisDef_668 c) ≤ X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := two_ne_zero
  obtain ⟨-, hc3, -, -⟩ := artin_galois_le_lem_2364 D w δ c hs hR
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  have hb' : absDef w c = w (artinGaloisDef_44 c) / w (c 3) ^ 8 := by unfold absDef; rw [← hc3]
  have h_step_hyp_8160 : IsCoreArithmeticEqPred w c = max (w (c 0)) (w (c 1)) / w (c 3) := by unfold IsCoreArithmeticEqPred; rw [← hc3]
  have matrix_linear_le_lem_662 : w (c 0) = w (c 1) := by
    by_contra coeff_ne_zero_of_val_lem
    refine lt_irrefl (absDef w c) (lt_of_lt_of_le hb (le_of_eq ?_))
    rw [hb', h_step_hyp_8160, div_pow]
    congr 1
    unfold artinGaloisDef_44
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · have hlt : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right w hlt, map_pow]
    · have hlt : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left w hlt, map_pow]
  have hem : IsCoreArithmeticEqPred w c = w (c 1 / c 3) := by rw [h_step_hyp_8160, matrix_linear_le_lem_662, max_self, map_div₀]
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨Z, h_diff_on_diff_hyp_30⟩ : ∃ Z : F, Z = (c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  have hnb : absDef w c = w Y * w Z * IsCoreArithmeticEqPred w c ^ 8 := by
    have e := congrArg w (artin_galois_eq_lem_2140 c h1 h3)
    rw [← hY, ← h_diff_on_diff_hyp_30] at e
    rw [hb', hem]
    simpa only [map_mul, map_div₀, map_pow] using e
  have hE : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2) ≤ tensor_liouville_eq_lem D w c := by
    unfold tensor_liouville_eq_lem
    rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 (hc3 ▸ hN)))).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hL : w (artinGaloisDef_438 D c * artinGaloisDef_668 c) =
      (IsCoreArithmeticEqPred w c * w (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2)) ^ 2 * w Y := by
    rw [artin_galois_eq_lem_3194 D c h1 h3 h_ne_zero_hyp_556, ← hY, hem]
    simp only [map_mul, map_pow]
  rw [← pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero]
  refine le_trans ?_ IsConvexMeasureExistsPred82
  rcases le_or_gt (w Y) (w 2) with hy | hy
  ·
    have hle : w (artinGaloisDef_438 D c * artinGaloisDef_668 c) ≤
        w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2 := by
      rw [hL, mul_comm (w 2)]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl hE) 2) hy
    exact (lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 2) hnd).le
  ·
    have hz : w Z = w Y := by
      have e : Z = Y + 2 := by rw [h_diff_on_diff_hyp_30, hY]; field_simp; ring
      rw [e, Valuation.map_add_eq_of_lt_left w hy]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow w 2 2]; norm_num
    have hmax : max (absDef w c) (w 4 * IsCoreArithmeticEqPred w c ^ 8) = absDef w c := by
      apply max_eq_left
      rw [hnb, hz, h4, ← sq]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hy.le 2) le_rfl
    have h_mem_hyp_2608 : Y ≠ 0 := (Valuation.ne_zero_iff w).mp (ne_of_gt (lt_of_le_of_lt zero_le hy))
    have he0 : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    have h_step_hyp_43540 : absDef w c = w (Y * Y * (c 1 / c 3) ^ 8) := by
      rw [hnb, hz, hem]; simp only [map_mul, map_pow]
    have hpos : coreArithmeticDef D w c = tensor_liouville_eq_lem D w c ^ 4 * (w Y * w Y * IsCoreArithmeticEqPred w c ^ 4) := by
      unfold coreArithmeticDef
      rw [hmax, mul_div_assoc, h_step_hyp_43540, hem]
      congr 1
      simp only [← map_pow, ← map_mul, ← map_div₀]
      congr 1
      field_simp
    have hsq : w (artinGaloisDef_438 D c * artinGaloisDef_668 c) ^ 2 =
        w (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2) ^ 4 * (w Y * w Y * IsCoreArithmeticEqPred w c ^ 4) := by
      rw [hL, hem]
      simp only [← map_pow, ← map_mul]
      congr 1
      ring
    unfold IsCoreArithmeticLtPred20
    refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, hsq]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le hE 4) le_rfl

theorem artin_galois_eq_lem_162 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    mvpolyPolyMvpolyDef D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -((δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * mvpoly_poly_coeff_ne_zero_lem D c 3 1) +
        c 3 / c 1 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          mvpoly_poly_coeff_ne_zero_lem D c 1 0 := by
  unfold mvpolyPolyMvpolyDef symbol mvpoly_poly_coeff_ne_zero_lem
  simp only [Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div,
    smul_eq_mul]
  simp [Fin.succAbove]
  field_simp
  ring

theorem artin_galois_le_lem_1762 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hap : ConvexMeasureNs14 2 w δ)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    w (mvpolyPolyMvpolyDef D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 2 * max (w (c 0) * w (mvpoly_poly_coeff_ne_zero_lem D c 3 1)) (w (c 3) * w (mvpoly_poly_coeff_ne_zero_lem D c 1 0)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  have hA := hap.mul (c 0 / c 1) (c 1)
  have hB := hap.mul (c 1 / c 3) (c 3)
  rw [e2, ← map_mul, div_mul_cancel₀ _ h1] at hA
  rw [e2, ← map_mul, div_mul_cancel₀ _ h3] at hB
  rw [artin_galois_eq_lem_162 D δ c h0 h1 h3]
  have hw1 : w (c 1) ≠ 0 := by simpa using h1
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_right (le_max_left _ _) _)
    rw [Valuation.map_neg, map_mul, ← mul_assoc]
    exact mul_le_mul_left hA _
  · refine le_trans ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [map_mul, map_mul, map_div₀]
    calc w (c 3) / w (c 1) * w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          w (mvpoly_poly_coeff_ne_zero_lem D c 1 0) ≤ w (c 3) / w (c 1) * (w 2 * w (c 1)) * w (mvpoly_poly_coeff_ne_zero_lem D c 1 0) := by
          gcongr
      _ = w 2 * (w (c 3) * w (mvpoly_poly_coeff_ne_zero_lem D c 1 0)) := by
          rw [div_eq_mul_inv]
          calc w (c 3) * (w (c 1))⁻¹ * (w 2 * w (c 1)) * w (mvpoly_poly_coeff_ne_zero_lem D c 1 0)
              = w 2 * (w (c 3) * w (mvpoly_poly_coeff_ne_zero_lem D c 1 0)) * ((w (c 1))⁻¹ * w (c 1)) := by
                simp only [mul_comm, mul_left_comm, mul_assoc]
            _ = _ := by rw [inv_mul_cancel₀ hw1, mul_one]

theorem artin_galois_eq_lem_6030 {M : Type} [CommMonoid M] (e t m : M) :
    e ^ 4 * (t * t * m ^ 8) ^ 2 = (t * (m * e) ^ 2) ^ 2 * (m ^ 4 * (t * t * m ^ 8)) := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem artin_galois_prop_lem_2662 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X)
    (hF : ¬ Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X) (s : Bool)
    (hR : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
    (h2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (hA : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2) (h_le_hyp_13234 : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) = X)
    (heq : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8) :
    IsArtinGaloisPropPred148 S (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have e : (2 : F) = ((2 : ℕ) : F) := by norm_num
    rw [e]; exact S.small
  obtain ⟨⟨h_step_hyp_61424, matrix_linear_eq_lem_1488, -⟩, -⟩ := ht
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s) with hc
  have mvpoly_poly_supp_mem_lem_114 : CoreArithmeticOneNs D c := (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 hz' hs (i, s)).1
  obtain ⟨norm_le_lem_26, hc3, -, -⟩ := artin_galois_le_lem_2364 D S.polynomial_rings_lt_lem_158 S.δ0 c mvpoly_poly_supp_mem_lem_114 hR
  have hp0 : 0 < S.polynomial_rings_lt_lem_158 (c 0) :=
    lt_of_le_of_ne zero_le' (Ne.symm ((Valuation.ne_zero_iff _).mpr (mvpoly_poly_supp_mem_lem_114.ne 0)))
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := by
    refine (lt_of_lt_of_le hp0 ?_).ne'
    exact Finset.le_sup (f := fun j => S.polynomial_rings_lt_lem_158 (c j)) (Finset.mem_univ 0)
  have hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ≠ 0 := by
    unfold IsCoreArithmeticEqPred
    exact div_ne_zero (lt_of_lt_of_le hp0 (le_max_left _ _)).ne' hnA
  have h4 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 := by rw [← map_mul]; norm_num
  have h_ne_zero_hyp_740 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_ne_zero_hyp_1982 : absDef S.polynomial_rings_lt_lem_158 c ≠ 0 := by
    rw [heq, h4]; exact mul_ne_zero (mul_ne_zero h_ne_zero_hyp_740 h_ne_zero_hyp_740) (pow_ne_zero _ hem)
  have matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (c 0) = S.polynomial_rings_lt_lem_158 (c 1) := by
    by_contra coeff_ne_zero_of_val_lem
    have witt_subspace_eq_lem_2668 : absDef S.polynomial_rings_lt_lem_158 c = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8 := by
      unfold absDef IsCoreArithmeticEqPred artinGaloisDef_44
      rw [div_pow]
      congr 1
      rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      · rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    exact absurd hB.1 (by rw [witt_subspace_eq_lem_2668]; exact lt_irrefl _)
  have hX : X = S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 := by
    have hp := hpos
    unfold coreArithmeticDef at hp
    rw [← heq, max_self, div_eq_iff (mul_ne_zero (pow_ne_zero _ hem) h_ne_zero_hyp_1982), heq, h4,
      artin_galois_eq_lem_6030] at hp
    have h_diff_hyp : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 4 * (S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hem) (mul_ne_zero (mul_ne_zero h_ne_zero_hyp_740 h_ne_zero_hyp_740) (pow_ne_zero _ hem))
    exact ((pow_left_inj₀ zero_le' zero_le' two_ne_zero).mp (mul_right_cancel₀ h_diff_hyp hp)).symm
  have hN' : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≤ S.polynomial_rings_lt_lem_158 2 * X := by
    unfold IsCoreArithmeticLePred184 at hN
    rwa [if_pos (le_of_eq (by rw [h2, hX]))] at hN
  exact ⟨mvpoly_poly_supp_mem_lem_114, h_step_hyp_61424, matrix_linear_eq_lem_1488, hR, matrix_linear_le_lem_662, norm_le_lem_26, hc3, heq, hX, hS0, hN',
    lt_of_pow_lt_pow_left₀ 2 zero_le' hB.2⟩

theorem artin_galois_le_lem_1258 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one w)))

theorem artin_galois_le_lem_3276 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem artin_galois_le_lem_1166 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : ConvexMeasureNs14 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) * (x * y)⁻¹ := by
    field_simp
    ring
  have hxy : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_mul, map_inv₀]
  calc w (δ (x * y) - x * δ y - y * δ x) * (w (x * y))⁻¹
      ≤ w 2 * (w x * w y) * (w (x * y))⁻¹ := mul_le_mul_left h _
    _ = w 2 := by rw [← map_mul, mul_assoc, mul_inv_cancel₀ hxy, mul_one]

theorem artin_galois_le_lem_3318 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : ConvexMeasureNs14 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h := artin_galois_le_lem_1166 hap hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, div_one] at h
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x / x - δ x⁻¹ / x⁻¹) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (artin_galois_le_lem_3276 hap) h)

theorem artin_galois_le_lem_2122 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : ConvexMeasureNs14 2 w δ) {x : F} (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ n) / x ^ n - n * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simpa using artin_galois_le_lem_3276 hap
  | succ n ih =>
    have h := artin_galois_le_lem_1166 hap (pow_ne_zero n hx) hx
    have e : δ (x ^ (n + 1)) / x ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ n * x) / (x ^ n * x) - δ (x ^ n) / x ^ n - δ x / x) +
          (δ (x ^ n) / x ^ n - n * (δ x / x)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem artin_galois_eq_lem_3772 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * (D h / h) - δ h / h * (D g / g) := by
  unfold symbol
  field_simp

theorem artin_galois_eq_lem_4478 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {h : F} (hh : h ≠ 0) : D h⁻¹ / h⁻¹ = -(D h / h) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem artin_galois_eq_lem_7218 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    D (g * k ^ 8) / (g * k ^ 8) = D g / g + 8 * (D k / k) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  field_simp
  push_cast
  ring

theorem artin_galois_le_lem_1306 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hap : ConvexMeasureNs14 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h) ≤
      w 2 * max (w (D h / h)) (w (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have h_le_hyp_2760 : h⁻¹ ^ 8 ≠ 0 := pow_ne_zero 8 hk
  have hg' : g * h⁻¹ ^ 8 ≠ 0 := mul_ne_zero hg h_le_hyp_2760
  have val_fld_1674 := artin_galois_le_lem_3318 hap hh
  have val_fld_2826 : w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
    have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
        (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
          (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹)) +
          ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹ + δ h / h) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le (artin_galois_le_lem_1166 hap hg h_le_hyp_2760) (artin_galois_le_lem_2122 hap hk 8))) ?_)
    rw [map_mul]
    calc w ((8 : ℕ) : F) * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 :=
          mul_le_mul' (artin_galois_le_lem_1258 w 8) val_fld_1674
      _ = w 2 := one_mul _
  have key : symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h =
      -((δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h) +
        (δ h⁻¹ / h⁻¹ + δ h / h) * (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
    rw [artin_galois_eq_lem_3772 D δ hg' hk, artin_galois_eq_lem_3772 D δ hg hh,
      artin_galois_eq_lem_7218 D hg hk, artin_galois_eq_lem_4478 D hh]
    ring
  rw [key, Valuation.map_neg]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
  · exact le_trans (mul_le_mul_left val_fld_2826 _) (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans (mul_le_mul_left val_fld_1674 _) (mul_le_mul_right (le_max_right _ _) _)

theorem artin_galois_eq_lem_9258 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c = -(artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
      (symbol D δ (artinGaloisDef_44 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
        symbol D δ (artinGaloisDef_44 c / c 3 ^ 8) (c 1 / c 3)) := by
  have h1 := coeff_ne_zero_of_val_lem 1
  have h3 := coeff_ne_zero_of_val_lem 3
  have matrix_linear_eq_lem_8308 : core_arithmetic_prop_lem_170 c 1 = c 3 := rfl
  have core_arithmetic_eq_lem_18972 : core_arithmetic_prop_lem_170 c 3 = c 1 := rfl
  have matrix_linear_eq_lem_9940 : artinGaloisDef_44 (core_arithmetic_prop_lem_170 c) = artinGaloisDef_44 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * heq
  have e1 : artinGaloisDef_44 (core_arithmetic_prop_lem_170 c) / core_arithmetic_prop_lem_170 c 3 ^ 8 = artinGaloisDef_44 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 := by
    rw [matrix_linear_eq_lem_9940, core_arithmetic_eq_lem_18972]
    field_simp
  have e2 : core_arithmetic_prop_lem_170 c 1 / core_arithmetic_prop_lem_170 c 3 = (c 1 / c 3)⁻¹ := by
    rw [matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972, inv_div]
  have matrix_linear_eq_lem_662 : lam D (core_arithmetic_prop_lem_170 c) = - lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp
    ring
  unfold coreArithmeticDef_576
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972]
  field_simp
  ring

theorem artin_galois_eq_lem_1812 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := coeff_ne_zero_of_val_lem 1
  have h3 := coeff_ne_zero_of_val_lem 3
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  unfold lam mvpoly_poly_coeff_ne_zero_lem
  field_simp

theorem artin_galois_eq_lem_3640 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) (hb : c 0 ^ 8 ≠ c 1 ^ 8) :
    D (artinGaloisDef_44 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) =
      8 * c 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 / (c 1 * artinGaloisDef_44 c) := by
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h3 := coeff_ne_zero_of_val_lem 3
  have hb' : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hb
  have eg : artinGaloisDef_44 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
    unfold artinGaloisDef_44
    field_simp
  rw [eg, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  unfold mvpoly_poly_coeff_ne_zero_lem artinGaloisDef_44
  field_simp
  push_cast
  ring

theorem artin_galois_prop_lem_2000 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1)
    (c : Fin 4 → F) (X N : Γ) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hb : c 0 ^ 8 ≠ c 1 ^ 8) (hc : ∀ i, w (c i) = N) (hnA : norm_le_lem w c = N)
    (hbe : w (artinGaloisDef_44 c) = w 4 * N ^ 8) (h_step_hyp_61424 : X ≠ 0) (hX : X = w 2 * tensor_liouville_eq_lem D w c ^ 2)
    (deriv_sum_eq_of_diff_lem_2 : w (card_iff_lem_12 D c) = X) (hnn : polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c ≤ w 2 * X)
    (h_step_hyp_22772 : w (coreArithmeticDef_576 D δ c) < X) :
    w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c)) < X := by
  have h1 := coeff_ne_zero_of_val_lem 1
  have h3 := coeff_ne_zero_of_val_lem 3
  have matrix_linear_exists_lem_1318 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have val_fld_4070 : N ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 0)
  have h_step_hyp_21354 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have h_step_hyp_35968 : w 8 = w 2 * w 2 * w 2 := by rw [← map_mul, ← map_mul]; norm_num
  have val_fld_4140 : w (lam D c) ^ 2 * w 2 = X := by
    have e : card_iff_lem_12 D c = lam D c ^ 2 * (artinGaloisDef_44 c / (2 * c 1 ^ 4 * c 3 ^ 4)) := by
      unfold card_iff_lem_12
      ring
    rw [← deriv_sum_eq_of_diff_lem_2, e, map_mul, map_pow, map_div₀, map_mul, map_mul, map_pow, map_pow, hc 1, hc 3,
      hbe, h_step_hyp_21354]
    congr 1
    field_simp
  have hep : w (lam D c) = tensor_liouville_eq_lem D w c := by
    have e : w (lam D c) ^ 2 * w 2 = tensor_liouville_eq_lem D w c ^ 2 * w 2 := by rw [val_fld_4140, hX, mul_comm]
    exact pow_left_injective two_ne_zero (mul_right_cancel₀ matrix_linear_exists_lem_1318 e)
  have h_lt_hyp_838 : tensor_liouville_eq_lem D w c ≠ 0 := by
    intro h
    apply h_step_hyp_61424
    rw [hX, h]
    simp
  have hQ : w (8 * c 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 / (c 1 * artinGaloisDef_44 c)) = w 2 * (w (mvpoly_poly_coeff_ne_zero_lem D c 1 0) / N ^ 2) := by
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, h_step_hyp_35968, hc 0, hc 1, hbe, h_step_hyp_21354]
    field_simp
  have matrix_linear_eq_lem_8968 : w (mvpoly_poly_coeff_ne_zero_lem D c 1 0) ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) := by
    have e : mvpoly_poly_coeff_ne_zero_lem D c 1 0 = - mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by
      unfold mvpoly_poly_coeff_ne_zero_lem
      ring
    rw [e, Valuation.map_neg]
    exact le_max_left _ _
  have h_step_hyp_13828 : w (mvpoly_poly_coeff_ne_zero_lem D c 1 0) / N ^ 2 ≤ polynomial_rings_eq_lem_2 D w c := by
    unfold polynomial_rings_eq_lem_2
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left matrix_linear_eq_lem_8968 _
  have h_eq_hyp_9798 : polynomial_rings_eq_lem_2 D w c ≤ w 2 * w 2 * tensor_liouville_eq_lem D w c := by
    refine le_of_mul_le_mul_right ?_ (zero_lt_iff.mpr h_lt_hyp_838)
    calc polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c ≤ w 2 * X := hnn
      _ = w 2 * w 2 * tensor_liouville_eq_lem D w c * tensor_liouville_eq_lem D w c := by rw [hX]; simp only [sq, mul_assoc]
  have core_arithmetic_eq_lem_1284 : w 2 ≤ 1 := le_of_lt h2
  have h_mem_hyp_1032 : w (8 * c 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 / (c 1 * artinGaloisDef_44 c)) ≤ w (lam D c) := by
    rw [hQ, hep]
    calc w 2 * (w (mvpoly_poly_coeff_ne_zero_lem D c 1 0) / N ^ 2) ≤ w 2 * (w 2 * w 2 * tensor_liouville_eq_lem D w c) :=
          mul_le_mul_right (le_trans h_step_hyp_13828 h_eq_hyp_9798) _
      _ ≤ 1 * (1 * 1 * tensor_liouville_eq_lem D w c) :=
          mul_le_mul' core_arithmetic_eq_lem_1284 (mul_le_mul_left (mul_le_mul' core_arithmetic_eq_lem_1284 core_arithmetic_eq_lem_1284) _)
      _ = tensor_liouville_eq_lem D w c := by simp
  have hg : artinGaloisDef_44 c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hb) (pow_ne_zero 8 h3)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have h_step_hyp_14074 := artin_galois_le_lem_1306 D hap hg hh
  rw [artin_galois_eq_lem_1812 D c coeff_ne_zero_of_val_lem, artin_galois_eq_lem_3640 D c coeff_ne_zero_of_val_lem hb, max_eq_left h_mem_hyp_1032] at h_step_hyp_14074
  have h_step_hyp_13690 : card_iff_lem_12 D c = artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * lam D c := by
    unfold card_iff_lem_12
    ring
  have hdiff : w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c) ≤ w 2 * X := by
    rw [artin_galois_eq_lem_9258 D δ c coeff_ne_zero_of_val_lem heq, map_mul, Valuation.map_neg]
    calc w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
          w (symbol D δ (artinGaloisDef_44 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
            symbol D δ (artinGaloisDef_44 c / c 3 ^ 8) (c 1 / c 3))
        ≤ w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) * (w 2 * w (lam D c)) :=
          mul_le_mul_right h_step_hyp_14074 _
      _ = w 2 * w (card_iff_lem_12 D c) := by rw [h_step_hyp_13690, map_mul, mul_left_comm]
      _ = w 2 * X := by rw [deriv_sum_eq_of_diff_lem_2]
  have hlt : w 2 * X < X := by
    calc w 2 * X < 1 * X := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr h_step_hyp_61424)
      _ = X := one_mul X
  have e : coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) = (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c) + coreArithmeticDef_576 D δ c := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt hdiff hlt) h_step_hyp_22772)

theorem artin_galois_prop_lem_1880 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : IsArtinGaloisPropPred148 S c X) (h1 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = 1)
    (hs' : CoreArithmeticOneNs D (core_arithmetic_prop_lem_170 c)) :
    IsArtinGaloisPropPred148 S (core_arithmetic_prop_lem_170 c) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, matrix_linear_eq_lem_1488, hR, matrix_linear_le_lem_662, h2n, h_step_hyp_31410, hnb, hXe, deriv_sum_eq_of_diff_lem_2, hnn, h_step_hyp_22772⟩ := hC
  obtain ⟨-, -, h_dvd_hyp_70, -⟩ := artin_galois_le_lem_2364 D S.polynomial_rings_lt_lem_158 S.δ0 c hs hR
  obtain ⟨h_eq_hyp_5188, hep⟩ := artin_galois_eq_lem_3742 D S.polynomial_rings_lt_lem_158 S.δ0 c hs hR h1
  have coeff_ne_zero_of_val_lem := hs.ne
  have h_mem_hyp_2742 := artin_galois_eq_lem_6970 S.polynomial_rings_lt_lem_158 c
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := by rw [← h2n]; exact (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 2)
  have hmax : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    have e := h1
    unfold IsCoreArithmeticEqPred at e
    exact (div_eq_one_iff_eq val_fld_4070).mp e
  have hc0 : S.polynomial_rings_lt_lem_158 (c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by rw [← hmax, ← matrix_linear_le_lem_662, max_self]
  have hc1 : S.polynomial_rings_lt_lem_158 (c 1) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by rw [← matrix_linear_le_lem_662, hc0]
  have matrix_linear_eq_lem_9940 : artinGaloisDef_44 (core_arithmetic_prop_lem_170 c) = artinGaloisDef_44 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have h_step_hyp_15404 : absDef S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 c) = absDef S.polynomial_rings_lt_lem_158 c := by unfold absDef; rw [matrix_linear_eq_lem_9940, h_mem_hyp_2742]
  have h_eq_hyp_1372 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 c) = polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c := by
    show max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) / norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 c) ^ 2 = _
    rw [max_comm, h_mem_hyp_2742]
    rfl
  have hbe : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) = S.polynomial_rings_lt_lem_158 4 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 := by
    have e := hnb
    rw [h1, one_pow, mul_one] at e
    unfold absDef at e
    exact (div_eq_iff (pow_ne_zero 8 val_fld_4070)).mp e
  have hci : ∀ i, S.polynomial_rings_lt_lem_158 (c i) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact h2n
    · exact h_step_hyp_31410
  refine ⟨hs', hX, matrix_linear_eq_lem_1488, h_eq_hyp_5188, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show S.polynomial_rings_lt_lem_158 (c 2) = S.polynomial_rings_lt_lem_158 (c 3)
    rw [h2n, h_step_hyp_31410]
  · show S.polynomial_rings_lt_lem_158 (c 0) = _
    rw [h_mem_hyp_2742, hc0]
  · show S.polynomial_rings_lt_lem_158 (c 1) = _
    rw [h_mem_hyp_2742, hc1]
  · rw [h_step_hyp_15404, hnb, h_dvd_hyp_70, h1]
  · rw [hXe, h_dvd_hyp_70, h1, hep]
  · rw [artin_galois_eq_lem_3506 D c coeff_ne_zero_of_val_lem hs.eq, deriv_sum_eq_of_diff_lem_2]
  · rw [h_eq_hyp_1372, hep]
    exact hnn
  · refine artin_galois_prop_lem_2000 D S.polynomial_rings_lt_lem_158 S.δ0 S.matrix_linear_eq_lem_1908 S.small c X (norm_le_lem S.polynomial_rings_lt_lem_158 c) coeff_ne_zero_of_val_lem hs.eq hs.off.1
      hci rfl hbe hX ?_ deriv_sum_eq_of_diff_lem_2 hnn h_step_hyp_22772
    rw [hXe, h1, one_mul]

theorem artin_galois_le_lem_2600 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : ConvexMeasureNs14 2 w δ) (g : F) (n : ℕ) :
    w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) ≤ w 2 * w g ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul (g ^ (n + 1)) g
    simp only [Nat.cast_ofNat] at hm
    have e : δ (g ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * g ^ (n + 1) * δ g =
        (δ (g ^ (n + 1) * g) - g ^ (n + 1) * δ g - g * δ (g ^ (n + 1))) +
          g * (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ (w g) (n + 1)]
    · rw [map_mul]
      calc w g * w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g)
          ≤ w g * (w 2 * w g ^ (n + 1)) := mul_le_mul' le_rfl ih
        _ = w 2 * w g ^ (n + 1 + 1) := by rw [pow_succ (w g) (n + 1)]; ac_rfl

theorem artin_galois_lt_lem_348 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x < w y) : w (x / y) < 1 := by
  rw [map_div₀]
  exact (div_lt_one₀ ((Valuation.pos_iff w).mpr hy)).mpr h

theorem artin_galois_lt_lem_616 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0) (h_step_hyp_52604 : D b ≠ 0)
    (hA1 : w (A - 1) < 1) (hA2 : w (A ^ 2 - 1) < 1) (hE : w (A ^ 8 - 1) = w 4) :
    w ((A ^ 8 - 1) * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2)) < 1 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_le_hyp_11598 : (2 : F) ≠ 0 := two_ne_zero
  have h_eq_hyp_5498 : (4 : F) ≠ 0 := by norm_num
  have h_lt_hyp_492 : 0 < w 2 := (Valuation.pos_iff w).mpr h_le_hyp_11598
  have h_step_hyp_21354 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have h_lt_hyp_1182 : 0 < w 4 := (Valuation.pos_iff w).mpr h_eq_hyp_5498
  have h_step_hyp_4904 : A ^ 8 - 1 ≠ 0 := by
    intro h
    rw [h, map_zero] at hE
    exact absurd hE.symm (ne_of_gt h_lt_hyp_1182)
  have hP0 : b ^ 8 ≠ 0 := pow_ne_zero _ hb
  set E := A ^ 8 - 1 with h_step_hyp_46612
  set P := b ^ 8 with h_step_hyp_50862
  have hDE : D E = 8 * A ^ 7 * D A := by
    rw [h_step_hyp_46612, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have h_eq_hyp_7458 : D P = 8 * b ^ 7 * D b := by
    rw [h_step_hyp_50862, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have h_step_hyp_32036 : D (P * E) = P * (8 * A ^ 7 * D A) + E * (8 * b ^ 7 * D b) := by
    rw [Derivation.leibniz, hDE, h_eq_hyp_7458, smul_eq_mul, smul_eq_mul]
  have key : E * symbol D δ (P * E) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2) =
      (δ E / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) / 2 +
        (δ (P * E) - P * δ E - E * δ P) / (4 * P) +
        E * (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) / (4 * P) := by
    unfold symbol
    rw [h_step_hyp_32036]
    rw [h_step_hyp_50862]
    field_simp
    push_cast
    ring
  rw [key]
  have hr := (core_arithmetic_eq_lem_21646 K F w δ h2 hap).2 A hA1
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
  · apply artin_galois_lt_lem_348 w h_le_hyp_11598
    refine lt_of_le_of_lt hr (max_lt ?_ (max_lt ?_ ?_))
    · rw [map_mul]; exact mul_lt_of_lt_one_right h_lt_hyp_492 hA2
    · rw [h_step_hyp_21354]; exact mul_lt_of_lt_one_right h_lt_hyp_492 h2
    · rw [hE, h_step_hyp_21354]; exact mul_lt_of_lt_one_right h_lt_hyp_492 h2
  · apply artin_galois_lt_lem_348 w (mul_ne_zero h_eq_hyp_5498 hP0)
    have hm := hap.mul P E
    simp only [Nat.cast_ofNat] at hm
    refine lt_of_le_of_lt hm ?_
    rw [map_mul, hE]
    have hpos : 0 < w P * w 4 := mul_pos ((Valuation.pos_iff w).mpr hP0) h_lt_hyp_1182
    calc w 2 * (w P * w 4) < w P * w 4 := mul_lt_of_lt_one_left hpos h2
      _ = w 4 * w P := mul_comm _ _
  · apply artin_galois_lt_lem_348 w (mul_ne_zero h_eq_hyp_5498 hP0)
    have hp : w (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 :=
      artin_galois_le_lem_2600 hap b 7
    rw [map_mul, map_mul, hE]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_lt hp ?_) h_lt_hyp_1182
    have hpos : 0 < w P := (Valuation.pos_iff w).mpr hP0
    rw [h_step_hyp_50862, map_pow] at hpos ⊢
    exact mul_lt_of_lt_one_left hpos h2

theorem artin_galois_lt_lem_670 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0)
    (h_step_hyp_52604 : D b ≠ 0) (hμ : w (D A / A) ≤ w 4 * w (D b / b)) :
    w (2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b)) < 1 := by
  have h_ne_zero_hyp_608 : D b / b ≠ 0 := div_ne_zero h_step_hyp_52604 hb
  have combinatorics_graph_ne_zero_lem_98 : 0 < w (D b / b) := (Valuation.pos_iff w).mpr h_ne_zero_hyp_608
  have h_step_hyp_21354 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  have e : 2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b) =
      2 * ((δ' A - δ A - φ * D A) / A) -
        2 * ((D A / A) / (D b / b)) * ((δ' b - δ b - φ * D b) / b) := by
    unfold symbol
    field_simp
    ring
  rw [e]
  have hq : ∀ g, g ≠ 0 → w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := fun g hg => by
    rw [map_div₀]
    exact (div_le_iff₀ ((Valuation.pos_iff w).mpr hg)).mpr (hc g)
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul]
    exact mul_lt_one' h2 (lt_of_le_of_lt (hq A hA) h2)
  · rw [map_mul, map_mul]
    have hy : w ((D A / A) / (D b / b)) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ combinatorics_graph_ne_zero_lem_98).mpr (le_trans hμ (mul_le_of_le_one_left (zero_le') h_step_hyp_21354))
    refine mul_lt_one' ?_ (lt_of_le_of_lt (hq b hb) h2)
    exact lt_of_le_of_lt (mul_le_of_le_one_right (zero_le') hy) h2

theorem artin_galois_lt_lem_926 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : IsArtinGaloisPropPred148 S c X) (d : S.Dir) :
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_438 D c * (artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c)) < X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, matrix_linear_le_lem_662, -, h_exp_le_hyp_68, hnb, -, deriv_sum_eq_of_diff_lem_2, hnn, h_step_hyp_22772⟩ := hC
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have h_le_hyp_11598 : (2 : F) ≠ 0 := two_ne_zero
  have h_eq_hyp_5498 : (4 : F) ≠ 0 := by norm_num
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  have h_lt_hyp_492 : 0 < S.polynomial_rings_lt_lem_158 2 := (Valuation.pos_iff _).mpr h_le_hyp_11598
  have h_step_hyp_21354 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 := by rw [← map_mul]; norm_num
  have h_lt_hyp_1182 : 0 < S.polynomial_rings_lt_lem_158 4 := (Valuation.pos_iff _).mpr h_eq_hyp_5498
  have h_lt_hyp_238 : S.polynomial_rings_lt_lem_158 4 < 1 := by rw [h_step_hyp_21354]; exact mul_lt_one' core_arithmetic_exists_lem_718 core_arithmetic_exists_lem_718
  have h_le_hyp_15196 : 0 < X := zero_lt_iff.mpr hX
  have h_le_hyp_2822 : ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 S.δ0 := S.matrix_linear_eq_lem_1908
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have h := hφ g
    simp only [Nat.cast_ofNat] at h
    exact h
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 c = S.polynomial_rings_lt_lem_158 (c 3) := h_exp_le_hyp_68.symm
  have h_le_hyp_3630 : 0 < S.polynomial_rings_lt_lem_158 (c 1) := (Valuation.pos_iff _).mpr h1
  have h_lt_hyp_222 : 0 < S.polynomial_rings_lt_lem_158 (c 3) := (Valuation.pos_iff _).mpr h3
  have h_le_hyp_1108 : S.polynomial_rings_lt_lem_158 (c 1) ≤ S.polynomial_rings_lt_lem_158 (c 3) := by
    rw [← hnA]
    exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (c i)) (Finset.mem_univ 1)
  set A := c 0 / c 1 with h_step_hyp_60346
  set b := c 1 / c 3 with h_step_hyp_54758
  have h_ne_zero_hyp_1368 : A ≠ 0 := div_ne_zero h0 h1
  have polynomial_rings_eq_lem_496 : b ≠ 0 := div_ne_zero h1 h3
  have h_step_hyp_3576 : S.polynomial_rings_lt_lem_158 A = 1 := by rw [h_step_hyp_60346, map_div₀, matrix_linear_le_lem_662, div_self (ne_of_gt h_le_hyp_3630)]
  have hwb : S.polynomial_rings_lt_lem_158 b ≤ 1 := by
    rw [h_step_hyp_54758, map_div₀]
    exact (div_le_one₀ h_lt_hyp_222).mpr h_le_hyp_1108
  have h_le_hyp_10988 : c 0 = A * c 1 := by rw [h_step_hyp_60346]; field_simp
  have h_ne_zero_hyp_1604 : c 1 = b * c 3 := by rw [h_step_hyp_54758]; field_simp
  have h_le_hyp_5712 : artinGaloisDef_438 D c = 2 * b ^ 4 * lam D c ^ 2 := rfl
  have hat : ∀ δ, artinGaloisDef_228 D δ c = 2 * symbol D δ A b / lam D c := fun δ => rfl
  have polynomial_rings_lt_lem_106 : artinGaloisDef_668 c = (A ^ 4 - 1) / 2 := rfl
  have hbe : artinGaloisDef_44 c / c 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    unfold artinGaloisDef_44
    rw [h_step_hyp_60346, h_step_hyp_54758]
    field_simp
  have h_step_hyp_13406 : coreArithmeticDef_576 D S.δ0 c =
      artinGaloisDef_44 c * lam D c * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (2 * c 1 ^ 4 * c 3 ^ 4) := by
    unfold coreArithmeticDef_576
    rw [hbe]
  clear_value A b
  have h_eq_hyp_4000 : mvpoly_poly_coeff_ne_zero_lem D c 3 1 = c 3 ^ 2 * D b := by
    unfold mvpoly_poly_coeff_ne_zero_lem
    rw [h_ne_zero_hyp_1604, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h_ne_zero_hyp_928 : mvpoly_poly_coeff_ne_zero_lem D c 1 0 = c 1 ^ 2 * D A := by
    unfold mvpoly_poly_coeff_ne_zero_lem
    rw [h_le_hyp_10988, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h_step_hyp_27208 : D b ≠ 0 := by
    intro h
    apply hs.core_arithmetic_exists_lem_1016 3 1 (by decide)
    rw [h_eq_hyp_4000, h, mul_zero]
  have h_ne_zero_hyp_800 : D A ≠ 0 := by
    intro h
    apply hs.core_arithmetic_exists_lem_1016 1 0 (by decide)
    rw [h_ne_zero_hyp_928, h, mul_zero]
  have val_fld_4140 : lam D c = D b / b := by
    unfold lam
    rw [h_eq_hyp_4000, h_ne_zero_hyp_1604]
    field_simp
  rw [val_fld_4140] at h_le_hyp_5712 hat h_step_hyp_13406
  have hE : S.polynomial_rings_lt_lem_158 (A ^ 8 - 1) = S.polynomial_rings_lt_lem_158 4 := by
    have h := hnb
    unfold absDef IsCoreArithmeticEqPred at h
    rw [matrix_linear_le_lem_662, max_self, hnA] at h
    have h' : S.polynomial_rings_lt_lem_158 (b ^ 8 * (A ^ 8 - 1)) = S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 (b ^ 8) := by
      rw [← hbe, map_div₀, map_pow, h, h_step_hyp_54758, map_pow, map_div₀]
    rw [map_mul, mul_comm (S.polynomial_rings_lt_lem_158 4)] at h'
    exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 8 polynomial_rings_eq_lem_496)) h'
  have h_val_hyp_170 : ∀ x : F, S.polynomial_rings_lt_lem_158 x ≤ 1 → S.polynomial_rings_lt_lem_158 (x - 1) ≤ 1 := fun x hx =>
    le_trans (Valuation.map_sub _ _ _) (max_le hx (le_of_eq (map_one _)))
  have h_step_hyp_15458 : ∀ x : F, S.polynomial_rings_lt_lem_158 2 < S.polynomial_rings_lt_lem_158 x → S.polynomial_rings_lt_lem_158 (x + 2) = S.polynomial_rings_lt_lem_158 x := fun x hx =>
    Valuation.map_add_eq_of_lt_left _ hx
  have hA1 : S.polynomial_rings_lt_lem_158 (A - 1) < 1 := by
    by_contra coeff_ne_zero_of_val_lem
    have e1 : S.polynomial_rings_lt_lem_158 (A - 1) = 1 := le_antisymm (h_val_hyp_170 A (le_of_eq h_step_hyp_3576)) (not_lt.mp coeff_ne_zero_of_val_lem)
    have g : ∀ y : F, S.polynomial_rings_lt_lem_158 y = 1 → S.polynomial_rings_lt_lem_158 (y + 2) = 1 := fun y hy => by
      rw [h_step_hyp_15458 y (by rw [hy]; exact core_arithmetic_exists_lem_718), hy]
    have e2 : S.polynomial_rings_lt_lem_158 (A ^ 2 - 1) = 1 := by
      rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul, e1, g _ e1, one_mul]
    have matrix_linear_eq_lem_662 : S.polynomial_rings_lt_lem_158 (A ^ 4 - 1) = 1 := by
      rw [show A ^ 4 - 1 = (A ^ 2 - 1) * ((A ^ 2 - 1) + 2) by ring, map_mul, e2, g _ e2, one_mul]
    have witt_subspace_eq_lem_2668 : S.polynomial_rings_lt_lem_158 (A ^ 8 - 1) = 1 := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, matrix_linear_eq_lem_662, g _ matrix_linear_eq_lem_662, one_mul]
    rw [hE] at witt_subspace_eq_lem_2668
    exact absurd witt_subspace_eq_lem_2668 (ne_of_lt h_lt_hyp_238)
  have hA2 : S.polynomial_rings_lt_lem_158 (A ^ 2 - 1) < 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul]
    exact mul_lt_one' hA1 (Valuation.map_add_lt _ hA1 core_arithmetic_exists_lem_718)
  have val_fld_5760 : S.polynomial_rings_lt_lem_158 (A ^ 4 - 1) ≤ S.polynomial_rings_lt_lem_158 2 := by
    by_contra coeff_ne_zero_of_val_lem
    have hgt := not_le.mp coeff_ne_zero_of_val_lem
    have e : S.polynomial_rings_lt_lem_158 (A ^ 8 - 1) = S.polynomial_rings_lt_lem_158 (A ^ 4 - 1) * S.polynomial_rings_lt_lem_158 (A ^ 4 - 1) := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, h_step_hyp_15458 _ hgt]
    rw [hE, h_step_hyp_21354] at e
    have hlt : S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 < S.polynomial_rings_lt_lem_158 (A ^ 4 - 1) * S.polynomial_rings_lt_lem_158 (A ^ 4 - 1) :=
      mul_lt_mul'' hgt hgt zero_le' zero_le'
    exact absurd e (ne_of_lt hlt)
  have h_step_hyp_17694 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_668 c) ≤ 1 := by
    rw [polynomial_rings_lt_lem_106, map_div₀]
    exact (div_le_one₀ h_lt_hyp_492).mpr val_fld_5760
  have hμ : S.polynomial_rings_lt_lem_158 (D A / A) ≤ S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 (D b / b) := by
    have hn1 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c := by
      unfold polynomial_rings_eq_lem_2
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have he1 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 3 1) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
      unfold tensor_liouville_eq_lem
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
        (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    have mvpoly_poly_tot_deg_le_lem_206 := le_trans (mul_le_mul' hn1 he1) hnn
    rw [hnA, ← deriv_sum_eq_of_diff_lem_2] at mvpoly_poly_tot_deg_le_lem_206
    have hP : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1 / c 3 ^ 2 * (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2)) ≤ S.polynomial_rings_lt_lem_158 (2 * card_iff_lem_12 D c) := by
      rw [map_mul, map_mul, map_div₀, map_div₀, map_pow]
      exact mvpoly_poly_tot_deg_le_lem_206
    have h_step_hyp_18944 : mvpoly_poly_coeff_ne_zero_lem D c 0 1 = - (c 1 ^ 2 * D A) := by
      rw [← h_ne_zero_hyp_928]
      unfold mvpoly_poly_coeff_ne_zero_lem
      ring
    have coreArithmeticDef_2274 : 2 * card_iff_lem_12 D c = -(mvpoly_poly_coeff_ne_zero_lem D c 0 1 / c 3 ^ 2 * (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2)) *
        (D b / b * (A ^ 8 - 1) * b / (A * (D A / A))) := by
      rw [h_step_hyp_18944, h_eq_hyp_4000]
      unfold card_iff_lem_12 artinGaloisDef_44
      rw [val_fld_4140, h_le_hyp_10988, h_ne_zero_hyp_1604]
      field_simp
    have hP0 : 0 < S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1 / c 3 ^ 2 * (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2)) := by
      rw [Valuation.pos_iff, h_step_hyp_18944, h_eq_hyp_4000]
      have n1 : c 1 ^ 2 * D A ≠ 0 := mul_ne_zero (pow_ne_zero _ h1) h_ne_zero_hyp_800
      have polynomial_rings_not_lem_24 : c 3 ^ 2 * D b ≠ 0 := mul_ne_zero (pow_ne_zero _ h3) h_step_hyp_27208
      exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr n1) (pow_ne_zero _ h3))
        (div_ne_zero polynomial_rings_not_lem_24 (pow_ne_zero _ h3))
    generalize hQ : mvpoly_poly_coeff_ne_zero_lem D c 0 1 / c 3 ^ 2 * (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2) = Q at hP coreArithmeticDef_2274 hP0
    generalize IsConvexMeasureExistsPred82 : D b / b * (A ^ 8 - 1) * b / (A * (D A / A)) = Z at coreArithmeticDef_2274
    rw [coreArithmeticDef_2274, map_mul, Valuation.map_neg] at hP
    have h_le_hyp_66 : 1 ≤ S.polynomial_rings_lt_lem_158 Z := by
      rw [← mul_le_mul_iff_right₀ hP0, mul_one]
      exact hP
    rw [← IsConvexMeasureExistsPred82, map_div₀, map_mul, map_mul, map_mul, h_step_hyp_3576, one_mul, hE] at h_le_hyp_66
    have hμp : 0 < S.polynomial_rings_lt_lem_158 (D A / A) := (Valuation.pos_iff _).mpr (div_ne_zero h_ne_zero_hyp_800 h_ne_zero_hyp_1368)
    rw [le_div_iff₀ hμp, one_mul] at h_le_hyp_66
    calc S.polynomial_rings_lt_lem_158 (D A / A) ≤ S.polynomial_rings_lt_lem_158 (D b / b) * S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 b := h_le_hyp_66
      _ ≤ S.polynomial_rings_lt_lem_158 (D b / b) * S.polynomial_rings_lt_lem_158 4 := mul_le_of_le_one_right zero_le' hwb
      _ = S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 (D b / b) := mul_comm _ _
  have h_step_hyp_34242 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_438 D c) = X := by
    have e : artinGaloisDef_438 D c * (A ^ 8 - 1) = 4 * card_iff_lem_12 D c := by
      rw [h_le_hyp_5712]
      unfold card_iff_lem_12 artinGaloisDef_44
      rw [val_fld_4140, h_le_hyp_10988, h_ne_zero_hyp_1604]
      field_simp
      ring
    have e' := congrArg S.polynomial_rings_lt_lem_158 e
    rw [map_mul, map_mul, hE, deriv_sum_eq_of_diff_lem_2, mul_comm] at e'
    exact mul_left_cancel₀ (ne_of_gt h_lt_hyp_1182) e'
  have hm := artin_galois_lt_lem_616 core_arithmetic_eq_lem_21646 D S.polynomial_rings_lt_lem_158 S.δ0 core_arithmetic_exists_lem_718 h_le_hyp_2822 A b h_ne_zero_hyp_1368 polynomial_rings_eq_lem_496 h_step_hyp_27208 hA1 hA2 hE
  have hY : S.polynomial_rings_lt_lem_158 ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) < 1 := by
    have e : coreArithmeticDef_576 D S.δ0 c = artinGaloisDef_438 D c *
        ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) := by
      rw [h_step_hyp_13406, h_le_hyp_5712]
      generalize symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b = s
      unfold artinGaloisDef_44
      rw [h_le_hyp_10988, h_ne_zero_hyp_1604]
      field_simp
      ring
    have h := h_step_hyp_22772
    rw [e, map_mul, h_step_hyp_34242] at h
    exact (mul_lt_mul_iff_right₀ h_le_hyp_15196).mp (by rw [mul_one]; exact h)
  rw [← hat S.δ0] at hm
  rw [← polynomial_rings_lt_lem_106] at hm
  have h_diff_hyp : S.polynomial_rings_lt_lem_158 (A ^ 8 * artinGaloisDef_228 D S.δ0 c + artinGaloisDef_668 c) < 1 := by
    have e : A ^ 8 * artinGaloisDef_228 D S.δ0 c + artinGaloisDef_668 c =
        (A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
          ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
            (A ^ 8 * artinGaloisDef_228 D S.δ0 c + artinGaloisDef_668 c)) := by ring
    rw [e]
    exact Valuation.map_sub_lt _ hY hm
  have h_ne_zero_hyp_1240 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_228 D S.δ0 c) ≤ 1 := by
    have e : A ^ 8 * artinGaloisDef_228 D S.δ0 c =
        (A ^ 8 * artinGaloisDef_228 D S.δ0 c + artinGaloisDef_668 c) - artinGaloisDef_668 c := by ring
    have h := le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt h_diff_hyp) h_step_hyp_17694)
    rw [← e, map_mul, map_pow, h_step_hyp_3576, one_pow, one_mul] at h
    exact h
  have hs0 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_228 D S.δ0 c + artinGaloisDef_668 c) < 1 := by
    have e : artinGaloisDef_228 D S.δ0 c + artinGaloisDef_668 c =
        (A ^ 8 * artinGaloisDef_228 D S.δ0 c + artinGaloisDef_668 c) -
          (A ^ 8 - 1) * artinGaloisDef_228 D S.δ0 c := by ring
    rw [e]
    refine Valuation.map_sub_lt _ h_diff_hyp ?_
    rw [map_mul, hE]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le' h_ne_zero_hyp_1240) h_lt_hyp_238
  have hdir := artin_galois_lt_lem_670 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ core_arithmetic_exists_lem_718 hc A b h_ne_zero_hyp_1368 polynomial_rings_eq_lem_496 h_step_hyp_27208 hμ
  rw [← hat S.δ0, ← hat (S.δ d)] at hdir
  have artin_galois_eq_lem_3870 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c) < 1 := by
    have e : artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c =
        (artinGaloisDef_228 D S.δ0 c + artinGaloisDef_668 c) +
          (artinGaloisDef_228 D (S.δ d) c - artinGaloisDef_228 D S.δ0 c) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hs0 hdir
  rw [map_mul, h_step_hyp_34242]
  exact mul_lt_of_lt_one_right h_le_hyp_15196 artin_galois_eq_lem_3870

theorem artin_galois_lt_lem_394 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  have h1 : w (x - 1) ≤ 1 := Valuation.map_sub_le w hx (by rw [Valuation.map_one])
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hs : w ((x - 1) ^ 2) < 1 := by
    rw [e]
    refine Valuation.map_sub_lt w h ?_
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  push_neg at hc
  rw [Valuation.map_pow, sq] at hs
  exact absurd hs (not_lt.mpr (one_le_mul hc hc))

theorem artin_galois_lt_lem_192 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  have hp : ∀ n : ℕ, w (x ^ n) ≤ 1 := fun n => by
    rw [Valuation.map_pow]; exact pow_le_one' hx n
  have h4 : w (x ^ 4 - 1) < 1 :=
    artin_galois_lt_lem_394 w h2 (hp 4) (by rw [← pow_mul]; exact h)
  have h2' : w (x ^ 2 - 1) < 1 :=
    artin_galois_lt_lem_394 w h2 (hp 2) (by rw [← pow_mul]; exact h4)
  exact artin_galois_lt_lem_394 w h2 hx h2'

theorem artin_galois_eq_lem_7790 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (h : w (x - 1) < 1) : w x = 1 := by
  have e : x = 1 - (1 - x) := by ring
  have h' : w (1 - x) < w 1 := by rw [Valuation.map_sub_swap, Valuation.map_one]; exact h
  rw [e, Valuation.map_sub_eq_of_lt_left w h', Valuation.map_one]

theorem artin_galois_lt_lem_948 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : w (x - 1) < 1) (hy : w (y - 1) < 1) : w (x * y - 1) < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt w ?_ hx
  rw [Valuation.map_mul, artin_galois_eq_lem_7790 w hx, one_mul]
  exact hy

theorem artin_galois_lt_lem_92 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) : w (x⁻¹ - 1) < 1 := by
  have h1 := artin_galois_eq_lem_7790 w hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at h1
    exact zero_ne_one h1
  have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [e, Valuation.map_mul, Valuation.map_neg, Valuation.map_inv, h1, inv_one, mul_one]
  exact hx

theorem artin_galois_lt_lem_796 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) (n : ℕ) : w (x ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact artin_galois_lt_lem_948 w ih hx

theorem artin_galois_lt_lem_244 {X y z : Γ} (hX : X ≠ 0) (hz : z ≤ X * y) (hy : y < 1) : z < X :=
  lt_of_le_of_lt hz (mul_lt_of_lt_one_right (zero_lt_iff.mpr hX) hy)

theorem artin_galois_lt_lem_106 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : IsArtinGaloisPropPred148 S c X) (d : S.Dir) :
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_1428 D (S.δ d) c) < X := by
  have hH := artin_galois_lt_lem_926 core_arithmetic_eq_lem_21646 D S c X hC d
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, matrix_linear_le_lem_662, h_step_hyp_25644, h_exp_le_hyp_68, hnb, hXe, deriv_sum_eq_of_diff_lem_2, hnn, -⟩ := hC
  have hap : ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 (S.δ d) := artin_galois_prop_lem_2120 S d
  have hE := artin_galois_le_lem_1762 D S.polynomial_rings_lt_lem_158 (S.δ d) c hap (hs.ne 0) (hs.ne 1) (hs.ne 3)
  have ht : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have h_eq_hyp_4000 : mvpoly_poly_coeff_ne_zero_lem D c 3 1 ≠ 0 := hs.core_arithmetic_exists_lem_1016 3 1 (by decide)
  have hl : lam D c ≠ 0 := div_ne_zero h_eq_hyp_4000 (mul_ne_zero h1 h3)
  have key : artinGaloisDef_1428 D (S.δ d) c =
      artinGaloisDef_438 D c * artinGaloisDef_228 D (S.δ d) c ^ 2 *
          ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) +
        8 * (mvpolyPolyMvpolyDef D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6 -
        4 * (mvpolyPolyMvpolyDef D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          (2 * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 3 1 * artinGaloisDef_228 D (S.δ d) c) / c 2 ^ 6 -
        artinGaloisDef_664 D c / 2 * (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) := by
    have hm : polynomial_rings_eq_lem D (S.δ d) (core_arithmetic_prop_lem_170 c) 0 = 4 * mvpolyPolyMvpolyDef D c (S.δ d ∘ c) 2 := by
      unfold polynomial_rings_eq_lem
      rw [artin_galois_eq_lem_4316]
    have h_step_hyp_50530 : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 1 3 = mvpoly_poly_coeff_ne_zero_lem D c 3 1 := rfl
    have h_step_hyp_8356 : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) 2 3 = mvpoly_poly_coeff_ne_zero_lem D c 0 1 := rfl
    have h_le_hyp_12198 : mvpoly_poly_coeff_ne_zero_lem D c 1 0 = - mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by unfold mvpoly_poly_coeff_ne_zero_lem; ring
    have a0 : core_arithmetic_prop_lem_170 c 0 = c 2 := rfl
    have a1 : core_arithmetic_prop_lem_170 c 1 = c 3 := rfl
    have a2 : core_arithmetic_prop_lem_170 c 2 = c 0 := rfl
    unfold artinGaloisDef_1428 coreArithmeticDef_394
    rw [hm, h_step_hyp_50530, h_step_hyp_8356, a0, a1, a2]
    simp only [artinGaloisDef_438, artinGaloisDef_228, artinGaloisDef_664, lam, h_le_hyp_12198]
    generalize mvpolyPolyMvpolyDef D c (S.δ d ∘ c) 2 = mvpolyPolySumDef_62
    generalize symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) = IsMatrixSumEqPred2
    generalize mvpoly_poly_coeff_ne_zero_lem D c 0 1 = Q
    generalize mvpoly_poly_coeff_ne_zero_lem D c 3 1 = P at h_eq_hyp_4000 ⊢
    field_simp
    ring
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := by rw [← h_exp_le_hyp_68]; exact (Valuation.ne_zero_iff _).mpr h3
  have hN : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 c := zero_lt_iff.mpr val_fld_4070
  have ha0 : S.polynomial_rings_lt_lem_158 (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c = S.polynomial_rings_lt_lem_158 (c 1) := by
    unfold IsCoreArithmeticEqPred
    rw [matrix_linear_le_lem_662, max_self, div_mul_cancel₀ _ val_fld_4070]
  have hep : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := by
    intro i j
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hnn' : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0) ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := by
    have h_le_hyp_12198 : mvpoly_poly_coeff_ne_zero_lem D c 1 0 = - mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by unfold mvpoly_poly_coeff_ne_zero_lem; ring
    rw [h_le_hyp_12198, Valuation.map_neg]
    unfold polynomial_rings_eq_lem_2
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
    exact le_max_left _ _
  have h4 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, Valuation.map_pow]
  have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 8 = S.polynomial_rings_lt_lem_158 2 ^ 3 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, Valuation.map_pow]
  have h_lt_hyp_1026 : S.polynomial_rings_lt_lem_158 4 < 1 := by
    rw [h4, sq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ht.le) ht
  have h_ne_zero_hyp_1594 : S.polynomial_rings_lt_lem_158 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have hbe : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) = S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 (c 1) ^ 8 := by
    have h := hnb
    unfold absDef at h
    rw [div_eq_iff (pow_ne_zero 8 val_fld_4070)] at h
    rw [h, ← hem, mul_pow, mul_assoc]
  have h_le_hyp_6678 : S.polynomial_rings_lt_lem_158 (c 1) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c :=
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (c i)) (Finset.mem_univ 1)
  have he1 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ≤ 1 := by
    unfold IsCoreArithmeticEqPred
    rw [matrix_linear_le_lem_662, max_self, div_le_one₀ hN]
    exact h_le_hyp_6678
  have hp0 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≠ 0 := by
    intro h
    apply hX
    rw [hXe, h]
    simp
  have h_le_hyp_5050 : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
    have h := mul_le_mul' hnn (le_refl (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c)⁻¹)
    rw [mul_inv_cancel_right₀ hp0, hXe] at h
    refine le_trans h ?_
    have e : S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2) * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c)⁻¹ =
        (S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c) * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) *
          (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c)⁻¹) := by
      rw [sq]; ac_rfl
    rw [e, mul_inv_cancel₀ hp0, mul_one]
    exact mul_le_of_le_one_left' (mul_le_one' (mul_le_one' ht.le ht.le) he1)
  have h_step_hyp_43438 : card_iff_lem_12 D c = artinGaloisDef_438 D c *
      (artinGaloisDef_668 c ^ 2 + artinGaloisDef_668 c) := by
    unfold card_iff_lem_12 artinGaloisDef_438 artinGaloisDef_668 artinGaloisDef_44
    field_simp
    ring
  have haI : artinGaloisDef_668 c ^ 2 + artinGaloisDef_668 c = artinGaloisDef_44 c / (4 * c 1 ^ 8) := by
    unfold artinGaloisDef_668 artinGaloisDef_44
    field_simp
    ring
  have polynomial_rings_lt_lem_106 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_668 c ^ 2 + artinGaloisDef_668 c) = 1 := by
    rw [haI, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, hbe]
    exact div_self (mul_ne_zero h_ne_zero_hyp_1594 (pow_ne_zero 8 ha0))
  have h_le_hyp_5712 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_438 D c) = X := by
    rw [← deriv_sum_eq_of_diff_lem_2, h_step_hyp_43438, Valuation.map_mul, polynomial_rings_lt_lem_106, mul_one]
  have h_step_hyp_42772 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_668 c) ≤ 1 := by
    by_contra hc
    push_neg at hc
    have e : artinGaloisDef_668 c ^ 2 + artinGaloisDef_668 c =
        artinGaloisDef_668 c * (artinGaloisDef_668 c + 1) := by ring
    have matrix_linear_le_lem_250 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_668 c + 1) = S.polynomial_rings_lt_lem_158 (artinGaloisDef_668 c) :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hc)
    rw [e, Valuation.map_mul, matrix_linear_le_lem_250] at polynomial_rings_lt_lem_106
    exact absurd polynomial_rings_lt_lem_106 (ne_of_gt (lt_of_lt_of_le hc (le_mul_of_one_le_right' hc.le)))
  have polynomial_rings_eq_lem_2194 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c) < 1 := by
    rw [Valuation.map_mul, h_le_hyp_5712] at hH
    by_contra hc
    push_neg at hc
    exact absurd hH (not_lt.mpr (le_mul_of_one_le_right' hc))
  have hat : S.polynomial_rings_lt_lem_158 (artinGaloisDef_228 D (S.δ d) c) ≤ 1 := by
    have e : artinGaloisDef_228 D (S.δ d) c =
        (artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c) - artinGaloisDef_668 c := by ring
    rw [e]
    exact Valuation.map_sub_le _ polynomial_rings_eq_lem_2194.le h_step_hyp_42772
  have hAv : S.polynomial_rings_lt_lem_158 (c 0 / c 1) = 1 := by rw [Valuation.map_div, matrix_linear_le_lem_662, div_self ha0]
  have h_step_hyp_51472 : S.polynomial_rings_lt_lem_158 ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = artinGaloisDef_44 c / c 1 ^ 8 := by unfold artinGaloisDef_44; field_simp
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, mul_div_assoc,
      div_self (pow_ne_zero 8 ha0), mul_one]
    exact h_lt_hyp_1026
  have hA : S.polynomial_rings_lt_lem_158 (c 0 / c 1 - 1) < 1 := artin_galois_lt_lem_192 S.polynomial_rings_lt_lem_158 ht hAv.le h_step_hyp_51472
  have h_step_hyp_31994 : S.polynomial_rings_lt_lem_158 (c 2 / c 3) = 1 := by
    rw [Valuation.map_div, h_step_hyp_25644, h_exp_le_hyp_68, div_self val_fld_4070]
  have h_step_hyp_54350 : S.polynomial_rings_lt_lem_158 ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = artinGaloisDef_44 c / c 3 ^ 8 := by
      unfold artinGaloisDef_44
      field_simp
      linear_combination -hs.eq
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, h_exp_le_hyp_68, div_lt_one₀ (pow_pos hN 8)]
    calc S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 (c 1) ^ 8 ≤ S.polynomial_rings_lt_lem_158 4 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 := by gcongr
      _ < norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) h_lt_hyp_1026
  have hB : S.polynomial_rings_lt_lem_158 (c 2 / c 3 - 1) < 1 := artin_galois_lt_lem_192 S.polynomial_rings_lt_lem_158 ht h_step_hyp_31994.le h_step_hyp_54350
  have hR : S.polynomial_rings_lt_lem_158 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) < 1 :=
    artin_galois_lt_lem_948 S.polynomial_rings_lt_lem_158 (artin_galois_lt_lem_796 S.polynomial_rings_lt_lem_158 hA 2)
      (artin_galois_lt_lem_796 S.polynomial_rings_lt_lem_158 (artin_galois_lt_lem_92 S.polynomial_rings_lt_lem_158 hB) 6)
  have hQ : S.polynomial_rings_lt_lem_158 (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < 1 :=
    Valuation.map_add_lt _ ht (artin_galois_lt_lem_948 S.polynomial_rings_lt_lem_158
      (artin_galois_lt_lem_796 S.polynomial_rings_lt_lem_158 (artin_galois_lt_lem_92 S.polynomial_rings_lt_lem_158 hA) 6)
      (artin_galois_lt_lem_796 S.polynomial_rings_lt_lem_158 (artin_galois_lt_lem_92 S.polynomial_rings_lt_lem_158 hB) 6))
  have htp : ∀ n : ℕ, S.polynomial_rings_lt_lem_158 2 ^ (n + 1) < 1 := fun n => by
    rw [pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' ht.le n)) ht
  have h_lt_hyp_462 : 0 < S.polynomial_rings_lt_lem_158 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hK : S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) ^ 2 = X * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 6 := by
    rw [hXe]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have h_mem_hyp_680 : S.polynomial_rings_lt_lem_158 (mvpolyPolyMvpolyDef D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
      S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) := by
    refine le_trans hE (mul_le_mul' le_rfl (max_le ?_ ?_))
    · rw [matrix_linear_le_lem_662]
      calc S.polynomial_rings_lt_lem_158 (c 1) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 3 1) ≤ S.polynomial_rings_lt_lem_158 (c 1) * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) := by
            gcongr
            exact hep 3 1
        _ = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
            rw [← hem]
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [h_exp_le_hyp_68]
      calc norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c * (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) := by
            gcongr
        _ ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) := by gcongr
        _ = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have combinatoricsGraphDef_132 : S.polynomial_rings_lt_lem_158 (2 * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 3 1 * artinGaloisDef_228 D (S.δ d) c) ≤
      S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, matrix_linear_le_lem_662]
    calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (c 1) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 3 1) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_228 D (S.δ d) c) ≤
          S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (c 1) * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) * 1 := by
          gcongr
          exact hep 3 1
      _ = S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul, mul_one]
          ac_rfl
  have val_fld_5822 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_438 D c * artinGaloisDef_228 D (S.δ d) c ^ 2 *
      ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < X := by
    refine artin_galois_lt_lem_244 hX ?_ hR
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, h_le_hyp_5712]
    calc X * S.polynomial_rings_lt_lem_158 (artinGaloisDef_228 D (S.δ d) c) ^ 2 *
          S.polynomial_rings_lt_lem_158 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) ≤
          X * 1 * S.polynomial_rings_lt_lem_158 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by
          gcongr
          exact pow_le_one' hat 2
      _ = X * S.polynomial_rings_lt_lem_158 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by rw [mul_one]
  have val_fld_6406 : S.polynomial_rings_lt_lem_158 (8 * (mvpolyPolyMvpolyDef D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, h_dvd_hyp_98, h_step_hyp_25644,
      div_lt_iff₀ (pow_pos hN 6)]
    refine artin_galois_lt_lem_244 (mul_ne_zero hX (pow_ne_zero 6 val_fld_4070)) ?_ (htp 3)
    calc S.polynomial_rings_lt_lem_158 2 ^ 3 * S.polynomial_rings_lt_lem_158 (mvpolyPolyMvpolyDef D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 ≤
          S.polynomial_rings_lt_lem_158 2 ^ 3 * (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3)) ^ 2 := by
          gcongr
      _ = S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) ^ 2 * S.polynomial_rings_lt_lem_158 2 ^ (3 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 6 * S.polynomial_rings_lt_lem_158 2 ^ (3 + 1) := by rw [hK]
  have val_fld_5644 : S.polynomial_rings_lt_lem_158 (4 * (mvpolyPolyMvpolyDef D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
      (2 * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 3 1 * artinGaloisDef_228 D (S.δ d) c) / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, h4, h_step_hyp_25644,
      div_lt_iff₀ (pow_pos hN 6)]
    refine artin_galois_lt_lem_244 (mul_ne_zero hX (pow_ne_zero 6 val_fld_4070)) ?_ (htp 2)
    calc S.polynomial_rings_lt_lem_158 2 ^ 2 * S.polynomial_rings_lt_lem_158 (mvpolyPolyMvpolyDef D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          S.polynomial_rings_lt_lem_158 (2 * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 3 1 * artinGaloisDef_228 D (S.δ d) c) ≤
          S.polynomial_rings_lt_lem_158 2 ^ 2 * (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3)) *
          (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3)) := by
          gcongr
      _ = S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) ^ 2 * S.polynomial_rings_lt_lem_158 2 ^ (2 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 6 * S.polynomial_rings_lt_lem_158 2 ^ (2 + 1) := by rw [hK]
  have val_fld_1524 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_664 D c / 2 *
      (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1))) < X := by
    refine artin_galois_lt_lem_244 hX ?_ hQ
    rw [Valuation.map_mul]
    refine mul_le_mul' ?_ le_rfl
    have e : artinGaloisDef_664 D c = mvpoly_poly_coeff_ne_zero_lem D c 3 1 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 * c 0 ^ 7 / (c 1 ^ 6 * c 3 ^ 5) := by
      unfold artinGaloisDef_664 lam
      field_simp
    rw [Valuation.map_div, div_le_iff₀ h_lt_hyp_462, e, Valuation.map_div, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, matrix_linear_le_lem_662, h_exp_le_hyp_68, div_le_iff₀ (mul_pos (pow_pos (zero_lt_iff.mpr ha0) 6)
        (pow_pos hN 5))]
    calc S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 3 1) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0) * S.polynomial_rings_lt_lem_158 (c 1) ^ 7 ≤
          (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) * (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) * S.polynomial_rings_lt_lem_158 (c 1) ^ 7 := by
          gcongr
          exact hep 3 1
      _ = polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (c 1) * (S.polynomial_rings_lt_lem_158 (c 1) ^ 6 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ S.polynomial_rings_lt_lem_158 2 * X * norm_le_lem S.polynomial_rings_lt_lem_158 c * (S.polynomial_rings_lt_lem_158 (c 1) ^ 6 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 4) := by gcongr
      _ = X * S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 (c 1) ^ 6 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 5) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
  rw [key]
  exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ (Valuation.map_add_lt _ val_fld_5822 val_fld_6406) val_fld_5644) val_fld_1524

theorem artin_galois_eq_lem_5128 {F : Type} [Field F] [CharZero F] (h_step_hyp_12146 h_step_hyp_5238 s MatrixLinearNs2444 a1 tt e1 MatrixLinearNs1366 : F)
    (h_le_hyp_5712 : MatrixLinearNs2444 ≠ 0) (hsub : h_step_hyp_12146 - h_step_hyp_5238 = 2 * s) (hs : s = MatrixLinearNs2444 * (a1 ^ 2 + a1))
    (he : e1 = MatrixLinearNs1366 / 2 - MatrixLinearNs2444 * tt ^ 2 - h_step_hyp_5238 / 2) :
    h_step_hyp_12146 = 2 * (MatrixLinearNs1366 / 2 + MatrixLinearNs2444 * a1 + 2 * a1 * (MatrixLinearNs2444 * (tt + a1)) - (MatrixLinearNs2444 * (tt + a1)) ^ 2 / MatrixLinearNs2444 - e1) := by
  have h : (MatrixLinearNs2444 * (tt + a1)) ^ 2 / MatrixLinearNs2444 = MatrixLinearNs2444 * (tt + a1) ^ 2 := by
    field_simp
  rw [h, he]
  linear_combination (norm := skip) hsub + 2 * hs
  field_simp
  ring

theorem artin_galois_eq_lem_8964 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    card_iff_lem_12 D c = artinGaloisDef_438 D c * (artinGaloisDef_668 c ^ 2 + artinGaloisDef_668 c) := by
  unfold card_iff_lem_12 artinGaloisDef_44 artinGaloisDef_438 artinGaloisDef_668
  field_simp
  ring

theorem artin_galois_eq_lem_7002 {F : Type} [Field F] [CharZero F] (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) :
    artinGaloisDef_668 c ^ 2 + artinGaloisDef_668 c = artinGaloisDef_44 c / (4 * c 1 ^ 8) := by
  unfold artinGaloisDef_668 artinGaloisDef_44
  field_simp
  ring

theorem artin_galois_eq_lem_7104 {F : Type} [Field F] [CharZero F] (c : Fin 4 → F) :
    2 * artinGaloisDef_668 c = (c 0 / c 1) ^ 4 - 1 := by
  unfold artinGaloisDef_668
  field_simp


theorem artin_galois_le_lem_1092 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : IsArtinGaloisPropPred148 S c X)
    (d : S.Dir) (hR : CombinatoricsGraphNs72 D (S.w d) (S.δ d) c)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) c ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (hnd : (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2) ^ 2 < IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c) :
    S.w d (IsArtinGaloisLtPred48 D c) ≤ S.polynomial_rings_lt_lem_158 2 * X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hH := artin_galois_lt_lem_926 core_arithmetic_eq_lem_21646 D S c X hC d
  have hI := artin_galois_lt_lem_106 core_arithmetic_eq_lem_21646 D S c X hC d
  obtain ⟨hs, hX, matrix_linear_eq_lem_1488, -, matrix_linear_le_lem_662, h2n, -, hnb, -, deriv_sum_eq_of_diff_lem_2, -, -⟩ := hC
  have core_arithmetic_exists_lem_718 : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := artin_galois_eq_lem_9376 S d
  have h_step_hyp_44336 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  have h_ne_zero_hyp_740 : S.polynomial_rings_lt_lem_158 (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_lt_hyp_884 : 0 < S.polynomial_rings_lt_lem_158 (2 : F) := lt_of_le_of_ne zero_le (Ne.symm h_ne_zero_hyp_740)
  have h_norm_lt_hyp_42 : 0 < X := lt_of_le_of_ne zero_le (Ne.symm hX)
  have hc : ∀ i, S.polynomial_rings_lt_lem_158 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hs.ne i)
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := by rw [← h2n]; exact hc 2
  have hmax : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) = S.polynomial_rings_lt_lem_158 (c 1) := by rw [matrix_linear_le_lem_662, max_self]
  have hbe : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) = S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 (c 1) ^ 8 := by
    have h := hnb
    unfold absDef IsCoreArithmeticEqPred at h
    rw [hmax, div_pow, mul_div_assoc', div_left_inj' (pow_ne_zero 8 hnA)] at h
    exact h
  have h_ne_zero_hyp_1594 : S.polynomial_rings_lt_lem_158 (4 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have h_le_hyp_5712 : artinGaloisDef_438 D c ≠ 0 := by
    simp [artinGaloisDef_438, lam, hs.ne, hs.core_arithmetic_exists_lem_1016 3 1 (by decide)]
  have h_step_hyp_36442 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_438 D c) = X := by
    have h := deriv_sum_eq_of_diff_lem_2
    rw [artin_galois_eq_lem_8964 D c (hs.ne 1) (hs.ne 3), map_mul,
      artin_galois_eq_lem_7002 c (hs.ne 1), map_div₀, map_mul, map_pow, hbe,
      div_self (mul_ne_zero h_ne_zero_hyp_1594 (pow_ne_zero 8 (hc 1))), mul_one] at h
    exact h
  have coreArithmeticDef_2274 := artin_galois_eq_lem_5128 (IsArtinGaloisLtPred48 D c) (artinGaloisDef_664 D c) (card_iff_lem_12 D c) (artinGaloisDef_438 D c)
    (artinGaloisDef_668 c) (artinGaloisDef_228 D (S.δ d) c) (artinGaloisDef_1428 D (S.δ d) c)
    (c 2 * coreArithmeticDef_394 D (S.δ d) (core_arithmetic_prop_lem_170 c)) h_le_hyp_5712 (artin_galois_eq_lem_392 D c hs.ne hs.eq)
    (artin_galois_eq_lem_8964 D c (hs.ne 1) (hs.ne 3)) rfl
  have prop_fld_854 : S.w d (c 2 * coreArithmeticDef_394 D (S.δ d) (core_arithmetic_prop_lem_170 c)) ≤ S.polynomial_rings_lt_lem_158 2 * X := by
    have hA := (artin_galois_le_lem_2364 D (S.w d) (S.δ d) c hs hR).1
    have hz : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) c = coreArithmeticDef_458 D (S.w d) (S.δ d) c := by
      unfold IsCoreArithmeticLePred184
      rw [if_neg (not_le.mpr hnd)]
    have hle : derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 2 c) ≤ coreArithmeticDef_458 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k c)) (Finset.mem_univ 2)
    have hk : coreArithmeticDef_182 2 c = core_arithmetic_prop_lem_170 c := rfl
    have e0 : core_arithmetic_prop_lem_170 c 0 = c 2 := rfl
    have h_eq_hyp_2426 : derivDef_100 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 c) = S.w d (c 2 * coreArithmeticDef_394 D (S.δ d) (core_arithmetic_prop_lem_170 c)) := by
      unfold derivDef_100
      rw [artin_galois_eq_lem_6970, e0, if_pos hA, map_mul, hA]
    rw [← h_eq_hyp_2426, ← hk]
    exact le_trans hle (hz ▸ hN)
  have h_step_hyp_10670 : absDef (S.w d) c < IsCoreArithmeticEqPred (S.w d) c ^ 8 := by
    by_contra hcon
    have h1 := mono_eq_lem_110 (not_lt.mp hcon)
    have hpr : artinGaloisDef_1514 (absDef (S.w d) c) = absDef S.polynomial_rings_lt_lem_158 c := by
      unfold absDef
      rw [map_div₀, map_pow, artin_galois_eq_lem_3766, artin_galois_eq_lem_5804]
    rw [map_pow, artin_galois_eq_lem_4884, hpr, hnb] at h1
    have hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ≠ 0 := by
      unfold IsCoreArithmeticEqPred
      rw [hmax]
      exact div_ne_zero (hc 1) hnA
    have h4 : S.polynomial_rings_lt_lem_158 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_lt_one' h_step_hyp_44336 h_step_hyp_44336
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left
      (pow_pos (lt_of_le_of_ne zero_le (Ne.symm hem)) 8) h4))
  have hD := artin_galois_le_lem_308 D (S.w d) (S.δ d) c X hs (artin_galois_lt_lem_146 S d) hR h_step_hyp_10670 IsConvexMeasureExistsPred82 hnd
  have h3 : S.polynomial_rings_lt_lem_158 (2 * artinGaloisDef_668 c * (artinGaloisDef_438 D c *
      (artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c))) < X := by
    have h1 : S.polynomial_rings_lt_lem_158 ((c 0 / c 1) ^ 4 - 1) ≤ 1 := Valuation.map_sub_le _
      (by rw [map_pow, map_div₀, matrix_linear_le_lem_662, div_self (hc 1), one_pow]) (by rw [map_one])
    rw [map_mul, artin_galois_eq_lem_7104]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hH
  have h4 : S.polynomial_rings_lt_lem_158 ((artinGaloisDef_438 D c *
      (artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c)) ^ 2 / artinGaloisDef_438 D c) < X := by
    rw [map_div₀, map_pow, h_step_hyp_36442, div_lt_iff₀ h_norm_lt_hyp_42, pow_two]
    exact mul_lt_mul'' hH hH zero_le zero_le
  have hN2 : S.w d (c 2 * coreArithmeticDef_394 D (S.δ d) (core_arithmetic_prop_lem_170 c) / 2) ≤ X := by
    rw [map_div₀, core_arithmetic_exists_lem_718, div_le_iff₀ h_lt_hyp_884, mul_comm X]
    exact prop_fld_854
  rw [coreArithmeticDef_2274, map_mul, core_arithmetic_exists_lem_718]
  gcongr
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ hN2 hD) (artin_galois_lt_lem_754 S d _ matrix_linear_eq_lem_1488 h3).le)
    (artin_galois_lt_lem_754 S d _ matrix_linear_eq_lem_1488 h4).le) (artin_galois_lt_lem_754 S d _ matrix_linear_eq_lem_1488 hI).le

theorem artin_galois_lt_lem_400 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) {X : Γ} (hX : IsPolynomialRingsIffPred48 X = 0)
    (h : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 2 * X) : S.w d g < S.polynomial_rings_lt_lem_158 2 * X := by
  by_contra hc
  have h1 := mono_eq_lem_110 (not_lt.mp hc)
  rw [map_mul, artin_galois_eq_zero_lem_448 hX, artin_galois_eq_zero_lem_448 (S.prop_fld_810 2),
    artin_galois_eq_lem_3766] at h1
  exact absurd h (not_lt.mpr h1)

theorem artin_galois_eq_lem_9370 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    artinGaloisDef_1514 (absDef (S.w d) b) = absDef S.polynomial_rings_lt_lem_158 b := by
  unfold absDef
  rw [map_div₀, map_pow, artin_galois_eq_lem_3766, artin_galois_eq_lem_5804]

theorem artin_galois_eq_lem_5276 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) :
    c 0 * coreArithmeticDef_1270 D δ c / 2 = c 0 ^ 8 * polynomial_rings_eq_lem D δ c 2 ^ 2 / (2 * c 2 ^ 14) +
      artinGaloisDef_664 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) +
      card_iff_lem_12 D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) := by
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  unfold coreArithmeticDef_1270 artinGaloisDef_664 card_iff_lem_12 lam artinGaloisDef_44 mvpoly_poly_coeff_ne_zero_lem
  field_simp
  ring

theorem artin_galois_eq_lem_2184 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0)
    (hl : lam D c ≠ 0) :
    c 0 ^ 8 * polynomial_rings_eq_lem D δ c 2 ^ 2 / (2 * c 2 ^ 14) + card_iff_lem_12 D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) =
      c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 * (artinGaloisDef_438 D c * artinGaloisDef_668 c) +
      c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (artinGaloisDef_438 D c * (artinGaloisDef_228 D δ c + artinGaloisDef_668 c) *
            (artinGaloisDef_228 D δ c + artinGaloisDef_668 c) -
          2 * artinGaloisDef_668 c *
            (artinGaloisDef_438 D c * (artinGaloisDef_228 D δ c + artinGaloisDef_668 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (artinGaloisDef_438 D c * artinGaloisDef_228 D δ c) *
            artinGaloisDef_228 D δ c) +
      8 * c 0 ^ 8 * (mvpolyPolyMvpolyDef D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) *
        (mvpolyPolyMvpolyDef D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * artinGaloisDef_228 D δ c) / c 2 ^ 14 := by
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  unfold polynomial_rings_eq_lem card_iff_lem_12 artinGaloisDef_44 artinGaloisDef_438 artinGaloisDef_668 artinGaloisDef_228
  generalize mvpolyPolyMvpolyDef D c (δ ∘ c) 2 = m
  generalize symbol D δ (c 0 / c 1) (c 1 / c 3) = y
  generalize hL : lam D c = L at hl ⊢
  field_simp
  ring

theorem artin_galois_prop_lem_390 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : IsArtinGaloisPropPred148 S c X)
    (d : S.Dir) (hR : CombinatoricsGraphNs72 D (S.w d) (S.δ d) c)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) c ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (hnd : (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2) ^ 2 < IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c) (hV : IsCoreArithmeticEqPred (S.w d) c < 1) :
    S.w d (artinGaloisDef_664 D c) < S.polynomial_rings_lt_lem_158 2 * X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have val_fld_5594 := hC
  obtain ⟨hs, hX, h_eq_hyp_3738, h_step_hyp_14068, matrix_linear_le_lem_662, h_step_hyp_60864, h_step_hyp_19020, h_ne_zero_hyp_1982, hXe, deriv_sum_eq_of_diff_lem_2, hnn, h_step_hyp_22772⟩ := hC
  have coeff_ne_zero_of_val_lem := hs.ne
  have h_mem_hyp_2742 : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := by rw [← h_step_hyp_19020]; exact (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 3)
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_lt_hyp_1952 : S.polynomial_rings_lt_lem_158 2 < 1 := by rw [← artin_galois_eq_lem_9376 S d]; exact artin_galois_lt_lem_146 S d
  have h_le_hyp_15196 : 0 < X := zero_lt_iff.mpr hX
  have hep : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold tensor_liouville_eq_lem
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 h_mem_hyp_2742)]
  obtain ⟨-, -, -, h_ne_zero_hyp_598⟩ := artin_galois_le_lem_2364 D S.polynomial_rings_lt_lem_158 S.δ0 c hs h_step_hyp_14068
  have hc0 : S.polynomial_rings_lt_lem_158 (c 0) = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    unfold IsCoreArithmeticEqPred; rw [← matrix_linear_le_lem_662, max_self, div_mul_cancel₀ _ h_mem_hyp_2742]
  have hc1 : S.polynomial_rings_lt_lem_158 (c 1) = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c := matrix_linear_le_lem_662 ▸ hc0
  rcases lt_or_eq_of_le h_ne_zero_hyp_598 with hlt | heq1
  ·
    apply artin_galois_lt_lem_400 S d _ h_eq_hyp_3738
    have hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ≠ 0 := by
      intro h; rw [h, zero_mul] at hc0; exact (coeff_ne_zero_of_val_lem 0) ((Valuation.zero_iff _).mp hc0)
    have core_arithmetic_prop_lem_2528 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_664 D c) = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 3 1) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) *
        (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) := by
      unfold artinGaloisDef_664 lam
      simp only [map_mul, map_div₀, map_pow]
      rw [hc0, hc1, h_step_hyp_19020]
      field_simp
    have h31 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 3 1) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 h_mem_hyp_2742))]; exact hep 3 1
    have h_step_hyp_48100 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 ≤ polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c := by
      have e : mvpoly_poly_coeff_ne_zero_lem D c 1 0 = - mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by unfold mvpoly_poly_coeff_ne_zero_lem; ring
      unfold polynomial_rings_eq_lem_2
      rw [e, Valuation.map_neg, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 h_mem_hyp_2742))]
      exact le_max_left _ _
    calc S.polynomial_rings_lt_lem_158 (artinGaloisDef_664 D c) ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) := by
          rw [core_arithmetic_prop_lem_2528, mul_assoc]
          exact mul_le_mul_right (by rw [mul_comm (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c)]; exact mul_le_mul' h31 h_step_hyp_48100) _
      _ ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * (S.polynomial_rings_lt_lem_158 2 * X) := mul_le_mul_right hnn _
      _ < S.polynomial_rings_lt_lem_158 2 * X := mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero core_arithmetic_exists_lem_718 hX)) hlt
  ·
    have hH := artin_galois_lt_lem_926 core_arithmetic_eq_lem_21646 D S c X val_fld_5594 d
    rw [heq1, one_mul] at hc0 hc1
    rw [heq1, one_pow, mul_one] at h_ne_zero_hyp_1982
    rw [heq1, one_mul] at hXe
    have h_step_hyp_21354 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 := by rw [← map_mul]; norm_num
    have h_lt_hyp_238 : S.polynomial_rings_lt_lem_158 4 < 1 := by
      rw [h_step_hyp_21354]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h_lt_hyp_1952.le) h_lt_hyp_1952
    have h_ne_zero_hyp_506 : S.polynomial_rings_lt_lem_158 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
    have h_lt_hyp_1610 : S.polynomial_rings_lt_lem_158 8 < 1 := by
      rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_lt_hyp_238.le) h_lt_hyp_1952
    have hbe : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) = S.polynomial_rings_lt_lem_158 4 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 := by
      unfold absDef at h_ne_zero_hyp_1982; rwa [div_eq_iff (pow_ne_zero 8 h_mem_hyp_2742)] at h_ne_zero_hyp_1982
    have h_step_hyp_51472 : S.polynomial_rings_lt_lem_158 ((c 0 / c 1) ^ 8 - 1) = S.polynomial_rings_lt_lem_158 4 := by
      have e : (c 0 / c 1) ^ 8 - 1 = artinGaloisDef_44 c / c 1 ^ 8 := by
        have := coeff_ne_zero_of_val_lem 1
        unfold artinGaloisDef_44; field_simp
      rw [e, map_div₀, map_pow, hbe, hc1]
      field_simp
    have h_le_hyp_5712 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_438 D c) = X := by
      have e : card_iff_lem_12 D c = artinGaloisDef_438 D c * (((c 0 / c 1) ^ 8 - 1) / 4) := by
        have := coeff_ne_zero_of_val_lem 1
        have := coeff_ne_zero_of_val_lem 3
        unfold card_iff_lem_12 artinGaloisDef_44 artinGaloisDef_438; field_simp; ring
      rw [e, map_mul, map_div₀, h_step_hyp_51472, div_self h_ne_zero_hyp_506, mul_one] at deriv_sum_eq_of_diff_lem_2
      exact deriv_sum_eq_of_diff_lem_2
    have polynomial_rings_lt_lem_106 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_668 c) ≤ 1 := by
      have e : artinGaloisDef_668 c * (artinGaloisDef_668 c + 1) = ((c 0 / c 1) ^ 8 - 1) / 4 := by
        unfold artinGaloisDef_668; ring
      have h1 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_668 c * (artinGaloisDef_668 c + 1)) = 1 := by
        rw [e, map_div₀, h_step_hyp_51472, div_self h_ne_zero_hyp_506]
      by_contra hc
      have hc' := not_le.mp hc
      have h2 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_668 c + 1) = S.polynomial_rings_lt_lem_158 (artinGaloisDef_668 c) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hc')
      rw [map_mul, h2] at h1
      have h3 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_668 c) ≤
          S.polynomial_rings_lt_lem_158 (artinGaloisDef_668 c) * S.polynomial_rings_lt_lem_158 (artinGaloisDef_668 c) :=
        le_mul_of_one_le_left' hc'.le
      exact (lt_of_lt_of_le hc' h3).ne' h1
    have hk : S.polynomial_rings_lt_lem_158 (artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c) < 1 := by
      have h := hH
      rw [map_mul, h_le_hyp_5712] at h
      exact (mul_lt_mul_iff_right₀ h_le_hyp_15196).mp (by rwa [mul_one])
    have htA : S.polynomial_rings_lt_lem_158 (artinGaloisDef_228 D (S.δ d) c) ≤ 1 := by
      have e : artinGaloisDef_228 D (S.δ d) c =
          (artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c) - artinGaloisDef_668 c := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hk.le polynomial_rings_lt_lem_106)
    have hT : S.polynomial_rings_lt_lem_158 (artinGaloisDef_438 D c * (artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c) *
            (artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c) -
          2 * artinGaloisDef_668 c *
            (artinGaloisDef_438 D c * (artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (artinGaloisDef_438 D c * artinGaloisDef_228 D (S.δ d) c) *
            artinGaloisDef_228 D (S.δ d) c) < X := by
      apply Valuation.map_add_lt
      · apply Valuation.map_sub_lt
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hk.le) hH
        · rw [map_mul, map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one' h_lt_hyp_1952.le polynomial_rings_lt_lem_106)) hH
      · rw [map_mul, map_mul, h_step_hyp_51472, map_mul, h_le_hyp_5712]
        calc S.polynomial_rings_lt_lem_158 4 * (X * S.polynomial_rings_lt_lem_158 (artinGaloisDef_228 D (S.δ d) c)) *
              S.polynomial_rings_lt_lem_158 (artinGaloisDef_228 D (S.δ d) c) ≤ S.polynomial_rings_lt_lem_158 4 * X := by
              rw [mul_assoc]
              exact mul_le_mul_right (le_trans (mul_le_of_le_one_right' htA)
                (mul_le_of_le_one_right' htA)) _
          _ < X := mul_lt_of_lt_one_left h_le_hyp_15196 h_lt_hyp_238
    have hP0 : S.polynomial_rings_lt_lem_158 (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [hc0, hc1, h_step_hyp_60864, h_step_hyp_19020]
      field_simp
    have h_step_hyp_50318 := artin_galois_lt_lem_754 S d (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (artinGaloisDef_438 D c * (artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c) *
            (artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c) -
          2 * artinGaloisDef_668 c *
            (artinGaloisDef_438 D c * (artinGaloisDef_228 D (S.δ d) c + artinGaloisDef_668 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (artinGaloisDef_438 D c * artinGaloisDef_228 D (S.δ d) c) *
            artinGaloisDef_228 D (S.δ d) c)) h_eq_hyp_3738 (by rw [map_mul, hP0, one_mul]; exact hT)
    have h_step_hyp_4904 := artin_galois_le_lem_1762 D S.polynomial_rings_lt_lem_158 (S.δ d) c (artin_galois_prop_lem_2120 S d) (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1)
      (coeff_ne_zero_of_val_lem 3)
    have hM : norm_le_lem S.polynomial_rings_lt_lem_158 c * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) =
        norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
      rw [pow_two]; ac_rfl
    have hε : S.polynomial_rings_lt_lem_158 (mvpolyPolyMvpolyDef D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
        S.polynomial_rings_lt_lem_158 2 * (norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) := by
      rw [← hM]
      refine le_trans h_step_hyp_4904 (mul_le_mul_right (max_le ?_ ?_) _)
      · rw [hc0]; exact mul_le_mul_right (hep 3 1) _
      · rw [h_step_hyp_19020]; exact mul_le_mul_right (hep 1 0) _
    have val_fld_4140 : S.polynomial_rings_lt_lem_158 (lam D c) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
      unfold lam
      rw [map_div₀, map_mul, hc1, h_step_hyp_19020, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero h_mem_hyp_2742 h_mem_hyp_2742)),
        ← pow_two]
      exact hep 3 1
    have det_eq_lem_132 : S.polynomial_rings_lt_lem_158 (c 0 * c 1 * c 3 * lam D c * artinGaloisDef_228 D (S.δ d) c) ≤
        norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
      simp only [map_mul]
      rw [hc0, hc1, h_step_hyp_19020]
      exact le_trans (mul_le_mul' (mul_le_mul_right val_fld_4140 _) htA) (le_of_eq (mul_one _))
    have hε2 : S.polynomial_rings_lt_lem_158 (mvpolyPolyMvpolyDef D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
        c 0 * c 1 * c 3 * lam D c * artinGaloisDef_228 D (S.δ d) c) ≤
        norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hε (mul_le_of_le_one_left' h_lt_hyp_1952.le)) det_eq_lem_132)
    have h_step_hyp_60436 : S.polynomial_rings_lt_lem_158 (8 * c 0 ^ 8 * (mvpolyPolyMvpolyDef D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
        (mvpolyPolyMvpolyDef D c (S.δ d ∘ c) 2 + c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * artinGaloisDef_228 D (S.δ d) c) / c 2 ^ 14) < X := by
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hc0, h_step_hyp_60864]
      calc _ ≤ S.polynomial_rings_lt_lem_158 8 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 *
            (S.polynomial_rings_lt_lem_158 2 * (norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c)) *
            (norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 14 := by
            rw [div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 14 h_mem_hyp_2742))]
            exact mul_le_mul' (mul_le_mul_right hε _) hε2
        _ = S.polynomial_rings_lt_lem_158 8 * X := by rw [hXe]; field_simp
        _ < X := mul_lt_of_lt_one_left h_le_hyp_15196 h_lt_hyp_1610
    have h_tot_deg_le_hyp_34 := artin_galois_lt_lem_754 S d _ h_eq_hyp_3738 h_step_hyp_60436
    obtain ⟨h_step_hyp_43548, h_step_hyp_42088, -, -⟩ := artin_galois_le_lem_2364 D (S.w d) (S.δ d) c hs hR
    have hn : norm_le_lem (S.w d) c ≠ 0 := by rw [← h_step_hyp_42088]; exact (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 3)
    have h_step_hyp_10670 : absDef (S.w d) c < IsCoreArithmeticEqPred (S.w d) c ^ 8 := by
      by_contra hc
      have h := mono_eq_lem_110 (not_lt.mp hc)
      rw [map_pow, artin_galois_eq_lem_4884, heq1, one_pow, artin_galois_eq_lem_9370, h_ne_zero_hyp_1982] at h
      exact absurd h (not_le.mpr h_lt_hyp_238)
    have hcd : S.w d (c 0) = S.w d (c 1) := by
      by_contra hc
      have h : absDef (S.w d) c = IsCoreArithmeticEqPred (S.w d) c ^ 8 := by
        unfold absDef IsCoreArithmeticEqPred artinGaloisDef_44
        rw [div_pow]
        congr 1
        rcases lt_or_gt_of_ne hc with hl | hl
        · rw [Valuation.map_sub_eq_of_lt_right _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_right hl.le]
        · rw [Valuation.map_sub_eq_of_lt_left _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_left hl.le]
      exact absurd h (ne_of_lt h_step_hyp_10670)
    have h_step_hyp_26430 : S.w d (c 0) = IsCoreArithmeticEqPred (S.w d) c * norm_le_lem (S.w d) c := by
      unfold IsCoreArithmeticEqPred; rw [← hcd, max_self, div_mul_cancel₀ _ hn]
    have h_step_hyp_43600 : S.w d (c 1) = IsCoreArithmeticEqPred (S.w d) c * norm_le_lem (S.w d) c := hcd ▸ h_step_hyp_26430
    have he : IsCoreArithmeticEqPred (S.w d) c ≠ 0 := by
      intro h; rw [h, zero_mul] at h_step_hyp_26430; exact (coeff_ne_zero_of_val_lem 0) ((Valuation.zero_iff _).mp h_step_hyp_26430)
    have h_step_hyp_20138 : S.w d (c 0) ≠ norm_le_lem (S.w d) c := by
      rw [h_step_hyp_26430]; exact ne_of_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr hn) hV)
    have h_eq_hyp_2426 : norm_le_lem (S.w d) c * S.w d (coreArithmeticDef_1270 D (S.δ d) c) ≤ S.polynomial_rings_lt_lem_158 2 * X := by
      have hz : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) c = coreArithmeticDef_458 D (S.w d) (S.δ d) c := by
        unfold IsCoreArithmeticLePred184; rw [if_neg (not_le.mpr hnd)]
      have h1 : derivDef_100 D (S.w d) (S.δ d) c ≤ coreArithmeticDef_458 D (S.w d) (S.δ d) c := by
        unfold coreArithmeticDef_458
        exact Finset.le_sup (f := fun k => derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k c)) (Finset.mem_univ 0)
      unfold derivDef_100 at h1
      rw [if_neg h_step_hyp_20138, if_pos h_step_hyp_43548] at h1
      exact le_trans h1 (hz ▸ hN)
    have h_le_hyp_4568 := artin_galois_le_lem_308 D (S.w d) (S.δ d) c X hs (artin_galois_lt_lem_146 S d) hR h_step_hyp_10670 IsConvexMeasureExistsPred82 hnd
    have core_arithmetic_eq_lem_1284 : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 *
        (artinGaloisDef_438 D c * artinGaloisDef_668 c)) < X := by
      have h_step_hyp_15192 : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14) = IsCoreArithmeticEqPred (S.w d) c ^ 8 := by
        simp only [map_div₀, map_mul, map_pow]
        rw [h_step_hyp_26430, h_step_hyp_43600, h_step_hyp_43548, h_step_hyp_42088]
        field_simp
      rw [map_mul, h_step_hyp_15192]
      exact lt_of_le_of_lt (mul_le_mul_right h_le_hyp_4568 _)
        (mul_lt_of_lt_one_left h_le_hyp_15196 (pow_lt_one₀ zero_le' hV (by norm_num)))
    have h_step_hyp_23630 : S.w d (c 0 * coreArithmeticDef_1270 D (S.δ d) c / 2) < X := by
      rw [map_div₀, map_mul, h_step_hyp_26430, artin_galois_eq_lem_9376, mul_assoc]
      calc IsCoreArithmeticEqPred (S.w d) c * (norm_le_lem (S.w d) c * S.w d (coreArithmeticDef_1270 D (S.δ d) c)) / S.polynomial_rings_lt_lem_158 2 ≤
            IsCoreArithmeticEqPred (S.w d) c * (S.polynomial_rings_lt_lem_158 2 * X) / S.polynomial_rings_lt_lem_158 2 :=
            (div_le_div_iff_of_pos_right (zero_lt_iff.mpr core_arithmetic_exists_lem_718)).mpr (mul_le_mul_right h_eq_hyp_2426 _)
        _ = IsCoreArithmeticEqPred (S.w d) c * X := by field_simp
        _ < X := mul_lt_of_lt_one_left h_le_hyp_15196 hV
    have h_step_hyp_33862 : S.w d (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [h_step_hyp_26430, h_step_hyp_43600, h_step_hyp_43548, h_step_hyp_42088]
      field_simp
    have hl : lam D c ≠ 0 := div_ne_zero (hs.core_arithmetic_exists_lem_1016 3 1 (by decide)) (mul_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
    have coreArithmeticDef_2274 := artin_galois_eq_lem_5276 D (S.δ d) c coeff_ne_zero_of_val_lem
    have mvpoly_poly_submodule_exists_lem_6 := artin_galois_eq_lem_2184 D (S.δ d) c coeff_ne_zero_of_val_lem hl
    have e1 : artinGaloisDef_664 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) =
        c 0 * coreArithmeticDef_1270 D (S.δ d) c / 2 - (c 0 ^ 8 * polynomial_rings_eq_lem D (S.δ d) c 2 ^ 2 / (2 * c 2 ^ 14) +
          card_iff_lem_12 D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14)) := by
      rw [coreArithmeticDef_2274]; ring
    have hlt : S.w d (artinGaloisDef_664 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6))) < X := by
      rw [e1, mvpoly_poly_submodule_exists_lem_6]
      exact Valuation.map_sub_lt _ h_step_hyp_23630 (Valuation.map_add_lt _ (Valuation.map_add_lt _ core_arithmetic_eq_lem_1284 h_step_hyp_50318) h_tot_deg_le_hyp_34)
    rw [map_mul, h_step_hyp_33862, mul_one] at hlt
    have e2 : artinGaloisDef_664 D c = 2 * (artinGaloisDef_664 D c / 2) := by ring
    rw [e2, map_mul, artin_galois_eq_lem_9376]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr core_arithmetic_exists_lem_718)

end ArtinGaloisNs1790

theorem artin_galois_prop_lem_1006 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : IsArtinGaloisPropPred148 S c X)
    (h_mem_hyp_3354 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = 1 → IsArtinGaloisPropPred148 S (core_arithmetic_prop_lem_170 c) X)
    (d : S.Dir) (hR : CombinatoricsGraphNs72 D (S.w d) (S.δ d) c) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c ≤ X ^ 2)
    (hN : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) c ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (h_eq_hyp_5188 : IsCoreArithmeticEqPred (S.w d) c = 1 → IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 c) = IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c ∧
      IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 c) = IsCoreArithmeticLePred184 D (S.w d) (S.δ d) c) :
    S.w d (artinGaloisDef_664 D c) ≤ S.polynomial_rings_lt_lem_158 2 * X ∧ S.w d (IsArtinGaloisLtPred48 D c) ≤ S.polynomial_rings_lt_lem_158 2 * X ∧
      (IsCoreArithmeticEqPred (S.w d) c < 1 → S.w d (artinGaloisDef_664 D c) < S.polynomial_rings_lt_lem_158 2 * X) ∧
      (IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 c) < 1 → S.w d (IsArtinGaloisLtPred48 D c) < S.polynomial_rings_lt_lem_158 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : CoreArithmeticOneNs D c := hC.1
  have hX : X ≠ 0 := hC.2.1
  have core_arithmetic_exists_lem_718 := artin_galois_eq_lem_9376 S d
  obtain ⟨-, -, h_dvd_hyp_70, hem⟩ := ArtinGaloisNs1790.artin_galois_le_lem_2364 D (S.w d) (S.δ d) c hs hR
  have hna : ¬ IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 c) < 1 := by rw [h_dvd_hyp_70]; exact lt_irrefl 1
  by_cases h_le_hyp_13234 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c ≤ (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2) ^ 2
  · obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := ArtinGaloisNs1790.artin_galois_le_lem_2986 D (S.w d) (S.δ d) c X hs
      (artin_galois_lt_lem_146 S d) hX hR IsConvexMeasureExistsPred82 (by rw [core_arithmetic_exists_lem_718]; exact hN) h_le_hyp_13234
    rw [core_arithmetic_exists_lem_718] at t1 t2 matrix_linear_le_lem_2088
    exact ⟨t1, t2, matrix_linear_le_lem_2088, fun h => absurd h hna⟩
  · push_neg at h_le_hyp_13234
    have t2 := ArtinGaloisNs1790.artin_galois_le_lem_1092 core_arithmetic_eq_lem_21646 D S c X hC d hR IsConvexMeasureExistsPred82 hN h_le_hyp_13234
    have matrix_linear_le_lem_2088 := fun h => ArtinGaloisNs1790.artin_galois_prop_lem_390 core_arithmetic_eq_lem_21646 D S c X hC d hR IsConvexMeasureExistsPred82 hN h_le_hyp_13234 h
    refine ⟨?_, t2, matrix_linear_le_lem_2088, fun h => absurd h hna⟩
    rcases lt_or_eq_of_le hem with h | h
    · exact le_of_lt (matrix_linear_le_lem_2088 h)
    · have h_eq_hyp_5986 := h_mem_hyp_3354 (artin_galois_eq_lem_520 S d c h)
      obtain ⟨h_le_hyp_3974, hep⟩ := ArtinGaloisNs1790.artin_galois_eq_lem_3742 D (S.w d) (S.δ d) c hs hR h
      obtain ⟨hz2, h_le_hyp_13008⟩ := h_eq_hyp_5188 h
      have h_step_hyp_410 : (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 c) * tensor_liouville_eq_lem D (S.w d) (core_arithmetic_prop_lem_170 c)) ^ 2) ^ 2 <
          IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 c) := by
        rw [h_dvd_hyp_70, hep, hz2, ← h]
        exact h_le_hyp_13234
      have := ArtinGaloisNs1790.artin_galois_le_lem_1092 core_arithmetic_eq_lem_21646 D S (core_arithmetic_prop_lem_170 c) X h_eq_hyp_5986 d h_le_hyp_3974
        (by rw [hz2]; exact IsConvexMeasureExistsPred82) (by rw [h_le_hyp_13008]; exact hN) h_step_hyp_410
      rwa [artin_galois_eq_lem_4094 D c hs.ne, Valuation.map_neg] at this

theorem artin_galois_eq_lem_512 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D (core_arithmetic_prop_lem_170 c))
    (hR : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 c)) : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = 1 := by
  obtain ⟨h2, -, -, -⟩ := ArtinGaloisNs1790.artin_galois_le_lem_2364 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 c) hs hR
  have h0 : S.polynomial_rings_lt_lem_158 (c 0) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    rw [← artin_galois_eq_lem_3766 S d, ← artin_galois_eq_lem_5804 S d, ← artin_galois_eq_lem_6970]
    exact congrArg artinGaloisDef_1514 h2
  have coeff_ne_zero_of_val_lem : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 2)
  have hm : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun j => S.polynomial_rings_lt_lem_158 (c j)) (Finset.mem_univ 0))
        (Finset.le_sup (f := fun j => S.polynomial_rings_lt_lem_158 (c j)) (Finset.mem_univ 1))
    · rw [← h0]; exact le_max_left _ _
  unfold IsCoreArithmeticEqPred
  rw [hm, div_self coeff_ne_zero_of_val_lem]

theorem ArtinGaloisNs1790 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X)
    (hF : ¬ Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X) (s : Bool)
    (hR : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
    (h2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (hA : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2) (h_le_hyp_13234 : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) = X)
    (heq : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (card_iff_lem_12 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (artinGaloisDef_664 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ S.polynomial_rings_lt_lem_158 2 * X ∧
      S.w d (IsArtinGaloisLtPred48 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ S.polynomial_rings_lt_lem_158 2 * X ∧
      (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < 1 → S.w d (artinGaloisDef_664 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < S.polynomial_rings_lt_lem_158 2 * X) ∧
      (IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (IsArtinGaloisLtPred48 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < S.polynomial_rings_lt_lem_158 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hC := ArtinGaloisNs1790.artin_galois_prop_lem_2662 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN hA
    hB hpos h_le_hyp_13234 hS0 heq
  intro d
  have h_exists_hyp_20 : ∀ q, CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := fun q =>
    (artin_galois_eq_lem_4748 h_card_hyp_78 S a (algebraMap K F z) hz' hs d q).1
  have core_arithmetic_exists_lem_718 := artin_galois_eq_lem_9376 S d
  have hcd : ∀ s', CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s')) →
      IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s')) ≤ X ^ 2 ∧
      IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s')) ≤ S.polynomial_rings_lt_lem_158 2 * X := by
    intro s' h
    obtain ⟨hx2, h_step_hyp_16150, -⟩ := (artin_galois_eq_lem_4748 h_card_hyp_78 S a (algebraMap K F z) hz' hs d (i, s')).2 h
    refine ⟨by rw [← hx2]; exact ht.1.2.2.2 d, ?_⟩
    rw [← h_step_hyp_16150, ← core_arithmetic_exists_lem_718]
    exact ht.2.2.2 d
  have h_eq_hyp_5188 : ∀ s', CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s')) →
      IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s')) = 1 →
      IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s'))) =
        IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s')) ∧
      IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s'))) =
        IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s')) := by
    intro s' h h1
    have hR' := (ArtinGaloisNs1790.artin_galois_eq_lem_3742 D (S.w d) (S.δ d) _ (h_exists_hyp_20 _) h h1).1
    rw [← artin_galois_eq_lem_1212] at hR' ⊢
    obtain ⟨e1, e2, -⟩ := (artin_galois_eq_lem_4748 h_card_hyp_78 S a (algebraMap K F z) hz' hs d (i, !s')).2 hR'
    obtain ⟨f1, f2, -⟩ := (artin_galois_eq_lem_4748 h_card_hyp_78 S a (algebraMap K F z) hz' hs d (i, s')).2 h
    exact ⟨e1.symm.trans f1, e2.symm.trans f2⟩
  have h_mem_hyp_3354 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = 1 →
      IsArtinGaloisPropPred148 S (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) X := fun h1 =>
    ArtinGaloisNs1790.artin_galois_prop_lem_1880 core_arithmetic_eq_lem_21646 D S _ X hC h1
      (by rw [← artin_galois_eq_lem_1212]; exact h_exists_hyp_20 _)
  obtain ⟨s', hR'⟩ := ((h_eq_hyp_8192 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have coeff_ne_zero_of_val_lem := (h_exists_hyp_20 (i, s)).ne
  have heqs := (h_exists_hyp_20 (i, s)).eq
  rcases Bool.eq_or_eq_not s' s with e | e
  · subst e
    obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := artin_galois_prop_lem_1006 core_arithmetic_eq_lem_21646 D S _ X hC h_mem_hyp_3354 d hR' (hcd _ hR').1
      (hcd _ hR').2 (h_eq_hyp_5188 _ hR')
    exact ⟨artin_galois_le_lem_922 S d _ X coeff_ne_zero_of_val_lem heqs t1 t2, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩
  · subst e
    rw [artin_galois_eq_lem_1212] at hR'
    have h_le_hyp_3746 := hcd _ (by rw [artin_galois_eq_lem_1212]; exact hR')
    rw [artin_galois_eq_lem_1212] at h_le_hyp_3746
    have h1 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = 1 :=
      artin_galois_eq_lem_512 S d _ (by rw [← artin_galois_eq_lem_1212]; exact h_exists_hyp_20 _) hR'
    have h_le_hyp_3974 := h_eq_hyp_5188 (!s) (by rw [artin_galois_eq_lem_1212]; exact hR')
    rw [artin_galois_eq_lem_1212] at h_le_hyp_3974
    obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := artin_galois_prop_lem_1006 core_arithmetic_eq_lem_21646 D S _ X (h_mem_hyp_3354 h1)
      (fun _ => by rw [artin_galois_lt_lem_134]; exact hC) d hR' h_le_hyp_3746.1 h_le_hyp_3746.2 h_le_hyp_3974
    rw [artin_galois_eq_lem_6900 D _ coeff_ne_zero_of_val_lem, Valuation.map_neg] at t1 matrix_linear_le_lem_2088
    rw [artin_galois_eq_lem_4094 D _ coeff_ne_zero_of_val_lem, Valuation.map_neg] at t2 matrix_linear_lt_lem_352
    rw [artin_galois_lt_lem_134] at matrix_linear_lt_lem_352
    exact ⟨artin_galois_le_lem_922 S d _ X coeff_ne_zero_of_val_lem heqs t2 t1, t2, t1, matrix_linear_lt_lem_352, matrix_linear_le_lem_2088⟩

theorem artin_galois_iff_lem_34 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ matrixLinearDef_900 γ < matrixLinearDef_900 γ' ∨ (matrixLinearDef_900 γ = matrixLinearDef_900 γ' ∧ IsPolynomialRingsIffPred48 γ' < IsPolynomialRingsIffPred48 γ) := by
  have e : γ < γ' ↔ toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ) < toLex (matrixLinearDef_900 γ', -IsPolynomialRingsIffPred48 γ') := by
    conv_lhs => rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem artin_galois_eq_zero_lem_936 : matrixLinearDef_900 (1 : Γ) = 0 := by
  simp [matrixLinearDef_900]
  rfl

theorem artin_galois_ne_zero_lem_310 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  simp [IsPolynomialRingsIffPred48]
  rfl

theorem artin_galois_eq_lem_2924 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    IsPolynomialRingsIffPred48 (γ * γ') = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  have e : ∀ t : Multiplicative (ℝ ×ₗ ℤ), IsPolynomialRingsIffPred48 (t : Γ) = -(ofLex (Multiplicative.toAdd t)).2 :=
    fun t => by simp [IsPolynomialRingsIffPred48]
  rw [← WithZero.coe_mul, e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem artin_galois_lt_lem_760 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (g : F) {B : Γ} (hB : B ≠ 0) (h_step_hyp_51370 : IsPolynomialRingsIffPred48 B = 0)
    (hle : ∀ d, S.w d g ≤ B) (d0 : S.Dir) (hlt : S.w d0 g < B) : S.polynomial_rings_lt_lem_158 g < B := by
  by_contra IsSumExistsPred28
  push_neg at IsSumExistsPred28
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at IsSumExistsPred28
    exact hB (le_antisymm IsSumExistsPred28 zero_le')
  have h0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  rcases lt_trichotomy (matrixLinearDef_900 B) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g)) with h1 | h1 | h1
  · have : B < S.w d0 g :=
      (artin_galois_iff_lem_34 hB (hd d0)).mpr (Or.inl (by rw [S.size]; exact h1))
    exact absurd (hle d0) (not_le.mpr this)
  · have matrix_linear_eq_lem_1488 : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d g) := fun d => by
      have := (val_iff_lem (hd d) hB (by rw [S.size]; exact h1.symm)).mp (hle d)
      omega
    have h2 := artin_galois_eq_zero_lem_916 S g matrix_linear_eq_lem_1488 d0
    have heq : S.w d0 g = B :=
      prime_spectrum_fin_place_log_height_ne_zero_lem (hd d0) hB (by rw [S.size]; exact h1.symm) (by rw [h2, h_step_hyp_51370])
    exact absurd heq (ne_of_lt hlt)
  · have : S.polynomial_rings_lt_lem_158 g < B := (artin_galois_iff_lem_34 h0 hB).mpr (Or.inl h1)
    exact absurd IsSumExistsPred28 (not_le.mpr this)

theorem artin_galois_lt_lem_836 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {g : F} (h : S.polynomial_rings_lt_lem_158 g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_one
  have h0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rcases (artin_galois_iff_lem_34 h0 one_ne_zero).mp h with h1 | ⟨-, h2⟩
  · exact (artin_galois_iff_lem_34 hd one_ne_zero).mpr (Or.inl (by rw [S.size]; exact h1))
  · rw [S.prop_fld_810, artin_galois_ne_zero_lem_310] at h2
    exact absurd h2 (lt_irrefl 0)

theorem artin_galois_eq_lem_10130 {F : Type} [Field F] (w : Valuation F Γ) {u v : F} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (h : w (u / v - 1) < 1) : w u = w v := by
  have h1 : w (u / v) = 1 := by
    have := w.map_eq_of_sub_lt (x := 1) (y := u / v) (by rwa [map_one])
    rwa [map_one] at this
  have e : u = u / v * v := by field_simp
  rw [e, map_mul, h1, one_mul]

theorem artin_galois_lt_lem_202 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  push_neg at hx
  have matrix_linear_le_lem_250 : ∀ A : F, 1 ≤ w A → w (A + 2) = w A := fun A hA =>
    w.map_add_eq_of_lt_left (lt_of_lt_of_le h2 hA)
  have hm : ∀ A B : F, 1 ≤ w A → 1 ≤ w B → 1 ≤ w (A * B) := fun A B hA hB => by
    rw [map_mul]
    exact one_le_mul hA hB
  have a1 : 1 ≤ w (x - 1 + 2) := by rw [matrix_linear_le_lem_250 _ hx]; exact hx
  have a2 := hm _ _ hx a1
  have a3 : 1 ≤ w ((x - 1) * (x - 1 + 2) + 2) := by rw [matrix_linear_le_lem_250 _ a2]; exact a2
  have polynomial_rings_le_lem_1128 := hm _ _ a2 a3
  have polynomial_rings_le_lem_1056 : 1 ≤ w ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by
    rw [matrix_linear_le_lem_250 _ polynomial_rings_le_lem_1128]; exact polynomial_rings_le_lem_1128
  have polynomial_rings_exists_lem_148 := hm _ _ polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056
  have e : x ^ 8 - 1 = (x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) *
      ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by ring
  rw [e] at h
  exact absurd h (not_lt.mpr polynomial_rings_exists_lem_148)

theorem artin_galois_lt_lem_76 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {u v : F}
    (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : w (u ^ 8 - v ^ 8) < max (w u) (w v) ^ 8) : w (u / v - 1) < 1 := by
  rcases le_or_gt (w u) (w v) with huv | huv
  · rw [max_eq_right huv] at h
    apply artin_galois_lt_lem_202 w h2
    have e : (u / v) ^ 8 - 1 = (u ^ 8 - v ^ 8) / v ^ 8 := by field_simp
    have hp : 0 < w v ^ 8 := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr core_arithmetic_eq_lem_15176)) 8
    rw [e, map_div₀, map_pow, div_lt_one₀ hp]
    exact h
  · rw [max_eq_left huv.le] at h
    have e : w (u ^ 8 - v ^ 8) = w u ^ 8 := by
      rw [w.map_sub_eq_of_lt_left, map_pow]
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ huv zero_le' (by norm_num)
    rw [e] at h
    exact absurd h (lt_irrefl _)

theorem artin_galois_lt_lem_776 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x y : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1)
    (hy : ∃ κ : K, w (y - algebraMap K F κ) < 1) (hxl : w x ≤ 1) (artin_galois_eq_lem_3756 : w y ≤ 1) :
    ∃ κ : K, w (x * y - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨κ * l, ?_⟩
  have hL : w (algebraMap K F l) ≤ 1 := by
    have e : algebraMap K F l = y - (y - algebraMap K F l) := by ring
    rw [e]
    exact w.map_sub_le artin_galois_eq_lem_3756 hl.le
  have e : x * y - algebraMap K F (κ * l) =
      x * (y - algebraMap K F l) + algebraMap K F l * (x - algebraMap K F κ) := by
    rw [map_mul]
    ring
  rw [e]
  apply w.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' hxl) hl
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' hL) hk

theorem artin_galois_lt_lem_584 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1) (h1 : w x = 1) :
    ∃ κ : K, w (x⁻¹ - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  have hK : w (algebraMap K F κ) = 1 := by
    have := w.map_eq_of_sub_lt (x := x) (y := algebraMap K F κ)
      (by rw [w.map_sub_swap, h1]; exact hk)
    rwa [h1] at this
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have core_arithmetic_exists_lem_758 : algebraMap K F κ ≠ 0 := by
    intro h
    rw [h, map_zero] at hK
    exact zero_ne_one hK
  refine ⟨κ⁻¹, ?_⟩
  have e : x⁻¹ - algebraMap K F κ⁻¹ =
      (algebraMap K F κ - x) * x⁻¹ * (algebraMap K F κ)⁻¹ := by
    rw [map_inv₀]
    field_simp
  rw [e, map_mul, map_mul, map_inv₀, map_inv₀, h1, hK, inv_one, mul_one, mul_one,
    w.map_sub_swap]
  exact hk

theorem artin_galois_eq_lem_3244 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem artin_galois_lt_lem_806 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) (h3 : w (c 3) = norm_le_lem w c)
    (hR : ∀ j, ∃ κ : K, w (c j / c 3 - algebraMap K F κ) < 1) :
    ∀ i j, w (c i) = norm_le_lem w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1 := by
  have hn : norm_le_lem w c ≠ 0 := by
    rw [← h3]
    exact (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 3)
  have hle : ∀ j, w (c j / c 3) ≤ 1 := fun j => by
    rw [map_div₀, h3, div_le_one₀ (zero_lt_iff.mpr hn)]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  intro i j hi
  have hi1 : w (c i / c 3) = 1 := by rw [map_div₀, hi, h3, div_self hn]
  have e : c j / c i = c j / c 3 * (c i / c 3)⁻¹ := by
    have := coeff_ne_zero_of_val_lem i
    have := coeff_ne_zero_of_val_lem 3
    field_simp
  rw [e]
  apply artin_galois_lt_lem_776 w (hR j) (artin_galois_lt_lem_584 w (hR i) hi1) (hle j)
  rw [map_inv₀, hi1, inv_one]

theorem artin_galois_lt_lem_820 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a c : Fin 4 → F)
    (hac : ∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧ a k = algebraMap K F u * c k')
    (hca : ∀ k', ∃ k, w (c k') = w (a k))
    (hc : ∀ i j, w (c i) = norm_le_lem w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1) :
    ∀ i j, w (a i) = norm_le_lem w a → ∃ κ : K, w (a j / a i - algebraMap K F κ) < 1 := by
  intro i j hi
  obtain ⟨i', u, hu, matrixLinearDef_166⟩ := hac i
  obtain ⟨j', u', hu', coreArithmeticDef_1900⟩ := hac j
  have hci : w (c i') = w (a i) := by rw [matrixLinearDef_166, map_mul, hu, one_mul]
  have htop : w (c i') = norm_le_lem w c := by
    apply le_antisymm (Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ i'))
    apply Finset.sup_le
    intro k _
    obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ := hca k
    show w (c k) ≤ w (c i')
    rw [core_arithmetic_exists_lem_758, hci, hi]
    exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ linear_recurrence_eq_lem_476)
  obtain ⟨κ, hk⟩ := hc i' j' htop
  refine ⟨u' / u * κ, ?_⟩
  have e : a j / a i - algebraMap K F (u' / u * κ) =
      algebraMap K F (u' / u) * (c j' / c i' - algebraMap K F κ) := by
    rw [matrixLinearDef_166, coreArithmeticDef_1900, map_mul, map_div₀]
    ring
  rw [e, map_mul, map_div₀ (algebraMap K F), map_div₀ w, hu, hu', div_one, one_mul]
  exact hk

theorem artin_galois_exists_lem_760 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (h_step_hyp_21172 : z ≠ 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧
      a k = algebraMap K F u * complex_analytic_eq_lem_4 a (algebraMap K F z) q k') ∧
    ∀ k', ∃ k, w (complex_analytic_eq_lem_4 a (algebraMap K F z) q k') = w (a k) := by
  have h1 : w (algebraMap K F 1) = 1 := by simp
  have hi : w (algebraMap K F z⁻¹) = 1 := by rw [map_inv₀, map_inv₀, hz, inv_one]
  have prop_fld_972 : algebraMap K F z ≠ 0 := (map_ne_zero _).mpr h_step_hyp_21172
  obtain ⟨i, s⟩ := q
  constructor
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, 1, h1, ?_⟩; simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]; done)
      | (refine ⟨1, 1, h1, ?_⟩; simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]; done)
      | (refine ⟨2, 1, h1, ?_⟩; simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]; done)
      | (refine ⟨3, 1, h1, ?_⟩; simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]; done)
      | (refine ⟨1, z⁻¹, hi, ?_⟩; simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, prop_fld_972]; done)
      | (refine ⟨3, z⁻¹, hi, ?_⟩; simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, prop_fld_972]; done)
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, ?_⟩; simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hz]; done)
      | (refine ⟨1, ?_⟩; simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hz]; done)
      | (refine ⟨2, ?_⟩; simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hz]; done)
      | (refine ⟨3, ?_⟩; simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hz]; done)

theorem artin_galois_eq_lem_4712 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : CoreArithmeticOneNs D c) (h2 : (2 : F) ≠ 0) :
    IsArtinGaloisLtPred48 D c - artinGaloisDef_664 D c = 2 * card_iff_lem_12 D c := by
  have h0 := hc.ne 0
  have h1 := hc.ne 1
  have h3 := hc.ne 3
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hE : c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8 = 0 := by rw [hc.eq]; ring
  have hS : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub,
      Nat.cast_ofNat] at h
    apply mul_left_cancel₀ h_dvd_hyp_98
    linear_combination h
  have key : IsArtinGaloisLtPred48 D c - artinGaloisDef_664 D c - 2 * card_iff_lem_12 D c =
      lam D c / (c 1 ^ 4 * c 3 ^ 5) * (D (c 3) * (c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8) -
        c 3 * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
          c 2 ^ 7 * D (c 2))) := by
    have h2' := hc.ne 2
    unfold IsArtinGaloisLtPred48 artinGaloisDef_664 card_iff_lem_12 artinGaloisDef_44 lam mvpoly_poly_coeff_ne_zero_lem
    field_simp
    ring
  rw [hE, hS] at key
  linear_combination key

theorem artin_galois_prop_lem_1046 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X)
    (hF : ¬ Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X) (s : Bool)
    (hR : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
    (h2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (hA : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2) (h_le_hyp_13234 : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (card_iff_lem_12 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (artinGaloisDef_664 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ S.polynomial_rings_lt_lem_158 2 * X ∧
      S.w d (IsArtinGaloisLtPred48 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ S.polynomial_rings_lt_lem_158 2 * X ∧
      (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < 1 → S.w d (artinGaloisDef_664 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < S.polynomial_rings_lt_lem_158 2 * X) ∧
      (IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (IsArtinGaloisLtPred48 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < S.polynomial_rings_lt_lem_158 2 * X)) :
    ¬ ConvexMeasureNs1152 S a := by
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s) with hc
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  have h_le_hyp_11242 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have mvpoly_poly_supp_mem_lem_114 : CoreArithmeticOneNs D c := (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ core_arithmetic_exists_lem_718 S.matrix_linear_eq_lem_1908 h_le_hyp_11242 hs (i, s)).1
  have coeff_ne_zero_of_val_lem := mvpoly_poly_supp_mem_lem_114.ne
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have h_step_hyp_21172 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hζ1 : S.polynomial_rings_lt_lem_158 (algebraMap K F z) = 1 := by
    have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 (algebraMap K F z) ^ 8 = 1 := by
      rw [← map_pow, h_le_hyp_11242, Valuation.map_neg, map_one]
    rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 (algebraMap K F z)) 1 with h | h | h
    · exact absurd h_dvd_hyp_98 (ne_of_lt (pow_lt_one₀ zero_le' h (by norm_num)))
    · exact h
    · exact absurd h_dvd_hyp_98 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  suffices hP : ∀ i j, S.polynomial_rings_lt_lem_158 (c i) = norm_le_lem S.polynomial_rings_lt_lem_158 c →
      ∃ κ : K, S.polynomial_rings_lt_lem_158 (c j / c i - algebraMap K F κ) < 1 by
    obtain ⟨hac, hca⟩ := artin_galois_exists_lem_760 S.polynomial_rings_lt_lem_158 a z hζ1 h_step_hyp_21172 (i, s)
    have hPa := artin_galois_lt_lem_820 S.polynomial_rings_lt_lem_158 a c hac hca hP
    rintro ⟨i0, ideal_zmod_eventually_lem, matrix_linear_eq_zero_lem_1390, hno⟩
    obtain ⟨κ, hk⟩ := hPa i0 ideal_zmod_eventually_lem matrix_linear_eq_zero_lem_1390
    exact hno κ hk
  have core_arithmetic_eq_lem_15176 : ∀ k, S.polynomial_rings_lt_lem_158 (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem k)
  have hnA := artin_galois_eq_lem_3244 S.polynomial_rings_lt_lem_158 c
  have hnpos : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (core_arithmetic_eq_lem_15176 3)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have core_arithmetic_le_lem_1142 : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := ne_of_gt hnpos
  have heq : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * mvpoly_poly_supp_mem_lem_114.eq
  have hb01 : S.polynomial_rings_lt_lem_158 (c 0 ^ 8 - c 1 ^ 8) ≤ max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) ^ 8 := by
    apply S.polynomial_rings_lt_lem_158.map_sub_le <;> rw [map_pow] <;>
      exact pow_le_pow_left₀ zero_le' (by simp) 8
  by_cases hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1
  · have matrix_linear_le_lem_662 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) < norm_le_lem S.polynomial_rings_lt_lem_158 c := (div_lt_one₀ hnpos).mp hem
    have h23 : max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
      rw [hnA] at matrix_linear_le_lem_662 ⊢
      rcases le_total (max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1))) (max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3))) with
        h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at matrix_linear_le_lem_662
        exact absurd matrix_linear_le_lem_662 (lt_irrefl _)
    have h_step_hyp_9564 : S.polynomial_rings_lt_lem_158 (c 2 ^ 8 - c 3 ^ 8) < max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) ^ 8 := by
      rw [heq, h23]
      exact lt_of_le_of_lt hb01 (pow_lt_pow_left₀ matrix_linear_le_lem_662 zero_le' (by norm_num))
    have h_le_hyp_7932 := artin_galois_lt_lem_76 S.polynomial_rings_lt_lem_158 core_arithmetic_exists_lem_718 (coeff_ne_zero_of_val_lem 3) h_step_hyp_9564
    have h_eq_hyp_7710 := artin_galois_eq_lem_10130 S.polynomial_rings_lt_lem_158 (coeff_ne_zero_of_val_lem 3) h_le_hyp_7932
    have h3 : S.polynomial_rings_lt_lem_158 (c 3) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by rw [← h23, h_eq_hyp_7710, max_self]
    apply artin_galois_lt_lem_806 S.polynomial_rings_lt_lem_158 c coeff_ne_zero_of_val_lem h3
    intro j
    fin_cases j
    · refine ⟨0, ?_⟩
      show S.polynomial_rings_lt_lem_158 (c 0 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_left _ _) matrix_linear_le_lem_662
    · refine ⟨0, ?_⟩
      show S.polynomial_rings_lt_lem_158 (c 1 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_right _ _) matrix_linear_le_lem_662
    · refine ⟨1, ?_⟩
      show S.polynomial_rings_lt_lem_158 (c 2 / c 3 - algebraMap K F 1) < 1
      rw [map_one]
      exact h_le_hyp_7932
    · refine ⟨1, ?_⟩
      show S.polynomial_rings_lt_lem_158 (c 3 / c 3 - algebraMap K F 1) < 1
      rw [div_self (coeff_ne_zero_of_val_lem 3), map_one, sub_self, map_zero]
      exact zero_lt_one
  · have hR' := hR
    unfold CombinatoricsGraphNs72 at hR'
    rw [if_neg hem] at hR'
    obtain ⟨h_step_hyp_31204, hnb, -, -⟩ := hR'
    have matrix_linear_le_lem_662 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
      have hle : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c := by
        rw [hnA]
        exact le_max_left _ _
      exact le_antisymm hle (not_lt.mp fun h => hem ((div_lt_one₀ hnpos).mpr h))
    have hA : norm_le_lem S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 c) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
      rw [artin_galois_eq_lem_3244, artin_galois_eq_lem_3244]
      exact max_comm _ _
    have h23 : max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
      unfold IsCoreArithmeticEqPred at h_step_hyp_31204
      rw [hA, div_eq_one_iff_eq core_arithmetic_le_lem_1142] at h_step_hyp_31204
      exact h_step_hyp_31204
    have hb : S.polynomial_rings_lt_lem_158 (c 0 ^ 8 - c 1 ^ 8) < norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 := by
      unfold absDef artinGaloisDef_44 at hnb
      rwa [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    have h_mem_hyp_1344 := artin_galois_lt_lem_76 S.polynomial_rings_lt_lem_158 core_arithmetic_exists_lem_718 (coeff_ne_zero_of_val_lem 1) (by rw [matrix_linear_le_lem_662]; exact hb)
    have h_le_hyp_7932 := artin_galois_lt_lem_76 S.polynomial_rings_lt_lem_158 core_arithmetic_exists_lem_718 (coeff_ne_zero_of_val_lem 3) (by rw [h23, heq]; exact hb)
    have h_eq_hyp_7504 := artin_galois_eq_lem_10130 S.polynomial_rings_lt_lem_158 (coeff_ne_zero_of_val_lem 1) h_mem_hyp_1344
    have h_eq_hyp_7710 := artin_galois_eq_lem_10130 S.polynomial_rings_lt_lem_158 (coeff_ne_zero_of_val_lem 3) h_le_hyp_7932
    have h1 : S.polynomial_rings_lt_lem_158 (c 1) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by rw [← matrix_linear_le_lem_662, h_eq_hyp_7504, max_self]
    have h3 : S.polynomial_rings_lt_lem_158 (c 3) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by rw [← h23, h_eq_hyp_7710, max_self]
    have hg1 : S.polynomial_rings_lt_lem_158 (c 1 / c 3) = 1 := by rw [map_div₀, h1, h3, div_self core_arithmetic_le_lem_1142]
    by_cases h_step_hyp_26672 : ∃ κ : K, S.polynomial_rings_lt_lem_158 (c 1 / c 3 - algebraMap K F κ) < 1
    · apply artin_galois_lt_lem_806 S.polynomial_rings_lt_lem_158 c coeff_ne_zero_of_val_lem h3
      intro j
      fin_cases j
      · show ∃ κ : K, S.polynomial_rings_lt_lem_158 (c 0 / c 3 - algebraMap K F κ) < 1
        have e : c 0 / c 3 = c 0 / c 1 * (c 1 / c 3) := by
          have := coeff_ne_zero_of_val_lem 1
          have := coeff_ne_zero_of_val_lem 3
          field_simp
        rw [e]
        refine artin_galois_lt_lem_776 S.polynomial_rings_lt_lem_158 ⟨1, by rw [map_one]; exact h_mem_hyp_1344⟩ h_step_hyp_26672 ?_ hg1.le
        rw [map_div₀, h_eq_hyp_7504, div_self (core_arithmetic_eq_lem_15176 1)]
      · exact h_step_hyp_26672
      · refine ⟨1, ?_⟩
        show S.polynomial_rings_lt_lem_158 (c 2 / c 3 - algebraMap K F 1) < 1
        rw [map_one]
        exact h_le_hyp_7932
      · refine ⟨1, ?_⟩
        show S.polynomial_rings_lt_lem_158 (c 3 / c 3 - algebraMap K F 1) < 1
        rw [div_self (coeff_ne_zero_of_val_lem 3), map_one, sub_self, map_zero]
        exact zero_lt_one
    · exfalso
      have h_deg_eq_hyp : ¬ ∃ κ : K, S.polynomial_rings_lt_lem_158 (c 3 / c 1 - algebraMap K F κ) < 1 := by
        intro h
        apply h_step_hyp_26672
        have := artin_galois_lt_lem_584 S.polynomial_rings_lt_lem_158 h (by rw [map_div₀, h1, h3, div_self core_arithmetic_le_lem_1142])
        rwa [inv_div] at this
      obtain ⟨d1, core_arithmetic_eq_lem_3242⟩ : ∃ d, 1 < S.w d (c 1 / c 3) := by
        by_contra hn
        push_neg at hn
        exact h_step_hyp_26672 (S.regular _ hn)
      obtain ⟨d2, has_deriv_eq_lem_62⟩ : ∃ d, 1 < S.w d (c 3 / c 1) := by
        by_contra hn
        push_neg at hn
        exact h_deg_eq_hyp (S.regular _ hn)
      have hpos : ∀ d k, 0 < S.w d (c k) := fun d k =>
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem k))
      have h_ne_hyp_312 : ∀ d, S.w d (c 0) = S.w d (c 1) := fun d =>
        artin_galois_eq_lem_10130 (S.w d) (coeff_ne_zero_of_val_lem 1) (artin_galois_lt_lem_836 S h_mem_hyp_1344 d)
      have h_dvd_hyp_76 : ∀ d, S.w d (c 2) = S.w d (c 3) := fun d =>
        artin_galois_eq_lem_10130 (S.w d) (coeff_ne_zero_of_val_lem 3) (artin_galois_lt_lem_836 S h_le_hyp_7932 d)
      have l1 : S.w d1 (c 3) < S.w d1 (c 1) := by
        rwa [map_div₀, one_lt_div₀ (hpos d1 3)] at core_arithmetic_eq_lem_3242
      have sqrtNormIntegralDef : S.w d2 (c 1) < S.w d2 (c 3) := by
        rwa [map_div₀, one_lt_div₀ (hpos d2 1)] at has_deriv_eq_lem_62
      have h_step_hyp_33756 : IsCoreArithmeticEqPred (S.w d2) c < 1 := by
        have h_eq_hyp_6772 : S.w d2 (c 3) ≤ norm_le_lem (S.w d2) c :=
          Finset.le_sup (f := fun k => S.w d2 (c k)) (Finset.mem_univ 3)
        unfold IsCoreArithmeticEqPred
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d2 3) h_eq_hyp_6772), h_ne_hyp_312, max_self]
        exact lt_of_lt_of_le sqrtNormIntegralDef h_eq_hyp_6772
      have h_eventually_hyp_114 : IsCoreArithmeticEqPred (S.w d1) (core_arithmetic_prop_lem_170 c) < 1 := by
        have h_val_hyp_138 : S.w d1 (c 1) ≤ norm_le_lem (S.w d1) (core_arithmetic_prop_lem_170 c) :=
          Finset.le_sup (f := fun k => S.w d1 (core_arithmetic_prop_lem_170 c k)) (Finset.mem_univ 3)
        unfold IsCoreArithmeticEqPred
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d1 1) h_val_hyp_138)]
        show max (S.w d1 (c 2)) (S.w d1 (c 3)) < norm_le_lem (S.w d1) (core_arithmetic_prop_lem_170 c)
        rw [h_dvd_hyp_76, max_self]
        exact lt_of_lt_of_le l1 h_val_hyp_138
      have hB : S.polynomial_rings_lt_lem_158 2 * X ≠ 0 := mul_ne_zero ((Valuation.ne_zero_iff _).mpr h_le_hyp_11598) ht.1.1
      have h_step_hyp_51370 : IsPolynomialRingsIffPred48 (S.polynomial_rings_lt_lem_158 2 * X) = 0 := by
        rw [artin_galois_eq_lem_2924 ((Valuation.ne_zero_iff _).mpr h_le_hyp_11598) ht.1.1, S.prop_fld_810, ht.1.2.1]
        rfl
      have h_le_hyp_14082 := artin_galois_lt_lem_760 S (artinGaloisDef_664 D c) hB h_step_hyp_51370 (fun d => (hreg d).2.1) d2
        ((hreg d2).2.2.2.1 h_step_hyp_33756)
      have h_step_hyp_49022 := artin_galois_lt_lem_760 S (IsArtinGaloisLtPred48 D c) hB h_step_hyp_51370 (fun d => (hreg d).2.2.1) d1
        ((hreg d1).2.2.2.2 h_eventually_hyp_114)
      have hlt : S.polynomial_rings_lt_lem_158 (2 * card_iff_lem_12 D c) < S.polynomial_rings_lt_lem_158 2 * X := by
        rw [← artin_galois_eq_lem_4712 D c mvpoly_poly_supp_mem_lem_114 h_le_hyp_11598]
        exact S.polynomial_rings_lt_lem_158.map_sub_lt h_step_hyp_49022 h_le_hyp_14082
      rw [map_mul, hS0] at hlt
      exact lt_irrefl _ hlt

def artinGaloisDef_946 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem mono_eq_lem_98 : Monotone artinGaloisDef_946 := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem artin_galois_eq_lem_7866 {γ : Γ} (h : γ ≠ 0) :
    artinGaloisDef_946 γ =
      ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [coeff_eq_lem_156 h]
  unfold artinGaloisDef_946
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem artin_galois_eq_zero_lem_922 {γ : Γ} (h : IsPolynomialRingsIffPred48 γ = 0) : artinGaloisDef_946 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [artin_galois_eq_lem_7866 h0]
  conv_rhs => rw [coeff_eq_lem_156 h0, h, neg_zero]

theorem artin_galois_eq_lem_880 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) :
    artinGaloisDef_946 (S.w d g) = S.polynomial_rings_lt_lem_158 g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [artin_galois_eq_lem_7866 h1, S.size d g]
  conv_rhs => rw [coeff_eq_lem_156 h0, S.prop_fld_810 g, neg_zero]

theorem artin_galois_eq_lem_6716 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    artinGaloisDef_946 (norm_le_lem (S.w d) b) = norm_le_lem S.polynomial_rings_lt_lem_158 b := by
  unfold norm_le_lem
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ mono_eq_lem_98 (map_zero _)]
  simp only [Function.comp_def, artin_galois_eq_lem_880]

theorem artin_galois_eq_lem_5164 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    artinGaloisDef_946 (absDef (S.w d) b) = absDef S.polynomial_rings_lt_lem_158 b := by
  unfold absDef
  rw [map_div₀, map_pow, artin_galois_eq_lem_880, artin_galois_eq_lem_6716]

theorem artin_galois_eq_lem_9878 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    artinGaloisDef_946 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b) = matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [map_div₀, mono_eq_lem_98.map_min, mono_eq_lem_98.map_max,
    mono_eq_lem_98.map_max, artin_galois_eq_lem_880, artin_galois_eq_lem_880, artin_galois_eq_lem_880,
    artin_galois_eq_lem_880, artin_galois_eq_lem_6716]

theorem artin_galois_eq_lem_10000 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hb : artinGaloisDef_44 b ≠ 0) (h2 : (2 : F) ≠ 0) :
    coreArithmeticDef_576 D δ' b - coreArithmeticDef_576 D δ b =
      card_iff_lem_12 D b * ((δ' (artinGaloisDef_44 b / b 3 ^ 8) - δ (artinGaloisDef_44 b / b 3 ^ 8) - φ * D (artinGaloisDef_44 b / b 3 ^ 8)) /
        (artinGaloisDef_44 b / b 3 ^ 8)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (artinGaloisDef_44 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (artinGaloisDef_44 b / b 3 ^ 8) / (artinGaloisDef_44 b / b 3 ^ 8))) := by
  unfold coreArithmeticDef_576 symbol card_iff_lem_12 lam mvpoly_poly_coeff_ne_zero_lem
  rw [Derivation.leibniz_div D (b 1) (b 3)]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem artin_galois_eq_lem_5016 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (s : Bool) : card_iff_lem_12 D (fourCycleEndpoints s b) = card_iff_lem_12 D b := by
  cases s
  · simp [fourCycleEndpoints]
  · show card_iff_lem_12 D (core_arithmetic_prop_lem_170 b) = card_iff_lem_12 D b
    unfold card_iff_lem_12 lam artinGaloisDef_44 mvpoly_poly_coeff_ne_zero_lem core_arithmetic_prop_lem_170
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have e : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination (-1 : F) * hb
    rw [e]
    ring

theorem artin_galois_eq_lem_446 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) (X : Γ)
    (h_exists_hyp_20 : CoreArithmeticOneNs D b) (h_ne_zero_hyp_556 : (2 : F) ≠ 0) (deriv_sum_eq_of_diff_lem_2 : S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D b) = X)
    (hT : S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
      (D (artinGaloisDef_44 b / b 3 ^ 8) / (artinGaloisDef_44 b / b 3 ^ 8))) < X)
    (hX : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) b) = X) : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 b) = X := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hbe : artinGaloisDef_44 b ≠ 0 := sub_ne_zero.mpr h_exists_hyp_20.off.1
  have hd := artin_galois_eq_lem_10000 D S.δ0 (S.δ d) φ b (h_exists_hyp_20.ne 1) (h_exists_hyp_20.ne 3) hbe h_ne_zero_hyp_556
  have h_step_hyp_61424 : 0 < X := lt_of_le_of_lt zero_le hT
  have hg : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b / b 3 ^ 8) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero hbe (pow_ne_zero _ (h_exists_hyp_20.ne 3)))
  have hh : S.polynomial_rings_lt_lem_158 (b 1 / b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero (h_exists_hyp_20.ne 1) (h_exists_hyp_20.ne 3))
  have e1 := div_le_of_le_mul₀ zero_le zero_le (hφ (artinGaloisDef_44 b / b 3 ^ 8))
  have e2 := div_le_of_le_mul₀ zero_le zero_le (hφ (b 1 / b 3))
  simp only [Nat.cast_ofNat] at e1 e2
  have t1 : S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D b * ((S.δ d (artinGaloisDef_44 b / b 3 ^ 8) - S.δ0 (artinGaloisDef_44 b / b 3 ^ 8) -
      φ * D (artinGaloisDef_44 b / b 3 ^ 8)) / (artinGaloisDef_44 b / b 3 ^ 8))) < X := by
    rw [map_mul, map_div₀, deriv_sum_eq_of_diff_lem_2]
    calc X * (S.polynomial_rings_lt_lem_158 (S.δ d (artinGaloisDef_44 b / b 3 ^ 8) - S.δ0 (artinGaloisDef_44 b / b 3 ^ 8) - φ * D (artinGaloisDef_44 b / b 3 ^ 8)) /
          S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b / b 3 ^ 8)) ≤ X * S.polynomial_rings_lt_lem_158 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right h_step_hyp_61424 S.small
  have t2 : S.polynomial_rings_lt_lem_158 ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
      (artinGaloisDef_44 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (artinGaloisDef_44 b / b 3 ^ 8) / (artinGaloisDef_44 b / b 3 ^ 8)))) < X := by
    rw [map_mul, map_div₀]
    refine lt_of_le_of_lt ?_ hT
    gcongr
  have hdiff : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) b - coreArithmeticDef_576 D S.δ0 b) < X := by
    rw [hd]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt t1 t2)
  have := S.polynomial_rings_lt_lem_158.map_sub_eq_of_lt_left (x := coreArithmeticDef_576 D (S.δ d) b)
    (y := coreArithmeticDef_576 D (S.δ d) b - coreArithmeticDef_576 D S.δ0 b) (by rw [hX]; exact hdiff)
  rwa [sub_sub_cancel, hX] at this

namespace ArtinGaloisNs556

theorem artin_galois_eq_lem_7562 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [le_max_iff]
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem artin_galois_eq_lem_952 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · have h_dvd_hyp_98 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_dvd_hyp_98, map_pow, max_eq_right h.le]
  · have h_dvd_hyp_98 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_dvd_hyp_98, map_pow, max_eq_left h.le]

theorem artin_galois_eq_lem_7860 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c)
    (hB : absDef w c < IsCoreArithmeticEqPred w c ^ 8) (hR : CombinatoricsGraphNs72 D w δ c) :
    w (c 0) = w (c 1) ∧ w (c 3) = norm_le_lem w c := by
  have hnA := artin_galois_eq_lem_7562 w c
  have h0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have h_le_hyp_10054 : w (c 0) ≤ norm_le_lem w c := by rw [hnA]; exact le_max_of_le_left (le_max_left _ _)
  have h_ne_zero_hyp_894 : norm_le_lem w c ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) h_le_hyp_10054).ne'
  have hM : max (w (c 0)) (w (c 1)) ≤ norm_le_lem w c := by rw [hnA]; exact le_max_left _ _
  have hbe : w (artinGaloisDef_44 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    by_contra hc
    replace hc := not_lt.mp hc
    refine absurd hB (not_lt.mpr ?_)
    simp only [absDef, IsCoreArithmeticEqPred, div_eq_mul_inv, mul_pow, inv_pow]
    exact mul_le_mul_left hc _
  have h_step_hyp_30908 : w (artinGaloisDef_44 c) < norm_le_lem w c ^ 8 :=
    lt_of_lt_of_le hbe (pow_le_pow_left' hM 8)
  have h_sum_mem_hyp_66 : artinGaloisDef_44 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold artinGaloisDef_44; linear_combination hs.eq
  refine ⟨?_, ?_⟩
  · by_contra h
    have := artin_galois_eq_lem_952 w (c 0) (c 1) h
    rw [← artinGaloisDef_44] at this
    exact absurd hbe (by rw [this]; exact lt_irrefl _)
  ·
    have h23 : max (w (c 2)) (w (c 3)) = norm_le_lem w c := by
      unfold CombinatoricsGraphNs72 at hR
      split_ifs at hR with hem
      · have hlt : max (w (c 0)) (w (c 1)) < norm_le_lem w c := by
          by_contra hc
          replace hc := not_lt.mp hc
          refine absurd hem (not_lt.mpr ?_)
          unfold IsCoreArithmeticEqPred
          rw [← div_self h_ne_zero_hyp_894]
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left hc _
        rw [hnA] at hlt ⊢
        rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
      · have hx := hR.1
        have h_step_hyp_34094 : norm_le_lem w (core_arithmetic_prop_lem_170 c) = norm_le_lem w c := by
          rw [artin_galois_eq_lem_7562, hnA]; simp [core_arithmetic_prop_lem_170, max_comm]
        unfold IsCoreArithmeticEqPred at hx
        rw [h_step_hyp_34094, div_eq_one_iff_eq h_ne_zero_hyp_894] at hx
        simpa [core_arithmetic_prop_lem_170] using hx
    by_contra h3
    have h_eq_hyp_2716 : w (c 3) < norm_le_lem w c := lt_of_le_of_ne (h23 ▸ le_max_right _ _) h3
    have h2 : w (c 2) = norm_le_lem w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rwa [max_eq_left h] at h23
    have coeff_ne_zero_of_val_lem : w (c 2) ≠ w (c 3) := by rw [h2]; exact h_eq_hyp_2716.ne'
    have := artin_galois_eq_lem_952 w (c 2) (c 3) coeff_ne_zero_of_val_lem
    rw [← h_sum_mem_hyp_66, h23] at this
    exact absurd h_step_hyp_30908 (by rw [this]; exact lt_irrefl _)

theorem artin_galois_eq_lem_3362 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (h_ne_zero_hyp_556 : (2 : F) ≠ 0) :
    2 * (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8))) =
      8 * (c 1 / c 3) * (mvpoly_poly_coeff_ne_zero_lem D c 1 0 / c 3 ^ 2) * (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2) * (c 0 / c 1) ^ 7 +
        2 ^ 4 * card_iff_lem_12 D c := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : artinGaloisDef_44 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  rw [Derivation.leibniz_div D (artinGaloisDef_44 c) (c 3 ^ 8)]
  unfold card_iff_lem_12 lam mvpoly_poly_coeff_ne_zero_lem artinGaloisDef_44 at *
  simp only [map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem artin_galois_lt_lem_88 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hs : CoreArithmeticOneNs D c)
    (h2 : w 2 < 1) (hA : (polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2 < X ^ 2) (matrix_linear_le_lem_662 : w (c 0) = w (c 1))
    (h3 : w (c 3) = norm_le_lem w c) (deriv_sum_eq_of_diff_lem_2 : w (card_iff_lem_12 D c) = X) :
    w 2 * w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8))) < X := by
  have h_step_hyp_61424 : 0 < X := by
    have h := lt_of_le_of_lt zero_le hA
    exact zero_lt_iff.mpr (fun h0 => by simp [h0] at h)
  by_cases h_ne_zero_hyp_556 : (2 : F) = 0
  · rw [h_ne_zero_hyp_556, map_zero, zero_mul]
    exact h_step_hyp_61424
  have coeff_ne_zero_of_val_lem : polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c < X := by
    by_contra hc
    exact absurd hA (not_lt.mpr (pow_le_pow_left' (not_lt.mp hc) 2))
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 3)
  have h_le_hyp_6678 : w (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 1)
  rw [← map_mul, artin_galois_eq_lem_3362 D c hs h_ne_zero_hyp_556]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ coeff_ne_zero_of_val_lem
    have witt_subspace_eq_lem_2668 : w 8 ≤ 1 := by
      rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
      exact pow_le_one' h2.le 3
    have h_step_hyp_31906 : w (c 1 / c 3) ≤ 1 := by
      rw [map_div₀]
      refine (div_le_one₀ (zero_lt_iff.mpr hN)).mpr ?_
      rw [h3]
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
    have h_step_hyp_47324 : w (c 0 / c 1) ^ 7 = 1 := by
      rw [map_div₀, matrix_linear_le_lem_662, div_self h_le_hyp_6678, one_pow]
    have artin_galois_ne_zero_lem_828 : w (mvpoly_poly_coeff_ne_zero_lem D c 1 0 / c 3 ^ 2) ≤ polynomial_rings_eq_lem_2 D w c := by
      unfold polynomial_rings_eq_lem_2
      rw [map_div₀, map_pow, h3, show mvpoly_poly_coeff_ne_zero_lem D c 1 0 = -mvpoly_poly_coeff_ne_zero_lem D c 0 1 by unfold mvpoly_poly_coeff_ne_zero_lem; ring,
        Valuation.map_neg]
      simp only [div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have h_step_hyp_36586 : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2) ≤ tensor_liouville_eq_lem D w c := by
      unfold tensor_liouville_eq_lem
      rw [map_div₀, map_pow, h3]
      simp only [div_eq_mul_inv]
      exact mul_le_mul'
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
          (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    rw [map_mul, map_pow, h_step_hyp_47324, mul_one, map_mul, map_mul, map_mul]
    calc w 8 * w (c 1 / c 3) * w (mvpoly_poly_coeff_ne_zero_lem D c 1 0 / c 3 ^ 2) * w (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / c 3 ^ 2)
        ≤ 1 * 1 * polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c := mul_le_mul' (mul_le_mul' (mul_le_mul' witt_subspace_eq_lem_2668 h_step_hyp_31906) artin_galois_ne_zero_lem_828) h_step_hyp_36586
      _ = polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c := by rw [one_mul, one_mul]
  · rw [map_mul, deriv_sum_eq_of_diff_lem_2, map_pow]
    exact mul_lt_of_lt_one_left h_step_hyp_61424 (pow_lt_one' h2 (by norm_num))

theorem artin_galois_le_lem_2360 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (u v : F) (hu : u ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le zero_le h

theorem artin_galois_le_lem_2782 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := artin_galois_le_lem_2360 w δ hap 1 1 one_ne_zero one_ne_zero
  have e : δ (1 * 1) / (1 * 1) - δ 1 / 1 - δ 1 / 1 = -δ 1 := by
    simp only [mul_one, div_one, sub_self, zero_sub]
  rwa [e, Valuation.map_neg] at h

theorem artin_galois_le_lem_112 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (y : F) (hy : y ≠ 0) (n : ℕ) :
    w (δ (y ^ n) / y ^ n - n * (δ y / y)) ≤ w 2 := by
  induction n with
  | zero => simpa using artin_galois_le_lem_2782 w δ hap
  | succ n ih =>
    have h := artin_galois_le_lem_2360 w δ hap (y ^ n) y (pow_ne_zero _ hy) hy
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - n * (δ y / y)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem artin_galois_le_lem_2310 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have h1 := artin_galois_le_lem_2360 w δ hap (x / y ^ 8) (y ^ 8)
      (div_ne_zero hx (pow_ne_zero _ hy)) (pow_ne_zero _ hy)
    have h2 := artin_galois_le_lem_112 w δ hap y hy 8
    rw [div_mul_cancel₀ x (pow_ne_zero 8 hy)] at h1
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h1 := artin_galois_le_lem_2360 w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy] at h1
    have h0 := artin_galois_le_lem_2782 w δ hap
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 / 1 - (δ 1 / 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h1)
    rwa [div_one]

theorem artin_galois_eq_lem_5478 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : CoreArithmeticOneNs D c) (h2 : (2 : F) ≠ 0) :
    coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c =
      card_iff_lem_12 D c * (δ (artinGaloisDef_44 c / c 1 ^ 8) / (artinGaloisDef_44 c / c 1 ^ 8) - δ (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8)) -
        8 * card_iff_lem_12 D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold coreArithmeticDef_576 symbol card_iff_lem_12 lam mvpoly_poly_coeff_ne_zero_lem artinGaloisDef_44 core_arithmetic_prop_lem_170
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem artin_galois_lt_lem_906 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : CoreArithmeticOneNs D c) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (deriv_sum_eq_of_diff_lem_2 : w (card_iff_lem_12 D c) = X)
    (hT : w 2 * w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
      (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8))) < X) :
    w (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_576 D δ c) < X := by
  have h_step_hyp_61424 : 0 < X := lt_of_le_of_lt zero_le hT
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    intro h0
    have e0 : card_iff_lem_12 D c = 0 := by unfold card_iff_lem_12; rw [h0]; simp
    rw [e0, map_zero] at deriv_sum_eq_of_diff_lem_2
    rw [← deriv_sum_eq_of_diff_lem_2] at h_step_hyp_61424
    exact lt_irrefl _ h_step_hyp_61424
  have hx : artinGaloisDef_44 c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨val_fld_5610, val_fld_1540⟩ := artin_galois_le_lem_2310 w δ hap _ _ hx hy
  have e1 : artinGaloisDef_44 c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = artinGaloisDef_44 c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at val_fld_5610
  rw [inv_div] at val_fld_1540
  have h_dvd_hyp_98 : w 8 ≤ 1 := by
    have witt_subspace_eq_lem_2668 : (8 : F) = 2 ^ 3 := by norm_num
    rw [witt_subspace_eq_lem_2668, map_pow]
    exact pow_le_one' h2.le 3
  rw [artin_galois_eq_lem_5478 D δ c hs h_ne_zero_hyp_556]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, deriv_sum_eq_of_diff_lem_2]
    calc X * _ ≤ X * w 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right h_step_hyp_61424 h2
  · rw [map_mul]
    have hm : w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8)) -
        8 * card_iff_lem_12 D c) ≤ max (w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8)))) (w (8 * card_iff_lem_12 D c)) := Valuation.map_sub _ _ _
    rcases le_total (w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8)))) (w (8 * card_iff_lem_12 D c)) with hle | hle
    · rw [max_eq_right hle] at hm
      calc _ ≤ w (8 * card_iff_lem_12 D c) * w 2 := by gcongr
        _ ≤ X * w 2 := by
          gcongr
          rw [map_mul, deriv_sum_eq_of_diff_lem_2]
          exact mul_le_of_le_one_left' h_dvd_hyp_98
        _ < X := mul_lt_of_lt_one_right h_step_hyp_61424 h2
    · rw [max_eq_left hle] at hm
      calc _ ≤ w (artinGaloisDef_44 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (artinGaloisDef_44 c / c 3 ^ 8) / (artinGaloisDef_44 c / c 3 ^ 8))) * w 2 := by gcongr
        _ < X := by rw [mul_comm]; exact hT

theorem artin_galois_prop_lem_2708 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 (S.δ d) := by
  have hp := fun x => artin_galois_eq_lem_880 S d x
  obtain ⟨matrix_linear_le_lem_250, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := mono_eq_lem_98 (matrix_linear_le_lem_250 g h)
    rwa [map_mul, mono_eq_lem_98.map_max, hp, hp, hp, hp] at this
  · have := mono_eq_lem_98 (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := mono_eq_lem_98 hpr
    rwa [map_mul, hp, hp] at this

end ArtinGaloisNs556


theorem ArtinGaloisNs556 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X)
    (hF : ¬ Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X) (s : Bool)
    (hR : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
    (h2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X) :
    ∀ d, ¬ Full D (S.w d) (S.δ d) (lin_indep_exists_lem (algebraMap K F z) i a) X := by
  intro d h_diff_hyp_104
  have submodule_le_lem_172 := artin_galois_ne_lem_142 IsConvexMeasureExistsPred82 hF
  rcases h_diff_hyp_104.2 with h | h
  · apply submodule_le_lem_172.1
    have := congrArg artinGaloisDef_946 h
    rwa [artin_galois_eq_lem_5164, map_pow, artin_galois_eq_lem_9878] at this
  · have hX : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) (lin_indep_exists_lem (algebraMap K F z) i a)) = X := by
      have := congrArg artinGaloisDef_946 h
      rwa [artin_galois_eq_lem_880, artin_galois_eq_zero_lem_922 ht.1.2.1] at this
    have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have h_exists_hyp_20 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) := (artin_galois_eq_lem_4748 h_card_hyp_78 S a _ hz' hs d (i, s)).1
    have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (map_ne_zero _).mpr two_ne_zero
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
    have hA := ArtinGaloisNs1120 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN
    have hB := artin_galois_prop_lem_2618 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN
    have hpos := artin_galois_eq_lem_4242 D S.polynomial_rings_lt_lem_158 S.δ0 _ X h2 hA hB.1 hB.2
    have h_le_hyp_13234 := ArtinGaloisNs2214 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN hA hB hpos
    have hS0 := artin_galois_prop_lem_3086 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN hpos h_le_hyp_13234
    have hP := Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs556.artin_galois_eq_lem_7860 D S.polynomial_rings_lt_lem_158 S.δ0 _ h_exists_hyp_20 hB.1 hR
    have hT := Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs556.artin_galois_lt_lem_88 D S.polynomial_rings_lt_lem_158 _ X h_exists_hyp_20 polynomial_rings_eq_of_mvpoly_poly_lem_560 hA
      hP.1 hP.2 hS0
    have h_card_eq_hyp_30 : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) = X := by
      cases s
      · simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using hX
      · have hE := Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs556.artin_galois_lt_lem_906 D S.polynomial_rings_lt_lem_158 (S.δ d) _ X
          h_exists_hyp_20 polynomial_rings_eq_of_mvpoly_poly_lem_560 (Arithmetic2.ArtinGaloisNs1284.ArtinGaloisNs694.ArtinGaloisNs556.artin_galois_prop_lem_2708 S d) hS0 hT
        have hb : core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, true)) = lin_indep_exists_lem (algebraMap K F z) i a := by
          funext k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, core_arithmetic_prop_lem_170]
        rw [hb] at hE
        have := S.polynomial_rings_lt_lem_158.map_sub_eq_of_lt_left (x := coreArithmeticDef_576 D (S.δ d) (lin_indep_exists_lem (algebraMap K F z) i a))
          (y := coreArithmeticDef_576 D (S.δ d) (lin_indep_exists_lem (algebraMap K F z) i a) -
            coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, true))) (by rw [hX]; exact hE)
        rwa [sub_sub_cancel, hX] at this
    have h0 := artin_galois_eq_lem_446 S d _ X h_exists_hyp_20 h_ne_zero_hyp_556 hS0 hT h_card_eq_hyp_30
    have hlt := hB.2
    rw [h0] at hlt
    exact lt_irrefl _ hlt

theorem artin_galois_le_lem_1328 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    matrixLinearDef_900 γ ≤ matrixLinearDef_900 γ' := by
  have e : γ ≤ γ' ↔ toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ) ≤ toLex (matrixLinearDef_900 γ', -IsPolynomialRingsIffPred48 γ') := by
    conv_lhs => rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hl) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem artin_galois_lt_lem_588 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') :
    γ < γ' := by
  rcases lt_or_ge γ γ' with h1 | h1
  · exact h1
  · exact absurd (artin_galois_le_lem_1328 h' h h1) (not_le.mpr hl)

theorem artin_galois_ne_zero_lem_362 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  constructor <;> simp [matrixLinearDef_900, IsPolynomialRingsIffPred48] <;> rfl

theorem artin_galois_eq_lem_3016 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ), IsPolynomialRingsIffPred48 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 :=
    fun m => by simp [IsPolynomialRingsIffPred48]
  rw [e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem abs_ne_zero_lem_130 {x : Γ} (hx : x ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (x ^ n) = n * IsPolynomialRingsIffPred48 x := by
  induction n with
  | zero => simp [artin_galois_ne_zero_lem_362.2]
  | succ n ih =>
    rw [pow_succ, artin_galois_eq_lem_3016 (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem artin_galois_eq_lem_8376 {x : Γ} (hx : x ≠ 0) : IsPolynomialRingsIffPred48 x⁻¹ = -IsPolynomialRingsIffPred48 x := by
  have h := artin_galois_eq_lem_3016 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, artin_galois_ne_zero_lem_362.2] at h
  linarith

theorem artin_galois_lt_lem_248 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) {g : F} (hg : S.polynomial_rings_lt_lem_158 g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases matrixLinearDef_936 : g = 0
  · rw [matrixLinearDef_936, map_zero]; exact zero_lt_one
  have h0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr matrixLinearDef_936
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr matrixLinearDef_936
  have hl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) < matrixLinearDef_900 1 := by
    rcases (artin_galois_le_lem_1328 h0 one_ne_zero hg.le).lt_or_eq with h | h
    · exact h
    · exact absurd (prime_spectrum_fin_place_log_height_ne_zero_lem h0 one_ne_zero h (by rw [S.prop_fld_810, artin_galois_ne_zero_lem_362.2])) hg.ne
  exact artin_galois_lt_lem_588 hd one_ne_zero (by rw [S.size]; exact hl)

theorem artin_galois_lt_lem_122 {F : Type} [Field F] (w : Valuation F Γ) (h : w 2 < 1) : w 4 < 1 := by
  have e : (4 : F) = 2 * 2 := by norm_num
  rw [e, map_mul]
  calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_right h.le _
    _ = w 2 := mul_one _
    _ < 1 := h

theorem artin_galois_eq_lem_3122 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hlt
  · have h_dvd_hyp_98 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w h_dvd_hyp_98, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have h_dvd_hyp_98 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h_dvd_hyp_98, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem artin_galois_eq_lem_3008 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold norm_le_lem
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    fin_cases k <;> simp
  · have l : ∀ k, w (c k) ≤ Finset.univ.sup fun k => w (c k) := fun k =>
      Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
    exact max_le (max_le (l 0) (l 1)) (max_le (l 2) (l 3))

theorem artin_galois_iff_lem_548 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    absDef w c ≤ w 4 * IsCoreArithmeticEqPred w c ^ 8 ↔ w (artinGaloisDef_44 c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8 := by
  have hA : 0 < norm_le_lem w c ^ 8 := by
    rw [artin_galois_eq_lem_3008]
    exact pow_pos (lt_max_of_lt_left (lt_max_of_lt_left
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0))))) 8
  unfold absDef IsCoreArithmeticEqPred
  rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right hA]

theorem artin_galois_eq_lem_692 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) (h4 : w 4 < 1) (hd : w (artinGaloisDef_44 c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) := by
  apply artin_galois_eq_lem_3122 w
  have hM : 0 < max (w (c 0)) (w (c 1)) ^ 8 :=
    pow_pos (lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))) 8
  calc w (c 0 ^ 8 - c 1 ^ 8) = w (artinGaloisDef_44 c) := rfl
    _ ≤ _ := hd
    _ < 1 * max (w (c 0)) (w (c 1)) ^ 8 := mul_lt_mul_of_pos_right h4 hM
    _ = _ := one_mul _

theorem artin_galois_eq_lem_10054 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    w ζ = 1 :=
  pow_left_injective (M := Γ) (n := 8) (by norm_num) (by
    show w ζ ^ 8 = 1 ^ 8
    rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow])

theorem artin_galois_eq_lem_9980 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ k, σ (τ k) = k) (hu : ∀ k, w (u k) = 1 ∧ D (u k) = 0)
    (hb : ∀ k, b' k = u k * b (σ k)) :
    (∀ k, w (b' k) = w (b (σ k))) ∧ norm_le_lem w b' = norm_le_lem w b ∧ tensor_liouville_eq_lem D w b' = tensor_liouville_eq_lem D w b := by
  have hw : ∀ k, w (b' k) = w (b (σ k)) := fun k => by rw [hb, map_mul, (hu k).1, one_mul]
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b' i j) = w (mvpoly_poly_coeff_ne_zero_lem D b (σ i) (σ j)) := by
    intro i j
    have e : mvpoly_poly_coeff_ne_zero_lem D b' i j = u i * u j * mvpoly_poly_coeff_ne_zero_lem D b (σ i) (σ j) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem, hb, Derivation.leibniz, (hu i).2, (hu j).2, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, (hu i).1, (hu j).1, one_mul, one_mul]
  have hA : norm_le_lem w b' = norm_le_lem w b := by
    unfold norm_le_lem
    apply le_antisymm
    · exact Finset.sup_le fun k _ =>
        (hw k).trans_le (Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ _))
    · refine Finset.sup_le fun k _ => ?_
      calc w (b k) = w (b' (τ k)) := by rw [hw, hστ]
        _ ≤ _ := Finset.le_sup (f := fun k => w (b' k)) (Finset.mem_univ _)
  refine ⟨hw, hA, ?_⟩
  unfold tensor_liouville_eq_lem
  rw [hA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (matrix_linear_eq_lem_8968 q.1 q.2).trans_le
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    calc w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) = w (mvpoly_poly_coeff_ne_zero_lem D b' (τ q.1) (τ q.2)) := by rw [matrix_linear_eq_lem_8968, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem     D b' q.1 q.2))
          (Finset.mem_univ (τ q.1, τ q.2))

theorem artin_galois_exists_lem_168 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ k, σ (τ k) = k) ∧ (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, complex_analytic_eq_lem_4 a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩

theorem artin_galois_exists_lem_688 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ k', w (complex_analytic_eq_lem_4 a ζ q k) = w (a k')) ∧ (∀ k, ∃ k', w (a k) = w (complex_analytic_eq_lem_4 a ζ q k')) ∧
      norm_le_lem w (complex_analytic_eq_lem_4 a ζ q) = norm_le_lem w a ∧ tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a ζ q) = tensor_liouville_eq_lem D w a := by
  obtain ⟨σ, τ, u, hστ, hu, hb⟩ := artin_galois_exists_lem_168 ζ a q
  have hu' : ∀ k, w (u k) = 1 ∧ D (u k) = 0 := by
    intro k
    rcases hu k with h | h <;> rw [h]
    · exact ⟨map_one w, D.map_one_eq_zero⟩
    · exact ⟨artin_galois_eq_lem_10054 w hz, hD⟩
  obtain ⟨h1, h2, h3⟩ := artin_galois_eq_lem_9980 D w a (complex_analytic_eq_lem_4 a ζ q) u σ τ hστ hu' hb
  exact ⟨fun k => ⟨σ k, h1 k⟩, fun k => ⟨τ k, by rw [h1, hστ]⟩, h2, h3⟩

theorem artin_galois_eq_lem_5654 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_le_lem w (core_arithmetic_prop_lem_170 b) = norm_le_lem w b ∧ tensor_liouville_eq_lem D w (core_arithmetic_prop_lem_170 b) = tensor_liouville_eq_lem D w b ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w (core_arithmetic_prop_lem_170 b) = matrix_linear_eq_of_mvpoly_poly_lem_4 w b ∧
      IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 b) = max (w (b 2)) (w (b 3)) / norm_le_lem w b := by
  obtain ⟨-, h2, h3⟩ := artin_galois_eq_lem_9980 D w b (core_arithmetic_prop_lem_170 b) (fun _ => 1) ![2, 3, 0, 1]
    ![2, 3, 0, 1] (by intro k; fin_cases k <;> rfl) (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)
    (by intro k; fin_cases k <;> simp [core_arithmetic_prop_lem_170])
  refine ⟨h2, h3, ?_, ?_⟩
  · show min (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) / norm_le_lem w (core_arithmetic_prop_lem_170 b) = _
    rw [h2, min_comm]
    rfl
  · show max (w (b 2)) (w (b 3)) / norm_le_lem w (core_arithmetic_prop_lem_170 b) = _
    rw [h2]

theorem artin_galois_eq_lem_5056 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w (fourCycleEndpoints s b) = matrix_linear_eq_of_mvpoly_poly_lem_4 w b := by
  cases s
  · rfl
  · exact (artin_galois_eq_lem_5654 D w b).2.2.1

theorem artin_galois_eq_lem_230 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s s' : Bool) (h : s' ≠ s) : complex_analytic_eq_lem_4 a ζ (i, s') = core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ (i, s)) := by
  cases s <;> cases s'
  · exact absurd rfl h
  · rfl
  · funext k; fin_cases k <;> rfl
  · exact absurd rfl h

theorem artin_galois_le_lem_2640 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ k, c k ≠ 0) (h2 : (2 : F) ≠ 0) (hbe : artinGaloisDef_44 c ≠ 0)
    (matrix_linear_eq_lem_8968 : mvpoly_poly_coeff_ne_zero_lem D c 3 1 ≠ 0) (matrix_linear_le_lem_662 : w (c 0) = w (c 1)) (h23 : w (c 2) = w (c 3))
    (h13 : w (c 1) ≤ w (c 3)) (hh : w (artinGaloisDef_44 c) ≤ w 4 * w (c 1) ^ 8) :
    norm_le_lem w c = w (c 3) ∧ IsCoreArithmeticEqPred w c = w (c 1) / w (c 3) ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 w c = w (c 1) / w (c 3) ∧
      w (card_iff_lem_12 D c) ^ 2 ≤ coreArithmeticDef D w c ∧ (w (card_iff_lem_12 D c) ^ 2 = coreArithmeticDef D w c →
        w (card_iff_lem_12 D c) = w 2 * (tensor_liouville_eq_lem D w c * IsCoreArithmeticEqPred w c) ^ 2 * (w (artinGaloisDef_44 c) / (w 2 ^ 2 * w (c 1) ^ 8))) := by
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hc k)
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hwb : w (artinGaloisDef_44 c) ≠ 0 := (Valuation.ne_zero_iff w).mpr hbe
  have hwp : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr matrix_linear_eq_lem_8968
  have hw1 := hw 1
  have h_le_hyp_7358 := hw 3
  have hnA : norm_le_lem w c = w (c 3) := by
    rw [artin_galois_eq_lem_3008, matrix_linear_le_lem_662, h23, max_self, max_self, max_eq_right h13]
  have hem : IsCoreArithmeticEqPred w c = w (c 1) / w (c 3) := by unfold IsCoreArithmeticEqPred; rw [hnA, matrix_linear_le_lem_662, max_self]
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w c = w (c 1) / w (c 3) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [hnA, matrix_linear_le_lem_662, h23, max_self, max_self, min_eq_left h13]
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hnb : absDef w c = w (artinGaloisDef_44 c) / w (c 3) ^ 8 := by unfold absDef; rw [hnA]
  have h_le_hyp_6996 : 0 < w (c 3) := zero_lt_iff.mpr h_le_hyp_7358
  have hP : w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) / w (c 3) ^ 2 ≤ tensor_liouville_eq_lem D w c := by
    unfold tensor_liouville_eq_lem; rw [hnA]
    exact (div_le_div_iff_of_pos_right (pow_pos h_le_hyp_6996 2)).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hmax : max (absDef w c) (w 4 * IsCoreArithmeticEqPred w c ^ 8) = w 4 * IsCoreArithmeticEqPred w c ^ 8 := by
    apply max_eq_right
    rw [hnb, hem, div_pow, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (pow_pos h_le_hyp_6996 8)).mpr hh
  have h_lt_hyp_114 : coreArithmeticDef D w c = (w 2 * (tensor_liouville_eq_lem D w c * (w (c 1) / w (c 3))) ^ 2 *
      (w (artinGaloisDef_44 c) / (w 2 ^ 2 * w (c 1) ^ 8))) ^ 2 := by
    unfold coreArithmeticDef; rw [hmax, hnb, hem, h4]; field_simp
  have deriv_sum_eq_of_diff_lem_2 : w (card_iff_lem_12 D c) = w 2 * (w (mvpoly_poly_coeff_ne_zero_lem D c 3 1) / w (c 3) ^ 2 * (w (c 1) / w (c 3))) ^ 2 *
      (w (artinGaloisDef_44 c) / (w 2 ^ 2 * w (c 1) ^ 8)) := by
    unfold card_iff_lem_12 lam; simp only [map_div₀, map_mul, map_pow]; field_simp
  refine ⟨hnA, hem, mvpoly_poly_supp_mem_lem_114, ?_, ?_⟩
  · rw [deriv_sum_eq_of_diff_lem_2, h_lt_hyp_114]
    apply pow_le_pow_left₀ zero_le'
    apply mul_le_mul_left
    apply mul_le_mul_right
    exact pow_le_pow_left₀ zero_le' (mul_le_mul_left hP _) 2
  · intro heq
    rw [hem]
    exact pow_left_injective (M := Γ) (n := 2) two_ne_zero (heq.trans h_lt_hyp_114)


theorem artin_galois_prop_lem_2982 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X)
    (hF : ¬ Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X) (s : Bool)
    (hR : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
    (h2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (hA : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2) (h_le_hyp_13234 : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (card_iff_lem_12 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (artinGaloisDef_664 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ S.polynomial_rings_lt_lem_158 2 * X ∧
      S.w d (IsArtinGaloisLtPred48 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ S.polynomial_rings_lt_lem_158 2 * X ∧
      (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < 1 → S.w d (artinGaloisDef_664 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < S.polynomial_rings_lt_lem_158 2 * X) ∧
      (IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (IsArtinGaloisLtPred48 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < S.polynomial_rings_lt_lem_158 2 * X))
    (hM : ¬ ConvexMeasureNs1152 S a)
    (h_step_hyp_29554 : ∀ d, IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (lin_indep_exists_lem (algebraMap K F z) i a) * tensor_liouville_eq_lem D (S.w d) a)) :
    ∀ d, X ^ 2 ≤ IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) := by
  set ζ : F := algebraMap K F z with hζ
  set c := complex_analytic_eq_lem_4 a ζ (i, s) with h_step_hyp_53444
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  have hDz : D ζ = 0 := D.map_algebraMap z
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  have h_exists_hyp_20 : CoreArithmeticOneNs D c := (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a ζ h_le_hyp_11598 S.matrix_linear_eq_lem_1908 hz' hs (i, s)).1
  have hc0 : ∀ k, c k ≠ 0 := h_exists_hyp_20.ne
  have hbe : artinGaloisDef_44 c ≠ 0 := sub_ne_zero.mpr h_exists_hyp_20.off.1
  have matrix_linear_eq_lem_8968 : mvpoly_poly_coeff_ne_zero_lem D c 3 1 ≠ 0 := h_exists_hyp_20.core_arithmetic_exists_lem_1016 3 1 (by decide)
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have h_ne_zero_hyp_1640 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have h_step_hyp_46502 : artinGaloisDef_44 c = c 2 ^ 8 - c 3 ^ 8 := by unfold artinGaloisDef_44; linear_combination h_exists_hyp_20.eq
  have h_step_hyp_30908 : artinGaloisDef_44 (core_arithmetic_prop_lem_170 c) = artinGaloisDef_44 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -h_exists_hyp_20.eq
  have h_step_hyp_61424 : X ≠ 0 := ht.1.1
  have h_le_hyp_14208 : IsPolynomialRingsIffPred48 X = 0 := ht.1.2.1
  have hE : ∀ d, S.w d (card_iff_lem_12 D c) = X := by
    have coeff_ne_zero_of_val_lem : card_iff_lem_12 D c ≠ 0 := by
      intro h0; rw [h0, map_zero] at hS0; exact h_step_hyp_61424 hS0.symm
    have hnd : ∀ d, S.w d (card_iff_lem_12 D c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr coeff_ne_zero_of_val_lem
    have hlg : ∀ d, matrixLinearDef_900 (S.w d (card_iff_lem_12 D c)) = matrixLinearDef_900 X := fun d => by rw [S.size, hS0]
    have matrix_linear_eq_lem_1488 : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d (card_iff_lem_12 D c)) := fun d => by
      have h := (val_iff_lem (hnd d) h_step_hyp_61424 (hlg d)).mp (hreg d).1
      rwa [h_le_hyp_14208] at h
    intro d
    exact prime_spectrum_fin_place_log_height_ne_zero_lem (hnd d) h_step_hyp_61424 (hlg d) (by rw [artin_galois_eq_zero_lem_916 S _ matrix_linear_eq_lem_1488 d, h_le_hyp_14208])
  have h_step_hyp_270 : ∀ w : Valuation F Γ,
      w (artinGaloisDef_44 c / (4 * c 1 ^ 8)) ≤ 1 ↔ w (artinGaloisDef_44 c) ≤ w 4 * w (c 1) ^ 8 := by
    intro w
    have hp : 0 < w 4 * w (c 1) ^ 8 := zero_lt_iff.mpr (mul_ne_zero
      ((Valuation.ne_zero_iff _).mpr h_ne_zero_hyp_1640) (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr (hc0 1))))
    rw [map_div₀, map_mul, map_pow, div_le_one₀ hp]
  have h_eq_hyp_5498 : S.polynomial_rings_lt_lem_158 4 < 1 := artin_galois_lt_lem_122 S.polynomial_rings_lt_lem_158 h_le_hyp_11598
  have core_arithmetic_exists_lem_828 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) ≤ S.polynomial_rings_lt_lem_158 4 * max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) ^ 8 :=
    (artin_galois_iff_lem_548 S.polynomial_rings_lt_lem_158 c hc0).mp h_le_hyp_13234
  have h_step_hyp_9742 : S.polynomial_rings_lt_lem_158 (c 0) = S.polynomial_rings_lt_lem_158 (c 1) := artin_galois_eq_lem_692 S.polynomial_rings_lt_lem_158 c hc0 h_eq_hyp_5498 core_arithmetic_exists_lem_828
  have h_step_hyp_37458 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c / (4 * c 1 ^ 8)) ≤ 1 := by
    rw [h_step_hyp_270]; rw [h_step_hyp_9742, max_self] at core_arithmetic_exists_lem_828; exact core_arithmetic_exists_lem_828
  have h_le_hyp_8176 := artin_galois_eq_lem_3008 S.polynomial_rings_lt_lem_158 c
  have prop_fld_1538 : 0 < max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) :=
    lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 0)))
  have h_step_hyp_35758 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) < max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) ^ 8 := by
    refine core_arithmetic_exists_lem_828.trans_lt ?_
    calc S.polynomial_rings_lt_lem_158 4 * max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) ^ 8
        < 1 * max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) ^ 8 := mul_lt_mul_of_pos_right h_eq_hyp_5498 (pow_pos prop_fld_1538 8)
      _ = _ := one_mul _
  have val_fld_1424 : ∀ d, S.w d (c 2) = S.w d (c 3) ∧ S.w d (c 1) ≤ S.w d (c 3) ∧
      S.w d (c 0) ≤ S.w d (c 3) := by
    by_cases hA : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) < norm_le_lem S.polynomial_rings_lt_lem_158 c
    · rw [h_le_hyp_8176] at hA
      have hlt : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) < max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) := by
        rcases lt_max_iff.mp hA with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      have h_sum_mem_hyp_66 : S.polynomial_rings_lt_lem_158 (c 2) = S.polynomial_rings_lt_lem_158 (c 3) := artin_galois_eq_lem_3122 S.polynomial_rings_lt_lem_158 (c 2) (c 3) (by
        rw [← h_step_hyp_46502]; exact h_step_hyp_35758.trans (pow_lt_pow_left₀ hlt zero_le' (by norm_num)))
      rw [h_sum_mem_hyp_66, max_self] at hlt
      have h_le_hyp_6996 : 0 < S.polynomial_rings_lt_lem_158 (c 3) := lt_of_le_of_lt zero_le' hlt
      have abelianHeightsDef_526 : S.polynomial_rings_lt_lem_158 (c 0 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ h_le_hyp_6996]; exact (le_max_left _ _).trans_lt hlt
      have r1 : S.polynomial_rings_lt_lem_158 (c 1 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ h_le_hyp_6996]; exact (le_max_right _ _).trans_lt hlt
      intro d
      have h_step_hyp_42088 : 0 < S.w d (c 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 3))
      have d0 := artin_galois_lt_lem_248 S abelianHeightsDef_526 d
      have d1 := artin_galois_lt_lem_248 S r1 d
      rw [map_div₀, div_lt_one₀ h_step_hyp_42088] at d0 d1
      have hb : S.w d (c 2 ^ 8 - c 3 ^ 8) < max (S.w d (c 2)) (S.w d (c 3)) ^ 8 := by
        rw [← h_step_hyp_46502]
        calc S.w d (artinGaloisDef_44 c) ≤ max (S.w d (c 0 ^ 8)) (S.w d (c 1 ^ 8)) := Valuation.map_sub _ _ _
          _ < S.w d (c 3) ^ 8 := by
            rw [map_pow, map_pow]
            exact max_lt (pow_lt_pow_left₀ d0 zero_le' (by norm_num))
              (pow_lt_pow_left₀ d1 zero_le' (by norm_num))
          _ ≤ _ := pow_le_pow_left₀ zero_le' (le_max_right _ _) 8
      exact ⟨artin_galois_eq_lem_3122 (S.w d) _ _ hb, d1.le, d0.le⟩
    · have h_step_hyp_12108 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 c :=
        le_antisymm (by rw [h_le_hyp_8176]; exact le_max_left _ _) (not_lt.mp hA)
      have h_ne_zero_hyp_894 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 c := h_step_hyp_12108 ▸ prop_fld_1538
      have h_step_hyp_18046 : ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1 := by unfold IsCoreArithmeticEqPred; rw [div_lt_one₀ h_ne_zero_hyp_894]; exact hA
      have h_eq_hyp_5188 := hR
      unfold CombinatoricsGraphNs72 at h_eq_hyp_5188
      rw [if_neg h_step_hyp_18046] at h_eq_hyp_5188
      have hac := h_eq_hyp_5188.1
      rw [(artin_galois_eq_lem_5654 D S.polynomial_rings_lt_lem_158 c).2.2.2, div_eq_one_iff_eq h_ne_zero_hyp_894.ne'] at hac
      have h_sum_mem_hyp_66 : S.polynomial_rings_lt_lem_158 (c 2) = S.polynomial_rings_lt_lem_158 (c 3) := artin_galois_eq_lem_3122 S.polynomial_rings_lt_lem_158 (c 2) (c 3) (by
        rw [← h_step_hyp_46502, hac, ← h_step_hyp_12108]; exact h_step_hyp_35758)
      have h_step_hyp_55898 : ∀ k, S.polynomial_rings_lt_lem_158 (c k) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
        intro k
        rw [h_step_hyp_9742, max_self] at h_step_hyp_12108
        rw [h_sum_mem_hyp_66, max_self] at hac
        fin_cases k
        · exact h_step_hyp_9742.trans h_step_hyp_12108
        · exact h_step_hyp_12108
        · exact h_sum_mem_hyp_66.trans hac
        · exact hac
      obtain ⟨-, matrix_linear_eq_lem_4296, h_det_lt_hyp_2, -⟩ := artin_galois_exists_lem_688 D S.polynomial_rings_lt_lem_158 a hz' hDz (i, s)
      rw [← h_step_hyp_53444] at matrix_linear_eq_lem_4296 h_det_lt_hyp_2
      have ha : ∀ k, S.polynomial_rings_lt_lem_158 (a k) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
        intro k; obtain ⟨k', hk'⟩ := matrix_linear_eq_lem_4296 k; rw [hk', h_step_hyp_55898, h_det_lt_hyp_2]
      have h_exists_hyp_124 := hM
      unfold ConvexMeasureNs1152 at h_exists_hyp_124
      push_neg at h_exists_hyp_124
      intro d
      have hj : ∀ j, S.w d (a j) = S.w d (a 0) := by
        intro j
        obtain ⟨k, hk⟩ := h_exists_hyp_124 0 j (ha 0)
        have ha0 : S.polynomial_rings_lt_lem_158 (a 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
        have hq : S.polynomial_rings_lt_lem_158 (a j / a 0) = 1 := by
          rw [map_div₀, ha j, ← ha 0]; exact div_self ha0
        have schemes_curves_mem_lem_272 : S.polynomial_rings_lt_lem_158 (algebraMap K F k) = 1 := by
          rw [← hq]
          exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hq]; exact hk)
        have abs_exists_lem_270 : S.w d (algebraMap K F k) = 1 := by rw [combinatorics_graph_eq_lem_1312 S d k, schemes_curves_mem_lem_272]
        have hd := artin_galois_lt_lem_248 S hk d
        have e : S.w d (a j / a 0) = 1 := by
          rw [← abs_exists_lem_270]; exact Valuation.map_eq_of_sub_lt _ (by rw [abs_exists_lem_270]; exact hd)
        rwa [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hs.ne 0))] at e
      obtain ⟨hw1, -, -, -⟩ := artin_galois_exists_lem_688 D (S.w d) a hz' hDz (i, s)
      rw [← h_step_hyp_53444] at hw1
      have hcd : ∀ k, S.w d (c k) = S.w d (a 0) := by
        intro k; obtain ⟨k', hk'⟩ := hw1 k; rw [hk', hj]
      exact ⟨(hcd 2).trans (hcd 3).symm, ((hcd 1).trans (hcd 3).symm).le,
        ((hcd 0).trans (hcd 3).symm).le⟩
  have h_eq_hyp_1326 : ∀ d, S.w d (artinGaloisDef_44 c / (4 * c 1 ^ 8)) ≤ 1 →
      X ^ 2 ≤ coreArithmeticDef D (S.w d) c ∧ coreArithmeticDef D (S.w d) c ≤ IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ ∧
      (X ^ 2 = coreArithmeticDef D (S.w d) c → X = S.w d 2 * (tensor_liouville_eq_lem D (S.w d) c * IsCoreArithmeticEqPred (S.w d) c) ^ 2 *
        (S.w d (artinGaloisDef_44 c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8))) ∧
      matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) c = IsCoreArithmeticEqPred (S.w d) c := by
    intro d hle
    obtain ⟨h_step_hyp_56090, f1, linear_recurrence_eq_lem_96⟩ := val_fld_1424 d
    have hb := (h_step_hyp_270 (S.w d)).mp hle
    have h_le_hyp_1674 := artin_galois_lt_lem_122 (S.w d) (artin_galois_lt_lem_146 S d)
    have core_arithmetic_eq_zero_lem_560 : S.w d (c 0) = S.w d (c 1) := artin_galois_eq_lem_692 (S.w d) c hc0 h_le_hyp_1674
      (hb.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' (le_max_right _ _) 8) _))
    obtain ⟨hnA, hem, mvpoly_poly_supp_mem_lem_114, h_sum_hyp_116, heq2⟩ :=
      artin_galois_le_lem_2640 D (S.w d) c hc0 h_ne_zero_hyp_556 hbe matrix_linear_eq_lem_8968 core_arithmetic_eq_zero_lem_560 h_step_hyp_56090 f1 hb
    rw [hE d] at h_sum_hyp_116 heq2
    refine ⟨h_sum_hyp_116, ?_, heq2, by rw [mvpoly_poly_supp_mem_lem_114, hem]⟩
    obtain ⟨s', hR'⟩ : ∃ s', CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ (i, s')) :=
      ((h_eq_hyp_8192 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
    have hx := ((artin_galois_eq_lem_4748 h_card_hyp_78 S a ζ hz' hs d (i, s')).2 hR').1
    have hz2 : coreArithmeticDef D (S.w d) (complex_analytic_eq_lem_4 a ζ (i, s')) ≤ IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ := by
      rw [hx]; unfold IsCoreArithmeticLtPred20; exact le_max_of_le_left (le_max_right _ _)
    by_cases hss : s' = s
    · rw [hss] at hz2; exact hz2
    · rw [artin_galois_eq_lem_230 a ζ i s s' hss, ← h_step_hyp_53444] at hR' hz2
      obtain ⟨hA', h_val_hyp_120, -, h_step_hyp_8160⟩ := artin_galois_eq_lem_5654 D (S.w d) c
      have h_step_hyp_18046 : IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 c) = 1 := by
        rw [h_step_hyp_8160, hnA, h_step_hyp_56090, max_self, div_self ((Valuation.ne_zero_iff _).mpr (hc0 3))]
      unfold CombinatoricsGraphNs72 at hR'
      rw [if_neg (by rw [h_step_hyp_18046]; exact lt_irrefl 1)] at hR'
      have hcc : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 c) = c := by funext k; fin_cases k <;> rfl
      have h_step_hyp_57146 : IsCoreArithmeticEqPred (S.w d) c = 1 := by rw [← hcc]; exact hR'.1
      have hp : coreArithmeticDef D (S.w d) (core_arithmetic_prop_lem_170 c) = coreArithmeticDef D (S.w d) c := by
        unfold coreArithmeticDef absDef; rw [h_val_hyp_120, hA', h_step_hyp_30908, h_step_hyp_18046, h_step_hyp_57146]
      rw [hp] at hz2; exact hz2
  have coeff_ne_zero_of_val_lem : artinGaloisDef_44 c / (4 * c 1 ^ 8) ≠ 0 :=
    div_ne_zero hbe (mul_ne_zero h_ne_zero_hyp_1640 (pow_ne_zero _ (hc0 1)))
  have core_arithmetic_eq_lem_7230 : ∀ d, S.w d (artinGaloisDef_44 c / (4 * c 1 ^ 8)) ≤ 1 := by
    rcases h_step_hyp_37458.lt_or_eq with hlt | heq
    · exact fun d => (artin_galois_lt_lem_248 S hlt d).le
    · have hnd : ∀ d, S.w d (artinGaloisDef_44 c / (4 * c 1 ^ 8)) ≠ 0 :=
        fun d => (Valuation.ne_zero_iff _).mpr coeff_ne_zero_of_val_lem
      have h_eq_zero_hyp_120 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c / (4 * c 1 ^ 8)) ≠ 0 := (Valuation.ne_zero_iff _).mpr coeff_ne_zero_of_val_lem
      have matrix_linear_eq_lem_1488 : ∀ d, IsPolynomialRingsIffPred48 (S.w d (artinGaloisDef_44 c / (4 * c 1 ^ 8))) ≤ 0 := by
        intro d
        by_contra hpos
        push_neg at hpos
        have hle : S.w d (artinGaloisDef_44 c / (4 * c 1 ^ 8)) ≤ 1 := by
          rw [← heq]
          exact (val_iff_lem (hnd d) h_eq_zero_hyp_120 (S.size d _)).mpr (by rw [S.prop_fld_810]; exact hpos.le)
        obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := h_eq_hyp_1326 d hle
        have hx : IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ = X ^ 2 := le_antisymm (ht.1.2.2.2 d) (p1.trans p2)
        have hY := core_arithmetic_ne_zero_lem_70 (le_antisymm p1 (p2.trans hx.le))
        have hT := h_step_hyp_29554 d hx
        obtain ⟨-, -, -, h_step_hyp_11402⟩ := artin_galois_exists_lem_688 D (S.w d) a hz' hDz (i, s)
        rw [← h_step_hyp_53444] at h_step_hyp_11402
        have h_step_hyp_43552 : matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (lin_indep_exists_lem ζ i a) = matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) c :=
          (artin_galois_eq_lem_5056 D (S.w d) (lin_indep_exists_lem ζ i a) s).symm
        rw [h_step_hyp_43552, ← h_step_hyp_11402, matrix_linear_le_lem_512, mul_comm] at hT
        have h_step_hyp_62802 : S.w d 4 = S.w d 2 ^ 2 := by rw [← map_pow]; norm_num
        have h_step_hyp_18508 : S.w d (artinGaloisDef_44 c / (4 * c 1 ^ 8)) =
            S.w d (artinGaloisDef_44 c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8) := by
          rw [map_div₀, map_mul, map_pow, h_step_hyp_62802]
        rw [← h_step_hyp_18508] at hY
        have hX' := h_step_hyp_61424
        rw [hY] at hX'
        have hA1 := left_ne_zero_of_mul hX'
        have hW := right_ne_zero_of_mul hX'
        have core_arithmetic_exists_lem_718 := left_ne_zero_of_mul hA1
        have h_eq_hyp_9784 := right_ne_zero_of_mul hA1
        have h_step_hyp_51080 : tensor_liouville_eq_lem D (S.w d) c * IsCoreArithmeticEqPred (S.w d) c ≠ 0 := fun h0 => h_eq_hyp_9784 (by rw [h0]; simp)
        have e := congrArg IsPolynomialRingsIffPred48 hY
        rw [artin_galois_eq_lem_3016 hA1 hW, artin_galois_eq_lem_3016 core_arithmetic_exists_lem_718 h_eq_hyp_9784,
          abs_ne_zero_lem_130 h_step_hyp_51080] at e
        have polynomial_rings_le_lem_1078 : IsPolynomialRingsIffPred48 (S.w d 2) = 0 := by
          have h := S.const d 2
          rwa [map_ofNat] at h
        push_cast at e
        linarith
      have h_step_hyp_21172 : ∀ d, IsPolynomialRingsIffPred48 (S.w d (artinGaloisDef_44 c / (4 * c 1 ^ 8))) = 0 := by
        have hinv := artin_galois_eq_zero_lem_916 S (artinGaloisDef_44 c / (4 * c 1 ^ 8))⁻¹ (fun d => by
          rw [map_inv₀, artin_galois_eq_lem_8376 (hnd d)]; linarith [matrix_linear_eq_lem_1488 d])
        intro d
        have h := hinv d
        rw [map_inv₀, artin_galois_eq_lem_8376 (hnd d)] at h
        linarith
      intro d
      exact (prime_spectrum_fin_place_log_height_ne_zero_lem (hnd d) h_eq_zero_hyp_120 (S.size d _) (by rw [h_step_hyp_21172 d, S.prop_fld_810])).trans_le h_step_hyp_37458
  intro d
  obtain ⟨p1, p2, -⟩ := h_eq_hyp_1326 d (core_arithmetic_eq_lem_7230 d)
  exact p1.trans p2

def artinGaloisDef_1124 : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    show toLex ((ofLex x).1 + (ofLex y).1, (0 : ℤ)) =
      toLex ((ofLex x).1, 0) + toLex ((ofLex y).1, 0)
    rfl

def artinGaloisDef_88 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative artinGaloisDef_1124)

theorem artin_galois_eq_lem_7118 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    artinGaloisDef_88 (x : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem mono_abs_ne_zero_lem_4 : Monotone artinGaloisDef_88 := by
  intro x y h
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [artin_galois_eq_lem_7118, artin_galois_eq_lem_7118, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [WithZero.coe_le_coe] at h
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  rw [Prod.Lex.toLex_le_toLex]
  rcases h1.lt_or_eq with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_rfl⟩

theorem abs_eq_lem_604 (γ : Γ) : matrixLinearDef_900 (artinGaloisDef_88 γ) = matrixLinearDef_900 γ := by
  rcases eq_or_ne γ 0 with h | h
  · rw [h, map_zero]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [artin_galois_eq_lem_7118]
  simp [matrixLinearDef_900]

theorem artin_galois_eq_lem_8674 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ') :
    artinGaloisDef_88 γ = artinGaloisDef_88 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [artin_galois_eq_lem_7118, artin_galois_eq_lem_7118, hl]

theorem artin_galois_lt_lem_684 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') :
    γ < γ' := by
  rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem artin_galois_eq_zero_lem_284 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  constructor <;> simp [matrixLinearDef_900, IsPolynomialRingsIffPred48] <;> rfl

theorem artin_galois_eq_lem_6826 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    norm_le_lem (v.map artinGaloisDef_88 mono_abs_ne_zero_lem_4) b = artinGaloisDef_88 (norm_le_lem v b) := by
  unfold norm_le_lem
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ mono_abs_ne_zero_lem_4 (map_zero _)]
  rfl

theorem artin_galois_eq_lem_7570 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 (v.map artinGaloisDef_88 mono_abs_ne_zero_lem_4) b = artinGaloisDef_88 (matrix_linear_eq_of_mvpoly_poly_lem_4 v b) := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [map_div₀, mono_abs_ne_zero_lem_4.map_min, mono_abs_ne_zero_lem_4.map_max,
    mono_abs_ne_zero_lem_4.map_max, artin_galois_eq_lem_6826]
  rfl

theorem artin_galois_eq_lem_9166 {K F : Type} [Field F] [Field K] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (b : Fin 4 → F) :
    tensor_liouville_eq_lem D (v.map artinGaloisDef_88 mono_abs_ne_zero_lem_4) b = artinGaloisDef_88 (tensor_liouville_eq_lem D v b) := by
  unfold tensor_liouville_eq_lem
  rw [map_div₀, map_pow, artin_galois_eq_lem_6826,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ mono_abs_ne_zero_lem_4 (map_zero _)]
  rfl

theorem artin_galois_eq_lem_8574 {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : CoreArithmeticNs212 p K F D) (d : S.Dir) :
    (S.w d).map artinGaloisDef_88 mono_abs_ne_zero_lem_4 =
      S.polynomial_rings_lt_lem_158.map artinGaloisDef_88 mono_abs_ne_zero_lem_4 := by
  refine Valuation.ext fun x => ?_
  rw [Valuation.map_apply, Valuation.map_apply]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  exact artin_galois_eq_lem_8674 ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hx)
    (S.size d x)

theorem artin_galois_lt_lem_920 {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : CoreArithmeticNs212 p K F D) (d : S.Dir) (x : F) (h : S.polynomial_rings_lt_lem_158 x < 1) : S.w d x < 1 := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  have h0 : S.polynomial_rings_lt_lem_158 x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 x) < 0 := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases hc.lt_or_eq with hc | hc
    · have := artin_galois_lt_lem_684 one_ne_zero h0 (artin_galois_eq_zero_lem_284.1 ▸ hc)
      exact absurd h (not_lt.mpr this.le)
    · have := (val_iff_lem one_ne_zero h0 (artin_galois_eq_zero_lem_284.1.trans hc)).mpr
        (by rw [S.prop_fld_810, artin_galois_eq_zero_lem_284.2])
      exact absurd h (not_lt.mpr this)
  exact artin_galois_lt_lem_684 hd one_ne_zero
    (by rw [S.size, artin_galois_eq_zero_lem_284.1]; exact hl)

theorem artin_galois_eq_lem_3934 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have h_dvd_hyp_98 : v ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd h_dvd_hyp_98 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_dvd_hyp_98 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem artin_galois_eq_lem_240 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    norm_le_lem v b = max (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) := by
  unfold norm_le_lem
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert, max_assoc]

theorem artin_galois_eq_lem_278 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1)
    (i : Fin 3)
    (a : Fin 4 → F) : norm_le_lem v (lin_indep_exists_lem ζ i a) = norm_le_lem v a := by
  have hu := artin_galois_eq_lem_3934 v ζ hz
  rw [artin_galois_eq_lem_240, artin_galois_eq_lem_240]
  fin_cases i <;> simp [lin_indep_exists_lem, hu] <;> simp only [max_comm, max_left_comm]

theorem artin_galois_eq_lem_9198 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 v b = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) / norm_le_lem v b ^ 2 := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [artin_galois_eq_lem_240]
  set x := max (v (b 0)) (v (b 1))
  set y := max (v (b 2)) (v (b 3))
  rcases eq_or_ne (max x y) 0 with h0 | h0
  · have hx : x = 0 := le_antisymm (h0 ▸ le_max_left x y) zero_le
    have hy : y = 0 := le_antisymm (h0 ▸ le_max_right x y) zero_le
    simp [hx, hy]
  rw [← min_mul_max x y, sq, ← div_div, mul_div_assoc, div_self h0, mul_one]

theorem artin_galois_prop_lem_2854 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X)
    (hF : ¬ Full D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X) (s : Bool)
    (hR : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)))
    (h2 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : IsCoreArithmeticLePred184 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 2 * X)
    (hA : (polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : coreArithmeticDef D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2) (h_le_hyp_13234 : absDef S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.polynomial_rings_lt_lem_158 (card_iff_lem_12 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (card_iff_lem_12 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (artinGaloisDef_664 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ S.polynomial_rings_lt_lem_158 2 * X ∧
      S.w d (IsArtinGaloisLtPred48 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) ≤ S.polynomial_rings_lt_lem_158 2 * X ∧
      (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) < 1 → S.w d (artinGaloisDef_664 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < S.polynomial_rings_lt_lem_158 2 * X) ∧
      (IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (IsArtinGaloisLtPred48 D (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) < S.polynomial_rings_lt_lem_158 2 * X))
    (hM : ¬ ConvexMeasureNs1152 S a)
    (h_step_hyp_29554 : ∀ d, IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (lin_indep_exists_lem (algebraMap K F z) i a) * tensor_liouville_eq_lem D (S.w d) a))
    (hx : ∀ d, IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2) :
    ∀ d, IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (lin_indep_exists_lem (algebraMap K F z) i a) * tensor_liouville_eq_lem D (S.w d) a) = 0 := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  set b := lin_indep_exists_lem (algebraMap K F z) i a with h_step_hyp_54758
  have finrank_le_lem_260 : CoreArithmeticOneNs D b := by
    have := (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) S.small S.matrix_linear_eq_lem_1908 hz' hs (i, false)).1
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints] using this
  have hnA : ∀ v : Valuation F Γ, norm_le_lem v b = norm_le_lem v a := fun v =>
    artin_galois_eq_lem_278 v _ hz' i a
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.polynomial_rings_lt_lem_158 (a k))
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
  obtain ⟨j, hj0, hj⟩ : ∃ j, S.polynomial_rings_lt_lem_158 (b j) = max (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) ∧
      ∀ v : Valuation F Γ, v (b j) ≤ max (v (b 0)) (v (b 1)) := by
    rcases le_total (S.polynomial_rings_lt_lem_158 (b 0)) (S.polynomial_rings_lt_lem_158 (b 1)) with h | h
    · exact ⟨1, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨0, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  obtain ⟨k, core_arithmetic_exists_lem_758, hk⟩ : ∃ k, S.polynomial_rings_lt_lem_158 (b k) = max (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3)) ∧
      ∀ v : Valuation F Γ, v (b k) ≤ max (v (b 2)) (v (b 3)) := by
    rcases le_total (S.polynomial_rings_lt_lem_158 (b 2)) (S.polynomial_rings_lt_lem_158 (b 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have h_log_hyp_324 : ∀ d, norm_le_lem (S.w d) a = S.w d (a i0) := by
    intro d
    refine le_antisymm (Finset.sup_le fun l _ => ?_) (Finset.le_sup (f := fun k => S.w d (a k))
      (Finset.mem_univ i0))
    have coeff_ne_zero_of_val_lem : a i0 ≠ 0 := hs.ne i0
    obtain ⟨κ, hκ⟩ : ∃ κ : K, S.polynomial_rings_lt_lem_158 (a l / a i0 - algebraMap K F κ) < 1 := by
      by_contra hc
      exact hM ⟨i0, l, matrix_linear_eq_zero_lem_1390.symm, fun c h => hc ⟨c, h⟩⟩
    have hy0 : S.polynomial_rings_lt_lem_158 (a l / a i0) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr coeff_ne_zero_of_val_lem)),
        ← matrix_linear_eq_zero_lem_1390]
      exact Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ l)
    have h_le_hyp_5262 : S.polynomial_rings_lt_lem_158 (algebraMap K F κ) ≤ 1 := by
      have e : algebraMap K F κ = a l / a i0 - (a l / a i0 - algebraMap K F κ) := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hy0 hκ.le)
    have h_step_hyp_37684 : S.w d (a l / a i0) ≤ 1 := by
      have e : a l / a i0 = (a l / a i0 - algebraMap K F κ) + algebraMap K F κ := by ring
      rw [e]
      exact le_trans (Valuation.map_add _ _ _)
        (max_le (artin_galois_lt_lem_920 S d _ hκ).le (by rw [combinatorics_graph_eq_lem_1312 S d κ]; exact h_le_hyp_5262))
    have e : a l = a l / a i0 * a i0 := (div_mul_cancel₀ _ coeff_ne_zero_of_val_lem).symm
    show S.w d (a l) ≤ S.w d (a i0)
    rw [e, map_mul]
    exact mul_le_of_le_one_left' h_step_hyp_37684
  have core_arithmetic_le_lem_1142 : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a i0) := matrix_linear_eq_zero_lem_1390
  have h_ne_zero_hyp_164 : mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 ≠ 0 := by
    have h1 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.core_arithmetic_exists_lem_1016 0 1 (by decide))
    have h2 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1) ≤ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
        (Finset.mem_univ ((0, 1) : Fin 4 × Fin 4))
    intro h
    rw [h, map_zero] at h2
    exact h1 (le_antisymm h2 zero_le)
  set g := b j * b k * mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 / a i0 ^ 4 with h_step_hyp_50890
  have hgne : g ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (finrank_le_lem_260.ne j) (finrank_le_lem_260.ne k)) h_ne_zero_hyp_164) (pow_ne_zero _ (hs.ne i0))
  have hP : ∀ v : Valuation F Γ, norm_le_lem v a = v (a i0) →
      matrix_linear_eq_of_mvpoly_poly_lem_4 v b * tensor_liouville_eq_lem D v a = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) *
        (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) / v (a i0) ^ 4 := by
    intro v core_arithmetic_eq_lem_15176
    rw [artin_galois_eq_lem_9198, tensor_liouville_eq_lem, hnA, core_arithmetic_eq_lem_15176, div_mul_div_comm, ← pow_add]
  have hg : ∀ v : Valuation F Γ,
      v g = v (b j) * v (b k) * v (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) / v (a i0) ^ 4 := by
    intro v
    simp only [h_step_hyp_50890, map_div₀, map_mul, map_pow]
  have hg0 : S.polynomial_rings_lt_lem_158 g = matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    rw [hP S.polynomial_rings_lt_lem_158 core_arithmetic_le_lem_1142, hg, hj0, core_arithmetic_exists_lem_758, hq]
  have hgd : ∀ d, S.w d g ≤ matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b * tensor_liouville_eq_lem D (S.w d) a := by
    intro d
    rw [hP (S.w d) (h_log_hyp_324 d), hg]
    apply div_le_div_of_nonneg_right _ zero_le
    exact mul_le_mul' (mul_le_mul' (hj _) (hk _))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ q))
  have hlg : ∀ d, matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b * tensor_liouville_eq_lem D (S.w d) a) = matrixLinearDef_900 (S.w d g) := by
    intro d
    have hfl : artinGaloisDef_88 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b * tensor_liouville_eq_lem D (S.w d) a) =
        artinGaloisDef_88 (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) := by
      rw [map_mul, map_mul, ← artin_galois_eq_lem_7570, ← artin_galois_eq_lem_7570, ← artin_galois_eq_lem_9166,
        ← artin_galois_eq_lem_9166, artin_galois_eq_lem_8574]
    calc matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b * tensor_liouville_eq_lem D (S.w d) a)
        = matrixLinearDef_900 (artinGaloisDef_88 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b * tensor_liouville_eq_lem D (S.w d) a)) := (abs_eq_lem_604 _).symm
      _ = matrixLinearDef_900 (artinGaloisDef_88 (matrix_linear_eq_of_mvpoly_poly_lem_4 S.polynomial_rings_lt_lem_158 b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)) := by rw [hfl]
      _ = matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) := by rw [abs_eq_lem_604, hg0]
      _ = matrixLinearDef_900 (S.w d g) := (S.size d g).symm
  have matrix_linear_eq_lem_1488 : ∀ d, IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b * tensor_liouville_eq_lem D (S.w d) a) ≤ IsPolynomialRingsIffPred48 (S.w d g) := by
    intro d
    have h_step_hyp_20044 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hgne
    have h_eq_hyp_4996 : matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) b * tensor_liouville_eq_lem D (S.w d) a ≠ 0 := fun h =>
      h_step_hyp_20044 (le_antisymm (h ▸ hgd d) zero_le)
    exact (val_iff_lem h_step_hyp_20044 h_eq_hyp_4996 (hlg d).symm).mp (hgd d)
  have hnn : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d g) := fun d => le_trans (h_step_hyp_29554 d (hx d)) (matrix_linear_eq_lem_1488 d)
  intro d
  exact le_antisymm (artin_galois_eq_zero_lem_916 S g hnn d ▸ matrix_linear_eq_lem_1488 d) (h_step_hyp_29554 d (hx d))

end ArtinGaloisNs694

theorem ArtinGaloisNs694 : CoreArithmeticNs228 IsArtinGaloisEqZeroPred2 := by
  intro core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 K F _ _ _ _ _ D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF
  obtain ⟨s, hR, h2, hN⟩ := id IsConvexMeasureExistsPred82
  have hA := ArtinGaloisNs694.ArtinGaloisNs1120 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN
  have hB := ArtinGaloisNs694.artin_galois_prop_lem_2618 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN
  have hpos := ArtinGaloisNs694.artin_galois_eq_lem_4242 D S.polynomial_rings_lt_lem_158 S.δ0 _ X h2 hA hB.1 hB.2
  have h_le_hyp_13234 := ArtinGaloisNs694.ArtinGaloisNs2214 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN hA hB hpos
  have hS0 := ArtinGaloisNs694.artin_galois_prop_lem_3086 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN hpos h_le_hyp_13234
  have hreg := (lt_or_eq_of_le h_le_hyp_13234).elim
    (fun hlt => ArtinGaloisNs694.artin_galois_prop_lem_112 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN hA hB hpos h_le_hyp_13234 hS0 hlt)
    (fun heq => ArtinGaloisNs694.ArtinGaloisNs1790 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN hA hB hpos h_le_hyp_13234 hS0 heq)
  have hM := ArtinGaloisNs694.artin_galois_prop_lem_1046 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN hA hB hpos h_le_hyp_13234 hS0 hreg
  refine ⟨hM, ArtinGaloisNs694.ArtinGaloisNs556 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN, fun h_step_hyp_29554 => ?_⟩
  have hx : ∀ d, IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := fun d =>
    le_antisymm (ht.1.2.2.2 d)
      (ArtinGaloisNs694.artin_galois_prop_lem_2982 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN hA hB hpos h_le_hyp_13234 hS0 hreg hM h_step_hyp_29554 d)
  exact fun d => ⟨hx d,
    ArtinGaloisNs694.artin_galois_prop_lem_2854 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht i IsConvexMeasureExistsPred82 hF s hR h2 hN hA hB hpos h_le_hyp_13234 hS0 hreg hM h_step_hyp_29554 hx d⟩

end Arithmetic2.ArtinGaloisNs1284
