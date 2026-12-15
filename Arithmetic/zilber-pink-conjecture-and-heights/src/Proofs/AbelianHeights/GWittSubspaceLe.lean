import Proofs.WittSubspace.HPolynomialRingsNs1400
import Proofs.AbelianHeights.KMvpolyPolySupp
import Proofs.CombinatoricsGraph.GCombinatoricsGraphEq
import Proofs.ArtinGalois.CurveReductionValIff282
import Proofs.PolynomialRings.CurveReductionCoeffNatDegPart2

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisNs298.G
open MvPolynomial NumberField MatrixLinearNs2372 CoreArithmeticNs1418 CoreArithmeticNs1418.G OptimalSubvarieties.MatrixLinearNs1842.K
open Arithmetic2.V.EffectiveForm (Bounded2)

theorem witt_subspace_le_of_coeff_nat_deg_lem (p1 : CurveReduction.PolynomialRingsNs244) {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {D B Z s : ℕ} (h : CurveReduction.MatrixLinearNs1270 P D B)
    (IsConvexMeasureExistsPred82 : Fintype.card σ ≤ Z) (h1 : D ≤ s) (h2 : (D + 1) ^ Z * B ≤ 2 ^ s) : Bounded2 s P := by
  classical
  obtain ⟨d, c⟩ := p1 σ P D B h
  have k : P.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (D + 1)).card :=
    Finset.card_le_card_of_injOn (fun m => ⇑m) (fun m hm => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2
      (Nat.lt_succ_of_le (((monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree P i)).trans d)))
      fun _ _ _ _ e => DFunLike.coe_injective e
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at k
  refine ⟨d.trans h1, (Finset.sum_le_card_nsmul _ _ B fun m _ => ?_).trans ((Nat.mul_le_mul_right B
    (k.trans (Nat.pow_le_pow_right D.succ_pos IsConvexMeasureExistsPred82))).trans h2)⟩
  have : |P.coeff m| ≤ B := by exact_mod_cast c m
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem abelian_heights_prop_lem_124 (p1 : CurveReduction.PolynomialRingsNs244) {E₀ G : ℕ → ℕ} (h : Arithmetic2.PointBounds.MatrixLinearQuotientsNs E₀)
    (hG : ∀ Z, ContainsSpecialLinear Z → E₀ (4 * Z) * (3 * (E₀ (4 * Z)).factorial) ≤ G Z) : H.MvpolyPolyInfPlaceStruct4 G := by
  intro σ ν _ _ _ _ ρ Z IsConvexMeasureExistsPred82 hc hρ F _ _ x v hT hI A B A1 WittSubspaceNs1172
  classical
  have polynomial_rings_eq_lem_4406 := hG Z IsConvexMeasureExistsPred82
  have CoreArithmeticNs3124 : 65536 ≤ Z := IsConvexMeasureExistsPred82
  obtain ⟨g, hg⟩ : ∃ g, g = 4 * Z := ⟨_, rfl⟩
  rw [← hg] at polynomial_rings_eq_lem_4406
  have mvpoly_poly_eq_lem_1986 : E₀ g ≤ G Z := (Nat.le_mul_of_pos_right _ (by positivity)).trans polynomial_rings_eq_lem_4406
  have matrix_linear_le_lem_2338 : ∀ P : MvPolynomial (σ ⊕ ν) ℤ, CurveReduction.MatrixLinearNs1270 P 1 (2 : ℕ) → Bounded2 g P := fun P hP => witt_subspace_le_of_coeff_nat_deg_lem p1 hP hc (by omega) (by
    rw [← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega))
  have g2 : ∀ l, Bounded2 g (X l : MvPolynomial (σ ⊕ ν) ℤ) := fun l => matrix_linear_le_lem_2338 _ fun t r h1 h2 => by
    rw [aeval_X, pow_one]; push_cast; linarith [h2 l]
  have coreArithmeticDef_2204 : ∀ l, Bounded2 g (1 + X l : MvPolynomial (σ ⊕ ν) ℤ) := fun l => matrix_linear_le_lem_2338 _ fun t r h1 h2 => by
    rw [map_add, map_one, aeval_X, pow_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]; push_cast; linarith [h2 l]
  have artin_galois_eq_lem_10278 : Bounded2 g (1 : MvPolynomial (σ ⊕ ν) ℤ) := matrix_linear_le_lem_2338 _ fun t r h1 h2 => by
    rw [map_one, norm_one, pow_one]; push_cast; linarith
  have matrixLinearDef_936 : Z * Z + Z ≤ 2 ^ 2 ^ g := by
    have h1 := sqrt_norm_sum_le_lem IsConvexMeasureExistsPred82
    have h2 := Z.lt_two_pow_self
    have h3 : 2 ^ (Z + 1) ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos (le_trans (by omega) g.lt_two_pow_self.le)
    rw [pow_succ] at h3
    omega
  have g1 : ∀ i, Bounded2 (2 ^ 2 ^ g) (ρ i) := fun i => witt_subspace_le_of_coeff_nat_deg_lem p1 (D := Z) (B := 2 ^ Z) (by exact_mod_cast hρ i) hc
    ((Nat.le_add_left _ _).trans matrixLinearDef_936) ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Z.lt_two_pow_self Z)).trans (by
      rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos matrixLinearDef_936))
  have artin_galois_eq_lem_4184 : (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) ≤ (∑ l, Height.logHeight₁ (x l)) / Z := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _)
      (Nat.cast_pos.2 (by omega)) (by exact_mod_cast (by omega : Z ≤ g + 1))
  refine (h g σ ν ((σ ⊕ ν) × Fin 3) ρ (fun k => ![X k.1, 1 + X k.1, if x k.1 = 0 then 1 else 1 + X k.1] k.2)
    (fun k => ![1, 1, if x k.1 = 0 then 1 else X k.1] k.2) (by rw [Fintype.card_prod, Fintype.card_fin]; omega)
    g1 ?_ F x v (fun k => matrixLinearDef_580 (x k.1) k.2) (fun s k => v s k.1 * deriv_eq_lem_6 (x k.1) k.2) hT ?_ ?_).elim
    (fun ⟨H, a, b, c⟩ => (a (hI H ((N.supp_coeff_le_of_mvpoly_poly_lem_108 b).mono mvpoly_poly_eq_lem_1986 (pow_le_pow_right₀ one_le_two mvpoly_poly_eq_lem_1986)) c)).elim) fun a =>
      (a A B A1 WittSubspaceNs1172).trans (add_le_add artin_galois_eq_lem_4184 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  · rintro ⟨l, i⟩
    fin_cases i
    · exact ⟨g2 l, artin_galois_eq_lem_10278⟩
    · exact ⟨coreArithmeticDef_2204 l, artin_galois_eq_lem_10278⟩
    · change Bounded2 g (if _ then _ else _) ∧ Bounded2 g (if _ then _ else _)
      split_ifs
      exacts [⟨artin_galois_eq_lem_10278, artin_galois_eq_lem_10278⟩, ⟨coreArithmeticDef_2204 l, g2 l⟩]
  · rintro ⟨l, i⟩
    fin_cases i
    · simp [matrixLinearDef_580]
    · simp [matrixLinearDef_580]
    · by_cases z : x l = 0
      · simp [matrixLinearDef_580, z]
      · simp [matrixLinearDef_580, z, mul_add, add_comm]
  · rintro s ⟨l, i⟩
    fin_cases i
    · simpa [deriv_eq_lem_6, -pderiv_X] using (mvpoly_poly_deriv_eq_lem_146 x (v s) l 1).symm
    · simpa [deriv_eq_lem_6, -pderiv_X] using (mvpoly_poly_deriv_eq_lem_146 x (v s) l 1).symm
    · by_cases z : x l = 0
      · simp [deriv_eq_lem_6, z]
      · refine Eq.trans ?_ ((mvpoly_poly_deriv_eq_lem_146 x (v s) l (-(x l)⁻¹)).symm.trans (Finset.sum_congr rfl fun k _ => ?_))
        · simp [deriv_eq_lem_6, z]; field_simp
        · simp [matrixLinearDef_580, z, -pderiv_X, mul_add]
  · have d1 : (1 : ℝ) ≤ Module.finrank ℚ F := Nat.one_le_cast.2 Module.finrank_pos
    have convexMeasureDef_642 : 0 ≤ Real.log |(discr F : ℝ)| / Module.finrank ℚ F :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (by linarith)
    have f1 : (1 : ℝ) ≤ (E₀ g).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
    have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) (E₀ g)
    rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ)))
      (show (0 : ℝ) ≤ Module.finrank ℚ F * (E₀ g).factorial by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 polynomial_rings_eq_lem_4406) (by linarith))
    push_cast
    rw [Arithmetic2.AllDegreesForm.artinGaloisDef_10, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    change _ + Real.log |(discr F : ℝ)| / Module.finrank ℚ F ≤ _
    nlinarith

theorem abelian_heights_eq_lem_2844 (p1 : CurveReduction.PolynomialRingsNs244) : H.MvpolyPolyInfPlaceStruct4 (absDef_436 40) :=
  abelian_heights_prop_lem_124 p1 (Arithmetic2.PointBounds.abelian_heights_eq_lem_3092 Arithmetic2.AllDegreesForm.WittSubspaceNs612.core_arithmetic_eq_lem_16780 _ Arithmetic2.PointBounds.core_arithmetic_eq_lem_7970) fun Z IsConvexMeasureExistsPred82 => by
    have e : ∀ x, AbcStatement.tower 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
    have hn := le_refl Z
    refine (?_ : Le 40 Z _) IsConvexMeasureExistsPred82
    beta_reduce
    rw [e]
    repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14

end ArtinGaloisNs298.G
