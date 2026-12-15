module
public import Proofs.MatrixLinear.CoreArithmeticNs172CombinatoricsGraphNs372
public import Proofs.AbelianHeights.CorollariesAbelianHeights812
public import Proofs.PolynomialRings.CoreArithmeticNs172PrimeZmodEq

@[expose] public section

namespace Corollaries.CoreArithmeticNs172

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

noncomputable def abelianHeightsDef_82 (g : SL(2, ℤ)) (τ : ℍ) : ℂ := (g 1 0 : ℂ) * τ + g 1 1

private lemma abelian_heights_ne_zero_lem_98 (g : SL(2, ℤ)) (τ : ℍ) :
    abelianHeightsDef_82 g τ * ((g • τ : ℍ) : ℂ) = (g 0 0 : ℂ) * τ + g 0 1 ∧ abelianHeightsDef_82 g τ ≠ 0 := by
  have h1 := coe_specialLinearGroup_apply g τ
  simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast] at h1
  have hf : abelianHeightsDef_82 g τ ≠ 0 := by
    intro h
    have h2 : ((g • τ : ℍ) : ℂ) = 0 := by
      rw [h1]
      simp only [abelianHeightsDef_82] at h
      rw [h, div_zero]
    have h3 := (g • τ).im_pos
    rw [← UpperHalfPlane.coe_im, h2, zero_im] at h3
    exact lt_irrefl _ h3
  refine ⟨?_, hf⟩
  rw [h1, abelianHeightsDef_82]
  exact mul_div_cancel₀ _ hf

private lemma matrix_linear_eq_lem_9042 {R : Type*} [CommRing R] (g : SL(2, ℤ)) :
    (g 0 0 : R) * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast congrArg (Int.cast : ℤ → R) h

private lemma abelian_heights_iff_lem_150 (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (abelianHeightsDef_192 (g • τ)).lattice ↔ abelianHeightsDef_82 g τ * x ∈ (abelianHeightsDef_192 τ).lattice := by
  obtain ⟨key, hf⟩ := abelian_heights_ne_zero_lem_98 g τ
  have diff_det_eq_of_matrix_lem_6 : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := matrix_linear_eq_lem_9042 g
  simp only [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    change _ = abelianHeightsDef_82 g τ * (m * 1 + n * ((g • τ : ℍ) : ℂ))
    push_cast
    simp only [abelianHeightsDef_82] at key ⊢
    change (_ : ℂ) * 1 + _ * (τ : ℂ) = _
    linear_combination (-(n : ℂ)) * key
  · rintro ⟨m, n, h⟩
    change (m : ℂ) * 1 + n * (τ : ℂ) = abelianHeightsDef_82 g τ * x at h
    refine ⟨g 0 0 * m - g 0 1 * n, g 1 1 * n - g 1 0 * m, ?_⟩
    change _ * 1 + _ * ((g • τ : ℍ) : ℂ) = x
    apply mul_left_cancel₀ hf
    rw [← h]
    push_cast
    simp only [abelianHeightsDef_82] at key ⊢
    linear_combination ((g 1 1 : ℂ) * n - g 1 0 * m) * key + ((m : ℂ) + n * τ) * diff_det_eq_of_matrix_lem_6

private lemma zmod_exists_of_prime_lem_14 (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ))
    (v : Fin 2 → ZMod p) (τ : ℍ) :
    ∃ ℓ ∈ (abelianHeightsDef_192 τ).lattice, abelianHeightsDef_82 g τ *
      polynomialRingsDef_88 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = polynomialRingsDef_88 p v τ + ℓ := by
  have : NeZero p := ⟨(matrix_linear_eq_lem_8250 p).ne_zero⟩
  obtain ⟨key, -⟩ := abelian_heights_ne_zero_lem_98 g τ
  set w := (g.1.map ((↑) : ℤ → ZMod p)).mulVec v with hw
  have hw0 : w 0 = (g 0 0 : ZMod p) * v 0 + (g 0 1 : ZMod p) * v 1 := by
    simp [hw]
  have hw1 : w 1 = (g 1 0 : ZMod p) * v 0 + (g 1 1 : ZMod p) * v 1 := by
    simp [hw]
  have diff_det_eq_of_matrix_lem_6 : (g 0 0 : ZMod p) * g 1 1 - g 0 1 * g 1 0 = 1 := matrix_linear_eq_lem_9042 g
  have e1 : (p : ℤ) ∣ ((w 0).val : ℤ) * g 1 1 - ((w 1).val : ℤ) * g 0 1 - (v 0).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hw0, hw1]
    linear_combination v 0 * diff_det_eq_of_matrix_lem_6
  have e2 : (p : ℤ) ∣ ((w 0).val : ℤ) * g 1 0 - ((w 1).val : ℤ) * g 0 0 + (v 1).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hw0, hw1]
    linear_combination (-v 1) * diff_det_eq_of_matrix_lem_6
  obtain ⟨k, hk⟩ := e1
  obtain ⟨l, hl⟩ := e2
  have hk' : ((w 0).val : ℂ) * g 1 1 - ((w 1).val : ℂ) * g 0 1 - (v 0).val = p * k := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
  have hl' : ((w 0).val : ℂ) * g 1 0 - ((w 1).val : ℂ) * g 0 0 + (v 1).val = p * l := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hl
  have hp : (p : ℂ) * (p : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (matrix_linear_eq_lem_8250 p).ne_zero)
  refine ⟨k * 1 + l * τ, PeriodPair.mem_lattice.2 ⟨k, l, rfl⟩, ?_⟩
  simp only [polynomialRingsDef_88, abelianHeightsDef_82, div_eq_mul_inv] at key ⊢
  linear_combination (-((w 1).val : ℂ) * (p : ℂ)⁻¹) * key + (p : ℂ)⁻¹ * hk' +
    ((τ : ℂ) * (p : ℂ)⁻¹) * hl' + ((k : ℂ) + l * τ) * hp

theorem zmod_eq_of_prime_lem_52 (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ) :
    zmodZmodDef_50 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      abelianHeightsDef_82 g τ ^ 2 * zmodZmodDef_50 p v τ := by
  obtain ⟨-, hf⟩ := abelian_heights_ne_zero_lem_98 g τ
  obtain ⟨nat_deg_eq_of_mvpoly_poly_lem_12, -, -⟩ := abelian_heights_eq_lem_2524 (abelianHeightsDef_192 τ) (abelianHeightsDef_192 (g • τ)) _ hf
    (abelian_heights_iff_lem_150 g τ)
  obtain ⟨ℓ, hℓ, h⟩ := zmod_exists_of_prime_lem_14 p g v τ
  rw [zmodZmodDef_50, zmodZmodDef_50, nat_deg_eq_of_mvpoly_poly_lem_12, h]
  exact congrArg _ (PeriodPair.weierstrassP_add_coe _ _ ⟨ℓ, hℓ⟩)

theorem abelian_heights_eq_lem_1330 (g : SL(2, ℤ)) (τ : ℍ) :
    abelianHeightsDef_246 (g • τ) = abelianHeightsDef_82 g τ ^ 4 * abelianHeightsDef_246 τ ∧
      abelianHeightsDef_328 (g • τ) = abelianHeightsDef_82 g τ ^ 6 * abelianHeightsDef_328 τ ∧
      abelianHeightsDef_74 (g • τ) = abelianHeightsDef_82 g τ ^ 12 * abelianHeightsDef_74 τ := by
  obtain ⟨-, hf⟩ := abelian_heights_ne_zero_lem_98 g τ
  obtain ⟨-, h₂, h₃⟩ := abelian_heights_eq_lem_2524 (abelianHeightsDef_192 τ) (abelianHeightsDef_192 (g • τ)) _ hf
    (abelian_heights_iff_lem_150 g τ)
  have h₄ : abelianHeightsDef_246 (g • τ) = abelianHeightsDef_82 g τ ^ 4 * abelianHeightsDef_246 τ := by
    rw [abelianHeightsDef_246, abelianHeightsDef_246, h₂]; ring
  have h₆ : abelianHeightsDef_328 (g • τ) = abelianHeightsDef_82 g τ ^ 6 * abelianHeightsDef_328 τ := by
    rw [abelianHeightsDef_328, abelianHeightsDef_328, h₃]; ring
  refine ⟨h₄, h₆, ?_⟩
  rw [abelianHeightsDef_74, abelianHeightsDef_74, h₄, h₆]
  ring

theorem abelian_heights_eq_lem_1548 : IsPrimeZmodEqPred10 := by
  intro p _ g v τ
  exact zmod_eq_of_prime_lem_52 p g v τ

theorem abelian_heights_eq_lem_1520 : IsPrimeZmodEqPred4 := by
  intro k p _ g v τ
  obtain ⟨-, hf⟩ := abelian_heights_ne_zero_lem_98 g τ
  obtain ⟨h₄, h₆, hΔ⟩ := abelian_heights_eq_lem_1330 g τ
  have h_ne_zero_hyp_338 : abelianHeightsDef_82 g τ ^ 12 ≠ 0 := pow_ne_zero 12 hf
  fin_cases k <;> simp only [absZmodDef_24]
  · rw [zmod_eq_of_prime_lem_52, h₄, h₆, hΔ]
    generalize abelianHeightsDef_82 g τ = f at h_ne_zero_hyp_338 ⊢
    rw [show f ^ 4 * abelianHeightsDef_246 τ * (f ^ 6 * abelianHeightsDef_328 τ) * (f ^ 2 * zmodZmodDef_50 p v τ) =
        f ^ 12 * (abelianHeightsDef_246 τ * abelianHeightsDef_328 τ * zmodZmodDef_50 p v τ) by ring, mul_div_mul_left _ _ h_ne_zero_hyp_338]
  · rw [zmod_eq_of_prime_lem_52, h₄, hΔ]
    generalize abelianHeightsDef_82 g τ = f at h_ne_zero_hyp_338 ⊢
    rw [show (f ^ 4 * abelianHeightsDef_246 τ) ^ 2 * (f ^ 2 * zmodZmodDef_50 p v τ) ^ 2 =
        f ^ 12 * (abelianHeightsDef_246 τ ^ 2 * zmodZmodDef_50 p v τ ^ 2) by ring, mul_div_mul_left _ _ h_ne_zero_hyp_338]
  · rw [zmod_eq_of_prime_lem_52, h₆, hΔ]
    generalize abelianHeightsDef_82 g τ = f at h_ne_zero_hyp_338 ⊢
    rw [show f ^ 6 * abelianHeightsDef_328 τ * (f ^ 2 * zmodZmodDef_50 p v τ) ^ 3 =
        f ^ 12 * (abelianHeightsDef_328 τ * zmodZmodDef_50 p v τ ^ 3) by ring, mul_div_mul_left _ _ h_ne_zero_hyp_338]

end Corollaries.CoreArithmeticNs172
