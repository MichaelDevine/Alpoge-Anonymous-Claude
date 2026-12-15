import Proofs.ArtinGalois.PComplexAnalytic2
import Proofs.ArtinGalois.MatrixLinearNs1842Mono

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372 NumberField
open ArtinGaloisNs298.P (complexAnalyticDef_2 PolynomialRingsNs64 CoreArithmeticNs2000 matrix_linear_eq_lem_14054 artin_galois_le_lem_342)
variable {g r : ℕ}

lemma abelian_heights_exists_lem_144 (wt : CoreArithmeticNs3752) (h0 : CardStruct) (k : AlgClosureLoc10) [NumberField k] {x : ℂ} {σ₀ : ℂ ≃+* ℂ} (m : x ∈ k) (m' : σ₀ x ∈ k)
    (ne : σ₀ x ≠ x) {H : ℝ} (h : complexAnalyticDef_2 x ≤ H) : ConvexMeasureNs1494 k (fun O => ∃ σ, ArtinGaloisNs1728 O σ ∧ σ₀ x = σ x) (3 * H + 1) := by
  have x0 : x ≠ 0 := fun z => ne (by simp [z])
  let z : Bool → k := fun b => cond b (⟨_, m'⟩ - ⟨x, m⟩) (⟨x, m⟩ : k)⁻¹
  have z0 : ∀ b, z b ≠ 0 := by
    rintro (_ | _)
    exacts [inv_ne_zero fun c => x0 (congrArg Subtype.val c), sub_ne_zero.2 fun c => ne (congrArg Subtype.val c)]
  refine ((wt k).1 Bool Finset.univ _ _ _ (fun b _ => (wt k).2.2.1 (z b) 1 (z0 b) one_pos) ?_).mono (fun _ x => x) ?_
  · rintro O - ⟨σ, s1, s2⟩
    by_cases c : x ∈ O
    · have := s1 x (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_exists_lem_354 k m) c
      rw [← s2] at this
      exact ⟨true, Finset.mem_univ _, z true, this, (pow_one _).ge⟩
    · have : O.valuation x⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 ((O.valuation_le_one_iff x).not.2 c))
      exact ⟨false, Finset.mem_univ _, z false, this, (pow_one _).ge⟩
  · have linear_recurrence_eq_lem_96 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
    have a := Height.logHeight₁_sub_le (⟨_, m'⟩ : k) ⟨x, m⟩
    rw [totalWeight_eq_finrank] at a
    have h1 := (div_le_iff₀ linear_recurrence_eq_lem_96).1 ((matrix_linear_eq_lem_14054 h0 k ⟨x, m⟩).symm.trans_le h)
    have h2 := (div_le_iff₀ linear_recurrence_eq_lem_96).1 ((matrix_linear_eq_lem_14054 h0 k ⟨_, m'⟩).symm.trans_le ((artin_galois_le_lem_342 h0 σ₀ x).trans_le h))
    simp only [Fintype.sum_bool, Nat.cast_one, div_one, z, cond_true, cond_false, Height.logHeight₁_inv]
    rw [← add_div, div_le_iff₀ linear_recurrence_eq_lem_96]
    nlinarith [Real.log_two_lt_d9]

lemma abelian_heights_prop_of_deg_lem (h0 : CardStruct) {κ κ' : Type} {x : κ → ℂ} {d R : ℕ} {t : ℝ} (α : κ' → κ →₀ ℕ) (h : PolynomialRingsNs64 x d) (h' : CoreArithmeticNs2000 x t) (t0 : 0 ≤ t)
    (hα : ∀ i, (α i).degree ≤ R) : PolynomialRingsNs64 (prod_eq_lem_2 α x) d ∧ CoreArithmeticNs2000 (prod_eq_lem_2 α x) (R * t) := by
  obtain ⟨k, _, a, b⟩ := h
  refine ⟨⟨k, inferInstance, a, fun i => prod_mem fun j _ => pow_mem (b j) _⟩, fun i => ?_⟩
  have e : prod_eq_lem_2 α x i = ((∏ j ∈ (α i).support, (⟨x j, b j⟩ : k) ^ α i j : k) : ℂ) := by simp [prod_eq_lem_2, Finsupp.prod]
  rw [e, matrix_linear_eq_lem_14054 h0]
  refine (div_le_div_of_nonneg_right (Height.logHeight₁_prod_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum (g := fun j => (α i j : ℝ) * t) fun j _ => ?_).trans ?_
  · rw [Height.logHeight₁_pow, mul_div_assoc, ← matrix_linear_eq_lem_14054 h0]
    exact mul_le_mul_of_nonneg_left (h' j) (Nat.cast_nonneg _)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finsupp.degree_apply _).symm.trans_le (hα i)) t0

lemma abelian_heights_eq_lem_2532 {M : ℕ} {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) {x y : tensorLiouvilleDef_74 g r M → ℂ} (h : ConvexMeasureNs1122 x y) :
    IsMvpolyPolyCoeffNeZeroPred (prod_eq_lem_2 D.α y) = IsMvpolyPolyCoeffNeZeroPred (prod_eq_lem_2 D.α x) := by
  obtain ⟨s, s0, rfl⟩ := h
  have e : ∀ i, prod_eq_lem_2 D.α (s • x) i = s ^ (D.α i).degree * prod_eq_lem_2 D.α x i := fun i => by
    simp only [prod_eq_lem_2, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  ext i
  rw [IsMvpolyPolyCoeffNeZeroPred, IsMvpolyPolyCoeffNeZeroPred, e, e, (D.hom i.1 i.2).1, mul_div_mul_left _ _ (pow_ne_zero _ s0)]

lemma polynomial_rings_le_lem_48 {h H W : ℝ} {U Q c δ d : ℕ} (H0 : 0 ≤ H) (CoreArithmeticNs2152 : 0 ≤ W) (witt_subspace_eq_lem_336 : U + 2 * U * (5 + ((U ^ 3 + U) * W + 1)) + 2 ≤ Q)
    (core_arithmetic_exists_lem_182 : δ ≤ Q * d) (matrix_linear_ne_zero_lem_334 : 2 * c + 2 + 1 ≤ Q) (e : U * δ + h + 2 ≤ (U + 2 * |(U : ℝ)| *
      (|Real.log 4 + Real.log (1 : ℕ) + H| + (3 * H + 1) + (U ^ 3 + U) * W + 1) + 2) * (δ : ℝ) ^ (2 * c + 2)) :
    h ≤ (Q * (d + H + 2)) ^ Q := by
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have u0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  have CoreArithmeticNs1878 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have core_arithmetic_le_lem_2090 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  rw [Nat.cast_one, Real.log_one, add_zero, abs_of_nonneg u0, abs_of_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) H0),
    add_assoc _ _ (1 : ℝ)] at e
  have CoreArithmeticNs3124 : 0 ≤ ((U : ℝ) ^ 3 + U) * W + 1 := by positivity
  generalize ((U : ℝ) ^ 3 + U) * W + 1 = Z at *
  have a1 : U + 2 * U * (Real.log 4 + H + (3 * H + 1) + Z) + 2 ≤ Q * (d + H + 2) := by
    have mvpoly_poly_eq_lem_1986 := mul_le_mul_of_nonneg_right witt_subspace_eq_lem_336 (show 0 ≤ d + H + 2 by positivity)
    have polynomial_rings_eq_lem_4406 := mul_nonneg (show 0 ≤ U + 2 * U * Z + 2 by positivity) (show 0 ≤ d + H + 1 by positivity)
    have polynomial_rings_eq_lem_3516 := mul_le_mul_of_nonneg_left (show Real.log 4 + H + (3 * H + 1) ≤ 5 * (d + H + 2) by linarith) u0
    linarith
  have a2 : (δ : ℝ) ≤ Q * (d + H + 2) := (show (δ : ℝ) ≤ Q * d by exact_mod_cast core_arithmetic_exists_lem_182).trans (by gcongr; linarith)
  have a3 := e.trans (mul_le_mul a1 (pow_le_pow_left₀ (Nat.cast_nonneg _) a2 _) (by positivity) (by positivity))
  rw [← pow_succ'] at a3
  have := a3.trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le CoreArithmeticNs1878 (by linarith)) matrix_linear_ne_zero_lem_334)
  linarith [mul_nonneg u0 (Nat.cast_nonneg δ)]
end OptimalSubvarieties.MatrixLinearNs1842
