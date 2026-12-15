import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLe144
import Proofs.CoreArithmetic.LPolynomialRingsEq
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]

variable (H) in
def matrix_linear_le_lem_12 (t : Fin l → R) : CoreArithmeticNs1920 n R := diagonal fun a => (fun k => (H.wt a k : R)) ⬝ᵥ t
theorem core_arithmetic_eq_zero_lem_442 (t : Fin l → R) (i) : ad H.L R (matrix_linear_le_lem_12 H t *ᵥ Pi.single i 1) = matrix_linear_le_lem_12 H t * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * matrix_linear_le_lem_12 H t := by
  rw [matrix_linear_le_lem_12, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul, matrix_linear_eq_zero_lem_1314, deriv_coeff_nat_deg_eq_lem_10]
  ext a b
  by_cases e : H.L.c i a b = 0
  · simp [e]
  · simp [H.matrixLinearDef_1292 _ _ _ e, dotProduct, mul_add, Finset.sum_add_distrib, mul_comm]
theorem core_arithmetic_mem_lem_682 (t : Fin l → R) : matrix_linear_le_lem_12 H t ∈ PolynomialRingsNs1658 H R {0} := fun _ _ h => diagonal_apply_ne _ fun e => h (by simp [e])
theorem Std.core_arithmetic_exists_lem_1106 (σ : Std H) : ArtinGaloisNs636 H ℝ := σ.tac_step_4 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
theorem Std.matrix_linear_prop_of_mvpoly_poly_lem_16 (σ : Std H) {y : IsPolynomialRingsEqPred490 n ℝ} (hy : SchemesCurvesNs156 H y) : ∃ t, ad H.L ℝ y = matrix_linear_le_lem_12 H t := by
  choose z hz using fun k => σ.core_arithmetic_exists_lem_1106.tot_deg_ne_zero_lem_2 (core_arithmetic_eq_zero_lem_442 (Pi.single k 1))
  have h1 : ∀ t : Fin l → ℝ, ad H.L ℝ (∑ k, t k • z k) = matrix_linear_le_lem_12 H t := fun t => by
    simp only [sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, ← hz]
    ext a b
    by_cases e : a = b <;> simp [matrix_linear_le_lem_12, Matrix.sum_apply, e, dotProduct, Pi.single_apply, mul_comm]
  let ζ := LinearMap.funLeft ℝ ℝ (Subtype.val : {i // H.wt i = 0} → Fin n) ∘ₗ Fintype.linearCombination ℝ z
  have h2 : ∀ (t : Fin l → ℝ) (y : IsPolynomialRingsEqPred490 n ℝ), SchemesCurvesNs156 H y → (ζ t = fun i => y i.1) → ad H.L ℝ y = matrix_linear_le_lem_12 H t := fun t y a b => by
    rw [← h1]
    refine congrArg _ (funext fun i => ?_)
    by_cases e : H.wt i = 0
    · exact (congrFun b ⟨i, e⟩).symm
    · rw [a i e, σ.core_arithmetic_exists_lem_1106.coreArithmeticDef_100 (S := {0}) (y := ∑ k, t k • z k) (by rw [h1]; exact core_arithmetic_mem_lem_682 t) e]
  obtain ⟨t, ht⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ζ) (by
    simp [Fintype.card_subtype, σ.rank])).1 ((injective_iff_map_eq_zero _).2 fun t h => funext fun k => by
      obtain ⟨i, hi⟩ := σ.base.1 k
      simpa [sum_eq_zero_lem_176, matrix_linear_le_lem_12, hi, dotProduct, Pi.single_apply, eq_comm] using congrFun₂ (h2 t 0 (fun _ _ => rfl) h) i i) fun i => y i.1
  exact ⟨t, h2 t y hy ht⟩
theorem Std.matrix_linear_eq_lem_3368 (σ : Std H) (i) : ∃ j, H.wt i + H.wt j = 0 ∧ PureShimura.matrix_linear_mem_lem_2370 H.L ℝ i j ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, PureShimura.matrix_linear_mem_lem_2370 H.L ℝ i j ≠ 0 := not_forall.1 fun h => σ.core_arithmetic_exists_lem_1106.matrix_linear_mem_lem_2370.ne_zero (det_eq_zero_of_row_eq_zero i h)
  refine ⟨j, by_contra fun e => hj ?_, hj⟩
  have := matrix_linear_eq_lem_12614 (L := H.L) (R := ℝ) (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, mulVec_single_one] at this
  exact this.trans (Finset.sum_eq_zero fun a _ => matrix_abs_lt_lem_56 (S'' := {H.wt i + H.wt j}) (matrix_linear_eq_zero_lem_1540 (S := {H.wt i}) rfl)
    (matrix_linear_eq_zero_lem_1540 (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; rfl) a a (by simpa [eq_comm] using e))

variable (H) in
structure MatrixLinearNs510 (i j : Fin n) (m : ℤ) (ν : Fin l → ℤ) : Prop where
  matrix_linear_eq_lem_3368 : H.wt i + H.wt j = 0
  ne : m ≠ 0
  two : H.wt i ⬝ᵥ ν = 2
  matrix_linear_le_of_matrix_lem_2 : (2 : ℤ) • (H.L.c i * H.L.c j - H.L.c j * H.L.c i) = m • diagonal fun a => H.wt a ⬝ᵥ ν
  IsMvpolyPolyCardExistsPred10 : ∀ a, -2 ≤ H.wt a ⬝ᵥ ν ∧ H.wt a ⬝ᵥ ν ≤ 2
  form : ∀ k, 2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a k = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i k
theorem Std.artin_galois_exists_lem_268 (σ : Std H) {i j} (hi : H.wt i ≠ 0) (e : H.wt i + H.wt j = 0) : ∃ m ν, MatrixLinearNs510 H i j m ν := by
  have γ := σ.core_arithmetic_exists_lem_1106
  have hj : H.wt j ≠ 0 := fun a => hi (by simpa [a] using e)
  obtain ⟨j', e', linear_recurrence_eq_lem_476⟩ := σ.matrix_linear_eq_lem_3368 i
  obtain rfl := H.one j j' (add_left_cancel (e.trans e'.symm)) hj
  obtain ⟨t, ht⟩ := σ.matrix_linear_prop_of_mvpoly_poly_lem_16 (y := ad H.L ℝ (Pi.single i 1) *ᵥ Pi.single j 1) fun a b => by
    simpa using matrix_linear_eq_zero_lem_1540 (H := H) (R := ℝ) (S := {H.wt i}) rfl a j fun c => b ((sub_eq_iff_eq_add.1 c).trans e)
  let w : Fin n → (Fin l → ℝ) → ℝ := fun a s => (fun k => (H.wt a k : ℝ)) ⬝ᵥ s
  have abelianHeightsDef_260 : ∀ {a b}, H.wt a + H.wt b = 0 → ∀ s, w b s = -w a s := fun h s => by
    simp [w, eq_neg_of_add_eq_zero_right h, dotProduct]
  have complexAnalyticDef_38 : ∀ s a, matrix_linear_le_lem_12 H s *ᵥ Pi.single a 1 = w a s • Pi.single a 1 := fun s a => by
    rw [matrix_linear_le_lem_12, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul]
  have f1 : ∀ s, ∑ a, w a t * w a s = w i s * PureShimura.matrix_linear_mem_lem_2370 H.L ℝ i j := fun s => by
    obtain ⟨z, hz⟩ := γ.tot_deg_ne_zero_lem_2 (core_arithmetic_eq_zero_lem_442 s)
    have := matrix_linear_eq_lem_12614 (L := H.L) (ad H.L ℝ (Pi.single i 1) *ᵥ Pi.single j 1) z
    rw [ht, ← hz, matrix_eq_lem_1636, matrix_eq_lem_1910, ← hz, complexAnalyticDef_38, mulVec_neg, dotProduct_neg, neg_neg, matrix_linear_eq_lem_2948, matrix_linear_le_lem_12, matrix_linear_le_lem_12, diagonal_mul_diagonal,
      trace_diagonal] at this
    rw [← this]; simp
  have m0 : w i t ≠ 0 := fun a => hi (funext fun k => by
    have b := f1 t
    rw [a, zero_mul, Finset.sum_mul_self_eq_zero_iff] at b
    have c := f1 (Pi.single k 1)
    rw [Finset.sum_eq_zero fun a h => by rw [b a h, zero_mul]] at c
    simpa [w] using (mul_eq_zero.1 c.symm).resolve_right linear_recurrence_eq_lem_476)
  have linear_recurrence_eq_lem_486 : ∀ a, ad H.L ℝ (ad H.L ℝ (Pi.single i 1) *ᵥ (-(2 * w i t)⁻¹ • Pi.single j 1)) *ᵥ Pi.single a 1 =
      (-(2 * w a t / w i t) / 4) • Pi.single a 1 := fun a => by
    rw [mulVec_smul, matrix_linear_eq_zero_lem_1314, ht, smul_mulVec, complexAnalyticDef_38, smul_smul]
    congr 1; field_simp; ring
  have linear_recurrence_eq_lem_500 := fun a => core_arithmetic_exists_lem_1350 (L := H.L) (e := Pi.single i 1) (f := -(2 * w i t)⁻¹ • Pi.single j 1) rfl
    (by rw [mulVec_smul _ _ (Pi.single j 1), linear_recurrence_eq_lem_486, smul_comm, abelianHeightsDef_260 e]; congr 1; field_simp; ring)
    (by rw [matrix_linear_eq_zero_lem_1314, smul_pow, γ.convexMeasureDef_696 j hj, smul_zero]) (by rw [linear_recurrence_eq_lem_486]; congr 1; field_simp; ring) (γ.convexMeasureDef_696 i hi)
    (by simp) (linear_recurrence_eq_lem_486 a)
  choose s hs using σ.base.1
  choose ν hν using fun k => (linear_recurrence_eq_lem_500 (s k)).2.1
  have n1 : ∀ a, ((H.wt a ⬝ᵥ ν : ℤ) : ℝ) = 2 * w a t / w i t := fun a => by
    have : ∀ k, w (s k) t = t k := fun k => by simp [w, hs, dotProduct, Pi.single_apply]
    generalize w i t = m at hν
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, ← hν, this]
    simp only [w, dotProduct, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have polynomial_rings_not_lem_24 : ∀ a b, (((H.L.c i * H.L.c j - H.L.c j * H.L.c i) a b : ℤ) : ℝ) = matrix_linear_le_lem_12 H t a b := fun a b => by
    rw [← ht, matrix_linear_eq_lem_4996, deriv_coeff_nat_deg_eq_lem_10, deriv_coeff_nat_deg_eq_lem_10]; simp [Matrix.mul_apply]
  have convexMeasureDef_106 : ∀ a, H.wt a ⬝ᵥ ν ≤ 2 := fun a => by exact_mod_cast (n1 a).trans_le (linear_recurrence_eq_lem_500 a).1
  refine ⟨(H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i, ν, e, fun a => m0 (by simpa [a, matrix_linear_le_lem_12] using (polynomial_rings_not_lem_24 i i).symm),
    by exact_mod_cast (n1 i).trans (mul_div_cancel_right₀ _ m0), Matrix.ext fun a b => Int.cast_injective (α := ℝ) ?_,
    fun a => ⟨?_, convexMeasureDef_106 a⟩, fun k => Int.cast_injective (α := ℝ) ?_⟩
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_mul, polynomial_rings_not_lem_24, polynomial_rings_not_lem_24, matrix_linear_le_lem_12, diagonal_apply_eq,
      diagonal_apply, diagonal_apply]
    split_ifs
    · rw [n1]; exact (mul_div_cancel₀ _ m0).symm
    · simp
  · obtain ⟨b, h, -⟩ := σ.matrix_linear_eq_lem_3368 a
    have := convexMeasureDef_106 b
    rw [eq_neg_of_add_eq_zero_right h, neg_dotProduct] at this
    omega
  · have a1 := f1 (Pi.single k 1)
    have a2 := f1 t
    simp only [show ∀ a, w a (Pi.single k 1) = H.wt a k by simp [w]] at a1
    simp only [Int.cast_mul, Int.cast_sum, Int.cast_pow, n1, show ∀ a b : ℝ, 2 * a / w i t * b = 2 / w i t * (a * b) by intros; ring,
      show ∀ a : ℝ, (2 * a / w i t) ^ 2 = (2 / w i t) ^ 2 * (a * a) by intros; ring, ← Finset.mul_sum, a1, a2]
    field_simp
    norm_num
theorem MatrixLinearNs510.sum_eq_lem_1672 {i j m ν} (c : MatrixLinearNs510 H i j m ν) (s : Fin l → ℤ) :
    2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ s = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i ⬝ᵥ s := by
  simp only [dotProduct.eq_1 _ s, Finset.mul_sum _ _ (_ ⬝ᵥ ν), ← mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, ← mul_assoc, c.form, mul_assoc]
theorem MatrixLinearNs510.nat_deg_exists_lem_2 {i j m ν} (c : MatrixLinearNs510 H i j m ν) : 0 < ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 := by
  have := Finset.single_le_sum (fun a _ => sq_nonneg (H.wt a ⬝ᵥ ν)) (Finset.mem_univ i)
  rw [c.two] at this; omega
theorem Std.det_eq_lem_278 (σ : Std H) {i j} (hi : H.wt i ≠ 0) (hj : H.wt j ≠ 0) (e : H.wt i + H.wt j ≠ 0) :
    ∃ ν, 0 < H.wt i ⬝ᵥ ν ∧ 0 < H.wt j ⬝ᵥ ν := by
  obtain ⟨_, ν, c⟩ := σ.artin_galois_exists_lem_268 hi (σ.matrix_linear_eq_lem_3368 i).choose_spec.1
  obtain ⟨_, μ, d⟩ := σ.artin_galois_exists_lem_268 hj (σ.matrix_linear_eq_lem_3368 j).choose_spec.1
  have h1 := (c.IsMvpolyPolyCardExistsPred10 j).1
  have h2 := (d.IsMvpolyPolyCardExistsPred10 i).1
  by_cases h : H.wt j ⬝ᵥ ν = -2 ∧ H.wt i ⬝ᵥ μ = -2
  · have a1 := c.sum_eq_lem_1672 μ
    have a2 := d.sum_eq_lem_1672 ν
    rw [h.2] at a1
    rw [h.1, Finset.sum_congr rfl fun a _ => mul_comm _ _] at a2
    have a3 := fun a => pow_eq_zero_iff two_ne_zero |>.1 <| (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      sq_nonneg (H.wt a ⬝ᵥ ν + H.wt a ⬝ᵥ μ)).1 (by
      simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; omega) a (Finset.mem_univ a)
    refine (e (funext fun k => mul_left_cancel₀ c.nat_deg_exists_lem_2.ne' ?_)).elim
    rw [Pi.add_apply, mul_add, ← c.form, show ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 = ∑ a, (H.wt a ⬝ᵥ μ) ^ 2 by omega, ← d.form, ← mul_add,
      ← Finset.sum_add_distrib]
    simp [← add_mul, a3]
  · by_cases k : H.wt j ⬝ᵥ ν = -2
    · exact ⟨(2 : ℤ) • ν + (3 : ℤ) • μ, by simp only [dotProduct_add, dotProduct_smul, c.two, d.two, smul_eq_mul]; omega⟩
    · exact ⟨(3 : ℤ) • ν + (2 : ℤ) • μ, by simp only [dotProduct_add, dotProduct_smul, c.two, d.two, smul_eq_mul]; omega⟩

end PureShimura.MatrixLinearNs1452
