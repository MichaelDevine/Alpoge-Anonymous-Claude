import Mathlib
import Proofs.ConvexMeasure.CoreArithmeticNs3740Deriv10
set_option autoImplicit false

noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open MeasureTheory Metric

theorem convex_measure_eq_lem_2042 {n : ℕ} (L : MatrixMatrixSumStruct n) (R : Type) [CommRing R] (x y : Fin n → R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have hj : ∀ i j a b, (∑ l, ((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R)) -
      ∑ l, ((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R) = ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) := by
    intro i j a b
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => ((M a b : ℤ) : R)) (L.jac i j)
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    push_cast at h
    exact h
  ext a b
  simp only [ad, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  have e1 : ∀ l, (∑ i, x i * ((L.c i a l : ℤ) : R)) * (∑ j, y j * ((L.c j l b : ℤ) : R)) =
      ∑ i, ∑ j, x i * y j * (((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R)) := by
    intro l; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ l, (∑ j, y j * ((L.c j a l : ℤ) : R)) * (∑ i, x i * ((L.c i l b : ℤ) : R)) =
      ∑ i, ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)) := by
    intro l; rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1, e2]
  rw [Finset.sum_comm (f := fun l i => ∑ j, x i * y j * _), Finset.sum_comm (f := fun l i => ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)))]
  rw [← Finset.sum_sub_distrib]
  have matrix_linear_eq_lem_9940 : ∀ i, (∑ l, ∑ j, x i * y j * (((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R))) -
      ∑ l, ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)) =
      ∑ j, x i * y j * ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) := by
    intro i
    rw [Finset.sum_comm, Finset.sum_comm (f := fun l j => x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R))),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, hj]
  simp only [matrix_linear_eq_lem_9940]
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc (∑ k, ∑ j, ∑ i, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R))
      = ∑ k, ∑ i, ∑ j, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring

section h_step_hyp_7542
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)

theorem convex_measure_eq_lem_2948 (hA : A ^ 3 = -A) (v : Fin n → ℂ) :
    A *ᵥ ((-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v) = I • ((-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v) := by
  have h3 : A *ᵥ (A *ᵥ (A *ᵥ v)) = -(A *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← neg_mulVec, ← hA, pow_succ, pow_two]
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_neg, mulVec_smul, mulVec_add, h3,
    Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ((A *ᵥ v) j / 2) * I_sq

theorem convex_measure_eq_lem_4420 (hA : A ^ 3 = -A) (v : Fin n → ℂ) :
    A *ᵥ (((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v) = -I • (((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v) := by
  have h3 : A *ᵥ (A *ᵥ (A *ᵥ v)) = -(A *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← neg_mulVec, ← hA, pow_succ, pow_two]
  ext j
  simp only [sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_sub, mulVec_smul, h3,
    Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_smul]
  linear_combination ((A *ᵥ v) j / 2) * I_sq

theorem convex_measure_eq_lem_656 (v : Fin n → ℂ) (h : A *ᵥ v = I • v) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = v := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination (-v j) * I_sq

theorem convex_measure_eq_lem_5000 (v : Fin n → ℂ) (h : A *ᵥ v = -I • v) : ((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v = v := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]; ring_nf
  ext j
  simp only [sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, neg_smul, Pi.neg_apply]
  linear_combination (-v j) * I_sq

theorem convex_measure_eq_zero_lem_420 (v : Fin n → ℂ) (h : A *ᵥ v = 0) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = 0 := by
  simp [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h]

theorem convex_measure_eq_zero_lem_984 (v : Fin n → ℂ) (h : A *ᵥ v = -I • v) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = 0 := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]; ring_nf
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, neg_smul, Pi.zero_apply]
  ring

end h_step_hyp_7542

section h_step_hyp_57764
variable (D : PolynomialRingsNs280)

theorem matrix_mem_lem_88 (y : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℂ (mvpoly_poly_eq_lem_10 y) = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := by
  ext a b
  simp [ad, Matrix.sum_apply, mvpoly_poly_eq_lem_10]

theorem convex_measure_eq_lem_4606 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ matrix_linear_nonempty_lem_12 D.L) : D.artinGaloisDef_152 y ^ 3 = -D.artinGaloisDef_152 y := by
  have h : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := hy.1
  show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) ^ 3 = -ad D.L ℂ (mvpoly_poly_eq_lem_10 y)
  rw [matrix_mem_lem_88, ← map_pow, h, map_neg]

theorem convex_measure_eq_zero_lem_182 {n : ℕ} (L : MatrixMatrixSumStruct n) (c : ℂ) (x : Fin n → ℂ) : ad L ℂ (c • x) = c • ad L ℂ x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem matrix_sum_eq_zero_lem_6 {n : ℕ} (L : MatrixMatrixSumStruct n) (x : Fin n → ℂ) : ad L ℂ x *ᵥ x = 0 := by
  ext k
  simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Pi.zero_apply]
  have e : ∑ j, (∑ i, x i * ((L.c i k j : ℤ) : ℂ)) * x j = ∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have hS : (∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ)) = -∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt j i k]; push_cast; ring
  linear_combination hS / 2

theorem convex_measure_eq_lem_6020 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ matrix_linear_nonempty_lem_12 D.L) (v : IsPolynomialRingsEqPred490 D.n ℂ) :
    D.pm y *ᵥ (D.pm y *ᵥ v) = D.pm y *ᵥ v :=
  convex_measure_eq_lem_5000 (D.artinGaloisDef_152 y) _ (convex_measure_eq_lem_4420 (D.artinGaloisDef_152 y) (convex_measure_eq_lem_4606 D hy) v)

theorem convex_measure_eq_lem_1152 {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ matrix_linear_nonempty_lem_12 D.L) : D.pm D.y₀ *ᵥ D.co D.y₀ x = D.co D.y₀ x := by
  have i0 := convex_measure_eq_lem_6020 D D.mem
  have primeDef_258 := convex_measure_eq_lem_6020 D hx
  set CoreArithmeticNs3418 := D.pm D.y₀ with h_ne_zero_hyp_604
  set h_mvpoly_poly_eq_hyp_28 := D.pm x with hQx
  set T := h_mvpoly_poly_eq_hyp_28 * CoreArithmeticNs3418 + (1 - h_mvpoly_poly_eq_hyp_28) * (1 - CoreArithmeticNs3418) with hT
  set c := mvpoly_poly_eq_lem_10 D.y₀
  set u := T⁻¹ *ᵥ (h_mvpoly_poly_eq_hyp_28 *ᵥ c) with hu
  suffices hu' : CoreArithmeticNs3418 *ᵥ u = u by
    show CoreArithmeticNs3418 *ᵥ (I • u) = I • u
    rw [mulVec_smul, hu']
  by_cases h_step_hyp_26526 : IsUnit T.det
  · have h_step_hyp_98 : T *ᵥ u = h_mvpoly_poly_eq_hyp_28 *ᵥ c := by
      rw [hu, mulVec_mulVec, mul_nonsing_inv _ h_step_hyp_26526, one_mulVec]
    set a := CoreArithmeticNs3418 *ᵥ u with ha
    set w := u - a with hw
    have h_step_hyp_15490 : h_mvpoly_poly_eq_hyp_28 *ᵥ a + (w - h_mvpoly_poly_eq_hyp_28 *ᵥ w) = h_mvpoly_poly_eq_hyp_28 *ᵥ c := by
      rw [← h_step_hyp_98, hT, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
    have hQa : h_mvpoly_poly_eq_hyp_28 *ᵥ a = h_mvpoly_poly_eq_hyp_28 *ᵥ c := by
      have := congrArg (h_mvpoly_poly_eq_hyp_28 *ᵥ ·) h_step_hyp_15490
      simp only [mulVec_add, mulVec_sub, primeDef_258] at this
      simpa using this
    have h1 : w - h_mvpoly_poly_eq_hyp_28 *ᵥ w = 0 := by
      have := h_step_hyp_15490; rw [hQa] at this; simpa using this
    have h_mem_hyp_2872 : CoreArithmeticNs3418 *ᵥ w = 0 := by rw [hw, mulVec_sub, ha, i0, sub_self]
    have h_eq_hyp_5880 : T *ᵥ w = 0 := by
      rw [hT, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, h_mem_hyp_2872,
        mulVec_zero, zero_add, sub_zero, h1]
    have hw0 : w = 0 := by
      have := congrArg (T⁻¹ *ᵥ ·) h_eq_hyp_5880
      simpa [mulVec_mulVec, nonsing_inv_mul _ h_step_hyp_26526] using this
    exact (sub_eq_zero.1 hw0).symm
  · rw [hu, nonsing_inv_apply_not_isUnit _ h_step_hyp_26526, zero_mulVec, mulVec_zero]

theorem convex_measure_eq_lem_3282 {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ matrix_linear_nonempty_lem_12 D.L) :
    D.artinGaloisDef_152 D.y₀ *ᵥ D.co D.y₀ x = -I • D.co D.y₀ x := by
  have h := convex_measure_eq_lem_4420 (D.artinGaloisDef_152 D.y₀) (convex_measure_eq_lem_4606 D D.mem) (D.co D.y₀ x)
  have hc := convex_measure_eq_lem_1152 D hx
  change D.artinGaloisDef_152 D.y₀ *ᵥ (D.pm D.y₀ *ᵥ D.co D.y₀ x) = -I • (D.pm D.y₀ *ᵥ D.co D.y₀ x) at h
  rwa [hc] at h

theorem convex_measure_eq_lem_4120 {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ matrix_linear_nonempty_lem_12 D.L) :
    D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * D.e2 (D.co D.y₀ x) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = D.mvpoly_poly_coeff_ne_zero_lem D.y₀ := by
  set A := D.artinGaloisDef_152 D.y₀ with hA
  set Z := D.co D.y₀ x
  set P := D.mvpoly_poly_coeff_ne_zero_lem D.y₀ with hP
  have val_fld_2980 := convex_measure_eq_lem_4606 D D.mem
  have h_card_le_hyp_46 : A *ᵥ Z = -I • Z := convex_measure_eq_lem_3282 D hx
  have hcomm : A * ad D.L ℂ Z = -I • ad D.L ℂ Z + ad D.L ℂ Z * A := by
    have hj := convex_measure_eq_lem_2042 D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) Z
    change ad D.L ℂ (A *ᵥ Z) = A * ad D.L ℂ Z - ad D.L ℂ Z * A at hj
    rw [h_card_le_hyp_46, convex_measure_eq_zero_lem_182] at hj
    rw [hj]; abel
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  set u := P *ᵥ v with hu
  have h_not_hyp_8 : A *ᵥ u = I • u := convex_measure_eq_lem_2948 A val_fld_2980 v
  have h_val_hyp_196 : P *ᵥ u = u := convex_measure_eq_lem_656 A u h_not_hyp_8
  set t := ad D.L ℂ Z *ᵥ u with ht
  have h_le_hyp_8720 : A *ᵥ t = 0 := by
    rw [ht, mulVec_mulVec, hcomm, add_mulVec, smul_mulVec, ← mulVec_mulVec, h_not_hyp_8, mulVec_smul]
    simp
  have h_step_hyp_29500 : P *ᵥ t = 0 := convex_measure_eq_zero_lem_420 A t h_le_hyp_8720
  set s := ad D.L ℂ Z *ᵥ t with hs
  have hAs : A *ᵥ s = -I • s := by
    rw [hs, mulVec_mulVec, hcomm, add_mulVec, smul_mulVec, ← mulVec_mulVec, h_le_hyp_8720, mulVec_zero, add_zero]
  have hPs : P *ᵥ s = 0 := convex_measure_eq_zero_lem_984 A s hAs
  have hE : D.e2 Z *ᵥ u = u + t + (2 : ℂ)⁻¹ • s := by
    simp only [PolynomialRingsNs280.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    rfl
  rw [hE, mulVec_add, mulVec_add, mulVec_smul, h_val_hyp_196, h_step_hyp_29500, hPs, smul_zero, add_zero, add_zero]

theorem convex_measure_eq_zero_lem_738 : tensorKronecker D D.y₀ = 1 := by
  have h0 : D.pm D.y₀ *ᵥ mvpoly_poly_eq_lem_10 D.y₀ = 0 := by
    simp only [PolynomialRingsNs280.pm, PolynomialRingsNs280.artinGaloisDef_152, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, matrix_sum_eq_zero_lem_6, mulVec_zero,
      smul_zero, sub_zero]
  have hc : D.co D.y₀ D.y₀ = 0 := by
    simp only [PolynomialRingsNs280.co, h0, mulVec_zero, smul_zero]
  simp only [CombinatoricsGraphNs1064.tensorKronecker, hc, star_zero, neg_zero, PolynomialRingsNs280.e2]
  simp [ad]

theorem matrix_det_eq_lem_304 {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ matrix_linear_nonempty_lem_12 D.L) : D.detDef_26 (tensorKronecker D D.y₀) x = 1 := by
  simp only [PolynomialRingsNs280.detDef_26, convex_measure_eq_zero_lem_738, Matrix.mul_one, convex_measure_eq_lem_4120 D hx, add_sub_cancel, det_one]

theorem convex_measure_mem_lem_200 : matrixMatrixDef_4 D D.y₀ = 1 := by
  simp only [CombinatoricsGraphNs1064.matrixMatrixDef_4, matrix_det_eq_lem_304 D D.mem, norm_one]

theorem convex_measure_mem_lem_86 {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ matrix_linear_nonempty_lem_12 D.L) : rho D x D.y₀ = matrixMatrixDef_4 D x := by
  simp only [rho, convex_measure_mem_lem_200, matrix_det_eq_lem_304 D hx, norm_one, one_pow, div_one, mul_one]

end h_step_hyp_57764

section h_step_hyp_45392
variable (D : PolynomialRingsNs280)

theorem convex_measure_mem_lem_256 {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hx

theorem convex_measure_mem_lem_120 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem

theorem abs_lt_lem_88 {g : CoreArithmeticNs1920 D.n ℝ} (hg : g ∈ CoreArithmeticNs4008 D) : CoreArithmeticNs1730 D g :=
  connectedComponentIn_subset {g : CoreArithmeticNs1920 D.n ℝ | CoreArithmeticNs1730 D g} 1 hg

theorem convex_measure_lt_lem_202 (val_fld_2508 : CoreArithmeticNs938) {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) : 0 < matrixMatrixDef_4 D x := by
  obtain ⟨c, -, h⟩ := val_fld_2508 D.n
  have := (h D le_rfl x hx D.y₀ (convex_measure_mem_lem_120 D)).1
  rwa [convex_measure_mem_lem_86 D (convex_measure_mem_lem_256 D hx)] at this

theorem convex_measure_eq_lem_3190 (h_le_hyp_3118 : ArtinGaloisStruct496) (val_fld_2508 : CoreArithmeticNs938) {g : CoreArithmeticNs1920 D.n ℝ} (hg : CoreArithmeticNs1730 D g) {x y : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X)
    (hy : y ∈ D.X) : rho D (g *ᵥ x) (g *ᵥ y) = rho D x y := by
  have e1 := ((h_le_hyp_3118 D y hy).2.2.1 x hx).2.2.2 g hg
  have e2 := ((h_le_hyp_3118 D x hx).2.2.1 x hx).2.2.2 g hg
  have h_finrank_eq_hyp_16 := ((h_le_hyp_3118 D y hy).2.2.1 y hy).2.2.2 g hg
  have matrix_linear_eq_lem_9940 := (h_le_hyp_3118 D x hx).2.1
  have h_sum_hyp_146 := (h_le_hyp_3118 D y hy).2.1
  have matrix_linear_eq_lem_662 := (h_le_hyp_3118 D (g *ᵥ x) (hg.2 x hx)).2.1
  have h_eq_hyp_4658 := (h_le_hyp_3118 D (g *ᵥ y) (hg.2 y hy)).2.1
  rw [matrix_linear_eq_lem_662, matrix_linear_eq_lem_9940] at e2
  rw [h_eq_hyp_4658, h_sum_hyp_146] at h_finrank_eq_hyp_16
  have polynomial_rings_not_lem_24 := congrArg (‖·‖) e2
  have h_step_hyp_49700 := congrArg (‖·‖) h_finrank_eq_hyp_16
  have n1 := congrArg (‖·‖) e1
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs] at n1 polynomial_rings_not_lem_24 h_step_hyp_49700
  have convexMeasureDef_464 := convex_measure_lt_lem_202 D val_fld_2508 hx
  have gy := convex_measure_lt_lem_202 D val_fld_2508 hy
  have h_eq_hyp_5604 := (convex_measure_lt_lem_202 D val_fld_2508 (hg.2 x hx)).le
  have h_eq_hyp_6994 := (convex_measure_lt_lem_202 D val_fld_2508 (hg.2 y hy)).le
  rw [abs_of_nonneg h_eq_hyp_5604, abs_of_pos convexMeasureDef_464] at polynomial_rings_not_lem_24
  rw [abs_of_nonneg h_eq_hyp_6994, abs_of_pos gy] at h_step_hyp_49700
  set a := ‖IsCardProdExistsPred12 D g x‖
  set b := ‖IsCardProdExistsPred12 D g y‖
  have ha : a ≠ 0 := by rintro h; rw [h] at polynomial_rings_not_lem_24; simp at polynomial_rings_not_lem_24; linarith
  have hb : b ≠ 0 := by rintro h; rw [h] at h_step_hyp_49700; simp at h_step_hyp_49700; linarith
  simp only [rho]
  rw [← polynomial_rings_not_lem_24, ← h_step_hyp_49700, ← n1]
  have hab : (a * b) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero ha hb)
  rw [show matrixMatrixDef_4 D (g *ᵥ x) * a * a * (matrixMatrixDef_4 D (g *ᵥ y) * b * b) = matrixMatrixDef_4 D (g *ᵥ x) * matrixMatrixDef_4 D (g *ᵥ y) * (a * b) ^ 2 by ring,
    show (‖D.detDef_26 (tensorKronecker D (g *ᵥ y)) (g *ᵥ x)‖ * a * b) ^ 2 = ‖D.detDef_26 (tensorKronecker D (g *ᵥ y)) (g *ᵥ x)‖ ^ 2 * (a * b) ^ 2 by ring,
    mul_div_mul_right _ _ hab]

theorem convex_measure_le_lem_2858 (m : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 + t) ^ m ≤ 1 + 2 ^ m * t := by
  have : (1 + t) ^ m ≤ 1 + (2 ^ m - 1) * t := by
    induction m with
    | zero => simp
    | succ k ih =>
      have h2 : (0 : ℝ) ≤ 2 ^ k - 1 := by have := one_le_pow₀ (M₀ := ℝ) (a := 2) (n := k) (by norm_num); linarith
      calc (1 + t) ^ (k + 1) = (1 + t) ^ k * (1 + t) := pow_succ _ _
        _ ≤ (1 + (2 ^ k - 1) * t) * (1 + t) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ ≤ 1 + (2 ^ (k + 1) - 1) * t := by
          rw [pow_succ]; nlinarith [mul_nonneg h2 (mul_nonneg h0 (sub_nonneg.2 h1))]
  linarith

end h_step_hyp_45392

section h_step_hyp_45576
variable (D : PolynomialRingsNs280)

def contDef_20 (g : CoreArithmeticNs2252 D.n) : ℝ := derivDef_10 D D.y₀ (of g *ᵥ D.y₀)

theorem cont_eq_lem_116 : Continuous (contDef_20 D) := by
  have core_arithmetic_eq_lem_15176 : Continuous fun g : CoreArithmeticNs2252 D.n => (of g *ᵥ D.y₀ - D.y₀) :=
    ((continuous_id (X := CoreArithmeticNs2252 D.n)).matrix_mulVec continuous_const).sub continuous_const
  exact core_arithmetic_eq_lem_15176.dotProduct (continuous_const.matrix_mulVec core_arithmetic_eq_lem_15176)

theorem convex_measure_le_lem_1064 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ matrix_linear_nonempty_lem_12 D.L) (v : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ euclid_norm_eq_lem_8 D y v := by
  have h : (D.exp_norm_exists_lem_6 y).PosDef := hy.2
  have := h.posSemidef.dotProduct_mulVec_nonneg v
  simpa [euclid_norm_eq_lem_8] using this

noncomputable def IsConvexMeasureLtPred48 (val_fld_2508 : CoreArithmeticNs938) : ℕ := Classical.choose (val_fld_2508 D.n)

theorem convex_measure_lt_lem_382 (val_fld_2508 : CoreArithmeticNs938) : 0 < IsConvexMeasureLtPred48 D val_fld_2508 := (Classical.choose_spec (val_fld_2508 D.n)).1

theorem convex_measure_le_lem_2426 (val_fld_2508 : CoreArithmeticNs938) {x y : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) : 0 < rho D x y :=
  ((Classical.choose_spec (val_fld_2508 D.n)).2 D le_rfl x hx y hy).1

theorem convex_measure_le_lem_2620 (val_fld_2508 : CoreArithmeticNs938) {x y : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    rho D x y * (1 + derivDef_10 D y x / IsConvexMeasureLtPred48 D val_fld_2508) ≤ 1 :=
  ((Classical.choose_spec (val_fld_2508 D.n)).2 D le_rfl x hx y hy).2.1

theorem convex_measure_le_lem_278 (val_fld_2508 : CoreArithmeticNs938) {x y : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    1 ≤ rho D x y * (1 + derivDef_10 D y x) ^ IsConvexMeasureLtPred48 D val_fld_2508 :=
  ((Classical.choose_spec (val_fld_2508 D.n)).2 D le_rfl x hx y hy).2.2.1

theorem convex_measure_le_lem_1524 (val_fld_2508 : CoreArithmeticNs938) {x y : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) :
    euclid_norm_eq_lem_8 D x v ≤ (1 + √(derivDef_10 D y x)) ^ IsConvexMeasureLtPred48 D val_fld_2508 * euclid_norm_eq_lem_8 D y v :=
  ((Classical.choose_spec (val_fld_2508 D.n)).2 D le_rfl x hx y hy).2.2.2.1 v

theorem abs_le_lem_180 {ν : Measure (CoreArithmeticNs2252 D.n)} (hH : IsAbsEqZeroPred D ν) (h_le_hyp_3118 : ArtinGaloisStruct496) (h_eq_hyp_2758 : IsPolynomialRingsIffPred) (val_fld_2508 : CoreArithmeticNs938) (h_step_hyp_44724 : IsCardNePred2)
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    ν {g | contDef_20 D g ≤ s} ≤ (⌊(2 * √s / √(r / (IsConvexMeasureLtPred48 D val_fld_2508 * 2 ^ IsConvexMeasureLtPred48 D val_fld_2508 *
      (1 + √s) ^ IsConvexMeasureLtPred48 D val_fld_2508)) + 1) ^ D.n⌋₊ : ENNReal) * ν {g | contDef_20 D g ≤ r} := by
  set c := IsConvexMeasureLtPred48 D val_fld_2508 with h_step_hyp_53444
  have hc : 0 < c := convex_measure_lt_lem_382 D val_fld_2508
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK1 : 1 ≤ K := by
    have h2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (1 + √s) ^ c := one_le_pow₀ (by linarith [Real.sqrt_nonneg s])
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ K := by rw [hK]; gcongr
  have hpos : 0 < r / K := div_pos hr0 (by linarith)
  set δ := √(r / K) with h_step_hyp_59250
  have hδ : 0 < δ := Real.sqrt_pos.2 hpos
  have hδ2 : δ ^ 2 = r / K := Real.sq_sqrt hpos.le
  set B := (2 * √s / δ + 1) ^ D.n with hB
  have hQ : (D.exp_norm_exists_lem_6 D.y₀).PosDef := D.mem.2
  have hy0 := convex_measure_mem_lem_120 D
  have hnq := convex_measure_le_lem_1064 D D.mem
  have h_step_hyp_51546 : ∀ v, euclid_norm_eq_lem_8 D D.y₀ (-v) = euclid_norm_eq_lem_8 D D.y₀ v := by intro v; simp [euclid_norm_eq_lem_8, Matrix.mulVec_neg]
  let O : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {x | (∃ h ∈ CoreArithmeticNs4008 D, x = h *ᵥ D.y₀) ∧ euclid_norm_eq_lem_8 D D.y₀ (x - D.y₀) ≤ s}
  let Sep : Finset (IsPolynomialRingsEqPred490 D.n ℝ) → Prop := fun F =>
    (↑F ⊆ O) ∧ ∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → δ ^ 2 ≤ euclid_norm_eq_lem_8 D D.y₀ (x - x')
  have hbound : ∀ F, Sep F → (F.card : ℝ) ≤ B := by
    intro F hF
    have hP := h_step_hyp_44724 D.n ((δ ^ 2)⁻¹ • D.exp_norm_exists_lem_6 D.y₀) (√s / δ) (F.image (· - D.y₀))
      (hQ.smul (by positivity)) (by positivity) ?_
    · rw [Finset.card_image_of_injective _ (sub_left_injective)] at hP
      rw [hB, mul_div_assoc]; exact hP
    · intro v core_arithmetic_eq_lem_15176
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
      refine ⟨?_, ?_⟩
      · have h1 : euclid_norm_eq_lem_8 D D.y₀ (x - D.y₀) ≤ s := (hF.1 hx).2
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, div_pow, Real.sq_sqrt hs]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · intro w hw hvw
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hw
        have hxx : x ≠ x' := fun h => hvw (by rw [h])
        have h1 := hF.2 x hx x' hx' hxx
        rw [sub_sub_sub_cancel_right, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
          le_div_iff₀ (by positivity), one_mul]
        exact h1
  have hex : ∃ F, Sep F ∧ ∀ F', Sep F' → F'.card ≤ F.card := by
    let S : Set ℕ := {k | ∃ F, Sep F ∧ F.card = k}
    have hbdd : BddAbove S := ⟨⌊B⌋₊, fun k ⟨F, hF, hk⟩ => hk ▸ Nat.le_floor (hbound F hF)⟩
    have coeff_ne_zero_of_val_lem : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨F, hF, hk⟩ := Nat.sSup_mem coeff_ne_zero_of_val_lem hbdd
    exact ⟨F, hF, fun F' hF' => hk ▸ le_csSup hbdd ⟨F', hF', rfl⟩⟩
  obtain ⟨F, hF, hmax⟩ := hex
  have h_step_hyp_47996 : ∀ x ∈ O, ∃ x' ∈ F, euclid_norm_eq_lem_8 D D.y₀ (x - x') < δ ^ 2 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∉ F := fun h => by
      have := hcon x h
      simp [euclid_norm_eq_lem_8] at this
      linarith [pow_pos hδ 2]
    have hsep : Sep (insert x F) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact hx
        · exact hF.1 h
      · intro z hz z' hz' coeff_ne_zero_of_val_lem
        rcases Finset.mem_insert.1 hz with h | h <;> rcases Finset.mem_insert.1 hz' with h' | h'
        · exact absurd (h.trans h'.symm) coeff_ne_zero_of_val_lem
        · rw [h]; exact hcon z' h'
        · rw [h', ← h_step_hyp_51546, neg_sub]; exact hcon z h
        · exact hF.2 z h z' h' coeff_ne_zero_of_val_lem
    have := hmax _ hsep
    rw [Finset.card_insert_of_notMem hxF] at this
    omega
  have h_eq_hyp_198 : ∀ x' ∈ F, ∃ h ∈ CoreArithmeticNs4008 D, x' = h *ᵥ D.y₀ := fun x' hx' => (hF.1 hx').1
  choose! hh h_step_hyp_47188 hhx using h_eq_hyp_198
  have hsub : {g : CoreArithmeticNs2252 D.n | contDef_20 D g ≤ s} ⊆ (CoreArithmeticNs4008 D : Set (CoreArithmeticNs2252 D.n))ᶜ ∪
      ⋃ x' ∈ F, {g : CoreArithmeticNs2252 D.n | contDef_20 D (of ((hh x')⁻¹ * of g)) ≤ r} := by
    intro g hg
    by_cases h_le_hyp_13138 : g ∈ (CoreArithmeticNs4008 D : Set (CoreArithmeticNs2252 D.n))
    · right
      set x := of g *ᵥ D.y₀ with h_step_hyp_6264
      have h_eq_hyp_5250 : x ∈ O := ⟨⟨of g, h_le_hyp_13138, rfl⟩, hg⟩
      obtain ⟨x', h_sum_eq_hyp_46, hlt⟩ := h_step_hyp_47996 x h_eq_hyp_5250
      refine Set.mem_iUnion₂.2 ⟨x', h_sum_eq_hyp_46, ?_⟩
      set h := hh x' with h_step_hyp_46598
      have h_mem_hyp_3778 : h ∈ CoreArithmeticNs4008 D := h_step_hyp_47188 x' h_sum_eq_hyp_46
      have h_step_hyp_2490 : x' = h *ᵥ D.y₀ := hhx x' h_sum_eq_hyp_46
      have h_eq_hyp_9772 := abs_lt_lem_88 D h_mem_hyp_3778
      have h_mem_hyp_3286 : h⁻¹ ∈ CoreArithmeticNs4008 D := ((h_eq_hyp_2758 D).2.2.1 h h_mem_hyp_3778).2.1
      have h_eq_hyp_8724 := abs_lt_lem_88 D h_mem_hyp_3286
      have h_step_hyp_58126 : x ∈ D.X := (abs_lt_lem_88 D h_le_hyp_13138).2 D.y₀ hy0
      have hpX : x' ∈ D.X := h_step_hyp_2490 ▸ h_eq_hyp_9772.2 D.y₀ hy0
      have hix : h⁻¹ *ᵥ x ∈ D.X := h_eq_hyp_8724.2 x h_step_hyp_58126
      have hip : h⁻¹ *ᵥ x' = D.y₀ := by
        rw [h_step_hyp_2490, mulVec_mulVec, nonsing_inv_mul _ h_eq_hyp_9772.1.1, one_mulVec]
      show derivDef_10 D D.y₀ (of ((hh x')⁻¹ * of g) *ᵥ D.y₀) ≤ r
      have h_cont_hyp_126 : of ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x := by
        show ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x
        rw [← mulVec_mulVec]
      rw [h_cont_hyp_126]
      have ha : derivDef_10 D x' x ≤ (1 + √s) ^ c * δ ^ 2 := by
        have h4 := convex_measure_le_lem_1524 D val_fld_2508 hpX hy0 (x - x')
        have hs' : derivDef_10 D D.y₀ x' ≤ s := (hF.1 h_sum_eq_hyp_46).2
        calc derivDef_10 D x' x = euclid_norm_eq_lem_8 D x' (x - x') := rfl
          _ ≤ (1 + √(derivDef_10 D D.y₀ x')) ^ c * euclid_norm_eq_lem_8 D D.y₀ (x - x') := h4
          _ ≤ (1 + √s) ^ c * δ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) c) hlt.le (hnq _) (by positivity)
      have witt_subspace_eq_lem_1574 : (1 + √s) ^ c * δ ^ 2 = r / (c * 2 ^ c) := by
        rw [hδ2, hK]; field_simp
      have matrix_linear_exists_lem_1318 : 0 ≤ derivDef_10 D x' x := convex_measure_le_lem_1064 D (convex_measure_mem_lem_256 D hpX) _
      have core_arithmetic_eq_lem_1284 : derivDef_10 D x' x ≤ r / (c * 2 ^ c) := ha.trans witt_subspace_eq_lem_1574.le
      have norm_le_lem_26 : (1 : ℝ) ≤ c * 2 ^ c := by
        have : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
        nlinarith
      have h_val_eq_hyp_8 : derivDef_10 D x' x ≤ 1 := core_arithmetic_eq_lem_1284.trans ((div_le_one (by linarith)).2 (hr1.trans norm_le_lem_26))
      have hb1 := convex_measure_le_lem_2620 D val_fld_2508 hix hy0
      rw [← hip, convex_measure_eq_lem_3190 D h_le_hyp_3118 val_fld_2508 h_eq_hyp_8724 h_step_hyp_58126 hpX] at hb1
      rw [hip] at hb1
      have hb2 := convex_measure_le_lem_278 D val_fld_2508 h_step_hyp_58126 hpX
      have polynomial_rings_eq_lem_496 := convex_measure_le_lem_2426 D val_fld_2508 h_step_hyp_58126 hpX
      have hle : 1 + derivDef_10 D D.y₀ (h⁻¹ *ᵥ x) / c ≤ (1 + derivDef_10 D x' x) ^ c :=
        le_of_mul_le_mul_left (hb1.trans hb2) polynomial_rings_eq_lem_496
      have hbe := convex_measure_le_lem_2858 c matrix_linear_exists_lem_1318 h_val_eq_hyp_8
      have h_step_hyp_60864 : (2 : ℝ) ^ c * derivDef_10 D x' x ≤ r / c := by
        calc (2 : ℝ) ^ c * derivDef_10 D x' x ≤ 2 ^ c * (r / (c * 2 ^ c)) := by gcongr
          _ = r / c := by field_simp
      have hfin : derivDef_10 D D.y₀ (h⁻¹ *ᵥ x) / c ≤ r / c := by linarith
      have hcpos : (0 : ℝ) < c := by linarith
      exact (div_le_div_iff_of_pos_right hcpos).1 hfin
    · left; exact h_le_hyp_13138
  have hqm : Measurable (contDef_20 D) := (cont_eq_lem_116 D).measurable
  have hU : ∀ x' ∈ F, ν {g : CoreArithmeticNs2252 D.n | contDef_20 D (of ((hh x')⁻¹ * of g)) ≤ r} = ν {g | contDef_20 D g ≤ r} := by
    intro x' hx'
    have hinv := ((h_eq_hyp_2758 D).2.2.1 _ (h_step_hyp_47188 x' hx')).2.1
    have hm : @Measure.map (CoreArithmeticNs2252 D.n) (CoreArithmeticNs2252 D.n) _ _ (fun g : CoreArithmeticNs2252 D.n => ((hh x')⁻¹ * of g : CoreArithmeticNs1920 D.n ℝ)) ν = ν :=
      hH.2.1 _ hinv
    have hL : @Measurable (CoreArithmeticNs2252 D.n) (CoreArithmeticNs2252 D.n) _ _ fun g : CoreArithmeticNs2252 D.n => ((hh x')⁻¹ * of g : CoreArithmeticNs1920 D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := CoreArithmeticNs2252 D.n))).measurable
    have val_fld_3706 : MeasurableSet {g : CoreArithmeticNs2252 D.n | contDef_20 D g ≤ r} := measurableSet_le hqm measurable_const
    calc ν {g : CoreArithmeticNs2252 D.n | contDef_20 D (of ((hh x')⁻¹ * of g)) ≤ r}
        = (@Measure.map (CoreArithmeticNs2252 D.n) (CoreArithmeticNs2252 D.n) _ _ (fun g : CoreArithmeticNs2252 D.n => ((hh x')⁻¹ * of g : CoreArithmeticNs1920 D.n ℝ)) ν)
          {g | contDef_20 D g ≤ r} := (Measure.map_apply hL val_fld_3706).symm
      _ = ν {g | contDef_20 D g ≤ r} := by rw [hm]
  have h_ne_zero_hyp_1506 : ν (CoreArithmeticNs4008 D : Set (CoreArithmeticNs2252 D.n))ᶜ = 0 := hH.1
  calc ν {g | contDef_20 D g ≤ s}
      ≤ ν ((CoreArithmeticNs4008 D : Set (CoreArithmeticNs2252 D.n))ᶜ ∪ ⋃ x' ∈ F, {g : CoreArithmeticNs2252 D.n | contDef_20 D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_mono hsub
    _ ≤ ν (CoreArithmeticNs4008 D : Set (CoreArithmeticNs2252 D.n))ᶜ + ν (⋃ x' ∈ F, {g : CoreArithmeticNs2252 D.n | contDef_20 D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ x' ∈ F, ν {g : CoreArithmeticNs2252 D.n | contDef_20 D (of ((hh x')⁻¹ * of g)) ≤ r} :=
        add_le_add (le_of_eq h_ne_zero_hyp_1506) (measure_biUnion_finset_le _ _)
    _ = F.card * ν {g | contDef_20 D g ≤ r} := by
        rw [zero_add, Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (⌊B⌋₊ : ENNReal) * ν {g | contDef_20 D g ≤ r} := by
        gcongr
        exact_mod_cast Nat.le_floor (hbound F hF)

end h_step_hyp_45576

section h_step_hyp_18368
variable (D : PolynomialRingsNs280)

theorem measurable_eq_of_cont_lem_2 {n : ℕ} (L : MatrixMatrixSumStruct n) : Continuous fun Z : Fin n → ℂ => ad L ℂ Z := by
  unfold ad
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

theorem measurable_eq_lem_170 : Measurable (matrixMatrixDef_4 D) := by
  set P0 := D.mvpoly_poly_coeff_ne_zero_lem D.y₀
  set CoreArithmeticNs3418 := D.pm D.y₀
  have hA : Continuous fun y : IsPolynomialRingsEqPred490 D.n ℝ => D.artinGaloisDef_152 y :=
    (measurable_eq_of_cont_lem_2 D.L).comp (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
  have matrix_linear_eq_lem_7668 : Continuous fun y : IsPolynomialRingsEqPred490 D.n ℝ => D.pm y := by
    show Continuous fun y : IsPolynomialRingsEqPred490 D.n ℝ => (2 : ℂ)⁻¹ • (I • D.artinGaloisDef_152 y - D.artinGaloisDef_152 y ^ 2)
    exact (continuous_const (y := (2 : ℂ)⁻¹)).smul (((continuous_const (y := I)).smul hA).sub (hA.pow 2))
  have hT : Continuous fun y : IsPolynomialRingsEqPred490 D.n ℝ => D.pm y * CoreArithmeticNs3418 + (1 - D.pm y) * (1 - CoreArithmeticNs3418) :=
    (matrix_linear_eq_lem_7668.mul continuous_const).add ((continuous_const.sub matrix_linear_eq_lem_7668).mul continuous_const)
  have core_arithmetic_eq_lem_15176 : Continuous fun y : IsPolynomialRingsEqPred490 D.n ℝ => D.pm y *ᵥ mvpoly_poly_eq_lem_10 D.y₀ := matrix_linear_eq_lem_7668.matrix_mulVec continuous_const
  have diff_det_eq_of_matrix_lem_6 : Measurable fun y : IsPolynomialRingsEqPred490 D.n ℝ => I * ((D.pm y * CoreArithmeticNs3418 + (1 - D.pm y) * (1 - CoreArithmeticNs3418)).det)⁻¹ :=
    measurable_const.mul (hT.matrix_det.measurable.inv)
  have hadj : Continuous fun y : IsPolynomialRingsEqPred490 D.n ℝ => (D.pm y * CoreArithmeticNs3418 + (1 - D.pm y) * (1 - CoreArithmeticNs3418)).adjugate *ᵥ (D.pm y *ᵥ mvpoly_poly_eq_lem_10 D.y₀) :=
    hT.matrix_adjugate.matrix_mulVec core_arithmetic_eq_lem_15176
  have matrix_linear_eq_lem_10524 : Measurable fun y : IsPolynomialRingsEqPred490 D.n ℝ => D.co D.y₀ y := by
    have e : (fun y : IsPolynomialRingsEqPred490 D.n ℝ => D.co D.y₀ y) = fun y => fun i =>
        (I * ((D.pm y * CoreArithmeticNs3418 + (1 - D.pm y) * (1 - CoreArithmeticNs3418)).det)⁻¹) *
          ((D.pm y * CoreArithmeticNs3418 + (1 - D.pm y) * (1 - CoreArithmeticNs3418)).adjugate *ᵥ (D.pm y *ᵥ mvpoly_poly_eq_lem_10 D.y₀)) i := by
      funext y i
      simp only [PolynomialRingsNs280.co, Matrix.inv_def, Ring.inverse_eq_inv, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rfl
    rw [e]
    exact measurable_pi_iff.2 fun i => diff_det_eq_of_matrix_lem_6.mul ((continuous_apply i).comp hadj).measurable
  have matrix_linear_eq_lem_6442 : Continuous fun Z : IsPolynomialRingsEqPred490 D.n ℂ => D.e2 Z := by
    unfold PolynomialRingsNs280.e2
    exact (continuous_const.add (measurable_eq_of_cont_lem_2 D.L)).add
      ((continuous_const (y := (2 : ℂ)⁻¹)).smul ((measurable_eq_of_cont_lem_2 D.L).pow 2))
  have hH : Continuous fun Z : IsPolynomialRingsEqPred490 D.n ℂ =>
      ‖(P0 * D.e2 (-star Z) * D.e2 Z * P0 + (1 - P0)).det‖ :=
    continuous_norm.comp (((((continuous_const.mul (matrix_linear_eq_lem_6442.comp (continuous_star.neg))).mul matrix_linear_eq_lem_6442).mul
      continuous_const).add continuous_const).matrix_det)
  exact hH.measurable.comp matrix_linear_eq_lem_10524

end h_step_hyp_18368

section h_step_hyp_49388

theorem convex_measure_le_lem_1132 (N m : ℕ) (hm : m ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    ((N + 1 - m : ℕ) : ℝ) ^ m / m.factorial * u ^ m ≤ (1 + u) ^ N := by
  have h1 : (N.choose m : ℝ) * u ^ m ≤ (1 + u) ^ N := by
    rw [add_comm, add_pow]
    have := Finset.single_le_sum (f := fun i => u ^ i * 1 ^ (N - i) * (N.choose i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    simpa [mul_comm] using this
  exact (mul_le_mul_of_nonneg_right (Nat.pow_le_choose m N) (by positivity)).trans h1

theorem convex_measure_le_lem_2726 (c P : ℕ) (hc : 1 ≤ c) : ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
    (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (c * k)) ^ (k / 2) := by
  set m := P + 1
  refine ⟨3 ^ P * (8 * c) ^ m * m.factorial, by positivity, fun k hk X hX => ?_⟩
  set N := k / 2
  have h_eq_hyp_1912 : 2 * m ≤ N := by omega
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h_le_hyp_14672 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  set u := X / (c * k)
  have hu : 0 ≤ u := by positivity
  have hb := convex_measure_le_lem_1132 N m (by omega) hu
  have hN1 : (N : ℝ) / 2 ≤ ((N + 1 - m : ℕ) : ℝ) := by
    have : N / 2 ≤ N + 1 - m := by omega
    have h2 : ((N : ℝ) / 2) ≤ ((N / 2 : ℕ) : ℝ) + 1 / 2 := by
      have := Nat.div_add_mod N 2
      have hlt := Nat.mod_lt N (by norm_num : 0 < 2)
      rw [div_le_iff₀ (by norm_num)]
      have : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have matrix_linear_eq_zero_lem_508 : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N % 2 ≤ 1)
      linarith
    have h3 : ((N / 2 : ℕ) : ℝ) + 1 ≤ ((N + 1 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : N / 2 + 1 ≤ N + 1 - m)
    linarith
  have h_le_hyp_9864 : (k : ℝ) / 4 ≤ N := by
    have := Nat.div_add_mod k 2
    have : (k : ℝ) = 2 * (N : ℝ) + ((k % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
    have matrix_linear_eq_zero_lem_508 : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
    linarith
  have h_eq_hyp_322 : X / (8 * c) ≤ ((N + 1 - m : ℕ) : ℝ) * u := by
    have h_eq_hyp_9468 : (0 : ℝ) < c * k := by positivity
    calc X / (8 * c) = ((k : ℝ) / 4 / 2) * (X / (c * k)) := by field_simp; ring
      _ ≤ ((N : ℝ) / 2) * u := by gcongr
      _ ≤ _ := by gcongr
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (X / (8 * c)) ^ m / m.factorial ≤ (1 + u) ^ N := by
    refine le_trans ?_ hb
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
  have h_step_hyp_61424 : 0 < X := by linarith
  calc (1 + 2 * X) ^ P ≤ (3 * X) ^ P := by gcongr; linarith
    _ = 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial) := by
        have e1 : (8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m = X ^ m := by
          rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
        have hf : (m.factorial : ℝ) ≠ 0 := by positivity
        symm
        calc 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial)
            = 3 ^ P * ((8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m) * ((m.factorial : ℝ) / m.factorial) / X := by ring
          _ = 3 ^ P * X ^ m / X := by rw [e1, div_self hf, mul_one]
          _ = (3 * X) ^ P := by
            rw [show m = P + 1 from rfl, pow_succ, mul_pow]; field_simp
    _ ≤ _ := by gcongr

end h_step_hyp_49388

section h_step_hyp_49756
variable (D : PolynomialRingsNs280)

theorem abs_le_lem_1152 {ν : Measure (CoreArithmeticNs2252 D.n)} (hH : IsAbsEqZeroPred D ν) (h_le_hyp_3118 : ArtinGaloisStruct496) (h_eq_hyp_2758 : IsPolynomialRingsIffPred) (val_fld_2508 : CoreArithmeticNs938) (h_step_hyp_44724 : IsCardNePred2) :
    ∃ A : ℝ, 0 < A ∧ ∃ P : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | contDef_20 D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | contDef_20 D g ≤ 1 / k} := by
  set c := IsConvexMeasureLtPred48 D val_fld_2508
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast convex_measure_lt_lem_382 D val_fld_2508
  refine ⟨2 ^ D.n * (4 * c * 4 ^ c + 1) ^ D.n, by positivity, (c + 1) * D.n, fun k hk s hs => ?_⟩
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < 1 / k := by positivity
  have hr1 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by linarith)]; exact h_le_hyp_14672
  refine (abs_le_lem_180 D hH h_le_hyp_3118 h_eq_hyp_2758 val_fld_2508 h_step_hyp_44724 hr0 hr1 hs).trans ?_
  gcongr
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK0 : 0 < K := by positivity
  set Z := 2 * √s / √(1 / k / K) with IsConvexMeasureExistsPred82
  have h_diff_hyp : 0 ≤ Z := by positivity
  have hZ2 : Z ^ 2 = 4 * (k * s) * K := by
    rw [IsConvexMeasureExistsPred82, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hsq : √s ≤ 1 + k * s := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s, sq_nonneg (√s - 1)]
  have h1s : 1 + √s ≤ 2 * (1 + k * s) := by nlinarith
  have h_le_hyp_9416 : K ≤ c * 4 ^ c * (1 + k * s) ^ c := by
    have h2 : (1 + √s) ^ c ≤ 2 ^ c * (1 + k * s) ^ c := by
      rw [← mul_pow]; gcongr
    calc K = c * 2 ^ c * (1 + √s) ^ c := hK
      _ ≤ c * 2 ^ c * (2 ^ c * (1 + k * s) ^ c) := by gcongr
      _ = c * 4 ^ c * (1 + k * s) ^ c := by
        rw [show (4 : ℝ) ^ c = 2 ^ c * 2 ^ c by rw [← mul_pow]; norm_num]; ring
  have matrix_linear_exists_of_surj_lem : 0 ≤ k * s := by positivity
  have h_le_hyp_14700 : Z ^ 2 + 1 ≤ (4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1) := by
    have h1 : (1 : ℝ) ≤ (1 + k * s) ^ (c + 1) := one_le_pow₀ (by linarith)
    have h2 : k * s * (1 + k * s) ^ c ≤ (1 + k * s) ^ (c + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + k * s) c]
    rw [hZ2]
    calc 4 * (k * s) * K + 1 ≤ 4 * (k * s) * (c * 4 ^ c * (1 + k * s) ^ c) + 1 := by gcongr
      _ = 4 * c * 4 ^ c * (k * s * (1 + k * s) ^ c) + 1 := by ring
      _ ≤ 4 * c * 4 ^ c * (1 + k * s) ^ (c + 1) + (1 + k * s) ^ (c + 1) := by gcongr
      _ = _ := by ring
  have val_fld_588 : Z + 1 ≤ 2 * (Z ^ 2 + 1) := by nlinarith
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((Nat.floor_le (by positivity)).trans ?_)
  calc (Z + 1) ^ D.n ≤ (2 * (Z ^ 2 + 1)) ^ D.n := by gcongr
    _ ≤ (2 * ((4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1))) ^ D.n := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring

end h_step_hyp_49756

section h_step_hyp_4594
variable (D : PolynomialRingsNs280)

theorem convex_measure_le_lem_3540 (val_fld_2508 : CoreArithmeticNs938) {g : CoreArithmeticNs2252 D.n} (hg : g ∈ (CoreArithmeticNs4008 D : Set (CoreArithmeticNs2252 D.n))) :
    0 < matrixMatrixDef_4 D (of g *ᵥ D.y₀) ∧ matrixMatrixDef_4 D (of g *ᵥ D.y₀) * (1 + contDef_20 D g / IsConvexMeasureLtPred48 D val_fld_2508) ≤ 1 ∧
      1 ≤ matrixMatrixDef_4 D (of g *ᵥ D.y₀) * (1 + contDef_20 D g) ^ IsConvexMeasureLtPred48 D val_fld_2508 ∧ 0 ≤ contDef_20 D g := by
  have hy0 := convex_measure_mem_lem_120 D
  have hx : of g *ᵥ D.y₀ ∈ D.X := (abs_lt_lem_88 D hg).2 D.y₀ hy0
  have hr := convex_measure_mem_lem_86 D (convex_measure_mem_lem_256 D hx)
  refine ⟨?_, ?_, ?_, convex_measure_le_lem_1064 D D.mem _⟩
  · rw [← hr]; exact convex_measure_le_lem_2426 D val_fld_2508 hx hy0
  · rw [← hr]; exact convex_measure_le_lem_2620 D val_fld_2508 hx hy0
  · rw [← hr]; exact convex_measure_le_lem_278 D val_fld_2508 hx hy0

theorem convex_measure_le_lem_3560 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (k : ℕ) : √(a ^ k) ≤ a ^ (k / 2) := by
  have : a ^ k ≤ (a ^ (k / 2)) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one h0 h1 (by omega)
  calc √(a ^ k) ≤ √((a ^ (k / 2)) ^ 2) := Real.sqrt_le_sqrt this
    _ = a ^ (k / 2) := Real.sqrt_sq (by positivity)

theorem abs_le_lem_2292 {ν : Measure (CoreArithmeticNs2252 D.n)} (hH : IsAbsEqZeroPred D ν) : ∀ᵐ g ∂ν, g ∈ (CoreArithmeticNs4008 D : Set (CoreArithmeticNs2252 D.n)) :=
  ae_iff.2 hH.1

theorem abs_integral_le_lem_12 {ν : Measure (CoreArithmeticNs2252 D.n)} (hH : IsAbsEqZeroPred D ν) (val_fld_2508 : CoreArithmeticNs938) {A A₁ : ℝ} (hA : 0 < A) (hA₁ : 0 < A₁)
    {P : ℕ} (h_finrank_le_hyp_142 : ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | contDef_20 D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | contDef_20 D g ≤ 1 / k})
    (h_eq_hyp_322 : ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
      (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (IsConvexMeasureLtPred48 D val_fld_2508 * k)) ^ (k / 2))
    {k : ℕ} (hk : 4 * (P + 1) + 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ g in {g | R ≤ k * contDef_20 D g}, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      2 * ENNReal.ofReal (A * A₁ / R) * ν {g | contDef_20 D g ≤ 1 / k} := by
  set c := IsConvexMeasureLtPred48 D val_fld_2508
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast convex_measure_lt_lem_382 D val_fld_2508
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast schemes_curves_mem_lem_272
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  set ρ := R / k with hρ
  have h_lt_hyp_894 : 0 < ρ := by positivity
  have hqm : Measurable (contDef_20 D) := (cont_eq_lem_116 D).measurable
  set S : ℕ → Set (CoreArithmeticNs2252 D.n) := fun j => {g | ρ * 2 ^ j ≤ contDef_20 D g ∧ contDef_20 D g ≤ ρ * 2 ^ (j + 1)}
  set m := ν {g | contDef_20 D g ≤ 1 / k}
  have hsub : {g : CoreArithmeticNs2252 D.n | R ≤ k * contDef_20 D g} ⊆ ⋃ j, S j := by
    intro g hg
    have h_le_hyp_2926 : ρ ≤ contDef_20 D g := by
      rw [hρ, div_le_iff₀ core_arithmetic_exists_lem_758, mul_comm]; exact hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (contDef_20 D g / ρ) (by norm_num : (1 : ℝ) < 2)
    have hex : ∃ j, contDef_20 D g ≤ ρ * 2 ^ (j + 1) := by
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ h_lt_hyp_894] at hn
      have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    classical
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact h_le_hyp_2926
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at h
      exact (not_le.1 h).le
  have hG := abs_le_lem_2292 D hH
  have h_abs_hyp_36 : ∀ j, ∫⁻ g in S j, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
    intro j
    set X := R * 2 ^ j with hX
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have h_step_hyp_61424 : 0 < X := by linarith
    set F := ((1 + ρ * 2 ^ j / c) ^ (k / 2))⁻¹ with hF
    have h_eq_hyp_8116 : 1 + ρ * 2 ^ j / c = 1 + X / (c * k) := by rw [hρ, hX]; field_simp
    have hbase : 0 < 1 + ρ * 2 ^ j / c := by positivity
    have h_step_hyp_57186 : MeasurableSet (S j) :=
      (measurableSet_le measurable_const hqm).inter (measurableSet_le hqm measurable_const)
    have hae : ∀ᵐ g ∂(ν.restrict (S j)), ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ≤ ENNReal.ofReal F := by
      filter_upwards [ae_restrict_mem h_step_hyp_57186, ae_restrict_of_ae hG] with g h_step_hyp_2866 h_le_hyp_13138
      obtain ⟨h0, h1, -, polynomial_rings_eq_lem_1442⟩ := convex_measure_le_lem_3540 D val_fld_2508 h_le_hyp_13138
      refine ENNReal.ofReal_le_ofReal ?_
      have polynomial_rings_eq_lem_774 : 1 ≤ 1 + contDef_20 D g / c := le_add_of_nonneg_right (by positivity)
      have h_val_hyp_138 : matrixMatrixDef_4 D (of g *ᵥ D.y₀) ≤ 1 := by nlinarith
      have hgi : matrixMatrixDef_4 D (of g *ᵥ D.y₀) ≤ (1 + contDef_20 D g / c)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; exact h1
      calc √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ≤ matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ (k / 2) := convex_measure_le_lem_3560 h0.le h_val_hyp_138 k
        _ ≤ ((1 + contDef_20 D g / c)⁻¹) ^ (k / 2) := by gcongr
        _ = ((1 + contDef_20 D g / c) ^ (k / 2))⁻¹ := inv_pow _ _
        _ ≤ F := by
          rw [hF]
          apply inv_anti₀ (by positivity)
          gcongr
          exact h_step_hyp_2866.1
    calc ∫⁻ g in S j, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν
        ≤ ∫⁻ _ in S j, ENNReal.ofReal F ∂ν := lintegral_mono_ae hae
      _ = ENNReal.ofReal F * ν (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal F * ν {g | contDef_20 D g ≤ ρ * 2 ^ (j + 1)} := by
          gcongr; exact fun g hg => hg.2
      _ ≤ ENNReal.ofReal F * (ENNReal.ofReal (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P) * m) := by
          gcongr; exact h_finrank_le_hyp_142 k schemes_curves_mem_lem_272 _ (by positivity)
      _ = ENNReal.ofReal (F * (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P)) * m := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
          gcongr ENNReal.ofReal ?_ * m
          have h_le_hyp_910 : k * (ρ * 2 ^ (j + 1)) = 2 * X := by rw [hρ, hX, pow_succ]; field_simp
          rw [h_le_hyp_910]
          have hk' := h_eq_hyp_322 k hk X hX1
          have hpos : 0 < (1 + X / (c * k)) ^ (k / 2) := by positivity
          calc F * (A * (1 + 2 * X) ^ P) ≤ F * (A * (A₁ / X * (1 + X / (c * k)) ^ (k / 2))) := by
                gcongr
            _ = A * A₁ / X := by
                rw [hF, h_eq_hyp_8116]; field_simp
            _ = A * A₁ / R * (2⁻¹) ^ j := by rw [hX, inv_pow]; field_simp
  have h_eq_hyp_9550 : ∑' j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = 2 * ENNReal.ofReal (A * A₁ / R) := by
    have e : ∀ j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = ENNReal.ofReal (A * A₁ / R) * (2⁻¹) ^ j := by
      intro j
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp only [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  calc ∫⁻ g in {g | R ≤ k * contDef_20 D g}, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν
      ≤ ∫⁻ g in ⋃ j, S j, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_mono_set hsub
    _ ≤ ∑' j, ∫⁻ g in S j, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := ENNReal.tsum_le_tsum h_abs_hyp_36
    _ = 2 * ENNReal.ofReal (A * A₁ / R) * m := by rw [ENNReal.tsum_mul_right, h_eq_hyp_9550]

end h_step_hyp_4594

theorem convex_measure_eq_lem_4268 : IsConvexMeasureEqPred216 := by
  intro h_le_hyp_3118 h_eq_hyp_2758 val_fld_2508 h_step_hyp_44724 D ν hH
  obtain ⟨A, hA, P, h_finrank_le_hyp_142⟩ := abs_le_lem_1152 D hH h_le_hyp_3118 h_eq_hyp_2758 val_fld_2508 h_step_hyp_44724
  obtain ⟨A₁, hA₁, h_eq_hyp_322⟩ := convex_measure_le_lem_2726 (IsConvexMeasureLtPred48 D val_fld_2508) P (convex_measure_lt_lem_382 D val_fld_2508)
  set c := IsConvexMeasureLtPred48 D val_fld_2508 with h_step_hyp_53444
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast convex_measure_lt_lem_382 D val_fld_2508
  set E := Real.exp c with hE
  have h_step_hyp_4904 : 0 < E := Real.exp_pos _
  refine ⟨(1 + 2 * (A * A₁)) * E, fun ε hε => ⟨2 * (A * A₁) * E / ε + 1, 4 * (P + 1) + 2, fun k hk => ?_⟩⟩
  dsimp only
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast schemes_curves_mem_lem_272
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  set m := ν {g | contDef_20 D g ≤ 1 / k} with h_step_hyp_22828
  have hm : 0 < m ∧ m < ⊤ := hH.2.2 (1 / k) (by positivity)
  have hG := abs_le_lem_2292 D hH
  have hqm : Measurable (contDef_20 D) := (cont_eq_lem_116 D).measurable
  have hcont : Continuous fun g : CoreArithmeticNs2252 D.n => of g *ᵥ D.y₀ :=
    (continuous_id (X := CoreArithmeticNs2252 D.n)).matrix_mulVec continuous_const
  have hgm : Measurable fun g : CoreArithmeticNs2252 D.n => matrixMatrixDef_4 D (of g *ᵥ D.y₀) := (measurable_eq_lem_170 D).comp hcont.measurable
  have h_lt_hyp_1256 : Measurable fun g : CoreArithmeticNs2252 D.n => matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k := hgm.pow_const k
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Measurable fun g : CoreArithmeticNs2252 D.n => √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) := h_lt_hyp_1256.sqrt
  have h_le_hyp_12408 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / k)) ^ k := by
          gcongr; linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
  have matrix_linear_exists_lem_288 : ∀ᵐ g ∂ν, 0 ≤ matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k ∧
      matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k ≤ √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∧ √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ≤ 1 ∧
        (contDef_20 D g ≤ 1 / k → E⁻¹ ≤ matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) := by
    filter_upwards [hG] with g hg
    obtain ⟨h0, h1, h2, polynomial_rings_eq_lem_1442⟩ := convex_measure_le_lem_3540 D val_fld_2508 hg
    set a := matrixMatrixDef_4 D (of g *ᵥ D.y₀)
    have polynomial_rings_lt_lem_106 : a ≤ 1 := by
      have : 1 ≤ 1 + contDef_20 D g / c := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hak : a ^ k ≤ 1 := pow_le_one₀ h0.le polynomial_rings_lt_lem_106
    have h_le_hyp_13560 : 0 ≤ a ^ k := by positivity
    refine ⟨h_le_hyp_13560, ?_, ?_, ?_⟩
    · calc a ^ k = √((a ^ k) ^ 2) := (Real.sqrt_sq h_le_hyp_13560).symm
        _ ≤ √(a ^ k) := Real.sqrt_le_sqrt (by nlinarith)
    · calc √(a ^ k) ≤ √1 := Real.sqrt_le_sqrt hak
        _ = 1 := Real.sqrt_one
    · intro hq
      have hb : ((1 + contDef_20 D g) ^ c)⁻¹ ≤ a := by
        rw [inv_le_comm₀ (by positivity) h0, ← one_div, div_le_iff₀ h0]; linarith [mul_comm a ((1 + contDef_20 D g) ^ c)]
      have hb2 : ((1 + contDef_20 D g) ^ c) ^ k ≤ E := by
        calc ((1 + contDef_20 D g) ^ c) ^ k ≤ ((1 + 1 / (k : ℝ)) ^ c) ^ k := by gcongr
          _ = ((1 + 1 / (k : ℝ)) ^ k) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (Real.exp 1) ^ c := by gcongr
          _ = E := by rw [hE, ← Real.exp_nat_mul, mul_one]
      calc E⁻¹ ≤ (((1 + contDef_20 D g) ^ c) ^ k)⁻¹ := inv_anti₀ (by positivity) hb2
        _ = (((1 + contDef_20 D g) ^ c)⁻¹) ^ k := (inv_pow _ _).symm
        _ ≤ a ^ k := by gcongr
  have hS : MeasurableSet {g : CoreArithmeticNs2252 D.n | 1 ≤ k * contDef_20 D g} :=
    measurableSet_le measurable_const (measurable_const.mul hqm)
  have val_fld_3706 : MeasurableSet {g : CoreArithmeticNs2252 D.n | contDef_20 D g ≤ 1 / k} := measurableSet_le hqm measurable_const
  have h_le_hyp_4298 := abs_integral_le_lem_12 D hH val_fld_2508 hA hA₁ h_finrank_le_hyp_142 h_eq_hyp_322 hk (le_refl (1 : ℝ))
  have hIs : ∫⁻ g, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
    rw [← lintegral_add_compl _ hS]
    have h_norm_lt_hyp_26 : ∫⁻ g in {g : CoreArithmeticNs2252 D.n | 1 ≤ k * contDef_20 D g}ᶜ, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ m := by
      calc _ ≤ ∫⁻ _ in {g : CoreArithmeticNs2252 D.n | 1 ≤ k * contDef_20 D g}ᶜ, 1 ∂ν :=
            lintegral_mono_ae (ae_restrict_of_ae (matrix_linear_exists_lem_288.mono fun g h => ENNReal.ofReal_le_one.2 h.2.2.1))
        _ = ν {g : CoreArithmeticNs2252 D.n | 1 ≤ k * contDef_20 D g}ᶜ := by rw [setLIntegral_const, one_mul]
        _ ≤ m := by
          refine measure_mono fun g hg => ?_
          have h : k * contDef_20 D g < 1 := not_le.1 hg
          show contDef_20 D g ≤ 1 / k
          rw [le_div_iff₀ core_arithmetic_exists_lem_758]; linarith [mul_comm (contDef_20 D g) (k : ℝ)]
    calc _ ≤ 2 * ENNReal.ofReal (A * A₁ / 1) * m + m := add_le_add h_le_hyp_4298 h_norm_lt_hyp_26
      _ = ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
        have e : ENNReal.ofReal (1 + 2 * (A * A₁)) = 1 + 2 * ENNReal.ofReal (A * A₁) := by
          rw [ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two (mul_pos hA hA₁).le), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [div_one, e]
        ring
  have h_mem_hyp_3326 : ∫⁻ g, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν < ⊤ :=
    hIs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)
  have hint : Integrable (fun g : CoreArithmeticNs2252 D.n => √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k)) ν :=
    ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => Real.sqrt_nonneg _)).2 h_mem_hyp_3326⟩
  have h_integral_hyp_8 : ∫⁻ g, ENNReal.ofReal (matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ∫⁻ g, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν :=
    lintegral_mono_ae (matrix_linear_exists_lem_288.mono fun g h => ENNReal.ofReal_le_ofReal h.2.1)
  have h_integral_le_hyp_4 : ENNReal.ofReal E⁻¹ * m ≤ ∫⁻ g, ENNReal.ofReal (matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
    calc ENNReal.ofReal E⁻¹ * m = ∫⁻ _ in {g : CoreArithmeticNs2252 D.n | contDef_20 D g ≤ 1 / k}, ENNReal.ofReal E⁻¹ ∂ν :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ g in {g : CoreArithmeticNs2252 D.n | contDef_20 D g ≤ 1 / k}, ENNReal.ofReal (matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem val_fld_3706, ae_restrict_of_ae matrix_linear_exists_lem_288] with g hg h
          exact ENNReal.ofReal_le_ofReal (h.2.2.2 hg)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hW : ∫ g, matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k ∂ν = (∫⁻ g, ENNReal.ofReal (matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (matrix_linear_exists_lem_288.mono fun g h => h.1) h_lt_hyp_1256.aestronglyMeasurable
  have h_ideal_hyp_96 : ∫ g, √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν = (∫⁻ g, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) polynomial_rings_eq_of_mvpoly_poly_lem_560.aestronglyMeasurable
  have h_eq_hyp_6242 := h_integral_hyp_8.trans_lt h_mem_hyp_3326
  have h_le_hyp_10594 : 0 < m.toReal := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have h_le_hyp_3238 : E⁻¹ * m.toReal ≤ ∫ g, matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k ∂ν := by
    rw [hW]
    have := ENNReal.toReal_mono h_eq_hyp_6242.ne h_integral_le_hyp_4
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨hint, lt_of_lt_of_le (by positivity) h_le_hyp_3238, ?_, ?_⟩
  · rw [h_ideal_hyp_96]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2).ne hIs
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    calc _ ≤ (1 + 2 * (A * A₁)) * m.toReal := h1
      _ = (1 + 2 * (A * A₁)) * E * (E⁻¹ * m.toReal) := by field_simp
      _ ≤ (1 + 2 * (A * A₁)) * E * ∫ g, matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr
  · set R := 2 * (A * A₁) * E / ε + 1 with h_eq_hyp_7114
    have hR1 : 1 ≤ R := by have : 0 ≤ 2 * (A * A₁) * E / ε := by positivity
                           linarith
    have h_step_hyp_14068 : 0 < R := by linarith
    have ht := abs_integral_le_lem_12 D hH val_fld_2508 hA hA₁ h_finrank_le_hyp_142 h_eq_hyp_322 hk hR1
    have hT : MeasurableSet {g : CoreArithmeticNs2252 D.n | R ≤ k * contDef_20 D g} :=
      measurableSet_le measurable_const (measurable_const.mul hqm)
    have h_step_hyp_45116 : ∫ g in {g : CoreArithmeticNs2252 D.n | R ≤ k * contDef_20 D g}, √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν =
        (∫⁻ g in {g : CoreArithmeticNs2252 D.n | R ≤ k * contDef_20 D g}, ENNReal.ofReal √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) polynomial_rings_eq_of_mvpoly_poly_lem_560.aestronglyMeasurable
    show ∫ g in {g : CoreArithmeticNs2252 D.n | R ≤ k * contDef_20 D g}, √(matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ε * ∫ g, matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k ∂ν
    rw [h_step_hyp_45116]
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) hm.2).ne ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h1
    have h_eq_hyp_600 : 2 * (A * A₁ / R) ≤ ε * E⁻¹ := by
      rw [← mul_div_assoc, div_le_iff₀ h_step_hyp_14068, h_eq_hyp_7114]
      have : ε * E⁻¹ * (2 * (A * A₁) * E / ε + 1) = 2 * (A * A₁) + ε * E⁻¹ := by field_simp
      rw [this]
      have : 0 ≤ ε * E⁻¹ := by positivity
      linarith
    calc _ ≤ 2 * (A * A₁ / R) * m.toReal := h1
      _ ≤ ε * E⁻¹ * m.toReal := by gcongr
      _ = ε * (E⁻¹ * m.toReal) := by ring
      _ ≤ ε * ∫ g, matrixMatrixDef_4 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr

end PureShimura.CoreArithmeticNs3740
