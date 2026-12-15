import Proofs.LinearRecurrence.HCoreArithmeticEq
import Proofs.ArtinGalois.CoreArithmeticNs1734MatrixLinearNs956
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82
import Proofs.ArtinGalois.TensorLiouvilleNs180Ext
import Proofs.MatrixLinear.LMatrixMatrix250
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.H
open Polynomial Finset Matrix PolynomialRingsNs280 PureShimura.L

theorem abs_exists_lem : SchemesCurvesNs450 := fun _ h => IntermediateField.mem_bot.1 (TensorLiouvilleNs180.combinatorics_graph_eq_of_matrix_sum_lem ⊥ fun σ _ => h σ)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {S : Finset ℂ} {P : ℚ[X]}
theorem matrix_eq_lem_356 (K : Type) [Field K] [CharZero K] (x : IsPolynomialRingsEqPred490 n ℚ) : core_arithmetic_eq_lem_20068 K (ad L ℚ x) = ad L K (algebraMap ℚ K ∘ x) := by
  ext; simp [ad, Matrix.sum_apply, Rat.smul_def]
theorem matrix_mem_lem_126 (A : CoreArithmeticNs1920 n ℤ) : IsIntegral ℤ (PolynomialRingsNs1684.matrixMatrixDef_106 A) :=
  map_isIntegral_int (Int.castRingHom ℚ).mapMatrix (Algebra.IsIntegral.isIntegral A)
theorem deriv_norm_integral_le_lem_2 {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ] {x r : K} (h : aeval (algebraMap K ℂ x) P = algebraMap K ℂ r) :
    aeval x P = r := (algebraMap K ℂ).injective ((aeval_algebraMap_apply ℂ x P).symm.trans h)
theorem polynomial_rings_prop_lem_102 {t : IsPolynomialRingsEqPred490 n ℚ} (h : LinearRecurrenceNs62 S (ad L ℚ t)) (m : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → aeval (a + b) P = aeval a P * aeval b P) :
    MatrixLinearNs2814 L (aeval (ad L ℚ t) P) := fun x => matrix_inj_eq_lem_26 (K := ℂ) (by
  have E := fun {v b} e => linear_recurrence_eq_lem_100 (K := ℂ) (A := ad L ℚ t) (v := v) (b := b) e P
  rw [map_mul, map_mul, matrix_eq_lem_356 ℂ x, matrix_eq_lem_356 ℂ (_ *ᵥ x), ← finrank_submodule_separable_exists_lem]
  generalize core_arithmetic_eq_lem_20068 ℂ (aeval (ad L ℚ t) P) = g at E
  refine h.ext (f := LinearMap.mulLeft ℂ g ∘ₗ matrixDef_478 L ℂ) (f' := LinearMap.mulRight ℂ g ∘ₗ matrixDef_478 L ℂ ∘ₗ toLin' g) (fun a matrix_eq_lem_2602 u norm_sum_le_lem_4 => ?_) _
  refine Matrix.ext_of_mulVec_single fun i => h.ext (f := toLin' (g * ad L ℂ u)) (f' := toLin' (ad L ℂ (g *ᵥ u) * g))
    (fun b coreArithmeticDef_2492 v ev => ?_) _
  have e : core_arithmetic_eq_lem_20068 ℂ (ad L ℚ t) *ᵥ ad L ℂ u *ᵥ v = (a + b) • ad L ℂ u *ᵥ v := by
    rw [matrix_eq_lem_356] at norm_sum_le_lem_4 ev ⊢
    rw [matrix_linear_eq_lem_128, norm_sum_le_lem_4, ev, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, add_smul]
  rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, E e, E norm_sum_le_lem_4, E ev, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, smul_smul]
  by_cases z : ad L ℂ u *ᵥ v = 0
  · rw [z, smul_zero, smul_zero]
  · rw [m a matrix_eq_lem_2602 b coreArithmeticDef_2492 (h.convex_measure_mem_lem_12 e z)])
theorem separable_eq_lem_6 {y : IsPolynomialRingsEqPred490 n ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 L) {t : IsPolynomialRingsEqPred490 n ℚ} (e : ad L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 t = 0) : (minpoly ℚ (ad L ℚ t)).Separable := by
  refine matrix_linear_eq_lem_10818 (matrix_linear_eq_lem_5762 h) ?_ (Commute.refl _).neg_right
  have c := matrix_linear_eq_lem_4996 (L := L) y (matrix_linear_prop_of_prime_lem_26 t)
  rw [e, sum_eq_zero_lem_176] at c
  rw [show core_arithmetic_eq_lem_20068 ℝ (ad L ℚ t) = ad L ℝ (matrix_linear_prop_of_prime_lem_26 t) from matrix_eq_lem_356 ℝ t, matrixMatrixDef_250, mul_neg, ← mul_assoc, matrix_linear_eq_lem_290, matrixDef_210, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (matrix_linear_mem_lem_2370 L ℝ * (ad L ℝ y * c + c * ad L ℝ y))

theorem matrixLinearDef_20 (artinGaloisDef_260 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : IsAbsExistsPred252 := fun D => by
  classical
  obtain ⟨c, hc⟩ := matrix_linear_prop_of_matrix_lem abs_exists_lem (D.n + 1)
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => ∑ j, ∑ k, (D.L.c k i j).natAbs).bddAbove
  refine ⟨(C + 1 + 1) * (2 * (D.n + 1) * (D.n + 1) + c), fun y hy t B hB e => ?_⟩
  have eT : ad D.L ℚ (submoduleDef_248 t) = PolynomialRingsNs1684.matrixMatrixDef_106 (ad D.L ℤ t) := by
    ext; simp only [ad, PolynomialRingsNs1684.matrixMatrixDef_106, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply]; simp [submoduleDef_248]
  have mvpolyPolyMvpolyDef_202 : core_arithmetic_eq_lem_20068 ℝ (ad D.L ℚ (submoduleDef_248 t)) *ᵥ y = (0 : ℝ) • y := by
    rw [show core_arithmetic_eq_lem_20068 ℝ (ad D.L ℚ (submoduleDef_248 t)) = ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t)) from matrix_eq_lem_356 ℝ _, matrix_eq_lem_1910, e, neg_zero, zero_smul]
  have h := (linear_recurrence_eq_of_separable_lem_2 (separable_eq_lem_6 (connectedComponentIn_subset _ _ hy) e)).mono (subset_insert 0 _)
  have st : AbelianHeightsNs16 (insert 0 (combinatorics_graph_eq_zero_of_mvpoly_poly_lem (ad D.L ℚ (submoduleDef_248 t)))) := fun σ b => by rw [mem_insert, mem_insert, linear_recurrence_exists_lem_54 σ b, map_eq_zero]
  have cd := (card_insert_le 0 _).trans (Nat.succ_le_succ (separable_card_nat_deg_le_lem (A := ad D.L ℚ (submoduleDef_248 t))))
  have z := mem_insert_self 0 (combinatorics_graph_eq_zero_of_mvpoly_poly_lem (ad D.L ℚ (submoduleDef_248 t)))
  have hS : ∀ b ∈ insert 0 (combinatorics_graph_eq_zero_of_mvpoly_poly_lem (ad D.L ℚ (submoduleDef_248 t))), AbsVariant2 b ∧ ‖b‖ ≤ (C * B : ℕ) := fun b m => by
    rcases mem_insert.1 m with rfl | m
    · exact ⟨isIntegral_zero, norm_zero.trans_le (Nat.cast_nonneg _)⟩
    obtain ⟨v, v0, ev⟩ := linear_recurrence_exists_lem_80 m
    refine ⟨card_prop_lem_78 (eT ▸ matrix_mem_lem_126 _) ev v0, linear_recurrence_le_lem_74 (fun i => ?_) (Nat.cast_nonneg _) ev v0⟩
    refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right B (hC ⟨i, rfl⟩)))
    rw [sum_mul, Nat.cast_sum, matrix_eq_lem_356]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul, Nat.cast_sum, ad, Matrix.sum_apply]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have : |(t k : ℝ)| ≤ B := by exact_mod_cast hB k
    simpa [submoduleDef_248, Nat.cast_natAbs, mul_comm] using mul_le_mul_of_nonneg_left this (abs_nonneg (D.L.c k i j : ℝ))
  generalize insert 0 (combinatorics_graph_eq_zero_of_mvpoly_poly_lem (ad D.L ℚ (submoduleDef_248 t))) = S at h st cd z hS
  obtain ⟨F, W, CoreArithmeticNs2152, coreArithmeticDef_392, PolynomialRingsNs1186, MatrixLinearNs1124, PolynomialRingsNs2176, MatrixLinearNs1284⟩ := hc S _ cd st z hS
  obtain ⟨d, d0, dl, hd⟩ := h.den abs_exists_lem st (R := C * B) cd one_pos (fun i j => by simpa [eT, PolynomialRingsNs1684.matrixMatrixDef_106] using core_arithmetic_eq_lem_16238 _) (by simpa using hS)
  have artinGaloisDef_144 : F 0 = 1 := mul_left_cancel₀ (MatrixLinearNs1124 0).1 (by rw [← PolynomialRingsNs2176 0 z 0 z (by rwa [add_zero]), add_zero, mul_one])
  obtain ⟨P, hP⟩ := artin_galois_eq_lem_492 abs_exists_lem st (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => PolynomialRingsNs1186 σ b
  obtain ⟨Q, hQ⟩ := artin_galois_eq_lem_492 abs_exists_lem st (F := fun b => (F b)⁻¹) (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => by rw [map_inv₀, PolynomialRingsNs1186]
  simp only [id] at hP hQ
  have core_arithmetic_le_lem_4728 : aeval (ad D.L ℚ (submoduleDef_248 t)) Q * aeval (ad D.L ℚ (submoduleDef_248 t)) P = 1 := (map_mul _ _ _).symm.trans
    ((h.eq fun b m => by rw [map_mul, map_one, hP b m, hQ b m, inv_mul_cancel₀ (MatrixLinearNs1124 b).1]).trans (map_one _))
  have core_arithmetic_le_lem_2850 := mul_eq_one_comm.1 core_arithmetic_le_lem_4728
  have hm := polynomial_rings_prop_lem_102 h fun a matrix_eq_lem_2602 b coreArithmeticDef_2492 m => by rw [hP a matrix_eq_lem_2602, hP b coreArithmeticDef_2492, hP _ m, PolynomialRingsNs2176 a matrix_eq_lem_2602 b coreArithmeticDef_2492 m]
  have polynomial_rings_eq_lem_7266 : ∀ P : ℚ[X], aeval (0 : ℂ) P = 1 → submoduleMatrixMatrixDef_2 (aeval (ad D.L ℚ (submoduleDef_248 t)) P) *ᵥ y = y := fun P h =>
    (linear_recurrence_eq_lem_100 mvpolyPolyMvpolyDef_202 P).trans (by rw [deriv_norm_integral_le_lem_2 (r := 1) (by rwa [map_zero, map_one]), one_smul])
  have mvpoly_poly_det_exists_lem_2 : ∀ P : ℚ[X], (∀ b ∈ S, AbsVariant2 (W * aeval b P)) → ∀ i j, ((d * W : ℕ) * aeval (ad D.L ℚ (submoduleDef_248 t)) P i j).den = 1 := fun P h i j => by
    obtain ⟨z, hz⟩ := hd ((W : ℚ) • aeval (ad D.L ℚ (submoduleDef_248 t)) P) (fun b m => ⟨_, h b m, fun v e => by
      rw [map_smul, smul_mulVec, linear_recurrence_eq_lem_100 e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]⟩) i j
    rw [Nat.cast_mul, mul_assoc, ← show (z : ℚ) = d * (W * _) from hz, Rat.den_intCast]
  refine ⟨_, d * W, ?_, ⟨mul_pos d0 CoreArithmeticNs2152, (artinGaloisDef_260 D y hy _ hm (det_ne_zero_of_left_inverse core_arithmetic_le_lem_4728) (polynomial_rings_eq_lem_7266 P ((hP 0 z).trans artinGaloisDef_144))).1.2.2, _,
    (artinGaloisDef_260 D y hy _ (hm.core_arithmetic_eq_lem_90 core_arithmetic_le_lem_2850) (det_ne_zero_of_left_inverse core_arithmetic_le_lem_2850) (polynomial_rings_eq_lem_7266 Q (by rw [hQ 0 z, artinGaloisDef_144, inv_one]))).1.2.2, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, fun i j =>
    ⟨mvpoly_poly_det_exists_lem_2 P (fun b m => hP b m ▸ (MatrixLinearNs1124 b).2.1) i j, mvpoly_poly_det_exists_lem_2 Q (fun b m => hQ b m ▸ (MatrixLinearNs1124 b).2.2) j i⟩⟩, aeval_mem_adjoin_singleton ℚ _,
    fun m m0 => ?_⟩
  · rw [pow_mul]
    refine ((Nat.mul_le_mul dl coreArithmeticDef_392).trans_eq (pow_add _ _ _).symm).trans (Nat.pow_le_pow_left ?_ _)
    rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (matrix_linear_exists_lem_1464 _ B))
  obtain ⟨G, hG⟩ := artin_galois_eq_lem_492 abs_exists_lem st (F := id) (MatrixLinearNs1284 m m0) (fun σ b _ => by rw [map_pow, PolynomialRingsNs1186]) fun _ _ _ => rfl
  have h_le_hyp_10430 : aeval (aeval (ad D.L ℚ (submoduleDef_248 t)) P ^ m) G = ad D.L ℚ (submoduleDef_248 t) := by
    rw [← map_pow, aeval_algHom_apply]
    exact (h.eq fun b coreArithmeticDef_2492 => by rw [← aeval_algHom_apply, map_pow, hP b coreArithmeticDef_2492, aeval_X]; exact hG b coreArithmeticDef_2492).trans (aeval_X _)
  refine ⟨Set.mem_of_eq_of_mem h_le_hyp_10430.symm (aeval_mem_adjoin_singleton ℚ _), fun a => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [← h_le_hyp_10430, linear_recurrence_eq_lem_52 (e.trans (one_smul ℚ a).symm), deriv_norm_integral_le_lem_2 (r := 0) (by simpa [artinGaloisDef_144] using hG 0 z), zero_smul]
  · rw [← map_pow, linear_recurrence_eq_lem_52 (e.trans (zero_smul ℚ a).symm), deriv_norm_integral_le_lem_2 (r := 1) (by simp [hP 0 z, artinGaloisDef_144]), one_smul]

theorem den (sp : TensorLiouvilleNs180.IsPolyCoeffNatDegNeZeroPred8) (artinGaloisDef_260 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : MvpolyPolyStruct118 := fun D => ⟨2 * D.n * D.n, fun 𝔱 x δ₀ δ N N' IsMatrixLinearLePred76 h₀ h ⟨MatrixLinearNs996, _, A, _, hA, _⟩ l => by
  have a : ∀ δ, LinearRecurrenceNs20 D 𝔱 δ → (minpoly ℚ δ).Separable ∧ ∀ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, ‖b‖ = 1 := fun δ h =>
    have := artinGaloisDef_260 D x IsMatrixLinearLePred76.1.1 δ h.1.1 h.2.1 ((submodule_iff_lem_198 (W := LinearMap.eqLocus (toLin' (submoduleMatrixMatrixDef_2 δ)) LinearMap.id)).2
      (fun a m => (matrix_eq_lem_1592 δ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (h.2.2 a m))) IsMatrixLinearLePred76.1.2.2)
    ⟨this.2.1, fun b m => this.2.2.1 b (mem_rootSet.2 ⟨mvpoly_poly_nat_deg_iff_lem _, linear_recurrence_iff_lem_60.1 m⟩)⟩
  have matrix_linear_le_lem_2338 : ∀ {g : CoreArithmeticNs1920 D.n ℚ} {v : IsPolynomialRingsEqPred490 D.n ℂ} {b : ℂ} (N : ℕ), core_arithmetic_eq_lem_20068 ℂ g *ᵥ v = b • v → core_arithmetic_eq_lem_20068 ℂ ((N : ℚ) • g) *ᵥ v = (N * b) • v :=
    fun N e => by rw [map_smul, smul_mulVec, e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, u⟩ := a _ h₀
  obtain ⟨l1, sqrtNormIntegralDef⟩ := polynomial_rings_exists_of_prime_lem s h₀.2.2 l
  refine ⟨s, fun a => ⟨l1 a, h₀.2.2 a⟩, fun WittSubspaceWeightNs10 i => ?_⟩
  obtain ⟨d, d0, dl, hd⟩ := (linear_recurrence_eq_of_separable_lem_2 s).den abs_exists_lem linear_recurrence_exists_lem_54 (R := N) separable_card_nat_deg_le_lem MatrixLinearNs996 (fun i j => by
    have := congrArg (fun B : CoreArithmeticNs1920 D.n ℚ => (B i j : ℂ)) hA
    simp only [PolynomialRingsNs1684.matrixMatrixDef_106, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this ▸ core_arithmetic_eq_lem_16238 _) fun b m => by
      obtain ⟨v, v0, e⟩ := linear_recurrence_exists_lem_80 m
      exact ⟨card_prop_lem_78 (hA ▸ matrix_mem_lem_126 A) (matrix_linear_le_lem_2338 N e) v0, by rw [norm_mul, u b m, mul_one, Complex.norm_natCast]⟩
  obtain ⟨δ₁, -, pl, -⟩ := sp D 𝔱 x IsMatrixLinearLePred76
  have c : δ * δ₀ = δ₀ * δ := by
    obtain ⟨P, rfl⟩ := pl δ h
    obtain ⟨Q, rfl⟩ := pl δ₀ h₀
    rw [← map_mul, ← map_mul, mul_comm]
  have k : ∀ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ₀, ∃ a : ℂ, AbsVariant2 (N' * a) ∧ ‖a‖ = 1 ∧ ∀ v, core_arithmetic_eq_lem_20068 ℂ δ₀ *ᵥ v = b • v → core_arithmetic_eq_lem_20068 ℂ δ *ᵥ v = a • v := fun b m => by
    obtain ⟨r, hr⟩ := sqrtNormIntegralDef δ c h.2.2 b m
    obtain ⟨v, v0, e⟩ := linear_recurrence_exists_lem_80 m
    exact ⟨r, card_prop_lem_78 i (matrix_linear_le_lem_2338 N' (hr v e)) v0, (a δ h).2 r ((linear_recurrence_eq_of_separable_lem_2 (a δ h).1).convex_measure_mem_lem_12 (hr v e) v0), hr⟩
  choose Z IsConvexMeasureExistsPred82 using hd ((N' : ℚ) • δ) fun b m => (k b m).elim fun r hr => ⟨_, hr.1, fun v e => matrix_linear_le_lem_2338 N' (hr.2.2 v e)⟩
  choose Z' hZ' using hd ((N' : ℚ) • δ⁻¹) fun b m => (k b m).elim fun r hr => ⟨N' * r⁻¹, by
    rw [Complex.inv_eq_conj hr.2.1, ← map_natCast (starRingEnd ℂ), ← map_mul]
    exact map_isIntegral_int _ hr.1, fun v e => matrix_linear_le_lem_2338 N' (by
      rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hr.2.1.trans_ne one_ne_zero)), ← mulVec_smul, ← hr.2.2 v e, mulVec_mulVec, ← map_mul,
        nonsing_inv_mul _ h.2.1.isUnit, map_one, one_mulVec])⟩
  refine ⟨d, dl, mul_pos d0 WittSubspaceWeightNs10, h.2.1, of Z, of Z', Matrix.ext fun i j => (IsConvexMeasureExistsPred82 i j).trans ?_, Matrix.ext fun i j => (hZ' i j).trans ?_⟩ <;>
  simp [mul_assoc]⟩

end PureShimura.CoreArithmeticNs1734.H
