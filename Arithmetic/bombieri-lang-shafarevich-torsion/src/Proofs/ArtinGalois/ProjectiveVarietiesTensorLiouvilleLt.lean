import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ArtinGalois.ProjectiveVarietiesSuppCoeffEq
set_option autoImplicit false

open MvPolynomial NumberField SmoothHypersurfaces

namespace ProjectiveVarieties
namespace ArtinGaloisNs1130
open SmoothHypersurfaces.MatrixLinearNs1486 ArtinGaloisNs1378

attribute [local irreducible] IsMatrixSumEqPred sumDef_518 matrixSumMatrixDef_20

theorem IsTensorLiouvilleLtPred (artin_galois_le_lem_2234 : IsCoeffEqPred10) (gg : IsComplexAnalyticEqPred92) {s N n d a b : ℕ} {K : Type} [Field K] [CharZero K]
    (x : IsMatrixSumEqPred s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (polynomial_rings_exists_of_coeff_lem_6 : ¬ ComplexAnalyticNs74 n d a b (sumDef_518 x)) :
    ∃ u : MvPolynomial (IsMatrixSumEqPred s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (y : IsMatrixSumEqPred s N d → F),
      (∀ P : MvPolynomial (IsMatrixSumEqPred s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ¬ ComplexAnalyticNs74 n d a b (sumDef_518 y) := by
  let f : MvPolynomial (IsMatrixSumEqPred s N d) ℚ →+* K := (aeval x : MvPolynomial (IsMatrixSumEqPred s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := gg s N n d a b (MvPolynomial (IsMatrixSumEqPred s N d) ℚ ⧸ RingHom.ker f) K (sumDef_518 fun α => Ideal.Quotient.mk _ (X α))
    ((artin_galois_le_lem_2234 s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun F _ submoduleDef_248 y h ne p => polynomial_rings_exists_of_coeff_lem_6 ?_⟩
  have r := hu F (Ideal.Quotient.lift _ (aeval y : MvPolynomial (IsMatrixSumEqPred s N d) ℚ →ₐ[ℚ] F).toRingHom fun P m => h P m) ne (by
    rw [supp_coeff_eq_lem_2]
    exact (congrArg (fun t : IsMatrixSumEqPred s N d → F => ComplexAnalyticNs74 n d a b (sumDef_518 t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [supp_coeff_eq_lem_2] at r
  exact (congrArg (fun t : IsMatrixSumEqPred s N d → K => ComplexAnalyticNs74 n d a b (sumDef_518 t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem polynomialRingsDef_124 {K ι : Type} [Field K] [CharZero K] {p : ℕ} {x : ι → K} (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (τ : Fin p → K) :
    ∃ (u : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), aeval x u ≠ 0 ∧ ∀ a, aeval x (w a) = aeval x u * τ a := by
  have h : ∀ a, ∃ P Q : MvPolynomial ι ℚ, aeval x Q ≠ 0 ∧ aeval x P = aeval x Q * τ a := fun a => by
    obtain ⟨P, Q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x (τ a)).1 (top.ge trivial)
    by_cases z : aeval x Q = 0
    · exact ⟨0, 1, by simp, by rw [e, z, div_zero, mul_zero, map_zero]⟩
    · exact ⟨P, Q, z, by rw [e, mul_div_cancel₀ _ z]⟩
  choose P Q q0 e using h
  refine ⟨∏ a, Q a, fun a => P a * ∏ i ∈ Finset.univ.erase a, Q i, ?_, fun a => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => q0 a
  · rw [← Finset.mul_prod_erase _ Q (Finset.mem_univ a), map_mul, map_mul, e, mul_right_comm]

theorem mvpoly_poly_lin_indep_le_lem (sh : LogHeightFinrankLogStruct) {F : Type} [Field F] [NumberField F] {S : ℝ} (S1 : 1 ≤ S) {y : F} (h : PolynomialRingsNs10 S y) :
    Height.logHeight₁ y ≤ 3 * Module.finrank ℚ F * Real.log S := by
  obtain ⟨⟨b, matrix_linear_eq_lem_4104, artinGaloisDef_1354, i⟩, c⟩ := h
  have S0 : S ≠ 0 := (zero_lt_one.trans_le S1).ne'
  have n : ∀ ι : F →+* ℂ, ‖ι (b : F)‖ ≤ S := fun ι => by rwa [map_natCast, Complex.norm_natCast]
  have h1 := (sh F b).2.1 S S1 ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (b : ℤ)), n⟩
  have h2 := (sh F (b * y)).2.1 (S * S) (one_le_mul_of_one_le_of_one_le S1 S1) ⟨i, fun ι => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (n ι) (c ι) (norm_nonneg _) (zero_le_one.trans S1)⟩
  have h3 := Height.logHeight₁_mul_le (b : F)⁻¹ (b * y)
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 matrix_linear_eq_lem_4104.ne'), Height.logHeight₁_inv] at h3
  rw [Real.log_mul S0 S0] at h2
  linarith

theorem val_iff_lem_8 {T b : ℕ} {H : ℝ} (H1 : 1 ≤ H) : 1 ≤ Real.exp (T * Real.log H / ((T * b : ℕ) + 1)) ∧ Real.exp (T * Real.log H / ((T * b : ℕ) + 1)) ^ b ≤ H := by
  have l := Real.log_nonneg H1
  refine ⟨Real.one_le_exp (by positivity), ?_⟩
  rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (zero_lt_one.trans_le H1), ← mul_div_assoc, div_le_iff₀ (by positivity)]
  push_cast
  nlinarith

end ArtinGaloisNs1130
open ArtinGaloisNs1378 SmoothHypersurfaces.MatrixLinearNs1486

theorem artin_galois_eq_lem_9766 : CoreArithmeticNs14 → IsMatrixLinearExistsPred146 → IsMvpolyPolyFinrankExistsPred8 → IsDiscrFinrankCoeffExistsPred4 := by
  intro o fb mvpolyPolyDef_720 s N n d a b r J a0 matrix_linear_eq_lem_4104
  have artin_galois_le_lem_2234 := o.matrixSumMatrixDef_20
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  obtain ⟨q, ψ, tac_step_4⟩ := elim artin_galois_le_lem_2234 o.val_fld_3862 s N (N - (n + 1)) d
  obtain ⟨c, hc⟩ := o.ideal_prime_exists_lem_2 (IsMatrixSumEqPred s N d) (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → ComplexAnalyticNs74 n d a b (sumDef_518 y) →
    (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → ArtinGaloisNs3078 (N - (n + 1)) d O (sumDef_518 y)) → ∃ c₀ ≤ c, ∀ H : ℝ, 1 ≤ H →
      (∀ α, PolynomialRingsNs10 (H ^ J c₀) ((sumDef_518 y).coeff α)) → IdealFinrankCoeffStruct c₀ (c * ((M : ℝ) * |(discr F : ℝ)|) ^ c * H) (sumDef_518 y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      obtain ⟨c₀, convexMeasureDef_642, h⟩ := h hr M M0 p go
      refine ⟨c₀, convexMeasureDef_642.trans le, fun H H1 sz => ?_⟩
      obtain ⟨L, _, _, _, γ, l, z⟩ := h H H1 sz
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact ⟨L, _, ‹_›, _, γ, l, fun α => mvpolyPolyDef_182 (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le)
        (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg) (zero_le_one.trans H1)) (z α)⟩) (by
    intro K _ _ x top
    by_cases polynomialRingsDef_452 : ComplexAnalyticNs74 n d a b (sumDef_518 x)
    swap
    · obtain ⟨u, u0, h⟩ := ArtinGaloisNs1130.IsTensorLiouvilleLtPred artin_galois_le_lem_2234 o.val_fld_3678 x top polynomialRingsDef_452
      exact ⟨u, 0, u0, fun F _ _ y k ne _ _ _ p => absurd p (h F y k ne)⟩
    have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
        (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
      simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, val_iff_lem_340]
      exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, convex_measure_mem_lem_12 o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
    obtain ⟨p, m, τ, π, g, ind, linear_recurrence_eq_lem_96, al, fr⟩ := fb s N n d a b K (sumDef_518 x) _ a0 matrix_linear_eq_lem_4104 polynomialRingsDef_452 ((Set.toFinite _).image _) fun T u O o v => ⟨sumDef_518 x, 1,
      (tac_step_4 K O x).2 ((tt O o).1 ⟨T, u, v⟩), (artin_galois_le_lem_2234 s N _ _).1.symm⟩
    obtain ⟨u₀, w, u0, hw⟩ := ArtinGaloisNs1130.polynomialRingsDef_124 top τ
    choose Q hQ using fun α => den (k := ℚ) (al α)
    obtain ⟨u, u1, h2⟩ := o.specialise s N d p K x τ g Q u₀ w top hw hQ
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = Fintype.card (IsMatrixSumEqPred s N d) * (3 * r * J b') := ⟨_, rfl⟩
    obtain ⟨u', a', core_arithmetic_eq_lem_20322, h1⟩ := mvpolyPolyDef_720 K _ q p m x ψ τ π top ind linear_recurrence_eq_lem_96 (fun O o => by simpa only [tt O o] using fr O o) u₀ w r (T * b') hw
    obtain ⟨c, h_eq_hyp_7434, h3⟩ := abelian_heights_le_lem_14 a' one_pos b'
    refine ⟨u * u' * u₀, c, by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero u1 core_arithmetic_eq_lem_20322) u0, fun F _ _ y h ne hr M M0 _ go => ⟨b', h_eq_hyp_7434, fun H H1 sz => ?_⟩⟩
    rw [map_mul, map_mul] at ne
    obtain ⟨H', H2, l1, sqrtNormIntegralDef⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    obtain ⟨e1, e2⟩ := ArtinGaloisNs1130.val_iff_lem_8 (T := T) (b := b') H1
    have matrix_linear_le_lem_2338 : ∑ i, Height.logHeight₁ (y i) ≤ T * Real.log H := by
      refine (Finset.sum_le_card_nsmul _ _ (3 * r * Real.log (H ^ J b')) fun i _ => ?_).trans (le_of_eq ?_)
      · have := ArtinGaloisNs1130.mvpoly_poly_lin_indep_le_lem o.val_fld_6696 (one_le_pow₀ H1) (sz i.1)
        rwa [((artin_galois_le_lem_2234 s N F 0).2.2.2.2.1 d y).2 i, hr] at this
      · rw [hT, Real.log_pow, nsmul_eq_mul, Finset.card_univ]
        push_cast
        ring
    obtain ⟨L, _, _, _, g', rk, z'⟩ := h2 F y _ hr (one_le_mul_of_one_le_of_one_le H2 e1) h
      (by rw [map_mul]; exact mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul ne)) (right_ne_zero_of_mul ne)) fun j => mvpolyPolyDef_182 (by
        have k := (h1 F y M hr M0 h (by rw [map_mul]; exact mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul ne)) (right_ne_zero_of_mul ne))
          (fun O v => (tac_step_4 F O y).1 (go O v)) j).trans (add_le_add le_rfl (div_le_div_of_nonneg_right matrix_linear_le_lem_2338 (by positivity)))
        have linear_recurrence_eq_lem_500 := l1 _ (sub_le_iff_le_add.2 k)
        rwa [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at linear_recurrence_eq_lem_500) (o.val_fld_6696 F _).1
    refine ⟨L, _, ‹_›, _, g', rk, fun α => mvpolyPolyDef_182 ?_ (z' α)⟩
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul sqrtNormIntegralDef e2 (by positivity) (by positivity))
  refine ⟨c, fun K _ _ hr M F M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : IsMatrixSumEqPred s N d → K, sumDef_518 y = F := ⟨_, ((artin_galois_le_lem_2234 s N K F).2.2.2.1 d p.matrix_linear_eq_zero_lem_420).2.2.2⟩
  exact hc K y hr M M0 p go
end ProjectiveVarieties
