import Proofs.CoreArithmetic.CoreArithmeticNs2066WittSubspaceEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs2066SumEq2400
import Proofs.CoreArithmetic.CoreArithmeticNs3958CoreArithmeticLe
import Proofs.ConvexMeasure.CoreArithmeticNs3958PointsConvexMeasureZmod
import Proofs.CoreArithmetic.CoreArithmeticNs3958AbsLePrime
import Proofs.ConvexMeasure.LiftDataInj48
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs2066

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ExplicitBounds.CoreArithmeticNs3958

def IsCoreArithmeticNePred22 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_228} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : MatrixLinearNs2816 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ}
        (S : CoreArithmeticNs1672 d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.ConvexMeasureReductionNs2 y → CoreArithmeticNs2784 S Z a y e p m →
    IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.val_fld_3292 ∧
        2 * H < S.val_fld_3292 → F.MatrixLinearNs106 s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := mass_2 n S.κ (fun j => a (α, j)) - mass_2 n S.κ (fun j => a (γ, j)) + S.cardDef_28 k
        (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.matrixLinearDef_434 S / S.η + 2 * (k + 1) * T
    CoreArithmeticNs2784 S (convexMeasureDef_582 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.IsAbsExistsPred8 s) (δ / k + √(2 * μ /
        k))
        (p - π') m' ∧
      ∀ m'', ComplexAnalyticStruct8 S Z (p - π') m'' → m' + m'' < S.IsDisjointAbsPrimeEventuallyPred.card →
        k * coreArithmeticDef_1642 S a 0 ^ 2 - μ - δ * coreArithmeticDef_1642 S a 0 ≤ norm_integral_eq_of_measurable_lem (F.IsAbsExistsPred8 s).matrix_linear_eq_lem_3254 * coreArithmeticDef_1642 S a 0 ∧
            norm_integral_eq_of_measurable_lem (F.IsAbsExistsPred8 s).matrix_linear_eq_lem_3254 ≤ k * coreArithmeticDef_1642 S a 0 + δ

private theorem witt_prop_of_prime_lem_10 (P : Nat.Primes) (n : ℕ) {b : ℤ}
    (h : ¬ ((P : ℕ) : ℤ) ∣ b) : IsUnit (b : ZMod ((P : ℕ) ^ n)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.mp P.2).coprime_iff_not_dvd.2 h).pow_left

private theorem core_arithmetic_prop_of_prime_lem_18 {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → convexMeasureDef_228} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
    (F : MatrixLinearNs2816 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) {P : Nat.Primes} (hP : P ∈ S.IsDisjointAbsPrimeEventuallyPred) (hn : 0 < n) (hαγ : α ≠ γ)
    (hk : 0 < k) (h_le_hyp_2840 : 2 * k + 8 ≤ S.val_fld_3292)
    (hint : IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)))
    (h_step_hyp_26864 : ∀ (g : SchemesCurvesNs400) E, ConvexMeasureNs634 ((P : ℕ) ^ n) (convexMeasureDef_894 g Z) E p →
      dist (A.primeDef_126 P (g • y)) (S.IsAbsExistsPred204 P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective fun v => (N v : ZMod P))
    (h_step_hyp_26672 : dist (A.primeDef_126 P (F.IsAbsExistsPred8 s)) (primeDef_4 (K := AlgebraicClosure (ZMod P)) P
      (fun v => zmodZmodDef_250 (N v : ZMod P)) (fun v => A.primeDef_126 P (F.convexMeasureDef_222.z v))
        (zmodZmodDef_250 ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (hE : ConvexMeasureNs634 ((P : ℕ) ^ n) Z E (p - π')) :
    let artinGaloisDef_162 := Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := norm_integral_eq_of_measurable_lem (S.IsAbsExistsPred204 P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := mass_2 n S.κ (fun j => a (α, j)) - mass_2 n S.κ (fun j => a (γ, j)) +
      S.cardDef_28 k (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ tensorLiouvilleDef_126 (A.primeDef_126 P (F.IsAbsExistsPred8 s)) (S.IsAbsExistsPred204 P artinGaloisDef_162 a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.primeDef_126 P (F.IsAbsExistsPred8 s)) (S.IsAbsExistsPred204 P artinGaloisDef_162 a) ≤ δ / k + √(2 * μ / k) ∧
      norm_integral_eq_of_measurable_lem (A.primeDef_126 P (F.IsAbsExistsPred8 s)) ≤ k * r + δ := by
  refine zmod_ne_zero_lem_118 (P : ℕ) (A.res P) n (S.IsAbsExistsPred204 P) S.κ S.κ₁ S.lam α γ a k _ e _ E N s.1 s.2
    _ _ (S.prop_fld_56 P hP) (S.polynomialRingsDef_430 P hP α γ a k hαγ hint h_le_hyp_2840) hn hαγ hk hE.1 hinj hnd
    (fun v => ?_) h_step_hyp_26672
  have h_eq_hyp_2670 := zmod_eq_lem_732 _ Z E (p - π') α γ 1 (N v) hE hαγ
      (by rw [Int.cast_one]; exact isUnit_one)
  have h_cont_hyp_126 := convex_measure_eq_lem_6560 _ _ _ _ _ π' h_eq_hyp_2670 (convex_measure_eq_lem_7264 _ _ _ (F.artin_galois_prop_lem_2318 v))
  rw [sub_add_cancel] at h_cont_hyp_126
  simpa only [Int.cast_one, one_mul, F.prop_fld_1264] using h_step_hyp_26864 (F.translation v) _ h_cont_hyp_126

theorem core_arithmetic_eq_lem_18128 : IsCoreArithmeticNePred22 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ h_step_hyp_52250 _ hrep hint hk matrix_linear_eq_lem_7668 hadm hT
    δ μ m'
  obtain ⟨h_le_hyp_2840, h_le_hyp_338⟩ := matrix_linear_eq_lem_7668
  obtain ⟨B, hB, h_step_hyp_58940⟩ := card_le_lem_216 S _ _ _ _
    (core_arithmetic_eq_lem_12526 S Z _ y e p m hrep (convex_measure_eq_lem_6620 S a).1 h_step_hyp_52250)
    (combinatorics_graph_eq_lem_1558 F S s T hadm h_le_hyp_338 hT)
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP h_le_hyp_15198 E' h_exp_le_hyp_114 => ?_⟩, fun m'' sumDef_588 hcard => ?_⟩
  · obtain ⟨h_step_hyp_26864, hnd, hinj, -, h_step_hyp_26672⟩ := h_step_hyp_58940 P hP h_le_hyp_15198
    obtain ⟨E, hE, rfl⟩ :=
      convex_measure_eq_lem_7310 _ Z E' (p - π') α γ s.2 s.1 hαγ (witt_prop_of_prime_lem_10 P n
          hnd) h_exp_le_hyp_114
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320]
    exact (core_arithmetic_prop_of_prime_lem_18 F S s a e p hP hn hαγ hk h_le_hyp_2840 hint h_step_hyp_26864 hnd hinj h_step_hyp_26672 E hE).2.1
  · obtain ⟨P, hP, ⟨h_step_hyp_26864, hnd, hinj, -, h_step_hyp_26672⟩, E, hE⟩ :=
      card_lt_lem_40 S _ _ (card_le_lem_216 S _ _ _ _ ⟨B, hB', h_step_hyp_58940⟩ sumDef_588) hcard
    obtain ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, -, mvpoly_poly_ideal_exists_lem_42⟩ :=
      core_arithmetic_prop_of_prime_lem_18 F S s a e p hP hn hαγ hk h_le_hyp_2840 hint h_step_hyp_26864 hnd hinj h_step_hyp_26672 E hE
    have h_step_hyp_53932 := (zmod_eq_lem_732 _ Z E (p - π') α γ s.2 s.1 hE hαγ
      (witt_prop_of_prime_lem_10 P n hnd)).1
    generalize Function.update E α (fun ω => (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω +
      (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω) = artinGaloisDef_162 at polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_53932
    rw [(convex_measure_eq_lem_3894 S P E a a hP hE.1).2.1] at polynomial_rings_le_of_mvpoly_poly_lem_152 mvpoly_poly_ideal_exists_lem_42
    refine ⟨polynomial_rings_le_of_mvpoly_poly_lem_152.trans ?_, (FilteredRingGrading.matrix_linear_le_lem_668 (L := A.M.Sub Unit) A.mass _).trans
      ((MatrixLinearNs110.convex_measure_eq_lem_3584 P _).symm.trans_le mvpoly_poly_ideal_exists_lem_42)⟩
    rw [← (convex_measure_eq_lem_3894 S P artinGaloisDef_162 a a hP h_step_hyp_53932).2.1, ← MatrixLinearNs110.convex_measure_eq_lem_3584 P, MatrixLinearNs370.Lift.core_arithmetic_eq_zero_lem_838]
    have hip := FilteredRingGrading.convex_measure_eq_lem_3122 (L := (A.res P).M.Sub Unit) (A.res P).mass
      (A.primeDef_126 P (F.IsAbsExistsPred8 s)) (S.IsAbsExistsPred204 P artinGaloisDef_162 a)
    rw [(S.prop_fld_56 P hP).mean _ a h_step_hyp_53932, mul_zero, sub_zero] at hip
    rw [← hip]
    exact (le_abs_self _).trans ((abs_le_lem_606 _ _).trans
      (mul_le_mul_of_nonneg_left
        (FilteredRingGrading.matrix_linear_le_lem_668 (L := (A.res P).M.Sub Unit) (A.res P).mass _) (convex_measure_eq_zero_lem_728 _)))

end ExplicitBounds.CoreArithmeticNs2066
