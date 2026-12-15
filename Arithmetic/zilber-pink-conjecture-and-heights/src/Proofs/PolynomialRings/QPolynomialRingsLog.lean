import Proofs.MatrixLinear.QMatrixLinearEqPart3
import Proofs.MatrixLinear.CombinatoricsGraphNs948MvpolyPoly1138
import Proofs.PolynomialRings.PolynomialRingsNs1568MvpolyPolyIdeal
set_option autoImplicit false
noncomputable section

namespace PureShimura.MatrixLinearNs1772.Q
open Matrix Complex PureShimura.Z.ConvexMeasureSitesNs
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred CombinatoricsGraphNs12 CombinatoricsGraphNs186 CoreArithmeticNs86 Le CoreArithmeticNs6 CoreArithmeticNs40 PolynomialRingsNs988 ComplexAnalyticNs64 deriv_eq_zero_lem)
open CoreArithmeticNs3740 (ArtinGaloisNs72)
open W.LinearRecurrenceNs124 (exp_norm_le_lem_38)
open PolynomialRingsNs606 (MatrixLinearNs898 IsLogExistsPred14)
variable {D₀ D : PolynomialRingsNs280} {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ}

variable (S : WittSubspaceNs1120) (R : ∀ D : PolynomialRingsNs280, ℕ → (IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ) → MvPolynomial (Fin (deriv_eq_zero_lem D + 1)) ℂ → Prop)
theorem polynomial_rings_prop_of_log_card_lem (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (hasDerivDef_8 : CardCoeffStruct2) (cr : ArtinGaloisNs72 D₀) (al : WittSubspaceNs1056 (S.C D₀)) (h : ∀ n, ∃ (c : ℕ) (r : PolynomialRingsNs280 → ℕ → ℕ)
    (z : ∀ D M, IsPolynomialRingsEqPred490 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → 3 ≤ X →
    (∃ w, CoreArithmeticNs40 D 3 w (z D 3) ((X + 2) ^ c) ∧ PolynomialRingsNs988 D 3 w ((S.C D).θ 3) (z D 3) ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X →
      ∃ s 𝔇, ComplexAnalyticNs64 D (z D 3) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ R D w s 𝔇) ∧
    ∀ D' ι' M', IsPolynomialRingsNeZeroPred D' → IsMatrixPrimeNormExistsPred4 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
      ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, IsMatrixPrimeNormExistsPred4 D' D α N X → (∀ i k, (α i k).den ∣ N) →
        ∃ j, D'.ComplexAnalyticNs154 j ∧ CoreArithmeticNs6 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D 3 (coreArithmeticDef_224 α y)) (z D' M')) (n : ℕ) :
    ∃ c : ℕ, ∀ D ι (X : ℕ), IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X →
      ∃ (r w : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), CoreArithmeticNs40 D 3 w z ((X + 2) ^ c) ∧ PolynomialRingsNs988 D 3 w ((S.C D).θ 3) z ∧
        (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, ComplexAnalyticNs64 D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ R D w s 𝔇) ∧
        ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, IsMatrixPrimeNormExistsPred4 D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
          PolynomialRingsNs1260 ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c) := by
  obtain ⟨c, r, z, h⟩ := h (n + D₀.n)
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ := cr
  obtain ⟨c₀, -⟩ := matrix_linear_le_lem_368 D₀
  have matrix_linear_eq_lem_4104 := det_le_lem_26 (D := D₀)
  obtain ⟨w₀, e0, z0, -⟩ := (h D₀ 1 _ s0 (by omega) matrix_linear_eq_lem_4104 (by omega)).1
  obtain ⟨ρ, d₀, k, B₀, IsCoreArithmeticExistsPred468, d0, linear_recurrence_eq_lem_476, t0, -⟩ := hasDerivDef_8 D₀ _ _ _ _ _ al e0 z0
  obtain ⟨b, hb⟩ := exists_nat_ge B₀
  generalize (matrix_linear_mem_lem_2370 D₀.L ℤ).det.natAbs = a at matrix_linear_eq_lem_4104 e0
  have tensorPower : ∀ (X : ℕ) (L : ℝ), 0 ≤ L → ((k + w₀ + b : ℕ) + 1) * ((X + (a + 3) : ℕ) + L + 2) ^ c ≤
      (X + L + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X L l =>
    le_of_eq_of_le (by push_cast; ring) (matrix_linear_le_lem_1514 (le_add_of_nonneg_left (by positivity)) (a + 3) _ c)
  have suppCoeffSumDef_2 : ∀ X : ℕ, (k + w₀ + b + 1) * (X + (a + 3) + 2) ^ c ≤ (X + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X => by
    have := tensorPower X 0 le_rfl
    rw [add_zero, add_zero] at this
    exact_mod_cast this
  refine ⟨k + w₀ + b + (a + 3 + 1) * c, fun D ι X s l complexAnalyticDef_134 => ?_⟩
  obtain ⟨⟨w, e1, matrix_linear_mem_lem_1776, ch⟩, h3⟩ := h D ι (X + (a + 3)) s (by omega) (det_lt_lem_14 complexAnalyticDef_134 (by omega) (by omega)) (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D₀ 1 3 s0 (det_lt_lem_14 matrix_linear_eq_lem_4104 (by omega) (by omega)) three_pos dvd_rfl (by omega)
  refine ⟨_, w, _, core_arithmetic_le_lem_3348 e1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (suppCoeffSumDef_2 X)), matrix_linear_mem_lem_1776, fun Ξ q => ?_, w₁ * k, w₂ * w₀,
    le_trans (by nlinarith [Nat.zero_le (w₁ * (w₀ + b + 1)), Nat.zero_le (w₂ * (k + b + 1))])
      ((Nat.mul_le_mul_left _ lw).trans (suppCoeffSumDef_2 X)), fun N α h_step_hyp_29682 dα MatrixLinearNs996 => ?_⟩
  · have convexMeasureDef_642 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (ch Ξ q).imp fun _ => .imp fun _ a => ⟨exp_le_lem_670 a.1 ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (tensorPower X _ convexMeasureDef_642)), a.2⟩
  obtain ⟨d, d1, -, h3⟩ := h3 N MatrixLinearNs996
  obtain ⟨j, hj, t1, t2⟩ := h3 α (det_lt_lem_14 h_step_hyp_29682 le_rfl (by omega)) dα
  have convexMeasureDef_642 := Real.log_natCast_nonneg N
  refine ⟨⟨h_step_hyp_29682.2.2.1, h_step_hyp_29682.2.2.2.1⟩, mul_pos p1 linear_recurrence_eq_lem_476, mul_pos p2 z0.1, by positivity,
    fun x => d₀ ^ w₂ * (ρ ^ w₂ * (d * j x ^ w₁)) ^ k, (CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 c₀).2 (((((((CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 c₀).1 hj).pow w₁).const_mul
      d).const_mul _).pow k).const_mul _), fun x q => mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d0.ne'))
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ IsCoreArithmeticExistsPred468) (mul_ne_zero d1 (pow_ne_zero _ fun e => ?_)))),
    fun i => artin_galois_eq_lem_3634 (matrix_linear_eq_lem_598 (t1 i) t0 linear_recurrence_eq_lem_476 z0.1) (le_trans ?_ (tensorPower X _ convexMeasureDef_642)) fun x _ => ?_⟩
  · obtain ⟨i, n⟩ := Function.ne_iff.1 (core_arithmetic_eq_lem_22044 e0 q)
    have := (polynomial_rings_prop_lem_1936 (t2 i) q).2 (.refl ℂ)
    rw [e, zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin (r D 3) → ℂ) = 0 from rfl, norm_zero, zero_pow p1.ne', mul_zero] at this
    exact mul_ne_zero d1 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
  · have : (w₂ : ℝ) ≤ ((X + (a + 3) : ℕ) + Real.log N + 2) ^ c := le_trans (by exact_mod_cast le_add_self.trans lw)
      (pow_le_pow_left₀ (a := ((X + (a + 3) : ℕ) : ℝ) + 2) (by positivity) (by linarith) c)
    generalize (((X + (a + 3) : ℕ) : ℝ) + Real.log N + 2) ^ c = T at this
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb w₂.cast_nonneg, mul_le_mul_of_nonneg_right this b.cast_nonneg,
      mul_nonneg (by positivity : (0 : ℝ) ≤ w₀ + 1) (w₂.cast_nonneg.trans this)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem polynomial_rings_exists_lem_642 (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (hasDerivDef_8 : CardCoeffStruct2) (h : PolynomialRingsNs1568.IsLogCardExistsPred10 S) : CombinatoricsGraphNs948.CoreArithmeticNs1250 S := fun D₀ cr al n =>
  (polynomial_rings_prop_of_log_card_lem S (fun D w s 𝔇 => ∃ β h, CombinatoricsGraphNs948.ArtinGaloisNs2734 D 3 w s 𝔇 β h) matrix_linear_le_lem_368 hasDerivDef_8 cr al (fun n => (h D₀ cr n).imp fun _ => .imp fun _ => .imp
    fun _ h D ι X a b c d => (h D ι X 3 a b c three_pos dvd_rfl d).imp_left (.imp fun _ e => ⟨e.1, e.2.1, fun Ξ q =>
      let ⟨s, 𝔇, β, g, u, v⟩ := e.2.2 Ξ q; ⟨s, 𝔇, u, β, g, v⟩⟩)) n).imp fun _ h D ι X a b c =>
    let ⟨r, w, z, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := h D ι X a b c
    ⟨r, w, z, e1, e2, fun Ξ q => let ⟨s, 𝔇, u, β, g, v⟩ := matrix_linear_eq_lem_9940 Ξ q; ⟨s, 𝔇, β, g, u, v⟩, matrix_linear_eq_lem_662⟩

theorem polynomial_rings_eq_lem_6228 (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : IsCoreArithmeticEqPred398 S := fun _ hasDerivDef_8 pl h => by
  have core_arithmetic_eq_lem_15206 : CoreArithmeticNs1250 S := fun D₀ cr al n => (polynomial_rings_prop_of_log_card_lem S (fun _ _ _ _ => True) matrix_linear_le_lem_368 hasDerivDef_8 cr al (fun n => (h D₀ cr n).imp fun _ => .imp
    fun _ => .imp fun _ h D ι X a b c d => let ⟨⟨w, e1, e2⟩, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := h D ι X 3 a b c three_pos dvd_rfl d
      ⟨⟨w, e1, e2, fun Ξ q => (matrix_linear_eq_lem_9940 Ξ q).imp fun _ => .imp fun _ u => ⟨u, trivial⟩⟩, matrix_linear_eq_lem_662⟩) n).imp fun _ h D ι X a b c =>
    let ⟨r, w, z, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := h D ι X a b c
    ⟨r, w, z, e1, e2, fun Ξ q => (matrix_linear_eq_lem_9940 Ξ q).imp fun _ => .imp fun _ u => u.1, matrix_linear_eq_lem_662⟩
  refine ⟨core_arithmetic_eq_lem_15206, fun D cr => ?_⟩
  by_cases al : WittSubspaceNs1056 (S.C D)
  swap
  · exact ⟨0, fun y q η _ _ _ p => (al ⟨y, q, η, p⟩).elim⟩
  obtain ⟨c, h⟩ := core_arithmetic_eq_lem_15206 D cr al D.n
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ := cr
  obtain ⟨r, w, z, e0, z0, -, w₁, w₂, -, h⟩ := h D 1 _ s0 le_rfl det_le_lem_26
  obtain ⟨ρ, d, k, B₀, IsCoreArithmeticExistsPred468, d0, linear_recurrence_eq_lem_476, -, t0⟩ := hasDerivDef_8 D _ _ _ _ _ al e0 z0
  obtain ⟨b, hb⟩ := exists_nat_ge B₀
  refine ⟨b + k + k * w₂ + ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3 + 1) * (c + 1), fun y q η α N val_fld_3528 p hm deriv_norm_integral_le_lem_2 => ?_⟩
  have dα := core_arithmetic_dvd_lem_56 deriv_norm_integral_le_lem_2.1 (matrix_eq_lem_202.1 deriv_norm_integral_le_lem_2).2.2.1
  have m := hm.2 y q
  obtain ⟨-, s, s0, hs⟩ := (pl _ _ _ _ _ _ _ _ _ _ (h N α (det_prop_lem_4 (ideal_prop_lem_46 hm deriv_norm_integral_le_lem_2.2.1) deriv_norm_integral_le_lem_2.1 dα) dα deriv_norm_integral_le_lem_2.1)).1 y q η val_fld_3528 (core_arithmetic_eq_lem_22044 e0 m) p
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq ((s / ρ) ^ k * d) z0.1
  have convexMeasureDef_642 := Real.log_natCast_nonneg N
  refine ⟨(polynomial_rings_eq_lem_3516 _).model.ne _ m, t, ne_zero_pow z0.1.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ (div_ne_zero s0 IsCoreArithmeticExistsPred468))
    (Nat.cast_ne_zero.2 d0.ne'))), fun i => polynomial_rings_prop_of_mvpoly_poly_lem_1076 z0.1 (by positivity) ?_⟩
  rw [mul_pow, e, mul_assoc]
  refine W.MatrixLinearNs852.mono (exp_ne_zero_lem_2 (polynomial_rings_prop_lem_1936 (t0 i) m) fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ IsCoreArithmeticExistsPred468]; exact hs i) (le_trans ?_ (matrix_linear_le_lem_1514 (by linarith) _ _ _))
  generalize (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3 = a
  have a0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have u1 : 1 ≤ η + Real.log N + 2 + a := by linarith
  have core_arithmetic_eq_lem_20322 := (pow_le_pow_left₀ (by positivity) (show a + Real.log N + 2 ≤ η + Real.log N + 2 + a by linarith) c).trans
    (pow_le_pow_right₀ u1 c.le_succ)
  have wittMvpolyPolyDef_84 := le_self_pow₀ u1 c.succ_ne_zero
  generalize (η + Real.log N + 2 + a) ^ (c + 1) = T at core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 ⊢
  push_cast
  linarith [mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_20322 k.cast_nonneg, le_mul_of_one_le_right b.cast_nonneg (u1.trans wittMvpolyPolyDef_84),
    mul_le_mul_of_nonneg_left (show η ≤ T by linarith) (by positivity : (0 : ℝ) ≤ k * w₂)]

end PureShimura.MatrixLinearNs1772.Q
