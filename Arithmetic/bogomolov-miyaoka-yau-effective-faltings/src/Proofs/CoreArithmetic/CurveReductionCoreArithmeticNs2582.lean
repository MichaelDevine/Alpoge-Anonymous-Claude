module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart4

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial WittSubspaceCarryNs
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittSubspaceCarryNs p k) A] [CharP K p]

namespace CoreArithmeticNs3300
variable (M : CoreArithmeticNs3300 p k K A) (E : α → A) (P : CoreArithmeticNs226 k K)

omit [CharP K p] in
def CoreArithmeticNs2582 (u : A) : Prop :=
  M.red u ≠ 0 ∧ ∀ φ : M.Lift, M.LinearRecurrenceNs E P φ → P.1 (φ.IsAbsPropPred u / M.red u ^ p) ≤ WithZero.exp (p : ℤ)

variable {M E P} {u v : A}

private theorem core_arithmetic_eq_zero_lem_574 (φ : M.Lift) : φ.IsAbsPropPred 1 = 0 := by
  have h := φ.core_arithmetic_eq_lem_7814 1 1
  rw [mul_one, map_one, one_pow, one_mul] at h
  linear_combination -h

private theorem core_arithmetic_eq_lem_5384 (φ : M.Lift) (hu : M.red u ≠ 0) (core_arithmetic_eq_lem_15176 : M.red v ≠ 0) :
    φ.IsAbsPropPred (u * v) / M.red (u * v) ^ p = φ.IsAbsPropPred u / M.red u ^ p + φ.IsAbsPropPred v / M.red v ^ p := by
  rw [φ.core_arithmetic_eq_lem_7814, map_mul, mul_pow]
  field_simp
  ring

theorem core_arithmetic_eq_lem_11174 : M.CoreArithmeticNs2582 E P 1 := by
  refine ⟨by simp, fun φ _ => ?_⟩
  simp [core_arithmetic_eq_zero_lem_574]

theorem CoreArithmeticNs2582.mul (hu : M.CoreArithmeticNs2582 E P u) (core_arithmetic_eq_lem_15176 : M.CoreArithmeticNs2582 E P v) : M.CoreArithmeticNs2582 E P (u * v) := by
  refine ⟨by rw [map_mul]; exact mul_ne_zero hu.1 core_arithmetic_eq_lem_15176.1, fun φ hφ => ?_⟩
  rw [core_arithmetic_eq_lem_5384 φ hu.1 core_arithmetic_eq_lem_15176.1]
  exact (Valuation.map_add _ _ _).trans (max_le (hu.2 φ hφ) (core_arithmetic_eq_lem_15176.2 φ hφ))

theorem CoreArithmeticNs2582.pow (hu : M.CoreArithmeticNs2582 E P u) (n : ℕ) : M.CoreArithmeticNs2582 E P (u ^ n) := by
  induction n with
  | zero => simpa using core_arithmetic_eq_lem_11174
  | succ n ih => rw [pow_succ]; exact ih.mul hu

theorem prod_mem_lem_302 {ι : Type} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, M.CoreArithmeticNs2582 E P (f i)) :
    M.CoreArithmeticNs2582 E P (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ ha hb => ha.mul hb) core_arithmetic_eq_lem_11174 h

theorem CoreArithmeticNs2582.polynomial_rings_eq_lem_18 (core_arithmetic_eq_lem_15176 : M.CoreArithmeticNs2582 E P v) (h : M.CoreArithmeticNs2582 E P (u * v)) : M.CoreArithmeticNs2582 E P u := by
  have hu : M.red u ≠ 0 := fun h0 => h.1 (by rw [map_mul, h0, zero_mul])
  refine ⟨hu, fun φ hφ => ?_⟩
  have he := core_arithmetic_eq_lem_5384 φ hu core_arithmetic_eq_lem_15176.1
  rw [← sub_eq_iff_eq_add.2 he]
  exact (Valuation.map_sub _ _ _).trans (max_le (h.2 φ hφ) (core_arithmetic_eq_lem_15176.2 φ hφ))

omit [CharP K p] in
theorem core_arithmetic_prop_lem_1738 (hu : u ∈ M.artinGaloisDef_962 E P) (h0 : M.red u ≠ 0) (h1 : P.nat_deg_exists_lem (M.red u) ≤ 1) :
    M.CoreArithmeticNs2582 E P u := by
  refine ⟨h0, fun φ hφ => ?_⟩
  have hle := ((artin_galois_le_lem_1960.1 hu) φ hφ).2
  rw [map_div₀, map_pow, CoreArithmeticNs226.sum_eq_zero_lem_206 P h0, div_le_iff₀ (pow_pos (zero_lt_iff.2 WithZero.exp_ne_zero) _),
    ← WithZero.exp_nsmul, ← WithZero.exp_add]
  refine hle.trans ?_
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  simp only [nsmul_eq_mul]
  have hp : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  nlinarith

theorem core_arithmetic_prop_lem_2056 {D N Z : A} {e : ℕ} (h : u * D = N * Z ^ e) (hD : D ∈ M.artinGaloisDef_962 E P)
    (hD1 : P.1 (M.red D) = 1) (hN : N ∈ M.artinGaloisDef_962 E P) (hN1 : P.1 (M.red N) = 1)
    (IsConvexMeasureExistsPred82 : Z ∈ M.artinGaloisDef_962 E P) (h_diff_hyp : M.red Z ≠ 0) (val_fld_588 : P.nat_deg_exists_lem (M.red Z) ≤ 1) : M.CoreArithmeticNs2582 E P u := by
  have unit {w : A} (hw : w ∈ M.artinGaloisDef_962 E P) (hw1 : P.1 (M.red w) = 1) : M.CoreArithmeticNs2582 E P w :=
    core_arithmetic_prop_lem_1738 hw (fun h => by simp [h] at hw1) (by simp [CoreArithmeticNs226.nat_deg_exists_lem, hw1])
  refine (unit hD hD1).polynomial_rings_eq_lem_18 ?_
  rw [h]
  exact (unit hN hN1).mul ((core_arithmetic_prop_lem_1738 IsConvexMeasureExistsPred82 h_diff_hyp val_fld_588).pow e)

omit [Fact p.Prime] [CharP K p] in
private theorem val_le_of_mvpoly_poly_lem_2 {t : K} (ht : P.1 t ≤ 1) (f : k[X]) : P.1 (aeval t f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    have ha : P.1 (algebraMap k K a) ≤ 1 := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · rw [P.2.2 a ha]
    exact mul_le_one' ha (pow_le_one' ht n)

theorem core_arithmetic_prop_lem_146 {w : A} (huw : u * w = 1) (hw : w ∈ M.artinGaloisDef_962 E P) (hw1 : P.1 (M.red w) < 1)
    (diff_on_diff_exists_lem_8 : M.CoreArithmeticNs2582 E P w) {π : (WittSubspaceCarryNs p k)[X]} (hπ : π.Monic) : M.CoreArithmeticNs2582 E P (aeval u π) := by
  let : Invertible u := ⟨w, by rw [mul_comm, huw], huw⟩
  have h_step_hyp_32032 : aeval u π * w ^ π.natDegree = aeval w π.reverse := by
    have h := eval₂_reverse_mul_pow (algebraMap (WittSubspaceCarryNs p k) A) u π
    rw [← aeval_def, ← aeval_def, show (⅟u : A) = w from rfl] at h
    rw [← h, mul_assoc, ← mul_pow, huw, one_pow, mul_one]
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := π.reverse)
  rw [coeff_zero_reverse, hπ.leadingCoeff, sub_eq_iff_eq_add] at hq
  have hR : aeval w π.reverse = 1 + w * aeval w q := by
    rw [hq, map_add, map_mul, aeval_X, map_one, map_one, add_comm]
  have hmem : aeval w π.reverse ∈ M.artinGaloisDef_962 E P :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hw) (aeval_mem_adjoin_singleton _ _)
  have hv1 : P.1 (M.red (aeval w π.reverse)) = 1 := by
    rw [hR, map_add, map_one, map_mul]
    refine Valuation.map_one_add_of_lt _ ?_
    rw [map_mul, core_arithmetic_eq_lem_9278]
    calc P.1 (M.red w) * P.1 (aeval (M.red w) (q.map wittSubspaceDef_76)) ≤ P.1 (M.red w) * 1 :=
          mul_le_mul_right (val_le_of_mvpoly_poly_lem_2 hw1.le _) _
      _ < 1 := by rwa [mul_one]
  have h_step_hyp_37910 : M.CoreArithmeticNs2582 E P (aeval w π.reverse) :=
    core_arithmetic_prop_lem_1738 hmem (fun h => by simp [h] at hv1) (by simp [CoreArithmeticNs226.nat_deg_exists_lem, hv1])
  exact (diff_on_diff_exists_lem_8.pow _).polynomial_rings_eq_lem_18 (h_step_hyp_32032 ▸ h_step_hyp_37910)

theorem CoreArithmeticNs2582.core_arithmetic_prop_lem_50 [IsAlgClosed k] [CoreArithmeticNs2252 k K] (hx : IsDerivCoeffExistsPred2 k M.ArtinGaloisStruct12) (hu : M.CoreArithmeticNs2582 E P u)
    (h_step_hyp_30152 : ((P.nat_deg_exists_lem (M.red u) : ℤ) : k) ≠ 0) (hex : ∃ φ : M.Lift, M.LinearRecurrenceNs E P φ) {ψ : M.Lift}
    (hψ : ψ.IsAbsPropPred u = 0) : M.LinearRecurrenceNs E P ψ := by
  obtain ⟨φ, hφ⟩ := hex
  have hd := artin_galois_eq_lem_382 hx P h_step_hyp_30152
  have abs_sum_le_lem_246 : P.1 (M.red u) ≠ 0 := by simpa using hu.1
  refine hφ.core_arithmetic_prop_lem_2812 hx (u := u) (fun h => ?_) ?_ hψ
  · rw [h, map_zero, eq_comm, mul_eq_zero] at hd
    exact hd.elim abs_sum_le_lem_246 WithZero.exp_ne_zero
  · have hl := hu.2 φ hφ
    rw [map_div₀, map_pow, div_le_iff₀ (pow_pos (zero_lt_iff.2 abs_sum_le_lem_246) _)] at hl
    refine hl.trans (le_of_eq ?_)
    rw [hd, mul_pow, mul_comm (WithZero.exp (p : ℤ)), mul_assoc, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 2
    simp only [nsmul_eq_mul]
    ring

end CoreArithmeticNs3300
end Arithmetic2.CurveReduction
