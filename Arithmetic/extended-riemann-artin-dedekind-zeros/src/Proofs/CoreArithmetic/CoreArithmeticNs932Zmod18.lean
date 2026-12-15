module
public import Proofs.ConvexMeasure.AnalyticZeroFreeMono
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureMemPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs932

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

def zmodDef_18 (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hN : N = a * b) : ZMod N ≃ ZMod a × ZMod b where
  toFun x := ((x.val : ZMod a), ((x.val / a : ℕ) : ZMod b))
  invFun y := ((y.1.val + a * y.2.val : ℕ) : ZMod N)
  left_inv x := by
    have hx : x.val < a * b := by rw [← hN]; exact ZMod.val_lt x
    have hq : x.val / a < b := Nat.div_lt_of_lt_mul hx
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hq]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv y := by
    have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
    have h1 : y.1.val < a := ZMod.val_lt y.1
    have h2 : y.2.val < b := ZMod.val_lt y.2
    have hlt : y.1.val + a * y.2.val < N := by
      rw [hN]
      have : a * (y.2.val + 1) ≤ a * b := Nat.mul_le_mul_left a h2
      nlinarith
    simp only [ZMod.val_cast_of_lt hlt]
    ext
    · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt h1, zero_add, ZMod.natCast_zmod_val]

theorem zmod_eq_lem_1010 (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hN : N = a * b) (x : ZMod N) :
    (zmodDef_18 a b N hN x).1 = (x.val : ZMod a) :=
  rfl

theorem zmod_eq_of_prime_lem_70 {q : ℕ} [NeZero q] {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) (P : Nat.Primes) {m n : ℕ}
    (hmn : m ≤ n) {τ : ℝ} {E : towerBound → ZMod ((P : ℕ) ^ m)} (hE : ConvexMeasureNs634 τ E (core_arithmetic_iff_lem_206 X)) :
    ∃ E' : towerBound → ZMod ((P : ℕ) ^ n), ConvexMeasureNs634 (2 * τ + 3 * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E' (core_arithmetic_iff_lem_206 X) ∧
      ∀ ω, zmodZmodDef (P : ℕ) m (E' ω) = E ω := by
  classical
  have hN : (P : ℕ) ^ n = (P : ℕ) ^ m * (P : ℕ) ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  let e := zmodDef_18 ((P : ℕ) ^ m) ((P : ℕ) ^ (n - m)) ((P : ℕ) ^ n) hN
  obtain ⟨H, hH⟩ := prime_exists_lem_16 (m := (P : ℕ) ^ n) hX
  let R : towerBound → ZMod ((P : ℕ) ^ m) := fun ω => (e (H ω)).1
  let U : towerBound → ZMod ((P : ℕ) ^ (n - m)) := fun ω => (e (H ω)).2
  have h_step_hyp_53542 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 R U) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hH.1 e
  obtain ⟨hR, hU, h_step_hyp_53310⟩ := convex_measure_iff_lem_102.1 h_step_hyp_53542
  have h_step_hyp_61510 : ∀ ω, R ω = zmodZmodDef (P : ℕ) m (H ω) := fun ω => zmod_eq_lem_1010 _ _ _ hN (H ω)
  have h_step_hyp_45378 : ConvexMeasureNs634 ((((P : ℕ) ^ n : ℕ) : ℝ) / q) R (core_arithmetic_iff_lem_206 X) := by
    refine ⟨hR, le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 (B := fun ω => H ω ≠ matrixLinearDef_666 ((P : ℕ) ^ n) (core_arithmetic_iff_lem_206 X) ω)
      fun ω h hc => h ?_) hH.2⟩
    rw [h_step_hyp_61510, hc]
    exact zmod_eq_of_prime_lem_82 hmn (core_arithmetic_iff_lem_206 X ω)
  have h_le_hyp_1800 := ConvexMeasureNs634.convex_measure_eq_zero_lem_774 hE h_step_hyp_45378
  have h_step_hyp_17650 : ∀ A : Set (ZMod ((P : ℕ) ^ m) × ZMod ((P : ℕ) ^ (n - m))),
      card_abs_prod_le_lem (fun ω => (E ω, U ω) ∈ A) ≤
        (𝔼 c : ZMod ((P : ℕ) ^ (n - m)), card_abs_prod_le_lem fun ω => (E ω, c) ∈ A) + card_abs_prod_le_lem (fun ω => E ω ≠ R ω) := by
    intro A
    have h1 : card_abs_prod_le_lem (fun ω => (E ω, U ω) ∈ A) ≤ card_abs_prod_le_lem (fun ω => (R ω, U ω) ∈ A) + card_abs_prod_le_lem (fun ω => E ω ≠ R ω) :=
      ConvexMeasureNs72.convex_measure_le_lem_1206 fun ω hB hC => by
        rw [not_not] at hC
        rw [hC]
        exact hB
    have h2 : card_abs_prod_le_lem (fun ω => (R ω, U ω) ∈ A) = 𝔼 c : ZMod ((P : ℕ) ^ (n - m)), card_abs_prod_le_lem fun ω => (R ω, c) ∈ A :=
      ConvexMeasureNs72.convex_measure_eq_lem_6512 hU h_step_hyp_53310.symm (fun r u => (r, u) ∈ A)
    have h3 : ∀ c : ZMod ((P : ℕ) ^ (n - m)), card_abs_prod_le_lem (fun ω => (R ω, c) ∈ A) = card_abs_prod_le_lem (fun ω => (E ω, c) ∈ A) :=
      fun c => (ConvexMeasureNs72.convex_measure_eq_lem_3454 hR (fun r => (r, c) ∈ A)).trans
        (ConvexMeasureNs72.convex_measure_eq_lem_3454 hE.1 (fun r => (r, c) ∈ A)).symm
    rw [h2] at h1
    simp only [h3] at h1
    exact h1
  obtain ⟨D, hD, hDE, h_step_hyp_40914⟩ := ConvexMeasureNs72.convex_measure_ne_lem_80 (Γ := ZMod ((P : ℕ) ^ (n - m))) hE.1.1 hU.1 h_step_hyp_17650
  refine ⟨fun ω => e.symm (E ω, D ω), ⟨?_, ?_⟩, fun ω => ?_⟩
  · exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (convex_measure_iff_lem_102.2 ⟨hE.1, hD, hDE.symm⟩) e.symm
  · have linear_recurrence_eq_lem_486 : card_abs_prod_le_lem (fun ω => e.symm (E ω, D ω) ≠ matrixLinearDef_666 ((P : ℕ) ^ n) (core_arithmetic_iff_lem_206 X) ω) ≤
        card_abs_prod_le_lem (fun ω => E ω ≠ R ω ∨ D ω ≠ U ω) + card_abs_prod_le_lem (fun ω => H ω ≠ matrixLinearDef_666 ((P : ℕ) ^ n) (core_arithmetic_iff_lem_206 X) ω) :=
      ConvexMeasureNs72.convex_measure_le_lem_1206 fun ω hB hC coeff_ne_zero_of_val_lem => by
        push_neg at hB hC
        apply coeff_ne_zero_of_val_lem
        rw [hB.1, hB.2, ← hC]
        exact e.symm_apply_apply (H ω)
    have linear_recurrence_eq_lem_500 : card_abs_prod_le_lem (fun ω => E ω ≠ R ω ∨ D ω ≠ U ω) ≤ card_abs_prod_le_lem (fun ω => E ω ≠ R ω) + card_abs_prod_le_lem (fun ω => D ω ≠ U ω) :=
      ConvexMeasureNs72.convex_measure_le_lem_1206 fun ω hB hC h => h.elim hB hC
    refine le_trans linear_recurrence_eq_lem_486 ?_
    rw [mul_div_assoc]
    linarith [hH.2]
  · have h := congrArg Prod.fst (e.apply_symm_apply (E ω, D ω))
    rw [zmod_eq_lem_1010] at h
    exact h

end ArtinDedekindLSeries.CoreArithmeticNs932
