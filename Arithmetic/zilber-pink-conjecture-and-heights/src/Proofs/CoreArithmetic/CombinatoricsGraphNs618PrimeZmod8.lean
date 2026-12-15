module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618LogPrimeZmod
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGalois996

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

def primeZmodDef_8 (Ps : Finset Nat.Primes) (X : ∀ α, towerBound → ZMod (q α)) (s : Nat.Primes → σ → ℝ≥0) :
    MatrixLinearNs110.ConvexMeasureNs w.A :=
  artinGaloisDef_996 Ps fun P => coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) (s P)

theorem core_arithmetic_prop_of_log_prime_lem_6 (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, towerBound → ZMod (q α)}
    (hX : MatrixLinearNs1134 fun ω α => X α ω) (Ps : Finset Nat.Primes) (s : Nat.Primes → σ → ℝ≥0) (val_fld_2002 : Nat.Primes → ℝ)
    (hs : ∀ P α, (s P α : ℝ) ≤ val_fld_2002 P) {z : ℝ} (hz : ∀ α, Real.log (q α) ≤ z) :
    logSumDef_12 (primeZmodDef_8 w (Ω := Ω) (v := v) Ps X s) ≤
      ∑ P ∈ Ps, Real.log P * (val_fld_2002 P * Real.sqrt (Fintype.card σ * z)) := by
  unfold primeZmodDef_8
  refine sum_le_lem_366 _ _ fun P hP => ?_
  have h1 := card_le_of_log_prime_lem_2 w hq hX P (s P) (hs P) hz
  rw [(w.A.pl P).abs_eq_zero_lem_38] at h1
  have h2 : norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 w.A.toConvexMeasureNs210 (fun α => IsLogPrimeZmodLePred P (Ω α) (v α) (X α)) (s P)).matrix_linear_eq_lem_3254 ≤
      |val_fld_2002 P| * Real.sqrt (Fintype.card σ * z) := by
    have h3 := Real.abs_le_sqrt (h := h1)
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at h3
    exact le_trans (le_abs_self _) h3
  rcases isEmpty_or_nonempty σ with he | coeff_ne_zero_of_val_lem
  · have h0 : (Fintype.card σ : ℝ) = 0 := by simp
    rw [h0, zero_mul, Real.sqrt_zero, mul_zero] at h2 ⊢
    exact h2
  · obtain ⟨α₀⟩ := coeff_ne_zero_of_val_lem
    have hM : 0 ≤ val_fld_2002 P := le_trans (NNReal.coe_nonneg _) (hs P α₀)
    rwa [abs_of_nonneg hM] at h2

theorem core_arithmetic_prop_of_log_prime_lem_4 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (towerBound → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, MatrixLinearNs1134 X → (S α X).integrable_integral_eq_of_tendsto_lem = 0) {X : ∀ α, towerBound → ZMod (q α)}
    (hX : MatrixLinearNs1134 fun ω α => X α ω) (Ps : Finset Nat.Primes) (s : Nat.Primes → σ → ℝ≥0)
    (val_fld_2002 : Nat.Primes → ℝ≥0) (hs : ∀ P α, s P α ≤ val_fld_2002 P) (r : ℕ) (hr : 1 ≤ r) {T τ σ₀ κ₁ κ₂ : ℝ}
    (hT : ∀ P ∈ Ps, ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ P ∈ Ps, ∀ α, (P : ℝ) / Ω α ≤ τ)
    (h_le_hyp_10768 : τ ≤ 1 / 4) (hnorm : ∀ α, norm_integral_eq_of_measurable_lem (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ P ∈ Ps, ∀ α (Δ : Type) [Fintype Δ] (Z : towerBound → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ (2 * r : ℕ) * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (mvpolyPolyDef_12 (X α) (κ ∘ Z)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (S α (X α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : towerBound → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ tensorLiouvilleDef_126 (S α (X α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z))
    (h_step_hyp_22042 : ∀ α, tensorLiouvilleDef_126 (S α (X α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) ≤ κ₂) :
    zmodDef_96 (primeZmodDef_8 w (Ω := Ω) (v := v) Ps X s) (core_arithmetic_prop_lem_1546 Finset.univ (fun α => S α (X α)) ⊞₂
             ((2 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω)) -
        2 * zmodDef_96 (primeZmodDef_8 w (Ω := Ω) (v := v) Ps X s)
          ((r : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω)) ≤
      ∑ P ∈ Ps, Real.log P * (∑ α, (s P α : ℝ) * Real.log P +
        val_fld_2002 P * (Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * coreArithmeticDef_620 (2 * τ) T))) +
        2 * norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω)).matrix_linear_eq_lem_3254) := by
  classical
  unfold zmodDef_96 primeZmodDef_8
  rw [artin_galois_mem_lem_232, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun P hP => ?_
  rw [artin_galois_eq_lem_8168 _ hP]
  set t : σ → ℝ≥0 := fun α => s P α / val_fld_2002 P with h_step_hyp_45322
  have hst : s P = val_fld_2002 P • t := by
    funext α
    simp only [h_step_hyp_45322, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne (val_fld_2002 P) 0 with h0 | h0
    · have h := hs P α
      rw [h0] at h ⊢
      simpa using le_antisymm h zero_le
    · rw [mul_div_cancel₀ _ h0]
  have core_arithmetic_eq_lem_1284 : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hs P α) zero_le
  have mvpoly_poly_ideal_exists_lem_42 := combinatorics_graph_prop_of_log_prime_lem_4 w hq S hS hS0 hX P (s P) t (val_fld_2002 P) hst core_arithmetic_eq_lem_1284 r hr (hT P hP) (hτ P hP) h_le_hyp_10768 hnorm
    (hshift P hP) hpos h_step_hyp_22042
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := log_sum_le_of_prime_zmod_lem w hq hX P (s P) (r : ℝ≥0)
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have e : ∑ α, (s P α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) =
      ∑ α, (s P α : ℝ) * Real.log P + 2 * ((r : ℝ≥0) : ℝ) * ∑ α, (s P α : ℝ) * Real.log (v α) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    push_cast
    ring
  rw [e] at mvpoly_poly_ideal_exists_lem_42
  have h1 := mul_le_mul_of_nonneg_left mvpoly_poly_ideal_exists_lem_42 diff_on_diff_exists_lem_8
  have h2 := mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 diff_on_diff_exists_lem_8
  nlinarith [h1, h2]

end AnalyticZeroFree
