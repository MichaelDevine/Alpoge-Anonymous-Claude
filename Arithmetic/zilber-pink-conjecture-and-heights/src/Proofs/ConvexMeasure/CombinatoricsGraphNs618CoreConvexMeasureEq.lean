module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLt
import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure710
import Proofs.ConvexMeasure.CombinatoricsGraphNs618FieldConvexMeasureEq
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_2 (w : CombinatoricsGraphNs232) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) :
    w.ideal_mem_of_mvpoly_poly_lem P n a E = (w.core P).convexMeasureDef_4 (Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n a fun o α => E α o) := by
  unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem Cone.ideal_mem_of_mvpoly_poly_lem
  rw [convex_measure_eq_lem_4208]
  simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]

theorem convex_measure_eq_of_zmod_lem_658 {m : ℕ} [NeZero m] {E : σ → towerBound → ZMod m} {E' : σ' → towerBound → ZMod m}
    (h : MatrixLinearNs1134 fun o α => Sum.elim E E' α o) :
    MatrixLinearNs1134 (fun o α => E α o) ∧ MatrixLinearNs1134 (fun o α => E' α o) ∧ Indep (fun o α => E α o) (fun o α => E' α o) :=
  convex_measure_iff_lem_102.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)))

section Core
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (PolynomialRingsNs2078 : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ}

theorem convex_measure_eq_of_zmod_lem_588 {A : σ → ℕ → ℝ → ℝ≥0} {A' : σ' → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ConvexMeasureNs1910 n (A α))
    (hA' : ∀ α, ConvexMeasureNs1910 n (A' α)) {E : σ → towerBound → ZMod (p ^ n)} {E' : σ' → towerBound → ZMod (p ^ n)}
    (hU : MatrixLinearNs1134 fun o α => Sum.elim E E' α o) {Γ : Type} {V : towerBound → Γ}
    (hi : Indep (fun o α => E' α o) (mvpoly_poly_eq_lem_28 V fun o α => E α o)) :
    absDef_484 V (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n (Sum.elim A A') fun o α => Sum.elim E E' α o) =
      absDef_484 V (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A fun o α => E α o) := by
  obtain ⟨hE, h_exp_le_hyp_114, -⟩ := convex_measure_eq_of_zmod_lem_658 hU
  have h_step_hyp_46682 : ∀ α, ConvexMeasureNs1910 n (Sum.elim A A' α) := by
    rintro (α | α)
    · exact hA α
    · exact hA' α
  rw [Cone.convex_measure_eq_of_zmod_lem_238 PolynomialRingsNs2078 h_step_hyp_46682 hU, CoreArithmeticNs3666.convex_measure_eq_lem_5090]
  exact convex_measure_eq_lem_982 hi (fun ω ω' h => congrArg Prod.fst h) ((Cone.convex_measure_eq_lem_2708 PolynomialRingsNs2078 hA').coreArithmeticDef_824 _ h_exp_le_hyp_114)
    (Cone.convex_measure_eq_lem_2588 PolynomialRingsNs2078 hA' h_exp_le_hyp_114) ((Cone.convex_measure_eq_lem_2588 PolynomialRingsNs2078 hA hE).mono fun ω ω' h => congrArg Prod.snd h)

theorem log_card_le_of_zmod_lem_4 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ConvexMeasureNs1910 n (A α)) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : ∀ α i μ, A α i μ ≤ ϱ) {E : σ → towerBound → ZMod (p ^ n)} {V : σ → towerBound → ℤ} (hV : ∀ α, Loc (V α)) {τ' : ℝ}
    (h_step_hyp_15398 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4) (hE : CombinatoricsGraphNs150 τ' E V) :
    dist (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A fun o α => E α o) (absDef_484 (fun o α => V α o) (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A fun o α => E α o)) ≤
      4 * ϱ * Fintype.card σ * artinGaloisDef_72 (2 * τ') (n * Real.log p) :=
  convex_measure_prop_of_log_card_lem_52 PolynomialRingsNs2078 hA h_lt_hyp_82 hE.1 (Loc.coreArithmeticDef_34 hV) (f := fun α z => (z α : ZMod (p ^ n))) h_step_hyp_15398 hτ₁ fun α => hE.2 α

end Core

theorem sqrt_le_lem_4 {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) {k : ℝ} (hk : k ≤ S⁻¹ ^ 4) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) + k ≤ S⁻¹ ^ 2 := by
  have hS0 : 0 < S := by linarith
  have h_eq_hyp_322 : 4 * S ^ 5 ≤ Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by
    rw [show 4 * S ^ 5 = Real.sqrt ((4 * S ^ 5) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : S ^ 20 * (S⁻¹ ^ 9 / 2) ≤ (N : ℝ) * (S⁻¹ ^ 9 / 2) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h2 : S ^ 20 * (S⁻¹ ^ 9 / 2) = S ^ 10 * S / 2 := by
      field_simp
    have h3 : (4 * S ^ 5) ^ 2 ≤ S ^ 10 * S / 2 := by
      have h_step_hyp_48100 : 0 < S ^ 10 := by positivity
      nlinarith
    linarith
  have hsq : 0 < Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := lt_of_lt_of_le (by positivity) h_eq_hyp_322
  have h3 : 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) ≤ S⁻¹ ^ 2 / 2 := by
    rw [div_le_iff₀ hsq]
    calc 2 * S ^ 3 = S⁻¹ ^ 2 / 2 * (4 * S ^ 5) := by field_simp; ring
      _ ≤ S⁻¹ ^ 2 / 2 * Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by gcongr
  have matrix_linear_exists_lem_1318 : 0 < S⁻¹ := inv_pos.2 hS0
  have core_arithmetic_eq_lem_1284 : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h4 : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 / 2 := by
    have h7 : S⁻¹ ^ 7 ≤ 1 / 100 := le_trans (pow_le_of_le_one matrix_linear_exists_lem_1318.le (by linarith) (by norm_num)) core_arithmetic_eq_lem_1284
    have h2 : S⁻¹ ^ 2 ≤ 1 / 100 := le_trans (pow_le_of_le_one matrix_linear_exists_lem_1318.le (by linarith) (by norm_num)) core_arithmetic_eq_lem_1284
    have core_arithmetic_eq_lem_2660 : S⁻¹ ^ 9 = S⁻¹ ^ 2 * S⁻¹ ^ 7 := by ring
    have matrix_linear_eq_lem_662 : S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 := by ring
    have hp : 0 ≤ S⁻¹ ^ 2 := by positivity
    have a1 : S⁻¹ ^ 2 * S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h7 hp
    have a2 : S⁻¹ ^ 2 * S⁻¹ ^ 2 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h2 hp
    rw [core_arithmetic_eq_lem_2660, matrix_linear_eq_lem_662]
    linarith
  linarith

theorem log_le_lem_1400 {S G : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (diff_on_diff_exists_lem_8 : Real.log G ≤ S) {N : ℕ}
    (hN : (N : ℝ) ≤ 2 * S ^ 20) : 4 * 10 ^ 5 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have h_ne_zero_hyp_608 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
  have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ S by linarith) 3]
  calc 4 * 10 ^ 5 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)
      ≤ 4 * 10 ^ 5 * (2 * S ^ 20) * (2 * S ^ 3) * (2 * S) := by gcongr
    _ = 3200000 * S ^ 24 := by ring
    _ ≤ S ^ 6 * S ^ 24 := by
        gcongr
        calc (3200000 : ℝ) ≤ 100 ^ 6 := by norm_num
          _ ≤ S ^ 6 := by gcongr
    _ = S ^ 30 := by ring

theorem convex_measure_le_lem_2530 {ω : ConvexMeasureNs10} {S G : ℝ} (h : ConvexMeasureNs2052 ω S G) :
    0 < S ∧ 1 ≤ G ∧ 100 ≤ G ^ 2 ∧ 1 / G ^ 2 ≤ S⁻¹ ^ 9 / 2 ∧ S ^ 3 ≤ G ^ 2 ∧ 4 * G ≤ G ^ 2 ∧
      2 * S ^ 20 ≤ G ^ 2 ∧ (G ^ 2) ^ 140 ≤ ω.Λ := by
  obtain ⟨hS, h_step_hyp_57512, -, hΛ⟩ := h
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_le_hyp_7904 : ∀ k ≤ 50, S ^ k ≤ G := fun k hk => le_trans (pow_le_pow_right₀ hS1 hk) h_step_hyp_57512
  have h_le_hyp_14342 : S ≤ G := by simpa using h_le_hyp_7904 1 (by norm_num)
  have val_fld_2938 : 1 ≤ G := by linarith
  have h_step_hyp_40434 : G ≤ G ^ 2 := by nlinarith
  have h_step_hyp_6958 : 2 * S ^ 20 ≤ S ^ 21 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 20]
  have h_le_hyp_11946 : 2 * S ^ 9 ≤ S ^ 10 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 9]
  refine ⟨hS0, val_fld_2938, by nlinarith, ?_, le_trans (h_le_hyp_7904 3 (by norm_num)) h_step_hyp_40434, by nlinarith,
    le_trans h_step_hyp_6958 (le_trans (h_le_hyp_7904 21 (by norm_num)) h_step_hyp_40434), ?_⟩
  · have h_eq_hyp_32 : 2 * S ^ 9 ≤ G ^ 2 := le_trans h_le_hyp_11946 (le_trans (h_le_hyp_7904 10 (by norm_num)) h_step_hyp_40434)
    have hp : 0 < 2 * S ^ 9 := by positivity
    calc 1 / G ^ 2 ≤ 1 / (2 * S ^ 9) := one_div_le_one_div_of_le hp h_eq_hyp_32
      _ = S⁻¹ ^ 9 / 2 := by field_simp
  · calc (G ^ 2) ^ 140 = G ^ 280 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
      _ ≤ ω.Λ := hΛ

theorem sqrt_le_lem_148 {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt N ≤ 1 / S := by
  have hS0 : 0 < S := by linarith
  have h_eq_hyp_322 : S ^ 10 ≤ Real.sqrt N := by
    rw [show S ^ 10 = Real.sqrt ((S ^ 10) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hN)
  have hsq : 0 < Real.sqrt N := lt_of_lt_of_le (by positivity) h_eq_hyp_322
  have h1 : 2 * S ^ 3 / Real.sqrt N ≤ 1 / (2 * S) := by
    rw [div_le_div_iff₀ hsq (by positivity)]
    have core_arithmetic_eq_lem_23628 : 4 ≤ S ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 6)
    calc 2 * S ^ 3 * (2 * S) = 4 * S ^ 4 := by ring
      _ ≤ S ^ 6 * S ^ 4 := by gcongr
      _ = 1 * S ^ 10 := by ring
      _ ≤ 1 * Real.sqrt N := by gcongr
  have h2 : S⁻¹ ^ 9 / 2 ≤ 1 / (2 * S) := by
    have matrix_linear_exists_lem_1318 : 0 < S⁻¹ := inv_pos.2 hS0
    have : S⁻¹ ^ 9 ≤ S⁻¹ := pow_le_of_le_one matrix_linear_exists_lem_1318.le (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
    have e : 1 / (2 * S) = S⁻¹ / 2 := by field_simp
    rw [e]; linarith
  have e : 1 / S = 1 / (2 * S) + 1 / (2 * S) := by field_simp; ring
  linarith

theorem sum_le_of_prime_lem_4 (ω : ConvexMeasureNs10) {f : Nat.Primes → ℝ} {Q : Nat.Primes → Prop} [DecidablePred Q]
    {C ε c : ℝ} (hC : 0 ≤ C) (hQ : ω.ConvexMeasureNs2124 ε Q) :
    ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) ≤ ∑ P ∈ ω.S, ω.w P * f P + c + C * ε := by
  have hQ' : ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) ≤ ε := by
    unfold ConvexMeasureNs10.ConvexMeasureNs2124 at hQ
    rw [Finset.sum_filter] at hQ
    convert hQ
  have hsum : ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) =
      ∑ P ∈ ω.S, ω.w P * f P + c * ∑ P ∈ ω.S, ω.w P + ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have h_step_hyp_23802 : ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) ≤ C * ε := by
    calc ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C)
        ≤ ∑ P ∈ ω.S, C * (if ¬ Q P then ω.w P else 0) := by
          refine Finset.sum_le_sum fun P _ => ?_
          by_cases hq : Q P
          · simp [hq]
          · simp [hq, mul_comm]
      _ = C * ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) := by rw [Finset.mul_sum]
      _ ≤ C * ε := mul_le_mul_of_nonneg_left hQ' hC
  rw [hsum, ω.artin_galois_eq_of_sum_lem_26, mul_one]
  linarith

theorem convex_measure_eq_lem_4390 {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {E : (α : σ) → towerBound → Γ α}
    {Q : (α : σ) → towerBound → Δ α} (h : MatrixLinearNs1134 fun o α => (E α o, Q α o)) : MatrixLinearNs1134 fun o α => E α o :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun o α => E α o) (E' := fun o α => Q α o)
    (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.arrowProdEquivProdArrow σ Γ Δ))

theorem convex_measure_eq_of_zmod_lem_472 {m : ℕ} [NeZero m] {E : σ → towerBound → ZMod m} {E' : σ' → towerBound → ZMod m}
    (h : MatrixLinearNs1134 fun o α => E α o) (h' : MatrixLinearNs1134 fun o α => E' α o)
    (hi : Indep (fun o α => E α o) (fun o α => E' α o)) : MatrixLinearNs1134 fun o α => Sum.elim E E' α o := by
  have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (convex_measure_iff_lem_102.2 ⟨h, h', hi⟩) (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)).symm
  convert this using 1
  funext o β
  cases β <;> rfl

theorem convex_measure_ne_of_zmod_lem_18 {m q : ℕ} [NeZero m] {X : towerBound → ZMod q} {E : towerBound → ZMod m} {Q : towerBound → ℕ} {t : ℝ}
    (h : card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 X o ≠ core_arithmetic_iff_lem_206 E o + (m : ℤ) * (Q o : ℤ)) ≤ t) : card_abs_prod_le_lem (fun o => E o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 X) o) ≤ t := by
  refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 (B := fun o => core_arithmetic_iff_lem_206 X o ≠ core_arithmetic_iff_lem_206 E o + (m : ℤ) * (Q o : ℤ)) fun o ho heq => ho ?_) h
  show E o = ((core_arithmetic_iff_lem_206 X o : ℤ) : ZMod m)
  rw [heq]
  simp [core_arithmetic_iff_lem_206, ZMod.natCast_self, ZMod.natCast_zmod_val]

theorem convex_measure_le_lem_3582 {S : ℝ} (hS : 100 ≤ S) {m q : ℕ} (hq : 4 * (m : ℝ) * S ^ 20 ≤ q) :
    (m : ℝ) / q ≤ tau_2 S := by
  unfold tau_2
  have hS0 : 0 < S := by linarith
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp only [Nat.cast_zero, zero_div]; positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have polynomial_rings_eq_lem_1442 : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hq
  rw [div_le_iff₀ polynomial_rings_eq_lem_1442, inv_pow]
  have h1 : (m : ℝ) * S ^ 20 ≤ q := by nlinarith [pow_pos hS0 20]
  calc (m : ℝ) = (S ^ 20)⁻¹ * (m * S ^ 20) := by field_simp
    _ ≤ (S ^ 20)⁻¹ * q := by gcongr

end AnalyticZeroFree
