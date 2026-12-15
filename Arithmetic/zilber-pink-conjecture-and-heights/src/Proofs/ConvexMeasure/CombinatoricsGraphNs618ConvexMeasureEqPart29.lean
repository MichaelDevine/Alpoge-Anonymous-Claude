module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMemPart6

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.convex_measure_eq_of_prime_lem {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : ConvexMeasureShapesNs ω S n a) {V : σ → towerBound → ℤ} {B e : ℝ} (h : w.ConvexMeasureNs1088 ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (V' : σ' → towerBound → ℤ) :
    w.ConvexMeasureNs1088 ω S n (fun P => Sum.elim (a P) 0) (Sum.elim V V') B e := by
  unfold CombinatoricsGraphNs232.ConvexMeasureNs1088 CombinatoricsGraphNs232.ArtinGaloisNs110 at h ⊢
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, hf⟩ := h
  refine ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
  have hsa : ∀ x, ConvexMeasureNs1910 n (Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) x) := by
    rintro (α | β)
    · exact (hst.1 P hP).1 α
    · exact convex_measure_mem_lem_426 n
  have h0 : w.ideal_mem_of_mvpoly_poly_lem P n (fun β => Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) (Sum.inr β)) (fun β => E (Sum.inr β)) = 0 :=
    CombinatoricsGraphNs232.convex_measure_eq_zero_of_zmod_lem_26 w P h7 (artin_galois_eq_of_inj_lem_6 Sum.inr_injective hE.1)
  rw [CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_238 w P h7 hsa hE.1, h0, convex_measure_eq_lem_2852]
  exact hf P hP (fun α => E (Sum.inl α)) ⟨artin_galois_eq_of_inj_lem_6 Sum.inl_injective hE.1, fun α => hE.2 (Sum.inl α)⟩

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.convex_measure_prop_of_prime_sum_lem {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : ConvexMeasureShapesNs ω S n a) (hb : ConvexMeasureShapesNs ω S n b) {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ P ∈ ω.S, ∑ α, Cone.finrankSubmoduleLogDef (P : ℕ) n (a P α) (b P α) ≤ r ^ 2) {V : σ → towerBound → ℤ} {B e : ℝ}
    (h : w.ConvexMeasureNs1088 ω S n a V B e) : w.ConvexMeasureNs1088 ω S n b V B (e + r) := by
  unfold CombinatoricsGraphNs232.ConvexMeasureNs1088 CombinatoricsGraphNs232.ArtinGaloisNs110 at h ⊢
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, hf⟩ := h
  refine ⟨y, fun P => f P + r, hy, fun P => add_nonneg (core_arithmetic_eq_zero_lem_46 P) hr, ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.artin_galois_eq_of_sum_lem_26, one_mul]
    linarith
  · have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
    have hd := CombinatoricsGraphNs232.sum_eq_lem_2412 w P h7 (ha.1 P hP).1 (hb.1 P hP).1 hE.1
    have hdr : dist (w.ideal_mem_of_mvpoly_poly_lem P n (a P) E) (w.ideal_mem_of_mvpoly_poly_lem P n (b P) E) ≤ r := by
      have h2 := hab P hP
      rw [← hd] at h2
      nlinarith [dist_nonneg (x := w.ideal_mem_of_mvpoly_poly_lem P n (a P) E) (y := w.ideal_mem_of_mvpoly_poly_lem P n (b P) E)]
    calc dist (w.A.primeDef_126 P y) (w.ideal_mem_of_mvpoly_poly_lem P n (b P) E)
        ≤ dist (w.A.primeDef_126 P y) (w.ideal_mem_of_mvpoly_poly_lem P n (a P) E) + dist (w.ideal_mem_of_mvpoly_poly_lem P n (a P) E) (w.ideal_mem_of_mvpoly_poly_lem P n (b P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + r := add_le_add (hf P hP E hE) hdr

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.core_arithmetic_prop_lem_18 {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : ConvexMeasureShapesNs ω S j a) {V : σ → towerBound → ℤ} {B e : ℝ}
    (h : w.ConvexMeasureNs1088 ω S j a V B e) : w.ConvexMeasureNs1088 ω S n a V B e := by
  unfold CombinatoricsGraphNs232.ConvexMeasureNs1088 CombinatoricsGraphNs232.ArtinGaloisNs110 at h ⊢
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, hf⟩ := h
  refine ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, fun P hP E hE => ?_⟩
  rw [CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_34 w P hjn (hst.1 P hP).1 hE.1]
  exact hf P hP _ (hE.zmodZmodDef hjn)

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.sum_le_lem_4 {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : ConvexMeasureNs2052 ω S G) {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → ℤ} (ht : ArtinGaloisNs2378 ω S n a V) (hst : ConvexMeasureShapesNs ω S j a) {B e : ℝ}
    (h : w.ConvexMeasureNs1088 ω S n a V B e) : w.ConvexMeasureNs1088 ω S j a V B (e + 1 / S) := by
  unfold CombinatoricsGraphNs232.ConvexMeasureNs1088 CombinatoricsGraphNs232.ArtinGaloisNs110 at h ⊢
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, hf⟩ := h
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : 0 < S := by linarith
  have h_card_hyp_122 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_step_hyp_60012 : 0 ≤ S⁻¹ := inv_nonneg.mpr hS0.le
  have h_eq_hyp_9522 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  refine ⟨y, fun P => f P + 1 / S, hy, fun P => add_nonneg (core_arithmetic_eq_zero_lem_46 P) (by positivity), ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.artin_galois_eq_of_sum_lem_26, one_mul]
    linarith
  · obtain ⟨-, hcard, htP⟩ := ht
    obtain ⟨-, -, h_le_hyp_10786, H, hH⟩ := htP P hP
    have h_lt_hyp_1960 := hH.zmodZmodDef (j := j) hjn
    have h_step_hyp_53200 := hst.1 P hP
    have h1 : dist (w.A.primeDef_126 P y) (w.ideal_mem_of_mvpoly_poly_lem P j (a P) (fun α o => zmodZmodDef (P : ℕ) j (H α o))) ≤ f P := by
      rw [← CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_34 w P hjn h_step_hyp_53200.1 hH.1]
      exact hf P hP H hH
    have h_le_hyp_8702 : 0 ≤ tau_2 S := by unfold tau_2; positivity
    have hτ1 : tau_2 S ≤ S⁻¹ := by unfold tau_2; exact pow_le_of_le_one h_step_hyp_60012 h_card_hyp_122 (by norm_num)
    have h_log_le_hyp_12 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have h_step_hyp_2880 : (j : ℝ) * Real.log P ≤ S :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) h_log_le_hyp_12) h_le_hyp_10786
    have coeff_ne_zero_of_val_lem : ∀ α, card_abs_prod_le_lem (fun o => zmodZmodDef (P : ℕ) j (H α o) ≠ E α o) ≤ tau_2 S + tau_2 S := fun α =>
      ConvexMeasureNs634.convex_measure_eq_zero_lem_774 ⟨core_arithmetic_prop_lem_1104 h_lt_hyp_1960.1 α, h_lt_hyp_1960.2 α⟩ ⟨core_arithmetic_prop_lem_1104 hE.1 α, hE.2 α⟩
    have h2 := CombinatoricsGraphNs232.log_card_le_of_prime_zmod_lem w P h_step_hyp_53200.1 h_step_hyp_53200.2 h_lt_hyp_1960.1 hE.1 (by linarith) (by linarith) coeff_ne_zero_of_val_lem
    have h_le_hyp_5262 : 0 ≤ artinGaloisDef_72 (tau_2 S + tau_2 S) (j * Real.log P) := Real.sqrt_nonneg _
    have h3 := convex_measure_le_lem_1186 hS (by linarith) (by linarith : tau_2 S + tau_2 S ≤ 5 * tau_2 S)
      (mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_12) h_step_hyp_2880
    have h4 : 4 * S * (Fintype.card σ : ℝ) * artinGaloisDef_72 (tau_2 S + tau_2 S) (j * Real.log P) ≤
        4 * S * S * artinGaloisDef_72 (tau_2 S + tau_2 S) (j * Real.log P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) h_le_hyp_5262
    have h5 : S⁻¹ ^ 4 ≤ 1 / S := by
      rw [one_div]; exact pow_le_of_le_one h_step_hyp_60012 h_card_hyp_122 (by norm_num)
    calc dist (w.A.primeDef_126 P y) (w.ideal_mem_of_mvpoly_poly_lem P j (a P) E)
        ≤ dist (w.A.primeDef_126 P y) (w.ideal_mem_of_mvpoly_poly_lem P j (a P) (fun α o => zmodZmodDef (P : ℕ) j (H α o))) +
          dist (w.ideal_mem_of_mvpoly_poly_lem P j (a P) (fun α o => zmodZmodDef (P : ℕ) j (H α o))) (w.ideal_mem_of_mvpoly_poly_lem P j (a P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + 1 / S := by linarith

end AnalyticZeroFree
