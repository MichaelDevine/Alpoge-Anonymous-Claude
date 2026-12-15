module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExists22
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe308
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMemPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace ConvexMeasureNs1152

private theorem convex_measure_mem_lem_426 {n : ℕ} : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem convex_measure_eq_lem_3072 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) : ConvexMeasureNs1910 n (a + b) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  obtain ⟨linear_recurrence_eq_lem_486, ⟨C, hC⟩, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := hb
  refine ⟨fun m => (h1 m).add (linear_recurrence_eq_lem_486 m), ⟨B + C, fun m μ => add_le_add (hB m μ) (hC m μ)⟩,
    fun m μ => add_le_add (h3 m μ) (linear_recurrence_eq_lem_320 m μ), fun m hm => ?_⟩
  funext μ
  simp [h4 m hm, linear_recurrence_eq_lem_844 m hm]

private theorem convex_measure_prop_lem_1396 {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0)) (hl : ∀ a ∈ l, ∀ α, ConvexMeasureNs1910 n (a α)) (α : σ) :
    ConvexMeasureNs1910 n (l.sum α) := by
  induction l with
  | nil => exact convex_measure_mem_lem_426
  | cons a l ih =>
    rw [List.sum_cons, Pi.add_apply]
    exact convex_measure_eq_lem_3072 (hl a (by simp) α) (ih fun b hb => hl b (by simp [hb]))

private theorem artin_galois_eq_of_prime_zmod_lem_26 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0))
    (hl : ∀ a ∈ l, ∀ α, ConvexMeasureNs1910 n (a α)) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o) :
    w.ideal_mem_of_mvpoly_poly_lem P n l.sum E = (l.map fun a => w.ideal_mem_of_mvpoly_poly_lem P n a E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rw [List.sum_nil, List.map_nil, List.foldr_nil]; exact w.convex_measure_eq_zero_of_zmod_lem_26 P hP hE
  | cons a l ih =>
    have hl' : ∀ b ∈ l, ∀ α, ConvexMeasureNs1910 n (b α) := fun b hb => hl b (by simp [hb])
    rw [List.sum_cons, w.convex_measure_eq_lem_3290 P hP (hl a (by simp)) (convex_measure_prop_lem_1396 l hl') hE, ih hl', List.map_cons,
      List.foldr_cons]

private theorem sum_mem_of_prime_zmod_lem_4 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} (s : Finset ι)
    (a : ι → σ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ s, ∀ α, ConvexMeasureNs1910 n (a i α)) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)}
    (hE : MatrixLinearNs1134 fun o α => E α o) : w.ideal_mem_of_mvpoly_poly_lem P n (∑ i ∈ s, a i) E = core_arithmetic_prop_lem_1546 s fun i => w.ideal_mem_of_mvpoly_poly_lem P n (a i) E := by
  have hl : ∀ b ∈ s.toList.map a, ∀ α, ConvexMeasureNs1910 n (b α) := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact ha i (Finset.mem_toList.1 hi)
  rw [← Finset.sum_map_toList, artin_galois_eq_of_prime_zmod_lem_26 w P hP _ hl hE, List.map_map]
  rfl

private theorem convex_measure_le_lem_2408 {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (artin_galois_eq_lem_8704 : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel artin_galois_eq_lem_8704]

private theorem log_le_lem_108 {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : AnalyticZeroFree.ConvexMeasureNs2052 ω S G) :
    100 ≤ G ∧ 1 / G ≤ S⁻¹ ^ 9 ∧ S⁻¹ ^ 9 ≤ 1 ∧ S ^ 3 ≤ G ∧ S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 ∧ G ^ 10 ≤ ω.Λ ∧
      G ^ 70 ≤ ω.Λ ∧ 0 ≤ Real.log G ∧ Real.log G ≤ S := by
  obtain ⟨hS, h_step_hyp_57512, diff_on_diff_exists_lem_8, hΛ⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_lt_hyp_2038 : (0 : ℝ) < S := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, k ≤ 50 → S ^ k ≤ G := fun k hk => (pow_le_pow_right₀ hS1 hk).trans h_step_hyp_57512
  have hG : 100 ≤ G := by
    have := deriv_coeff_nat_deg_le_lem_6 1 (by norm_num)
    rw [pow_one] at this
    linarith
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  have hinv : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  have h_eq_hyp_1090 : 0 ≤ S⁻¹ := inv_nonneg.2 h_lt_hyp_2038.le
  refine ⟨hG, ?_, pow_le_one₀ h_eq_hyp_1090 hinv, deriv_coeff_nat_deg_le_lem_6 3 (by norm_num), pow_le_pow_of_le_one h_eq_hyp_1090 hinv (by norm_num),
    (pow_le_pow_right₀ val_fld_2938 (by norm_num)).trans hΛ, (pow_le_pow_right₀ val_fld_2938 (by norm_num)).trans hΛ,
    Real.log_nonneg val_fld_2938, diff_on_diff_exists_lem_8⟩
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos h_lt_hyp_2038 9) (deriv_coeff_nat_deg_le_lem_6 9 (by norm_num))


theorem artin_galois_prop_of_prime_zmod_lem_2 {w : CombinatoricsGraphNs232 L} {P : Nat.Primes} {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)}
    {V : σ → towerBound → 𝓞 L} (h : w.CombinatoricsGraphNs150 P n τ E V) : w.CombinatoricsGraphNs150 P n (4 * τ) E V :=
  ⟨h.1, fun α => (h.2 α).trans (by linarith)⟩

private theorem matrix_le_lem_216 {S : ℝ} (hS : 0 ≤ S) : 0 ≤ tau_2 S := pow_nonneg (inv_nonneg.2 hS) _

private theorem prime_le_lem_78 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) : w.artinGaloisDef_1328 ≤ S :=
  (le_self_pow₀ (by linarith [w.val_fld_6436.hundred]) (by norm_num)).trans hreg.2.2

private theorem artin_galois_eq_of_prime_lem_68 {w : CombinatoricsGraphNs232 L} {P : Nat.Primes} (c : ℝ≥0) (y : w.W.M.F) :
    w.zmodZmodDef P (c • y) = c • w.zmodZmodDef P y := by
  unfold CombinatoricsGraphNs232.zmodZmodDef
  split_ifs
  · exact CoreArithmeticNs2216.convex_measure_eq_lem_6320 _ c y
  · simp

end ConvexMeasureNs1152

open ConvexMeasureNs1152

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.add {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → 𝓞 L} (ha : w.ArtinGaloisNs2378 ω S n a V) (hb : w.ArtinGaloisNs2378 ω S n b V)
    (hab : w.ArtinGaloisNs2378 ω S n (a + b) V) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (matrix_linear_eq_zero_lem_1192 : e' ≤ 1)
    (h : w.ConvexMeasureNs1088 ω S n a V B e) (h' : w.ConvexMeasureNs1088 ω S n b V B' e') :
    w.ConvexMeasureNs1088 ω S n (a + b) V (B + B' + S ^ 30) (e + e' + 1 / S) := by
  obtain ⟨hG, h_le_hyp_576, hδ1, h_le_hyp_12852, hδ2, h_step_hyp_9042, -, h_log_le_hyp_998, h_log_hyp_372⟩ := log_le_lem_108 hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_mem_hyp_1054 : w.artinGaloisDef_1328 ≤ S := prime_le_lem_78 hreg
  have hc0 : (0 : ℝ) ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
  have h_step_hyp_57512 : S ≤ G := (le_self_pow₀ (by linarith) (by norm_num)).trans h_le_hyp_12852
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hf⟩ := h
  obtain ⟨y', f', hy', h_ne_zero_hyp_494, h_step_hyp_19682, hf'⟩ := h'
  obtain ⟨z, hz, -, h_norm_sum_le_hyp_2⟩ := log_exists_lem_22 w ω hreg.2.1 hG (h_mem_hyp_1054.trans h_step_hyp_57512) h_le_hyp_576 hδ1 h_le_hyp_12852 h_le_hyp_12852 hB hB' h_step_hyp_9042 hy hy'
  classical
  have h_step_hyp_10822 : ∀ P ∈ ω.S, ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), w.CombinatoricsGraphNs150 P n (tau_2 S) E V :=
    fun P hP => (hab.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → towerBound → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (h_step_hyp_10822 P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.CombinatoricsGraphNs150 P n (tau_2 S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (h_step_hyp_10822 P hP).choose_spec
  have val_fld_3972 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have hR : S ^ 3 + S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := convex_measure_le_lem_2408 (C := 3) hS (k := 3) (m := 7) (by norm_num) (by norm_num)
    linarith
  have h_eq_hyp_3334 : ω.ConvexMeasureNs2124 (S⁻¹ ^ 9) fun P =>
      dist (w.zmodZmodDef P z) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ((a + b) P) (E P)) ≤ (f P + f' P) + S⁻¹ ^ 2 := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h_norm_sum_le_hyp_2 le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
    have hsum : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ((a + b) P) (E P) = w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P) ⊞₂ w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (b P) (E P) :=
      w.combinatoricsGraphDef_32.convex_measure_eq_lem_3290 P h7 (ha.2.2 P hP).1 (hb.2.2 P hP).1 (hE P hP).1
    rw [hsum]
    calc dist (w.zmodZmodDef P z) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P) ⊞₂ w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (b P) (E P))
        ≤ dist (w.zmodZmodDef P z) (w.zmodZmodDef P y ⊞₂ w.zmodZmodDef P y') +
            dist (w.zmodZmodDef P y ⊞₂ w.zmodZmodDef P y') (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P) ⊞₂ w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (b P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + (f P + f' P) :=
          add_le_add hQ.1 ((CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans
            (add_le_add (hf P hP _ (hE P hP)) (hf' P hP _ (hE P hP))))
      _ ≤ (f P + f' P) + S⁻¹ ^ 2 := by linarith
  have IsSumExistsPred28 : ∑ P ∈ ω.S, ω.w P * (f P + f' P) ≤ e + e' := by
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  obtain ⟨u, g, hu, hg0, h_step_hyp_45862, hg⟩ := w.convex_measure_prop_of_prime_sum_lem_2 hreg hab hz hR E
    (fun P hP => artin_galois_prop_of_prime_zmod_lem_2 (matrix_le_lem_216 hS0) (hE P hP)) (fun P => add_nonneg (core_arithmetic_eq_zero_lem_46 P) (h_ne_zero_hyp_494 P))
    (by linarith) IsSumExistsPred28 h_eq_hyp_3334
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, h_step_hyp_45862, hg⟩
  have h_le_hyp_10858 := convex_measure_le_lem_2408 (C := 30) hS (k := 5) (m := 30) (by norm_num) (by norm_num)
  have h1 : 10 * w.artinGaloisDef_1328 * (S ^ 3 + S ^ 3 + 1) ≤ 10 * S * (3 * S ^ 3) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hmul : 10 * w.artinGaloisDef_1328 * (S ^ 3 + S ^ 3 + 1) * Real.log G ≤ 10 * S * (3 * S ^ 3) * S :=
    mul_le_mul h1 h_log_hyp_372 h_log_le_hyp_998 (by rw [show 10 * S * (3 * S ^ 3) = 30 * S ^ 4 by ring]; positivity)
  have h_eq_hyp_6194 : 10 * S * (3 * S ^ 3) * S = 30 * S ^ 5 := by ring
  linarith

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.smul {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → 𝓞 L} (ha : w.ArtinGaloisNs2378 ω S n a V) {c : ℝ≥0} (hc : (c : ℝ) ≤ S)
    (hca : w.ArtinGaloisNs2378 ω S n (c • a) V) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1)
    (h : w.ConvexMeasureNs1088 ω S n a V B e) :
    w.ConvexMeasureNs1088 ω S n (c • a) V (c * B) (c * e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hf⟩ := h
  classical
  have h_step_hyp_10822 : ∀ P ∈ ω.S, ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), w.CombinatoricsGraphNs150 P n (tau_2 S) E V :=
    fun P hP => (hca.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → towerBound → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (h_step_hyp_10822 P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.CombinatoricsGraphNs150 P n (tau_2 S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (h_step_hyp_10822 P hP).choose_spec
  have hR : (c : ℝ) * S ^ 3 ≤ S ^ 7 := by
    have h4 := convex_measure_le_lem_2408 (C := 1) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    have : (c : ℝ) * S ^ 3 ≤ S * S ^ 3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hS0 3)
    have h_eq_hyp_6194 : S * S ^ 3 = 1 * S ^ 4 := by ring
    linarith
  have h_eq_hyp_3334 : ω.ConvexMeasureNs2124 (S⁻¹ ^ 9) fun P =>
      dist (w.zmodZmodDef P (c • y)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ((c • a) P) (E P)) ≤ c * f P + S⁻¹ ^ 2 := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.matrix_linear_eq_lem_1110 ω fun P hP => ?_) (by positivity) fun _ _ hQ => hQ
    have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
    rw [artin_galois_eq_of_prime_lem_68, show (c • a) P = c • a P from rfl,
      w.combinatoricsGraphDef_32.convex_measure_eq_of_zmod_lem_190 P h7 (ha.2.2 P hP).1 c (hE P hP).1]
    erw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have := mul_le_mul_of_nonneg_left (hf P hP _ (hE P hP)) (NNReal.coe_nonneg c)
    have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
    linarith
  have IsSumExistsPred28 : ∑ P ∈ ω.S, ω.w P * (c * f P) ≤ c * e := by
    have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  exact w.convex_measure_prop_of_prime_sum_lem_2 hreg hca (hy.smul c) hR E (fun P hP => artin_galois_prop_of_prime_zmod_lem_2 (matrix_le_lem_216 hS0) (hE P hP))
    (fun P => mul_nonneg (NNReal.coe_nonneg c) (core_arithmetic_eq_zero_lem_46 P)) (by linarith) IsSumExistsPred28 h_eq_hyp_3334

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.artin_galois_prop_of_prime_lem_68 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} (hS : 0 ≤ S) (hω : w.ArtinGaloisNs846 ω) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, ∀ α, ConvexMeasureNs1910 n (a P α)) {V : σ → towerBound → 𝓞 L} {c : ℝ≥0}
    (hc : c ≤ 1) {B e : ℝ} (h : w.ConvexMeasureNs1088 ω S n a V B e) :
    w.ConvexMeasureNs1088 ω S n (c • a) V (c * B) (c * e) := by
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hf⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, fun P => c * f P, (hy.smul c).mono ?_ le_rfl, fun P => mul_nonneg (NNReal.coe_nonneg c) (core_arithmetic_eq_zero_lem_46 P),
    ?_, fun P hP E hE => ?_⟩
  · have := mul_le_mul_of_nonneg_right hc1 (pow_nonneg hS 3)
    linarith
  · have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  · rw [artin_galois_eq_of_prime_lem_68, show (c • a) P = c • a P from rfl, w.combinatoricsGraphDef_32.convex_measure_eq_of_zmod_lem_190 P (ω.prop_fld_2172 P hP) (ha P hP) c hE.1]
    erw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left (hf P hP E hE) (NNReal.coe_nonneg c)

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.core_arithmetic_prop_lem_8 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → 𝓞 L}
    (ha : ∀ i ∈ s, w.ArtinGaloisNs2378 ω S n (a i) V) (hsum : w.ArtinGaloisNs2378 ω S n (∑ i ∈ s, a i) V) {B e : ι → ℝ}
    (hB : ∀ i ∈ s, B i ≤ G) (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1)
    (h : ∀ i ∈ s, w.ConvexMeasureNs1088 ω S n (a i) V (B i) (e i)) :
    w.ConvexMeasureNs1088 ω S n (∑ i ∈ s, a i) V (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  obtain ⟨hG, h_le_hyp_576, hδ1, h_le_hyp_12852, hδ2, -, h_step_hyp_59106, h_log_le_hyp_998, h_log_hyp_372⟩ := log_le_lem_108 hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_mem_hyp_1054 : w.artinGaloisDef_1328 ≤ S := prime_le_lem_78 hreg
  have hc0 : (0 : ℝ) ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
  have h_step_hyp_57512 : S ≤ G := (le_self_pow₀ (by linarith) (by norm_num)).trans h_le_hyp_12852
  classical
  simp only [CombinatoricsGraphNs232.ConvexMeasureNs1088, CombinatoricsGraphNs232.ArtinGaloisNs110] at h
  choose! y f hy core_arithmetic_eq_zero_lem_46 hfe hf using h
  obtain ⟨z, hz, -, h_norm_sum_le_hyp_2⟩ := log_card_sum_exists_lem w ω hreg.2.1 hG (h_mem_hyp_1054.trans h_step_hyp_57512) h_le_hyp_576 hδ1 s (hs.trans h_step_hyp_57512)
    (R := fun _ => S ^ 3) hy (fun _ _ => h_le_hyp_12852) hB h_step_hyp_59106
  have h_step_hyp_10822 : ∀ P ∈ ω.S, ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), w.CombinatoricsGraphNs150 P n (tau_2 S) E V :=
    fun P hP => (hsum.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → towerBound → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (h_step_hyp_10822 P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.CombinatoricsGraphNs150 P n (tau_2 S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (h_step_hyp_10822 P hP).choose_spec
  have hcard0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have h_le_hyp_1400 : ∑ _i ∈ s, S ^ 3 = s.card * S ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
  have val_fld_1558 : s.card * S ^ 3 ≤ S ^ 4 := by
    have := mul_le_mul_of_nonneg_right hs (pow_nonneg hS0 3)
    have h_eq_hyp_6194 : S * S ^ 3 = S ^ 4 := by ring
    linarith
  have h_le_hyp_10874 : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ (by linarith)
  have hR : ∑ _i ∈ s, S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := convex_measure_le_lem_2408 (C := 2) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    rw [h_le_hyp_1400]
    linarith
  have h_eq_hyp_3334 : ω.ConvexMeasureNs2124 (S⁻¹ ^ 9) fun P =>
      dist (w.zmodZmodDef P z) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ((∑ i ∈ s, a i) P) (E P)) ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h_norm_sum_le_hyp_2 le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
    rw [Finset.sum_apply, sum_mem_of_prime_zmod_lem_4 w.combinatoricsGraphDef_32 P h7 s (fun i => a i P)
      (fun i hi => ((ha i hi).2.2 P hP).1) (hE P hP).1]
    calc dist (w.zmodZmodDef P z) (core_arithmetic_prop_lem_1546 s fun i => w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a i P) (E P))
        ≤ dist (w.zmodZmodDef P z) (core_arithmetic_prop_lem_1546 s fun i => w.zmodZmodDef P (y i)) +
            dist (core_arithmetic_prop_lem_1546 s fun i => w.zmodZmodDef P (y i)) (core_arithmetic_prop_lem_1546 s fun i => w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a i P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + ∑ i ∈ s, f i P :=
          add_le_add hQ ((sum_le_lem_206 s _ _).trans (Finset.sum_le_sum fun i hi => hf i hi P hP _ (hE P hP)))
      _ ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by linarith
  have IsSumExistsPred28 : ∑ P ∈ ω.S, ω.w P * ∑ i ∈ s, f i P ≤ ∑ i ∈ s, e i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i hi => hfe i hi
  have core_arithmetic_eq_lem_4516 : ∑ i ∈ s, e i ≤ S + 1 := by
    have : ∑ i ∈ s, e i ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum he
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  obtain ⟨u, g, hu, hg0, h_step_hyp_45862, hg⟩ := w.convex_measure_prop_of_prime_sum_lem_2 hreg hsum hz hR E
    (fun P hP => artin_galois_prop_of_prime_zmod_lem_2 (matrix_le_lem_216 hS0) (hE P hP)) (fun P => Finset.sum_nonneg fun i hi => core_arithmetic_eq_zero_lem_46 i hi P)
    core_arithmetic_eq_lem_4516 IsSumExistsPred28 h_eq_hyp_3334
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, h_step_hyp_45862, hg⟩
  have h_le_hyp_10858 := convex_measure_le_lem_2408 (C := 400) hS (k := 7) (m := 30) (by norm_num) (by norm_num)
  have h_step_hyp_61424 : (0 : ℝ) ≤ ∑ _i ∈ s, S ^ 3 + 1 := by
    rw [h_le_hyp_1400]
    nlinarith [pow_nonneg hS0 3]
  have hA : (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) ≤ S * (2 * S ^ 4) := by
    rw [h_le_hyp_1400]
    exact mul_le_mul hs (by linarith) (by positivity) hS0
  have h_subset_hyp_160 : 200 * w.artinGaloisDef_1328 * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) ≤ 200 * S * (S * (2 * S ^ 4)) := by
    have : 200 * w.artinGaloisDef_1328 * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) =
        (200 * w.artinGaloisDef_1328) * ((s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1)) := by ring
    rw [this]
    exact mul_le_mul (by linarith) hA (mul_nonneg hcard0 h_step_hyp_61424) (by linarith)
  have hmul : 200 * w.artinGaloisDef_1328 * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) * Real.log G ≤
      200 * S * (S * (2 * S ^ 4)) * S :=
    mul_le_mul h_subset_hyp_160 h_log_hyp_372 h_log_le_hyp_998 (by rw [show 200 * S * (S * (2 * S ^ 4)) = 400 * S ^ 6 by ring]; positivity)
  have h_eq_hyp_6194 : 200 * S * (S * (2 * S ^ 4)) * S = 400 * S ^ 7 := by ring
  linarith

end AnalyticZeroFree.Field.Quantitative
