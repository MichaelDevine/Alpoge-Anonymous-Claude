module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618GaloisPrime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart31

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

private theorem convex_measure_prop_lem_1242 (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : Fin 2 → towerBound → 𝓞 L) :
    w.ConvexMeasureNs1088 ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (Ext.IsRat.mvpoly_poly_eq_lem_20).mono (pow_nonneg hS 3) le_rfl, fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
  have hz : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ((0 : Nat.Primes → Fin 2 → ℕ → ℝ → ℝ≥0) P) E = 0 := w.combinatoricsGraphDef_32.convex_measure_eq_zero_of_zmod_lem_26 P h7 hE.1
  rw [hz]
  change norm_integral_eq_of_measurable_lem (w.zmodZmodDef P 0) ≤ 0
  unfold CombinatoricsGraphNs232.zmodZmodDef
  split_ifs
  · rw [(ConvexMeasureReductionNs.convex_measure_eq_lem_1674 _ _ 0).2, convex_measure_iff_lem_362]
  · rw [convex_measure_iff_lem_362]

private theorem convex_measure_prop_of_prime_lem_8 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → Fin 2 → ℕ → ℝ → ℝ≥0}
    {V : Fin 2 → towerBound → 𝓞 L} {B B' e e' : ℝ} (h : w.ConvexMeasureNs1088 ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.ConvexMeasureNs1088 ω S n a V B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono le_rfl hB, hf, hs.trans he, hd⟩

theorem CombinatoricsGraphNs232.convex_measure_prop_of_measurable_lem_100 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {V : Fin 2 → towerBound → 𝓞 L} {γ : ℝ → ℝ} (h_step_hyp_26646 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e)
    (he : e ≤ 1) {N i₀ : ℕ} (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, card_exists_lem_2 γ e r i μ = 0)
    (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ} (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : w.IsConvexMeasureLePred88 ω S G n V)
    (core_arithmetic_exists_lem_630 : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.ConvexMeasureNs1088 ω S n (fun _ => ![card_exists_lem_2 γ e r, card_exists_lem_2 γ e r]) V B e' →
        w.ConvexMeasureNs1088 ω S n (fun _ => ![convexMeasureDef_308 γ e (card_exists_lem_2 γ e r), convexMeasureDef_146 e (card_exists_lem_2 γ e r)]) V (B + h) (e' + 2 / S)) :
    w.ConvexMeasureNs1088 ω S n (fun _ => ![card_exists_lem_2 γ e N, card_exists_lem_2 γ e N]) V (N * (h + S ^ 30)) (4 * N / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hT : 0 ≤ h + S ^ 30 := add_nonneg hh (pow_nonneg hS.le 30)
  have key : ∀ r, r ≤ N →
      w.ConvexMeasureNs1088 ω S n (fun _ => ![card_exists_lem_2 γ e r, card_exists_lem_2 γ e r]) V (r * (h + S ^ 30)) (4 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      have h0 : (fun _ : Nat.Primes => ![card_exists_lem_2 γ e 0, card_exists_lem_2 γ e 0]) = 0 := by
        rw [convex_measure_eq_zero_lem_788]
        funext P k
        fin_cases k <;> rfl
      rw [h0]
      exact convex_measure_prop_of_prime_lem_8 (convex_measure_prop_lem_1242 w ω hS.le n V) (by simp) (by simp)
    | succ r ih =>
      intro hr
      have hrN : r < N := by omega
      have hr1 : (r : ℝ) + 1 ≤ N := by exact_mod_cast hrN
      have hB0 : 0 ≤ (r : ℝ) * (h + S ^ 30) := mul_nonneg (Nat.cast_nonneg r) hT
      have hBN : (r : ℝ) * (h + S ^ 30) + h + S ^ 30 ≤ N * (h + S ^ 30) := by
        have := mul_le_mul_of_nonneg_right hr1 hT
        linarith
      have h_le_hyp_14602 : 0 ≤ S ^ 30 := pow_nonneg hS.le 30
      have h1 := ih (by omega)
      have h2 := core_arithmetic_exists_lem_630 r hrN _ _ hB0 (by linarith) le_rfl h1
      have hzr := hz r hrN
      have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ i μ, ((convexMeasureDef_308 γ e (card_exists_lem_2 γ e r) i μ : ℝ≥0) : ℝ) ≤ S := by
        intro i μ
        rw [convex_measure_eq_lem_2642]
        refine (CoreArithmeticNs3406.core_arithmetic_le_lem_2502 (fun j => CoreArithmeticNs3406.convex_measure_le_lem_4164 (hγ μ) he₀ r j) (hγ μ) he₀ (by positivity) i).trans ?_
        linarith
      have he1 : 4 * (r : ℝ) / S + 2 / S ≤ 1 := by
        rw [← add_div, div_le_one hS]
        linarith
      have h3 := hswap _ _ _ _ (convex_measure_prop_of_measurable_lem_110 h_step_hyp_26646 hγ he₀ hi₀ hzr) (convex_measure_prop_of_measurable_lem_82 h_step_hyp_26646 hγ he₀ hi₀ hzr) supp_coeff_le_of_mvpoly_poly_lem_80
        (convex_measure_le_lem_3876 he₀ r) (by linarith) he1 h2
      rw [convex_measure_eq_lem_3590] at h3
      exact convex_measure_prop_of_prime_lem_8 h3 (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  exact key N le_rfl

theorem CombinatoricsGraphNs232.convex_measure_prop_of_measurable_lem_102 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {V : Fin 2 → towerBound → 𝓞 L} {γ : ℝ → ℝ} (h_step_hyp_26646 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e)
    (he : e ≤ 1) {N i₀ : ℕ} (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, card_exists_lem_2 γ e r i μ = 0)
    (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ} (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : w.IsConvexMeasureLePred88 ω S G n V)
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (h_eq_hyp_3552 : w.IsConvexMeasureLePred152 ω S G n V β q)
    (core_arithmetic_exists_lem_630 : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.ConvexMeasureNs1088 ω S n (fun _ => ![card_exists_lem_2 γ e r, card_exists_lem_2 γ e r]) V B e' →
        w.ConvexMeasureNs1088 ω S n (fun _ => ![convexMeasureDef_308 γ e (card_exists_lem_2 γ e r), convexMeasureDef_146 e (card_exists_lem_2 γ e r)]) V (B + h) (e' + 2 / S)) :
    w.ConvexMeasureNs74 ω S n (fun _ (_ : Unit) => card_exists_lem_2 γ e N) β (fun _ : Unit => q) (N * (h + S ^ 30) + S ^ 30)
      ((4 * N + 1) / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hA := w.convex_measure_prop_of_measurable_lem_100 hreg h_step_hyp_26646 hγ he₀ he hi₀ hz hN hh hG hswap core_arithmetic_exists_lem_630
  have hst : ConvexMeasureNs1910 n (card_exists_lem_2 γ e N) := convex_measure_prop_of_measurable_lem_64 h_step_hyp_26646 hγ he₀ hi₀ (convex_measure_eq_zero_lem_1092 he₀ hz)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ i μ, ((card_exists_lem_2 γ e N i μ : ℝ≥0) : ℝ) ≤ S := by
    intro i μ
    rw [convex_measure_eq_lem_4648]
    have := CoreArithmeticNs3406.convex_measure_le_lem_4164 (hγ μ) he₀ N i
    linarith
  have he1 : 4 * (N : ℝ) / S ≤ 1 := by
    rw [div_le_one hS]
    linarith
  have hx := h_eq_hyp_3552 _ _ _ _ hst hst supp_coeff_le_of_mvpoly_poly_lem_80 le_rfl hG he1 hA
  rw [add_div]
  exact hx

end AnalyticZeroFree.Field.Quantitative
