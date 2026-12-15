module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Mono
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618MonoPart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SubmoduleLe94

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232)

theorem CombinatoricsGraphNs232.convex_measure_le_of_log_prime_lem (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1) {E E' : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E') {τ₀ T : ℝ}
    (hτ : card_abs_prod_le_lem (fun ω => E ω ≠ E' ω) ≤ τ₀) (h_step_hyp_15398 : τ₀ ≤ 1 / 2) (hT : n * Real.log P ≤ T) :
    dist (w.cone_2 P n a E) (w.cone_2 P n a E') ≤ 4 * coreArithmeticDef_620 τ₀ T := by
  unfold CombinatoricsGraphNs232.cone_2
  split_ifs with h7
  · rw [(w.core P).convex_measure_eq_lem_1636.dist_eq]
    have hm := Cone.convex_measure_le_of_zmod_lem_106 (w.sys P h7) ha (ϱ := 1) (fun μ _ => polynomial_rings_lt_lem_106 0 μ) hE h_exp_le_hyp_114
    have h_step_hyp_52250 : Loc fun ω => E ω - E' ω := by
      obtain ⟨I, hI⟩ := hE.1
      obtain ⟨I', hI'⟩ := h_exp_le_hyp_114.1
      refine ⟨I ∪ I', fun x y hxy => ?_⟩
      have h1 := hI fun i hi => hxy i (by simp [hi])
      have h2 := hI' fun i hi => hxy i (by simp [hi])
      show E x - E' x = E y - E' y
      rw [h1, h2]
    have hpr : (card_abs_prod_le_lem fun ω => E ω - E' ω ≠ 0) = card_abs_prod_le_lem fun ω => E ω ≠ E' ω := by
      congr 1
      funext ω
      exact propext sub_ne_zero
    have hF := log_card_ne_lem_2 h_step_hyp_52250 (0 : ZMod ((P : ℕ) ^ n))
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hF
    have nat_deg_lt_fld_2 : 0 ≤ card_abs_prod_le_lem fun ω => E ω ≠ E' ω := measureReal_nonneg
    have hb : Real.binEntropy (card_abs_prod_le_lem fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨nat_deg_lt_fld_2, by linarith⟩ ⟨nat_deg_lt_fld_2.trans hτ, by linarith⟩ hτ
    have diff_on_diff_exists_lem_8 : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hmul : (card_abs_prod_le_lem fun ω => E ω ≠ E' ω) * (n * Real.log P) ≤ τ₀ * T :=
      mul_le_mul hτ hT diff_on_diff_exists_lem_8 (nat_deg_lt_fld_2.trans hτ)
    calc dist (primeZmodDef_20 (w.sys P h7) n a E) (primeZmodDef_20 (w.sys P h7) n a E')
        ≤ 4 * ((1 : ℝ≥0) : ℝ) * √(H fun ω => E ω - E' ω) := hm
      _ ≤ 4 * coreArithmeticDef_620 τ₀ T := by
        rw [NNReal.coe_one, mul_one, coreArithmeticDef_620]
        gcongr
        linarith
  · rw [dist_self]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem CombinatoricsGraphNs232.WittSubspaceNs1054.convex_measure_le_lem_586 {ω : ConvexMeasureNs10} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1)
    {q : ℕ} [NeZero q] {X : towerBound → ZMod q} {x : w.A.M.F} {e τ τ' ε T : ℝ} (h : w.WittSubspaceNs1054 ω n a X x e τ ε)
    (hex : ∀ P ∈ ω.S, ∃ E : towerBound → ZMod ((P : ℕ) ^ n), ConvexMeasureNs634 τ E (core_arithmetic_iff_lem_206 X))
    (hT : ∀ P ∈ ω.S, n * Real.log P ≤ T) (hτ : τ + τ' ≤ 1 / 2) :
    w.WittSubspaceNs1054 ω n a X x (e + 4 * coreArithmeticDef_620 (τ + τ') T) τ' ε := by
  unfold CombinatoricsGraphNs232.WittSubspaceNs1054 at h ⊢
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h le_rfl fun P hP hQ E' h_exp_le_hyp_114 => ?_
  obtain ⟨E, hE⟩ := hex P hP
  have hd := w.convex_measure_le_of_log_prime_lem P ha polynomial_rings_lt_lem_106 hE.deriv_norm_eventually_lem h_exp_le_hyp_114.deriv_norm_eventually_lem (hE.convex_measure_eq_zero_lem_774 h_exp_le_hyp_114) hτ (hT P hP)
  calc dist (w.A.primeDef_126 P x) (w.cone_2 P n a E')
      ≤ dist (w.A.primeDef_126 P x) (w.cone_2 P n a E) + dist (w.cone_2 P n a E) (w.cone_2 P n a E') := dist_triangle _ _ _
    _ ≤ e + 4 * coreArithmeticDef_620 (τ + τ') T := add_le_add (hQ E hE) hd

end AnalyticZeroFree
