module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MvpolyPoly60
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodEqPrime
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasure306

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

open Classical in
theorem combinatorics_graph_eq_of_zmod_lem_4 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (z : Fin k → W.M.F) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') (hz : ∀ v, z v = x (c v)) (u : ℤ) :
    IsConvexMeasureExistsPred82 p c z u = zmodDef_6 p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (IsPrimeExistsPred20 x)
      ((u : ZMod p) : OnePoint (ZMod p)) := by
  have h_inj_hyp_216 : Function.Injective (algebraMap (ZMod p) (AlgClosureLoc6 p)) := (algebraMap (ZMod p) (AlgClosureLoc6 p)).injective
  have hcast : ∀ n : ℤ, linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
    intro n
    simp [linear_recurrence_le_lem, map_intCast]
  unfold IsConvexMeasureExistsPred82 zmodDef_6
  rw [hcast u]
  have hN : (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))).map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) =
      Finset.univ.image fun v => ((c v : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply convex_measure_eq_zero_lem_892
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
  have hex : ∃ i', ((c i' : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = ((c i : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := ⟨i, rfl⟩
  rw [dite_cond_eq_true (eq_true hex)]
  have hi : hex.choose = i := by
    apply hc
    have h2 : ((c hex.choose : AlgClosureLoc6 p)) = (c i : AlgClosureLoc6 p) := OnePoint.coe_injective hex.choose_spec
    apply h_inj_hyp_216
    simpa [map_intCast] using h2
  rw [hi, hz i]
  have hinv : Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) ((c i : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective _
  simp only [hinv, IsPrimeExistsPred20, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem combinatorics_graph_prop_of_log_prime_lem_2 (w : CombinatoricsGraphNs232) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {T MatrixLinearNs540 e₁ e : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    (j : σ₁) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (h_step_hyp_1058 : 1 ≤ MatrixLinearNs540) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) {k : ℕ}
    (hk : 3 ≤ k) (val_fld_2332 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ MatrixLinearNs540 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun ω α => E α ω) (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.A.M.F)
    (val_fld_5684 : ∀ v, dist (w.A.primeDef_126 P (z v)) (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : ℤ) (x : w.A.M.F)
    (hx : dist (w.A.primeDef_126 P x) (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (u : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => w.A.primeDef_126 P (z v)) u) (w.A.primeDef_126 P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * MatrixLinearNs540 * T + k * e := by
  classical
  have := (w.core P).dense
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  set x' : ℤ → (w.core P).W'.M.F := zmodDef_344 (w.sys P h7) n b E none (some (.inr j)) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have h_step_hyp_51838 : OnePoint.infty ∉ N := by
    simp [hN]
  have h_le_hyp_8198 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → 1 ≤ μ := by
    intro m μ hd
    by_cases h0 : b none m μ = 0
    · have h1 : b (some (.inr j)) m μ ≠ 0 := by
        intro h1
        apply hd
        simp [h0, h1]
      exact (hsupp _ m μ h1).1.le
    · exact (hsupp _ m μ h0).1.le
  have hw := core_arithmetic_prop_of_log_card_lem_4 (w.sys P h7) j b N w.matrix_linear_mem_lem_64 hT hn hcard hb val_fld_3706 hsupp hint h_step_hyp_51838 (hNcard ▸ hk)
    (lo := 1) (hi := MatrixLinearNs540) (fun m μ hd => ⟨⟨h_le_hyp_8198 m μ hd, (val_fld_2332 m μ hd).1⟩, by rw [hNcard]; exact (val_fld_2332 m μ hd).2.1,
      (val_fld_2332 m μ hd).2.2⟩) one_pos h_step_hyp_1058 le_rfl E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, h_step_hyp_14234⟩ := hw
  have h_inj_hyp_216 : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have h_ncard_lt_hyp : ∀ s : ℤ, w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).convexMeasureDef_4 (x' s) := by
    intro s
    rw [CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_6 w P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (val_fld_5684 ⟨0, core_arithmetic_exists_lem_758⟩)
  have e1 : dist (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => w.A.primeDef_126 P (z v)) u)
      (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => (w.core P).convexMeasureDef_4 (x' (c v))) u) ≤ k * e₁ := by
    unfold IsConvexMeasureExistsPred82
    refine (sum_eq_zero_lem_60 _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v core_arithmetic_eq_lem_15176
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← h_ncard_lt_hyp]
          exact val_fld_5684 _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => (w.core P).convexMeasureDef_4 (x' (c v))) u)
      ((w.core P).convexMeasureDef_4 ((k : ℝ≥0) • x' u)) ≤ 2 * MatrixLinearNs540 * T := by
    rw [← convex_measure_eq_of_inj_zmod_lem_4 (w.core P) c h_inj_hyp_216, (w.core P).convex_measure_eq_lem_1636.dist_eq,
      combinatorics_graph_eq_of_zmod_lem_4 c hc (fun v => x' (c v)) x' hcong (fun v => rfl) u]
    have h := h_step_hyp_14234 u
    rwa [hNcard] at h
  have matrix_linear_eq_lem_9940 : dist ((w.core P).convexMeasureDef_4 ((k : ℝ≥0) • x' u)) (w.A.primeDef_126 P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).convexMeasureDef_4 ((k : ℝ≥0) • x' u) = (k : ℝ≥0) • (w.core P).convexMeasureDef_4 (x' u) := by
      simp only [Core.convexMeasureDef_4]
      exact ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 _ _ _ _
    rw [hi, MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm, ← h_ncard_lt_hyp]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => w.A.primeDef_126 P (z v)) u) (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => (w.core P).convexMeasureDef_4 (x' (c v))) u) +
        dist (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => (w.core P).convexMeasureDef_4 (x' (c v))) u) ((w.core P).convexMeasureDef_4 ((k : ℝ≥0) • x' u)) +
        dist ((w.core P).convexMeasureDef_4 ((k : ℝ≥0) • x' u)) (w.A.primeDef_126 P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * MatrixLinearNs540 * T + k * e := by linarith

end AnalyticZeroFree
