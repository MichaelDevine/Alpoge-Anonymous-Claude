module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Trunc
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart17

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace CoreArithmeticNs884

theorem artin_galois_prop_lem_2674 (hR : IsPrimeCardExistsPred2) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (Lp : ℕ) (t : TowerConstants g Lp)
    (L : CoreArithmeticNs884) (G₀ e₀ ε₀ : ℝ), L.MatrixLinearNs364 c sc g t G₀ e₀ ε₀ →
    ∀ (MatrixLinearNs1768 : ∀ r k, w.ArtinGaloisNs814 sc.ω (L.CoreArithmeticNs3984 k) sc.n (t.trunc r).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
      (MatrixLinearNs1444 : ∀ r k, w.ArtinGaloisNs814 sc.ω (L.M k) sc.n (t.trunc r).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀),
      dist ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • L.coreArithmeticDef_534 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1444))
          ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤
        L.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := core_arithmetic_prop_lem_3194 hR
  exact ⟨c, fun w sc g Lp t L G₀ e₀ ε₀ hF MatrixLinearNs1768 MatrixLinearNs1444 => L.core_arithmetic_prop_lem_1056 w t hF L.matrix_linear_mem_of_mvpoly_poly_lem_134 L.M MatrixLinearNs1768 MatrixLinearNs1444
    (fun j hj => L.core_arithmetic_le_lem_5482 hj.le) (fun j hj => L.core_arithmetic_le_lem_558 hj.le)
    (fun k hk => (hc w sc g Lp t L G₀ e₀ ε₀ hF k hk).1)⟩

theorem artin_galois_lt_lem_260 (hR : IsPrimeCardExistsPred2) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (Lp : ℕ) (t : TowerConstants g Lp)
    (L : CoreArithmeticNs884) (G₀ e₀ ε₀ : ℝ), L.MatrixLinearNs364 c sc g t G₀ e₀ ε₀ →
    ∀ (MatrixLinearNs1768 : ∀ r k, w.ArtinGaloisNs814 sc.ω (L.CoreArithmeticNs3984 k) sc.n (t.trunc r).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀) (γ : convexMeasureDef_312),
      (∀ k < L.n, convex_measure_eq_lem_1760 γ (L.X k) = mvpolyPolyDef_12 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * core_arithmetic_iff_lem_206 L.R ω) →
      dist ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • (γ • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768)))
          ((w.A.pl L.q₀).nu_2 (g.β.toNNReal • L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤
        2 * L.n * g.β / sc.T + 20 * L.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := core_arithmetic_prop_lem_3194 hR
  refine ⟨c, fun w sc g Lp t L G₀ e₀ ε₀ hF MatrixLinearNs1768 γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos L.n with core_arithmetic_le_lem_1142 | hnpos
  · have h0 : L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768 = 0 := by simp [matrixLinearDef_1008, core_arithmetic_le_lem_1142, core_arithmetic_prop_lem_1546]
    rw [h0, convex_measure_eq_zero_lem_972]
    simp [core_arithmetic_le_lem_1142]
  obtain ⟨γ₀, h_step_hyp_7804, -, -, -, h_step_hyp_13934⟩ := L.convex_measure_ne_lem_28
  let ν : w.A.M.F → w.A.X L.q₀ := fun y => (w.A.pl L.q₀).nu_2 (g.β.toNNReal • y)
  have h_step_hyp_44990 : ∀ (h : convexMeasureDef_312) (y : w.A.M.F), ν (h • y) = h • ν y := by
    intro h y
    show (w.A.pl L.q₀).nu_2 (g.β.toNNReal • h • y) = h • (w.A.pl L.q₀).nu_2 (g.β.toNNReal • y)
    rw [(smul_comm h g.β.toNNReal y).symm]
    exact (w.A.convex_measure_eq_lem_3856 L.q₀ h (g.β.toNNReal • y) 0 Chain2.o).1
  let x₀ := L.matrixLinearDef_1008 w (fun r => (t.trunc r).convex_measure_eq_lem_2594) MatrixLinearNs1768
  let S₀ := core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (MatrixLinearNs1768 (L.n - k) k).Y (matrixLinearDef_666 (L.CoreArithmeticNs3984 k) (L.small (L.coreArithmeticDef_1846 0) k))
  let S₁ := core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (MatrixLinearNs1768 (L.n - k) k).Y (matrixLinearDef_666 (L.CoreArithmeticNs3984 k) (L.small (L.coreArithmeticDef_1846 1) k))
  let P₁ := core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (MatrixLinearNs1768 (L.n - k) k).Y (convex_measure_eq_lem_1760 γ₀ (convex_measure_eq_lem_1760 γ (L.X k)))
  have h_step_hyp_592 : L.small (L.coreArithmeticDef_1846 0) = L.small (fun _ => 0) := by
    congr 1
    funext ω
    simp [coreArithmeticDef_1846]
  have h_eq_hyp_2056 : γ₀ • x₀ = S₀ := by
    show γ₀ • core_arithmetic_prop_lem_1546 _ _ = _
    rw [abs_eq_lem_178]
    refine convex_measure_eq_lem_5068 _ fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [(MatrixLinearNs1768 (L.n - k) k).eqv γ₀ (L.X k) (L.artin_galois_eq_lem_5580 hk'), h_step_hyp_7804 k hk', h_step_hyp_592]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • core_arithmetic_prop_lem_1546 _ _ = _
    rw [abs_eq_lem_178, abs_eq_lem_178]
    refine convex_measure_eq_lem_5068 _ fun k hk => ?_
    have hu := L.artin_galois_eq_lem_5580 (Finset.mem_range.1 hk)
    rw [(MatrixLinearNs1768 (L.n - k) k).eqv γ (L.X k) hu, (MatrixLinearNs1768 (L.n - k) k).eqv γ₀ _ (hu.convex_measure_eq_lem_1760 γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← h_eq_hyp_2056, h_step_hyp_44990 γ₀ (γ • x₀), h_step_hyp_44990 γ₀ x₀, _root_.dist_smul]
  have h_step_hyp_47216 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (MatrixLinearNs1768 (L.n - k) k).Y (matrixLinearDef_666 (L.CoreArithmeticNs3984 k) (L.small (L.coreArithmeticDef_1846 c') k))))
        (ν x₀) ≤ L.n * g.β / sc.T := by
    intro c' hc'
    let v : ℕ → towerBound → ℤ := fun j => if j = L.n then core_arithmetic_iff_lem_206 L.R else L.small (L.coreArithmeticDef_1846 c') j
    have core_arithmetic_eq_lem_15176 : ∀ j < L.n, v j = L.small (L.coreArithmeticDef_1846 c') j := fun j hj => if_neg (by omega)
    have key := L.core_arithmetic_prop_lem_1056 w t hF v L.CoreArithmeticNs3984 MatrixLinearNs1768 MatrixLinearNs1768
      (fun j hj => by rw [core_arithmetic_eq_lem_15176 j hj]; exact L.core_arithmetic_eq_lem_3608 hc' hj)
      (fun j hj => by rw [core_arithmetic_eq_lem_15176 j hj]; exact L.core_arithmetic_eq_lem_14672 hc' hj)
      (fun k hk x x' h1 h2 => (hc w sc g Lp t L G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1 (by rw [core_arithmetic_eq_lem_15176 k hk] at h2; exact h2))
    rwa [convex_measure_eq_lem_5068 (Finset.range L.n) fun k hk => by rw [core_arithmetic_eq_lem_15176 k (Finset.mem_range.1 hk)]] at key
  have h_eq_hyp_8354 : ∀ y : w.A.M.F, y = P₁ ∨ y = S₁ → (g.β.toNNReal • y).integrable_integral_eq_of_tendsto_lem = 0 := by
    rintro y (rfl | rfl) <;> rw [FilteredRingGrading.integral_le_lem_12, convex_measure_eq_zero_lem_466 _ _ fun k hk => ?_, mul_zero]
    · exact (MatrixLinearNs1768 (L.n - k) k).mean _ ((L.artin_galois_eq_lem_5580 (Finset.mem_range.1 hk)).convex_measure_eq_lem_1760 γ |>.convex_measure_eq_lem_1760 γ₀)
    · exact (MatrixLinearNs1768 (L.n - k) k).mean _ (L.core_arithmetic_eq_lem_3608 (Or.inr rfl) (Finset.mem_range.1 hk))
  have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.val_fld_5168.le
  have h_eq_hyp_2426 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) := by
    have h1 := ((w.A.pl L.q₀).abs_eq_zero_lem_218 (g.β.toNNReal • P₁) (g.β.toNNReal • S₁)).1
    rw [core_arithmetic_eq_zero_lem_808 (h_eq_hyp_8354 _ (Or.inl rfl)), core_arithmetic_eq_zero_lem_808 (h_eq_hyp_8354 _ (Or.inr rfl)), CoreArithmeticNs3666.convex_measure_eq_zero_lem, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (L.convex_measure_prop_lem_1230 w t hF hnpos MatrixLinearNs1768 γ γ₀ hγ h_step_hyp_13934) g.val_fld_5168.le)
  have h1 := h_step_hyp_47216 1 (Or.inr rfl)
  have h0 := h_step_hyp_47216 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ L.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
  have h_lt_hyp_316 : 0 ≤ g.β := g.val_fld_5168.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + L.n * g.β / sc.T + L.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        gcongr
    _ ≤ 2 * L.n * g.β / sc.T + 20 * L.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * L.n * sc.e * g.β := by nlinarith [mul_nonneg he h_lt_hyp_316]
        have e2 : 2 * L.n * g.β / sc.T = L.n * g.β / sc.T + L.n * g.β / sc.T := by ring
        linarith

end CoreArithmeticNs884
end AnalyticZeroFree
