module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodZmodEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
public import Proofs.CoreArithmetic.CoreArithmeticNs1798CoreArithmeticEq
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem artin_galois_prop_lem_2486 {Θ Λ : Type} {Y : towerBound → Θ} {Z : towerBound → Λ} (h : IsConvexMeasureEqPred184 Y Z) {u : w.A.M.F}
    (hu : ConvexMeasureConeNs2 Y u) : ConvexMeasureConeNs2 Z u := by
  intro r hr
  apply hu r
  funext ω
  exact h _ _ (congrFun hr ω)

theorem convex_measure_prop_lem_1392 (act : Γ → Δ → Γ) (ξ : ConvexMeasureNs1988 w Γ) (y : ConvexMeasureNs1988 w Δ) {κ : ℕ} (hκ : 1 ≤ κ) {δ : ℝ}
    (h : Le (fun (a : Fin κ → Γ) (d : Fin κ → Δ) k => act (a k) (d k)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin κ => ξ)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin κ => y) δ) :
    Le act ξ y (δ / √κ) := by
  classical
  have linear_recurrence_eq_lem_476 : Fin κ := ⟨0, hκ⟩
  have hb : ∀ d, Function.Bijective fun a => act a d := by
    intro d₀
    have polynomial_rings_eq_lem_496 := h.1 (fun _ => d₀)
    constructor
    · intro a b hab
      have e : (fun _ : Fin κ => a) = fun _ => b :=
        polynomial_rings_eq_lem_496.1 (funext fun _ => hab)
      exact congrFun e linear_recurrence_eq_lem_476
    · intro c
      obtain ⟨a, ha⟩ := polynomial_rings_eq_lem_496.2 (fun _ => c)
      exact ⟨a linear_recurrence_eq_lem_476, congrFun ha linear_recurrence_eq_lem_476⟩
  refine ⟨hb, fun A X h_log_hyp_334 => ?_⟩
  set act' : Γ × Δ → Γ × Δ := fun p => (act p.1 p.2, p.2) with h_step_hyp_40870
  have hb' : Function.Bijective act' := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ e
      simp only [h_step_hyp_40870, Prod.mk.injEq] at e
      obtain ⟨e1, rfl⟩ := e
      exact Prod.ext ((hb d).1 e1) rfl
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp [h_step_hyp_40870, ha]⟩
  have h_step_hyp_48842 : CoreArithmeticNs118 act' := convex_measure_eq_lem_4216 (Equiv.ofBijective act' hb')
  obtain ⟨h_eq_hyp_7248⟩ : Nonempty towerBound := inferInstance
  have : Nonempty (Γ × Δ) := ⟨(A h_eq_hyp_7248, X h_eq_hyp_7248)⟩
  obtain ⟨artinGaloisDef_162, -, h_step_hyp_53932⟩ := AnalyticZeroFree.Cone.CoreArithmeticNs1798.core_arithmetic_eq_lem_20714 h_log_hyp_334
  have hU : MatrixLinearNs1134 fun ω (k : Fin κ) => artinGaloisDef_162 k ω := h_step_hyp_53932 (Fin κ) Fin.valEmbedding
  obtain ⟨h_step_hyp_25466, h_step_hyp_26658⟩ := (convex_measure_iff_lem_316 (E := fun k : Fin κ => artinGaloisDef_162 k)).1 hU
  set f₁ : (towerBound → Γ × Δ) → w.A.M.F := fun E => (ConvexMeasureNs1988.box ξ y).Y E
  set f₂ : (towerBound → Γ × Δ) → w.A.M.F := fun E => (ConvexMeasureNs1988.box ξ y).Y (act' ∘ E)
  have h_step_hyp_37988 : Eqv f₁ := (ConvexMeasureNs1988.box ξ y).eqv
  have h_step_hyp_30326 : Eqv f₂ := Eqv.comp (ConvexMeasureNs1988.box ξ y).eqv h_step_hyp_48842
  have hconst : ∀ E : towerBound → Γ × Δ, MatrixLinearNs1134 E →
      dist (f₁ E) (f₂ E) ^ 2 = dist (f₁ fun o => (A o, X o)) (f₂ fun o => (A o, X o)) ^ 2 := by
    intro E hE
    rw [abs_le_lem_16, abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266,
      Eqv.integral_eq_lem_164 h_step_hyp_37988 h_step_hyp_37988 h_log_hyp_334 hE, Eqv.integral_eq_lem_164 h_step_hyp_30326 h_step_hyp_30326 h_log_hyp_334 hE, Eqv.integral_eq_lem_164 h_step_hyp_37988 h_step_hyp_30326 h_log_hyp_334 hE]
  have hfst : ∀ k : Fin κ, ConvexMeasureConeNs2 (artinGaloisDef_162 k) (ξ.Y fun o => (artinGaloisDef_162 k o).1) := fun k =>
    artin_galois_prop_lem_2486 (fun ω ω' e => by rw [e]) (ξ.fix _ (MatrixLinearNs1134.computable_eq_lem_10 (h_step_hyp_25466 k)))
  have hsnd : ∀ k : Fin κ, ConvexMeasureConeNs2 (artinGaloisDef_162 k) (y.Y fun o => (artinGaloisDef_162 k o).2) := fun k =>
    artin_galois_prop_lem_2486 (fun ω ω' e => by rw [e]) (y.fix _ (MatrixLinearNs1134.snd (h_step_hyp_25466 k)))
  have hact : ∀ k : Fin κ, ConvexMeasureConeNs2 (artinGaloisDef_162 k) (ξ.Y fun o => act (artinGaloisDef_162 k o).1 (artinGaloisDef_162 k o).2) := by
    intro k
    have hu : MatrixLinearNs1134 (act' ∘ artinGaloisDef_162 k) := (h_step_hyp_25466 k).comp h_step_hyp_48842
    refine artin_galois_prop_lem_2486 (Y := fun o => act (artinGaloisDef_162 k o).1 (artinGaloisDef_162 k o).2) (fun ω ω' e => by dsimp only; rw [e]) ?_
    exact ξ.fix _ (MatrixLinearNs1134.computable_eq_lem_10 hu)
  have hx : ∀ k : Fin κ, (ξ.Y fun o => (artinGaloisDef_162 k o).1) ∈ absDef_476 w.A (artinGaloisDef_162 k) := fun k =>
    ⟨hfst k, ξ.mean _ (MatrixLinearNs1134.computable_eq_lem_10 (h_step_hyp_25466 k))⟩
  have hx' : ∀ k : Fin κ, (y.Y fun o => (artinGaloisDef_162 k o).2) ∈ absDef_476 w.A (artinGaloisDef_162 k) := fun k =>
    ⟨hsnd k, y.mean _ (MatrixLinearNs1134.snd (h_step_hyp_25466 k))⟩
  have hx'' : ∀ k : Fin κ, (ξ.Y fun o => act (artinGaloisDef_162 k o).1 (artinGaloisDef_162 k o).2) ∈ absDef_476 w.A (artinGaloisDef_162 k) := fun k =>
    ⟨hact k, ξ.mean _ (MatrixLinearNs1134.computable_eq_lem_10 ((h_step_hyp_25466 k).comp h_step_hyp_48842))⟩
  have hu : ∀ k : Fin κ, f₁ (artinGaloisDef_162 k) ∈ absDef_476 w.A (artinGaloisDef_162 k) := fun k =>
    ⟨(ConvexMeasureNs1988.box ξ y).fix _ (h_step_hyp_25466 k), (ConvexMeasureNs1988.box ξ y).mean _ (h_step_hyp_25466 k)⟩
  have core_arithmetic_eq_lem_15176 : ∀ k : Fin κ, f₂ (artinGaloisDef_162 k) ∈ absDef_476 w.A (artinGaloisDef_162 k) := fun k =>
    ⟨artin_galois_prop_lem_2486 (Y := act' ∘ artinGaloisDef_162 k) (fun ω ω' e => by simp only [Function.comp, e])
      ((ConvexMeasureNs1988.box ξ y).fix _ ((h_step_hyp_25466 k).comp h_step_hyp_48842)), (ConvexMeasureNs1988.box ξ y).mean _ ((h_step_hyp_25466 k).comp h_step_hyp_48842)⟩
  obtain ⟨-, hr1⟩ := AnalyticZeroFree.sum_eq_lem_1954 w.A h_step_hyp_26658 hx hx'
  obtain ⟨-, norm_le_lem_480⟩ := AnalyticZeroFree.sum_eq_lem_1954 w.A h_step_hyp_26658 hx'' hx'
  obtain ⟨hd, -⟩ := AnalyticZeroFree.sum_eq_lem_1954 w.A h_step_hyp_26658 hu core_arithmetic_eq_lem_15176
  have h_step_hyp_39754 : MatrixLinearNs1134 fun o => ((fun k : Fin κ => (artinGaloisDef_162 k o).1), (fun k : Fin κ => (artinGaloisDef_162 k o).2)) :=
    hU.comp (convex_measure_eq_lem_4216 (Equiv.arrowProdEquivProdArrow _ _ _))
  have hP := h.2 _ _ h_step_hyp_39754
  have hP' : dist (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => f₁ (artinGaloisDef_162 k))
      (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => f₂ (artinGaloisDef_162 k)) ≤ δ := by
    have e1 : core_arithmetic_prop_lem_1546 Finset.univ (fun k : Fin κ => f₁ (artinGaloisDef_162 k)) =
        core_arithmetic_prop_lem_1546 Finset.univ (fun k : Fin κ => ξ.Y fun o => (artinGaloisDef_162 k o).1) ⊞₂
          core_arithmetic_prop_lem_1546 Finset.univ (fun k : Fin κ => y.Y fun o => (artinGaloisDef_162 k o).2) := hr1.symm
    have e2 : core_arithmetic_prop_lem_1546 Finset.univ (fun k : Fin κ => f₂ (artinGaloisDef_162 k)) =
        core_arithmetic_prop_lem_1546 Finset.univ (fun k : Fin κ => ξ.Y fun o => act (artinGaloisDef_162 k o).1 (artinGaloisDef_162 k o).2) ⊞₂
          core_arithmetic_prop_lem_1546 Finset.univ (fun k : Fin κ => y.Y fun o => (artinGaloisDef_162 k o).2) := norm_le_lem_480.symm
    rw [e1, e2]
    exact hP
  set D := dist (f₁ fun o => (A o, X o)) (f₂ fun o => (A o, X o))
  have hsum : dist (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => f₁ (artinGaloisDef_162 k))
      (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => f₂ (artinGaloisDef_162 k)) ^ 2 = κ * D ^ 2 := by
    rw [hd, Finset.sum_congr rfl fun (k : Fin κ) _ => hconst (artinGaloisDef_162 k) (h_step_hyp_25466 k), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have prop_fld_1244 : 0 ≤ δ := dist_nonneg.trans hP'
  have hsq : (κ : ℝ) * D ^ 2 ≤ δ ^ 2 := by
    rw [← hsum]
    exact pow_le_pow_left₀ dist_nonneg hP' 2
  have h_le_hyp_5262 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hs0 : 0 < √(κ : ℝ) := Real.sqrt_pos.2 h_le_hyp_5262
  have hD0 : 0 ≤ D := dist_nonneg
  have h_eq_hyp_1326 : D * √(κ : ℝ) ≤ δ := by
    refine (pow_le_pow_iff_left₀ (by positivity) prop_fld_1244 two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt h_le_hyp_5262.le, mul_comm]
    exact hsq
  show D ≤ δ / √(κ : ℝ)
  rw [le_div_iff₀ hs0]
  exact h_eq_hyp_1326

end ArtinDedekindLSeries.Full
