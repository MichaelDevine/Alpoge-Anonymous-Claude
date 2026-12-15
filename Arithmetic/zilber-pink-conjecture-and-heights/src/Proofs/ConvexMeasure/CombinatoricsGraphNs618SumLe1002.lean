module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Cone

section h_step_hyp_59224
variable {σ Γ : Type} [Fintype σ] [DecidableEq σ]

theorem sum_le_lem_1002 (F : towerBound → σ → Γ) (hF : ∀ α, Loc fun ω => F ω α) : H F ≤ ∑ α, H fun ω => F ω α := by
  have key : ∀ s : Finset σ, H (fun ω (x : s) => F ω x) ≤ ∑ α ∈ s, H fun ω => F ω α := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hc : Loc fun _ : towerBound => () := ⟨∅, fun _ _ _ => rfl⟩
      have h0 := log_card_ne_lem_2 hc ()
      have hpr : card_abs_prod_le_lem (fun _ : towerBound => () ≠ ()) = 0 := by simp [card_abs_prod_le_lem]
      rw [hpr] at h0
      simp only [Real.binEntropy_zero, zero_mul, add_zero] at h0
      have h1 : H (fun ω (x : (∅ : Finset σ)) => F ω x) ≤ H fun _ : towerBound => () :=
        log_card_sum_le_lem_82 hc fun ω ω' _ => funext fun x => absurd x.2 (Finset.notMem_empty _)
      simpa using h1.trans h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hs : Loc fun ω (x : s) => F ω x := Loc.coreArithmeticDef_34 (Z := fun (x : s) ω => F ω x) fun x => hF x
      have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (fun ω (x : (insert a s : Finset σ)) => F ω x)
          (mvpoly_poly_eq_lem_28 (fun ω => F ω a) fun ω (x : s) => F ω x) := by
        intro ω ω' h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        funext ⟨x, hx⟩
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact h1
        · exact congrFun h2 ⟨x, hx'⟩
      calc H (fun ω (x : (insert a s : Finset σ)) => F ω x)
          ≤ H (mvpoly_poly_eq_lem_28 (fun ω => F ω a) fun ω (x : s) => F ω x) := log_card_sum_le_lem_82 ((hF a).mvpoly_poly_eq_lem_28 hs) h_eq_hyp_9734
        _ ≤ H (fun ω => F ω a) + H (fun ω (x : s) => F ω x) := convex_measure_le_lem_106 (hF a) hs
        _ ≤ _ := by linarith
  calc H F ≤ H (fun ω (x : (Finset.univ : Finset σ)) => F ω x) :=
        log_card_sum_le_lem_82 (Loc.coreArithmeticDef_34 (Z := fun (x : (Finset.univ : Finset σ)) ω => F ω x) fun x => hF x)
          fun ω ω' h => funext fun α => congrFun h ⟨α, Finset.mem_univ α⟩
    _ ≤ _ := key _

theorem core_arithmetic_eq_of_prime_zmod_lem_6 {m : ℕ} [NeZero m] {i j : σ} (hij : i ≠ j) {E : σ → towerBound → ZMod m}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (s : ZMod m) : MatrixLinearNs1134 fun ω α => zmodZmodDef_24 E i j s α ω := by
  let e : (σ → ZMod m) ≃ (σ → ZMod m) :=
    { toFun := fun x => Function.update x i (x i + s * x j)
      invFun := fun x => Function.update x i (x i - s * x j)
      left_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h] }
  have h := convex_measure_eq_lem_4042 hE e
  convert h using 1
  funext ω α
  by_cases h : α = i
  · subst h; simp [e, zmodZmodDef_24, Function.update_of_ne hij.symm]
  · simp [e, zmodZmodDef_24, Function.update_of_ne h]

end h_step_hyp_59224

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_le_of_zmod_lem_22 {n : ℕ} (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, ConvexMeasureNs1910 n (b α)) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : ∀ α, ∀ μ ∈ matrix_linear_eq_lem_80 p, b α 0 μ ≤ ϱ) {i j : σ} (hij : i ≠ j) {E E'' : σ → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (h_step_hyp_398 : MatrixLinearNs1134 fun ω α => E'' α ω) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ∀ (s : ZMod (p ^ n)) α, card_abs_prod_le_lem (fun ω => zmodZmodDef_24 E i j s α ω ≠ zmodZmodDef_24 E'' i j s α ω) ≤ ε)
    (s : ℤ) :
    dist (zmodDef_344 S n b E i j s) (zmodDef_344 S n b E'' i j s) ≤
      4 * ϱ * (√(Fintype.card σ) * coreArithmeticDef_620 ε (n * Real.log p)) := by
  have h₁ := core_arithmetic_eq_of_prime_zmod_lem_6 hij hE (s : ZMod (p ^ n))
  have h₂ := core_arithmetic_eq_of_prime_zmod_lem_6 hij h_step_hyp_398 (s : ZMod (p ^ n))
  refine (convex_measure_le_of_zmod_lem_174 S hb h_lt_hyp_82 h₁ h₂).trans ?_
  gcongr
  rw [coreArithmeticDef_620, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hloc : ∀ α, Loc fun ω => zmodZmodDef_24 E i j (s : ZMod (p ^ n)) α ω -
      zmodZmodDef_24 E'' i j (s : ZMod (p ^ n)) α ω := fun α =>
    (h₁.1.mvpoly_poly_eq_lem_28 h₂.1).comp fun x : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) => x.1 α - x.2 α
  refine (sum_le_lem_1002 _ hloc).trans ?_
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have diff_on_diff_exists_lem_8 : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  calc ∑ α, H (fun ω => zmodZmodDef_24 E i j (s : ZMod (p ^ n)) α ω - zmodZmodDef_24 E'' i j (s : ZMod (p ^ n)) α ω)
      ≤ ∑ _α : σ, (Real.binEntropy ε + ε * (n * Real.log p)) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (log_card_ne_lem_2 (hloc α) 0).trans ?_
        have hq : card_abs_prod_le_lem (fun ω => zmodZmodDef_24 E i j (s : ZMod (p ^ n)) α ω -
            zmodZmodDef_24 E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) ≤ ε := by
          simpa only [ne_eq, sub_eq_zero] using h (s : ZMod (p ^ n)) α
        have polynomial_rings_eq_lem_1442 : 0 ≤ card_abs_prod_le_lem (fun ω => zmodZmodDef_24 E i j (s : ZMod (p ^ n)) α ω -
            zmodZmodDef_24 E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) := by
          unfold card_abs_prod_le_lem; exact MeasureTheory.measureReal_nonneg
        rw [hcard]
        gcongr
        exact Real.binEntropy_strictMonoOn.monotoneOn ⟨polynomial_rings_eq_lem_1442, by linarith⟩ ⟨hε, by linarith⟩ hq
    _ = Fintype.card σ * (Real.binEntropy ε + ε * (n * Real.log p)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_le_of_zmod_lem_26 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N z r) ^ 2 - norm_integral_eq_of_measurable_lem (zmodDef_6 p N z' r) ^ 2 ≤
      (∑ v ∈ N, dist (z v) (z' v)) * ∑ v ∈ N, (norm_integral_eq_of_measurable_lem (z v) + norm_integral_eq_of_measurable_lem (z' v)) := by
  have hd := ConvexMeasureFrameNs.sum_le_lem_1458 N r (z := z) (z' := z')
  have hn : ∀ y : OnePoint (ZMod p) → M.F, norm_integral_eq_of_measurable_lem (zmodDef_6 p N y r) ≤ ∑ v ∈ N, norm_integral_eq_of_measurable_lem (y v) := fun y => by
    have h := ConvexMeasureFrameNs.sum_le_lem_1458 N r (z := y) (z' := fun _ => 0)
    rw [ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662] at h
    exact h
  have ha := hn z
  have hb := hn z'
  have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (zmodDef_6 p N z' r) := dist_nonneg
  have h_deriv_hyp_28 : 0 ≤ norm_integral_eq_of_measurable_lem (zmodDef_6 p N z r) := dist_nonneg
  have h_eq_hyp_6180 : norm_integral_eq_of_measurable_lem (zmodDef_6 p N z r) - norm_integral_eq_of_measurable_lem (zmodDef_6 p N z' r) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
    have := dist_triangle (zmodDef_6 p N z r) (zmodDef_6 p N z' r) 0
    unfold norm_integral_eq_of_measurable_lem
    linarith
  rw [Finset.sum_add_distrib]
  have hD : 0 ≤ ∑ v ∈ N, dist (z v) (z' v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  nlinarith [mul_le_mul_of_nonneg_right h_eq_hyp_6180 (add_nonneg h_deriv_hyp_28 h0), mul_le_mul_of_nonneg_left (add_le_add ha hb) hD]

end AnalyticZeroFree
