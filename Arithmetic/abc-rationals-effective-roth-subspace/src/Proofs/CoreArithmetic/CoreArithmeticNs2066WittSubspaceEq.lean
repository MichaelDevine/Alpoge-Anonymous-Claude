import Proofs.MatrixLinear.CoreArithmeticNs2066MatrixLinearNs2816
import Proofs.ConvexMeasure.ConvexMeasureIndexNsIndexConvexMeasureIff

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs2066

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ExplicitBounds.CoreArithmeticNs3958

private theorem witt_subspace_eq_of_zmod_lem_6 {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) {α γ : σ}
    (coeff_ne_zero_of_val_lem : α ≠ γ) {b : ZMod (p ^ n)} (hb : IsUnit b) (c : ZMod (p ^ n)) :
    MatrixLinearNs1134 fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  convert hE.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 (ConvexMeasureIndexNs.polyDef_76 α γ b c)
    (ConvexMeasureIndexNs.surj_prop_lem_42 coeff_ne_zero_of_val_lem hb c)) using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [ConvexMeasureIndexNs.polyDef_76]
  · simp [ConvexMeasureIndexNs.polyDef_76, hδ]

def IsPrimeZmodNePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (κ κ₁ : ℝ)
      (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → towerBound → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    ZmodZmodStruct ζ κ κ₁ l → IsPolynomialRingsEqPred228 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → MatrixLinearNs1134 (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v)
        (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (primeDef_4 (K := AlgebraicClosure (ZMod p)) p (fun v => zmodZmodDef_250 (N v : ZMod p)) u
        (zmodZmodDef_250 ((s₁ : ZMod p) / s₂))) ≤ b →
    let artinGaloisDef_162 := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := norm_integral_eq_of_measurable_lem (ζ E a)
    let δ := k * e₀ + b
    let μ := mass_2 n κ (fun j => a (α, j)) - mass_2 n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ tensorLiouvilleDef_126 x (ζ artinGaloisDef_162 a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ artinGaloisDef_162 a) ≤ δ / k + √(2 * μ / k) ∧
      norm_integral_eq_of_measurable_lem x ≤ k * r + δ

theorem zmod_ne_zero_lem_118 : IsPrimeZmodNePred := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn coeff_ne_zero_of_val_lem hk hE hN hs₂ hu hx
  dsimp only
  have h_zmod_ne_zero_hyp_8 : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hunit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => (N v : ZMod (p ^ n))) (s₂ : ZMod (p ^ n)) (s₁ : ZMod (p ^ n))
    ((s₁ : ZMod p) / s₂) hE (by simpa only [CoreArithmeticNs1622.inj_zmod_eq_lem_12 hn] using hN) hunit
    (by rw [CoreArithmeticNs1622.inj_zmod_eq_lem_12 hn, CoreArithmeticNs1622.inj_zmod_eq_lem_12 hn, div_mul_cancel₀ _ h_zmod_ne_zero_hyp_8])
  simp only [CoreArithmeticNs1622.inj_zmod_eq_lem_12 hn] at bound
  have h_le_hyp_3910 : ∀ v, MatrixLinearNs1134 fun ω δ =>
      Function.update E α (fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using witt_subspace_eq_of_zmod_lem_6 hE coeff_ne_zero_of_val_lem isUnit_one (N v : ZMod (p ^ n))
  have h_step_hyp_16176 := CoreArithmeticNs1622.core_arithmetic_eq_of_zmod_lem_60 hζ (witt_subspace_eq_of_zmod_lem_6 hE coeff_ne_zero_of_val_lem hunit (s₁ : ZMod (p ^ n))) hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a
  set s := zmodZmodDef_250 ((s₁ : ZMod p) / (s₂ : ZMod p))
  set h := primeDef_4 (K := AlgebraicClosure (ZMod p)) p (fun v => zmodZmodDef_250 (N v : ZMod p)) z s
  have hinj : Function.Injective fun v => zmodZmodDef_250 (N v : ZMod p) :=
    CoreArithmeticNs1622.inj_zmod_eq_lem.comp hN
  have h_le_hyp_13024 : norm_integral_eq_of_measurable_lem h ≤ k * norm_integral_eq_of_measurable_lem (ζ E a) := (sum_le_of_inj_lem_14 W.mass p hinj z z s).2.trans_eq <| by
    simp [z, CoreArithmeticNs1622.core_arithmetic_eq_of_zmod_lem_60 hζ (h_le_hyp_3910 _) hE a]
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  have h_step_hyp_47996 : dist x h ≤ k * e₀ + b := by
    linarith [(sum_le_of_inj_lem_14 W.mass p hinj u z s).1,
      dist_triangle x (primeDef_4 (K := AlgebraicClosure (ZMod p)) p (fun v => zmodZmodDef_250 (N v : ZMod p)) u s) h]
  have hip : k * norm_integral_eq_of_measurable_lem (ζ E a) ^ 2 - (mass_2 n κ (fun j => a (α, j)) - mass_2 n κ (fun j => a (γ, j)) + e)
      ≤ tensorLiouvilleDef_126 h (ζ (Function.update E α fun ω =>
        (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω) a) := by
    linarith
  have h_mem_hyp_2010 := CoreArithmeticNs1622.core_arithmetic_le_lem_1026 hk h_le_hyp_13024 h_step_hyp_16176 hip h_step_hyp_47996
  refine ⟨h_mem_hyp_2010.1, h_mem_hyp_2010.2, ?_⟩
  have hx₀ : norm_integral_eq_of_measurable_lem x = dist x 0 := rfl
  have hh₀ : norm_integral_eq_of_measurable_lem h = dist h 0 := rfl
  linarith [dist_triangle x h 0]

end ExplicitBounds.CoreArithmeticNs2066
