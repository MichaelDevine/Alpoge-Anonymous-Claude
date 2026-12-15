import Proofs.WittSubspace.CoreArithmeticNs216ExpInjAbsPart2
import Proofs.ConvexMeasure.ConvexMeasureIndexNsIndexConvexMeasureIff

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.CombinatoricsGraphNs572
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.Heights.CoreArithmeticNs1622 PlacedTensorLiouville.Heights.ConvexMeasureIndexNs
  Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.CoreArithmeticNs216

theorem core_arithmetic_eq_lem_11714 {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ)
    {b : ZMod (p ^ n)}
    (hb : IsUnit b) (c : ZMod (p ^ n)) :
    MatrixLinearNs1134 fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  have := hE.comp (convex_measure_prop_of_surj_lem_8 (polyDef_76 α γ b c) (surj_prop_lem_42 coeff_ne_zero_of_val_lem hb c))
  convert this using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [polyDef_76]
  · simp [polyDef_76, hδ]

theorem zmod_ne_zero_lem_50 : CoreArithmeticNs3096 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn coeff_ne_zero_of_val_lem hk hE hN hs₂ hu hx
  dsimp only
  have hp : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have isUnit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => ((N v : ℤ) : ZMod (p ^ n))) ((s₂ : ℤ) : ZMod (p ^ n))
      ((s₁ : ℤ) : ZMod (p ^ n))
    (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) hE (by simpa only [inj_zmod_eq_lem_12 hn] using hN) isUnit
    (by rw [inj_zmod_eq_lem_12 hn, inj_zmod_eq_lem_12 hn, div_mul_cancel₀ _ hp])
  simp only [inj_zmod_eq_lem_12 hn] at bound
  have hinj : Function.Injective fun v => zmodZmodDef_250 (((N v : ℤ) : ZMod p)) := inj_zmod_eq_lem.comp hN
  have h_le_hyp_3910 : ∀ v, MatrixLinearNs1134 fun ω δ =>
      Function.update E α (fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using core_arithmetic_eq_lem_11714 hE coeff_ne_zero_of_val_lem isUnit_one ((N v : ℤ) : ZMod (p ^ n))
  have hUs := core_arithmetic_eq_lem_11714 hE coeff_ne_zero_of_val_lem isUnit ((s₁ : ℤ) : ZMod (p ^ n))
  have h_eq_hyp_7262 := core_arithmetic_eq_of_zmod_lem_60 hζ hUs hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) a with hz
  set s := zmodZmodDef_250 (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) with hs
  set h := primeDef_4 (K := AlgebraicClosure (ZMod p)) p (fun v => zmodZmodDef_250 (((N v : ℤ) : ZMod p))) z s with hh
  have IsSumZmodLePred8 := sum_le_of_inj_lem_14 W.mass p hinj u z s
  have norm_le_lem_1164 := sum_le_of_inj_lem_14 W.mass p hinj z z s
  have h_eq_hyp_2362 : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h ≤ k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a) := norm_le_lem_1164.2.trans_eq (by
    rw [Finset.sum_congr rfl fun v _ => core_arithmetic_eq_of_zmod_lem_60 hζ (h_le_hyp_3910 v) hE a, Finset.sum_const,
        Finset.card_fin,
      nsmul_eq_mul])
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ := by
    refine (Finset.sum_le_sum fun v _ => hu v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have sum_ne_zero_of_abs_lem : dist x h ≤ k * e₀ + b := by
    have t := dist_triangle x (primeDef_4 (K := AlgebraicClosure (ZMod p)) p
        (fun v => zmodZmodDef_250 (((N v : ℤ) : ZMod p))) u s) h
    linarith [IsSumZmodLePred8.1]
  have tensorLiouvilleDef_126 : k * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (ζ E a) ^ 2 -
      (mass_2 n κ (fun j => a (α, j)) - mass_2 n κ (fun j => a (γ, j)) + e) ≤
      CoreArithmeticNs3666.tensorLiouvilleDef_126 h (ζ (Function.update E α fun ω =>
          ((s₂ : ℤ) : ZMod (p ^ n)) * E α ω + ((s₁ : ℤ) : ZMod (p ^ n)) * E γ ω) a) := by
    have := bound
    linarith
  have core_arithmetic_le_lem_4224 := core_arithmetic_le_lem_1026 hk h_eq_hyp_2362 h_eq_hyp_7262 tensorLiouvilleDef_126 sum_ne_zero_of_abs_lem
  refine ⟨core_arithmetic_le_lem_4224.1, core_arithmetic_le_lem_4224.2, ?_⟩
  have t := dist_triangle x h 0
  change dist x 0 ≤ _
  have e1 : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem h = dist h 0 := rfl
  linarith

end Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.CombinatoricsGraphNs572
