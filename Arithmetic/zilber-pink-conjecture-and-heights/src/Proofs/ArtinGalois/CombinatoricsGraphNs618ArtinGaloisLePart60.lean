module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGaloisExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618GaloisArtinGaloisEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs104ConeConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs548
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_of_log_lem {d : ℕ} {P n c cF : ℕ} {Y β T τ val_fld_3224 Q : ℝ} (hP2 : 2 ≤ P) (h_step_hyp_49020 : (P : ℝ) ≤ Y)
    (hc : 1 ≤ c) (hcF : 1 ≤ cF) (h_le_hyp_8404 : 100 ≤ val_fld_3224) (hT : T = val_fld_3224 ^ 30) (hβ : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ)
    (hQ : Y ^ n * (β * T) ^ (cF : ℝ) ≤ Q) (diff_on_diff_exists_lem_8 : (d : ℝ) * Real.log Q ≤ val_fld_3224) :
    (d : ℝ) * ((P : ℝ) ^ n) / Q ≤ τ / 4 ∧ (P : ℝ) ^ n ≤ Q := by
  have h_le_hyp_13692 : 100 * val_fld_3224 ≤ T := by
    rw [hT]
    have h1 : (1 : ℝ) ≤ val_fld_3224 := by linarith
    have : val_fld_3224 ^ 2 ≤ val_fld_3224 ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by nlinarith
  have h_step_hyp_55652 : T ≤ β := by
    have : T ^ 1 ≤ T ^ c := pow_le_pow_right₀ val_fld_5822 hc
    simpa using this.trans hβ
  have h_ne_zero_hyp_1696 : 0 < β := by linarith
  have h_mem_hyp_3552 : 1 ≤ β * T := by nlinarith
  have hrp : β * T ≤ (β * T) ^ (cF : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le h_mem_hyp_3552 (show (1 : ℝ) ≤ cF by exact_mod_cast hcF)
    simpa using this
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have h_eq_hyp_1940 : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ P))
  have h_step_hyp_32994 : (P : ℝ) ^ n ≤ Y ^ n := pow_le_pow_left₀ hP0 h_step_hyp_49020 n
  have h_step_hyp_9322 : (P : ℝ) ^ n * (β * T) ≤ Q := by
    have h0 : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
    calc (P : ℝ) ^ n * (β * T) ≤ Y ^ n * (β * T) ^ (cF : ℝ) :=
          mul_le_mul h_step_hyp_32994 hrp (by linarith) (by linarith)
      _ ≤ Q := hQ
  have h_step_hyp_55370 : β * T ≤ Q := by nlinarith
  have h_lt_hyp_742 : 0 < Q := by linarith
  have h_log_hyp_64 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le h_lt_hyp_742]
    have := Real.exp_one_lt_d9
    nlinarith
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hd : (d : ℝ) ≤ val_fld_3224 := by nlinarith
  refine ⟨?_, by nlinarith⟩
  rw [div_le_iff₀ h_lt_hyp_742]
  have h_step_hyp_38728 : 1 ≤ τ * β := by
    have := mul_le_mul_of_nonneg_right hτ h_ne_zero_hyp_1696.le
    rwa [inv_mul_cancel₀ h_ne_zero_hyp_1696.ne'] at this
  have h_le_hyp_8702 : 0 < τ := by
    by_contra h
    push_neg at h
    nlinarith
  have h_ne_zero_hyp_1918 : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
  calc (d : ℝ) * (P : ℝ) ^ n ≤ val_fld_3224 * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right hd h_ne_zero_hyp_1918
    _ ≤ (T / 4) * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1918
    _ ≤ (τ * β) * ((T / 4) * (P : ℝ) ^ n) := le_mul_of_one_le_left (mul_nonneg (by linarith) h_ne_zero_hyp_1918) h_step_hyp_38728
    _ = τ / 4 * ((P : ℝ) ^ n * (β * T)) := by ring
    _ ≤ τ / 4 * Q := mul_le_mul_of_nonneg_left h_step_hyp_9322 (by linarith)

theorem artin_galois_le_lem_3160 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834)
      (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → towerBound → convexMeasureDef_696 w.D ω),
      ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W →
    ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      w.IsPrimeZmodPropPred2 P sc.n (sc.τ / 4) E (fun γ => w.artinGaloisDef_1058 1 (X γ)) ∧ Indep (fun t i => E i t) (fun o α => W α o) := by
  refine ⟨1, fun c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ X pos ω _ W hG P hP => ?_⟩
  classical
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := K.exp_eventually_lem_18.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  obtain ⟨h_mem_hyp_2608, core_arithmetic_le_lem_1142, h_step_hyp_6808, h_le_hyp_8126, -⟩ := K.val_fld_6466
  have hb : ∀ γ, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / AlgebraicNumbers γ ≤ sc.τ / 4 ∧
      (P : ℕ) ^ sc.n ≤ AlgebraicNumbers γ := by
    intro γ
    obtain ⟨-, hS, diff_on_diff_exists_lem_8⟩ := hG.prop_fld_76.2 γ
    rw [core_arithmetic_le_lem_1142, h_step_hyp_6808, h_le_hyp_8126] at hS
    have h_card_lt_hyp := artin_galois_le_of_log_lem (d := Fintype.card w.D) (P := (P : ℕ)) (n := sc.n) (c := c) (cF := cF)
      (Y := sc.Y) (β := g.β) (T := sc.T) (τ := sc.τ) (val_fld_3224 := val_fld_3224) (Q := (AlgebraicNumbers γ : ℝ)) P.prop.two_le
      (sc.computable_exists_lem_38 P hP).2 hc (hc.trans hcF) K.prop_fld_1224 K.T_eq K.exp_eventually_lem_18.1.2.2.2.1 K.exp_eventually_lem_18.1.1.2 hS diff_on_diff_exists_lem_8
    refine ⟨by push_cast; exact h_card_lt_hyp.1, ?_⟩
    exact_mod_cast h_card_lt_hyp.2
  haveI hm0 : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  set m := (P : ℕ) ^ sc.n with hm
  have h_le_hyp_4652 : Indep (fun o γ => X γ o) (fun o α => W α o) := ConvexMeasureNs344.convex_measure_eq_lem_6820 hG.val_fld_4476
  have h_step_hyp_50406 : Loc (fun o α => W α o) := hG.val_fld_4476.1.comp Prod.snd
  obtain ⟨F, polyPrimeDef_2, h_eq_hyp_1298, h_step_hyp_26658, hpr⟩ := core_arithmetic_exists_lem_980 (σ := ν) (m := m) (fun _ => w.matrix_linear_eq_of_mvpoly_poly_lem 1)
    (q := AlgebraicNumbers) (X := X) hG.val_fld_2108 h_step_hyp_50406 h_le_hyp_4652 (fun γ => (hb γ).2)
  let e2 : ((γ : ν) → convexMeasureDef_696 w.D m × (w.D → Fin (AlgebraicNumbers γ / m))) ≃
      (ν → convexMeasureDef_696 w.D m) × ((γ : ν) → (w.D → Fin (AlgebraicNumbers γ / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have val_fld_2760 := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_eq_hyp_1298 e2
  have hF : MatrixLinearNs1134 fun o (u : ν) => F u o :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun o (u : ν) => polyPrimeDef_2 u o) val_fld_2760
  let mvpoly_poly_fld_6 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_zmod_mem_fld P hSp sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hbij : Function.Bijective (euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6) := w.bij_eq_of_prime_lem hSp sc.n
  refine ⟨fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert artin_galois_eq_of_bij_zmod_lem (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 hbij hF
  · have hrd : ∀ a, w.matrix_linear_exists_lem_470 P sc.n a = w.prime_zmod_mem_fld P hSp sc.n a := fun a => by rw [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, dif_pos hSp]; rfl
    have hg : ∀ a : 𝓞 L, w.matrix_linear_exists_lem_470 P sc.n (τ' • a) = mvpoly_poly_fld_6 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X α o) =
        core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F α o) + (m : ℤ) • ∑ j, ((polyPrimeDef_2 α o j : ℕ) : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j →
        euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F α o) τ' = w.matrix_linear_exists_lem_470 P sc.n (τ' • w.artinGaloisDef_1058 1 (X α) o) := by
      intro o ho
      rw [hg, CombinatoricsGraphNs232.artinGaloisDef_1058, ho, map_add, map_zsmul, sum_zmod_eq_lem_6]
      simp only [euclidMatrixSumDef, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc card_abs_prod_le_lem (fun o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F α o) τ' ≠ w.matrix_linear_exists_lem_470 P sc.n (τ' • w.artinGaloisDef_1058 1 (X α) o))
        ≤ card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X α o) ≠
            core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F α o) + (m : ℤ) • ∑ j, ((polyPrimeDef_2 α o j : ℕ) : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / AlgebraicNumbers α := hpr α
      _ ≤ sc.τ / 4 := (hb α).1
  · refine Indep.mono h_step_hyp_26658 (fun o o' h => ?_) (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
    have hF' : (fun α => F α o) = fun α => F α o' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs548
