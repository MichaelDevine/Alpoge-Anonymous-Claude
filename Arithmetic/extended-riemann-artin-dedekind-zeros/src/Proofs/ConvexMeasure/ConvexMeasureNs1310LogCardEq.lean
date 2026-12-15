module
public import Proofs.ConvexMeasure.ConvexMeasureNs1448PolynomialRingsNs50
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1448.ConvexMeasureNs1310

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

theorem log_card_eq_zero_lem_2 : ∀ c : ℕ, ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω → Fintype.card σ = 0 →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.ConvexMeasureNs1206 sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → ZmodLogZmodStruct w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : towerBound → ZMod (q' α)), MatrixLinearNs1134 X →
        |norm_integral_eq_of_measurable_lem ((ζ' α h).Y X) ^ 2 - sumIntegralDef sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : towerBound → ∀ k : σ × Fin N, ZMod (q k.1), MatrixLinearNs1134 X → w.ConvexMeasureNs14 (y.Y X) R D o ∧
        dist (y.Y X) (w.zmodDef_132 N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1), MatrixLinearNs1134 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, sumIntegralDef_12 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.IsZmodPrimeEqPred (Q j) (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω (Q j) (A j) X)) →
    ∀ (CoreArithmeticNs3504 : σ → ℕ) [∀ α, NeZero (CoreArithmeticNs3504 α)], (∀ α ∈ ch, CoreArithmeticNs3504 α = primeProdPrimeDef_2 Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (CoreArithmeticNs3504 α) P) →
      (∀ α ∈ ch, (CoreArithmeticNs3504 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : towerBound → PolynomialRingsNs50 N ch q CoreArithmeticNs3504) (Z : towerBound → ArtinGaloisNs1492 N ch q q'), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C Z) →
      w.ConvexMeasureNs14 (absDef_484 Z (pre N ch q q' CoreArithmeticNs3504 y (S ^ 10).toNNReal C Z))
        (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
        (D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, sumIntegralDef_12 sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
        (o + 2 / sc.T) := by
  intro c w hw sc g S z hmid σ _ _ N a q Ω _ hfr hσ J M hM1 hM2 hM3 ch q' _ h_le_hyp_10924 h_step_hyp_26940 ζ' hζ' y R D o ε hy hR1
    h_le_hyp_668 hD1 val_fld_5152 h_le_hyp_1830 h_step_hyp_43854 prop_fld_734 hε2 m Q A hm hQ h_step_hyp_55370 hL hA' hprim CoreArithmeticNs3504 _ h_le_hyp_12796 hcop h_le_hyp_14392 C Z h_eq_hyp_8466
  haveI : IsEmpty σ := Fintype.card_eq_zero_iff.mp hσ
  haveI : IsEmpty {k : σ × Fin N // k.1 ∈ ch} := ⟨fun k => isEmptyElim k.1.1⟩
  haveI : IsEmpty {k : σ × Fin N // k.1 ∉ ch} := ⟨fun k => isEmptyElim k.1.1⟩
  have hX : MatrixLinearNs1134 (fun o => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C o, Z o)) := by
    let e : (PolynomialRingsNs50 N ch q CoreArithmeticNs3504 × ArtinGaloisNs1492 N ch q q') ≃ (∀ k : σ × Fin N, ZMod (q k.1)) :=
      { toFun := zmodZmodDef_8 N ch q q' CoreArithmeticNs3504
        invFun := fun _ => (fun k => isEmptyElim k, fun k => isEmptyElim k, fun k => isEmptyElim k)
        left_inv := fun _ => Prod.ext (funext fun k => isEmptyElim k)
          (Prod.ext (funext fun k => isEmptyElim k) (funext fun k => isEmptyElim k))
        right_inv := fun _ => funext fun k => isEmptyElim k }
    have h1 : (fun o => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C o, Z o)) = e ∘ mvpoly_poly_eq_lem_28 C Z := funext fun _ => rfl
    rw [h1]
    exact h_eq_hyp_8466.comp (convex_measure_eq_lem_4216 e)
  have hfix : ConvexMeasureConeNs2 Z (y.Y fun o => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C o, Z o)) :=
    (y.fix _ hX).mono fun _ _ _ => by
      first
        | exact funext fun k => isEmptyElim k
        | exact Prod.ext (funext fun k => isEmptyElim k) (funext fun k => isEmptyElim k)
  have hF : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C = 0 := by
    have hC : C = fun _ => (fun k => isEmptyElim k : PolynomialRingsNs50 N ch q CoreArithmeticNs3504) := funext fun _ => funext fun k => isEmptyElim k
    rw [hC]
    exact convex_measure_eq_zero_lem_312 _
  have hpre : absDef_484 Z (pre N ch q q' CoreArithmeticNs3504 y (S ^ 10).toNNReal C Z) = y.Y fun o => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C o, Z o) := by
    simp only [pre, hF, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, CoreArithmeticNs3666.convex_measure_eq_lem_2852]
    exact ConvexMeasureNs1308.convex_measure_eq_lem_4636 hfix
  have hap := (hy _ hX).1
  have e1 : ((Fintype.card σ * N : ℕ) : ℝ) = 0 := by simp [hσ]
  have matrix_linear_eq_lem_9940 : ∀ j, ∑ α ∈ A j, sumIntegralDef_12 sc.n (a α) = 0 := fun j => by simp [Finset.eq_empty_of_isEmpty (A j)]
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_6406 : 0 < 2 / sc.T := div_pos two_pos (by linarith)
  rw [hpre]
  refine AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ hap ?_ ?_ ?_
  · simp only [e1, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
    linarith
  · simp only [e1, matrix_linear_eq_lem_9940, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, add_zero, le_refl]
  · linarith

end ArtinDedekindLSeries.ConvexMeasureNs1448.ConvexMeasureNs1310
