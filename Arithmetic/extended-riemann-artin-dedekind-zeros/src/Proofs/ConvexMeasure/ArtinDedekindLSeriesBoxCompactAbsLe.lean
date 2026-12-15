module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesHelpersZmodMem22
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

section Box

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' CoreArithmeticNs3504 : σ → ℕ)

def IsCompactAbsLePred (k : σ × Fin N) : ℕ := if k.1 ∈ ch then q' k.1 else q k.1

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (CoreArithmeticNs3504 α)]

instance h_step_hyp_18806 (k : σ × Fin N) : NeZero (IsCompactAbsLePred N ch q q' k) :=
  ⟨by unfold IsCompactAbsLePred; split_ifs <;> exact NeZero.ne _⟩

def IsInjZmodZmodEqPred (b : ∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) : ZmodStruct10 N ch q q' :=
  (fun k => ((b k.1).val : ZMod (q' k.1.1)), fun k => ((b k.1).val : ZMod (q k.1.1)))

omit [∀ α, NeZero (CoreArithmeticNs3504 α)] in
theorem inj_zmod_mem_lem_2 : Function.Injective (IsInjZmodZmodEqPred N ch q q') := by
  intro b b' h_ne_zero_hyp_1932
  funext k
  apply ZMod.val_injective
  by_cases h : k.1 ∈ ch
  · have h1 := congrArg (fun x : ZmodStruct10 N ch q q' => (x.1 ⟨k, h⟩).val) h_ne_zero_hyp_1932
    simp only [IsInjZmodZmodEqPred, ZMod.val_natCast] at h1
    have hq : IsCompactAbsLePred N ch q q' k = q' k.1 := by simp [IsCompactAbsLePred, h]
    rwa [Nat.mod_eq_of_lt ((ZMod.val_lt (b k)).trans_eq hq),
      Nat.mod_eq_of_lt ((ZMod.val_lt (b' k)).trans_eq hq)] at h1
  · have h1 := congrArg (fun x : ZmodStruct10 N ch q q' => (x.2 ⟨k, h⟩).val) h_ne_zero_hyp_1932
    simp only [IsInjZmodZmodEqPred, ZMod.val_natCast] at h1
    have hq : IsCompactAbsLePred N ch q q' k = q k.1 := by simp [IsCompactAbsLePred, h]
    rwa [Nat.mod_eq_of_lt ((ZMod.val_lt (b k)).trans_eq hq),
      Nat.mod_eq_of_lt ((ZMod.val_lt (b' k)).trans_eq hq)] at h1

theorem card_zmod_eq_lem_40 :
    Fintype.card (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) = Fintype.card (ZmodStruct10 N ch q q') := by
  simp only [Fintype.card_pi, Fintype.card_prod, ZMod.card]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun k : σ × Fin N => k.1 ∈ ch)]
  congr 1
  · exact Finset.prod_congr rfl fun k _ => by simp [IsCompactAbsLePred, k.2]
  · exact Finset.prod_congr rfl fun k _ => by simp [IsCompactAbsLePred, k.2]

theorem bij_zmod_eq_lem_12 : Function.Bijective (IsInjZmodZmodEqPred N ch q q') :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨inj_zmod_mem_lem_2 N ch q q', card_zmod_eq_lem_40 N ch q q'⟩

theorem convex_measure_eq_of_zmod_lem_314 (Z : towerBound → ∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    MatrixLinearNs1134 fun o => IsInjZmodZmodEqPred N ch q q' (Z o) :=
  ConvexMeasureNs878.convex_measure_prop_of_bij_lem_18 IsConvexMeasureExistsPred82 (bij_zmod_eq_lem_12 N ch q q')

def IsZmodZmodPropPred46 {w : CombinatoricsGraphNs232} (y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) :=
  (IsMatrixLinearLtPred32 N ch q q' CoreArithmeticNs3504 y ρ).tensorLiouvilleDef_10 (IsInjZmodZmodEqPred N ch q q') (convex_measure_eq_of_zmod_lem_314 N ch q q')

theorem convex_measure_eq_of_zmod_lem_324 {w : CombinatoricsGraphNs232} (y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    (C : towerBound → ZmodStruct32 N ch q CoreArithmeticNs3504) (Z : towerBound → ∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C Z)) :
    (IsZmodZmodPropPred46 N ch q q' CoreArithmeticNs3504 y ρ).Y Z =
      absDef_484 Z (y.Y (fun o => IsZmodMemPred N ch q q' CoreArithmeticNs3504 (C o, IsInjZmodZmodEqPred N ch q q' (Z o))) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) := by
  have hK : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C fun o => IsInjZmodZmodEqPred N ch q q' (Z o)) :=
    ConvexMeasureNs878.convex_measure_prop_of_bij_lem_18 h (Function.bijective_id.prodMap (bij_zmod_eq_lem_12 N ch q q'))
  show (IsMatrixLinearLtPred32 N ch q q' CoreArithmeticNs3504 y ρ).Y (fun o => IsInjZmodZmodEqPred N ch q q' (Z o)) = _
  rw [IsMatrixLinearLtPred32, ConvexMeasureNs1988.convex_measure_eq_lem_4878 _ C _ hK,
    convex_measure_eq_lem_4194 (Z := fun o => IsInjZmodZmodEqPred N ch q q' (Z o)) (Z' := Z) (fun ω ω' e => by simp only [e])
      (fun ω ω' e => inj_zmod_mem_lem_2 N ch q q' e)]
  rfl

end Box

theorem log_le_lem_834 (hH : IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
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
    ∃ (CoreArithmeticNs3504 : σ → ℕ) (_ : ∀ α, NeZero (CoreArithmeticNs3504 α)),
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (CoreArithmeticNs3504 α) P) ∧
      (∀ α ∈ ch, (CoreArithmeticNs3504 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) ∧
      (∀ α ∈ ch, Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T) ≤ Real.log (CoreArithmeticNs3504 α)) ∧
      ∀ Z : towerBound → (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)), MatrixLinearNs1134 Z →
        dist ((IsZmodZmodPropPred46 N ch q q' CoreArithmeticNs3504 y (S ^ 10).toNNReal).Y Z)
            (((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toConvexMeasureNs1988)
              (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toConvexMeasureNs1988)).tensorLiouvilleDef_10
              (IsInjZmodZmodEqPred N ch q q') (convex_measure_eq_of_zmod_lem_314 N ch q q')).Y Z) ≤
          (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) ∧
        w.ConvexMeasureNs14 ((IsZmodZmodPropPred46 N ch q q' CoreArithmeticNs3504 y (S ^ 10).toNNReal).Y Z)
          (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
          (D - N * ∑ α ∈ ch, sumIntegralDef_12 sc.n (a α) *
              (Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) +
            ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
          (o + 2 / sc.T) := by
  obtain ⟨c, hc⟩ := log_le_lem_1312 hH
  refine ⟨c, fun w hw sc g S z hM σ _ _ N a q Ω _ hF J M hM₁ hM₂ h_eq_hyp_1848 ch q' _ hq₁ hq₂ ζ' hζ y R D o ε hy
    hR₁ hR₂ h_le_hyp_11480 h_le_hyp_440 ho₁ ho₂ hε₁ hε₂ => ?_⟩
  obtain ⟨CoreArithmeticNs3504, h_le_hyp_12796, h₁, h₂, h₃, h₄⟩ := hc w hw sc g S z hM σ N a q Ω hF J M hM₁ hM₂ h_eq_hyp_1848 ch q' hq₁ hq₂ ζ' hζ y R D
    o ε hy hR₁ hR₂ h_le_hyp_11480 h_le_hyp_440 ho₁ ho₂ hε₁ hε₂
  exact ⟨CoreArithmeticNs3504, h_le_hyp_12796, h₁, h₂, h₃, fun Z IsConvexMeasureExistsPred82 => h₄ _ (convex_measure_eq_of_zmod_lem_314 N ch q q' Z IsConvexMeasureExistsPred82)⟩

end ArtinDedekindLSeries
