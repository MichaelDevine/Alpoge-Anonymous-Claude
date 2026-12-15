module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticPrimePart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraph636
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.ConvexMeasureNs1320
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

def mvpolyPolyDef_60 {σ : Type} [DecidableEq σ] {m : ℕ} (i j : σ) (hij : i ≠ j) (s : ZMod m) :
    (σ → ZMod m) ≃ (σ → ZMod m) where
  toFun f := Function.update f i (f i + s * f j)
  invFun f := Function.update f i (f i - s * f j)
  left_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update, hij.symm]
    · simp [Function.update, h]
  right_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update, hij.symm]
    · simp [Function.update, h]

theorem core_arithmetic_eq_of_zmod_lem_104 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → towerBound → ZMod m) {i j : σ} (hij : i ≠ j)
    (s : ZMod m) : (fun ω α => zmodZmodDef_24 E i j s α ω) = fun ω => mvpolyPolyDef_60 i j hij s fun α => E α ω := by
  funext ω α
  by_cases hα : α = i
  · subst hα; simp [zmodZmodDef_24, mvpolyPolyDef_60, Function.update]
  · simp [zmodZmodDef_24, mvpolyPolyDef_60, Function.update, hα]

theorem core_arithmetic_eq_lem_11714 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → towerBound → ZMod m}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (s : ZMod m) :
    MatrixLinearNs1134 fun ω α => zmodZmodDef_24 E i j s α ω := by
  rw [core_arithmetic_eq_of_zmod_lem_104 E hij s]
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (mvpolyPolyDef_60 i j hij s)

theorem core_arithmetic_eq_of_zmod_lem_74 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → towerBound → ZMod m) {i j : σ} (hij : i ≠ j)
    (s : ZMod m) : IsConvexMeasureEqPred184 (fun ω α => zmodZmodDef_24 E i j s α ω) (fun ω α => E α ω) := by
  rw [core_arithmetic_eq_of_zmod_lem_104 E hij s]
  exact CombinatoricsGraphNs104.convex_measure_exists_lem_434 (fun ω α => E α ω) (mvpolyPolyDef_60 i j hij s)

theorem core_arithmetic_eq_lem_4158 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ}
    (h : IsConvexMeasureEqPred184 Z Z') (h' : IsConvexMeasureEqPred184 Z' Z) : IsMvpolyPolyIdealEqZeroPred12 W Z = IsMvpolyPolyIdealEqZeroPred12 W Z' := convex_measure_eq_lem_5488 h h'

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)

open Classical in
theorem core_arithmetic_eq_of_zmod_lem_136 (N : Finset (OnePoint (ZMod p))) {v : OnePoint (ZMod p)} (core_arithmetic_eq_lem_15176 : v ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : towerBound → Γ₁} {R : towerBound → Γ} {Z₀ : towerBound → Θ}
    (hT : Loc T) (h_step_hyp_18228 : MatrixLinearNs1134 R) (hi : Indep Z₀ R) (hfix : ∀ w ∈ N, ConvexMeasureConeNs2 Z₀ (z w)) (h_le_hyp_10418 : IsConvexMeasureEqPred184 T Z₀) (t : ℝ≥0)
    (r : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert v N) (Function.update z v (t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 T R))) r) ^ 2 =
      norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert v N) (Function.update z v (t • IsMvpolyPolyIdealEqZeroPred12 W T)) r) ^ 2 + (t : ℝ) ^ 2 * H R := by
  have hTR : Indep T R := hi.mono h_le_hyp_10418 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 R)
  have hF : t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 T R) = t • IsMvpolyPolyIdealEqZeroPred12 W T ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 W R := by
    rw [(convex_measure_eq_zero_lem_1022 hTR).1, CoreArithmeticNs2318.convex_measure_eq_lem_5054]
  rw [hF]
  let ρ := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p
  have hlift : ∀ u : W.M.F, (fun w => Function.update (Function.extend ρ z 0) (ρ v) u (ρ w)) =
      Function.update z v u := by
    intro u; funext w
    by_cases hw : w = v
    · subst hw; simp
    · rw [Function.update_of_ne hw, Function.update_of_ne (fun h => hw (ρ.injective h)),
        ρ.injective.extend_apply]
  have hconv : ∀ u : W.M.F, zmodDef_6 p (insert v N) (Function.update z v u) r =
      convexMeasureDef_844 p (insert (ρ v) (Finset.map ρ N)) (Function.update (Function.extend ρ z 0) (ρ v) u) (ρ r) := by
    intro u
    rw [← Finset.map_insert, MatrixLinearNs1650.CoreArithmeticNs196.combinatorics_graph_eq_of_zmod_lem_26, hlift u]
  rw [hconv, hconv]
  have hw : ρ v ∉ Finset.map ρ N := by
    rw [Finset.mem_map' ρ]; exact core_arithmetic_eq_lem_15176
  have h_val_hyp_268 : ∀ w ∈ Finset.map ρ N, ConvexMeasureConeNs2 Z₀ (Function.extend ρ z 0 w) := by
    intro w hw'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hw'
    rw [ρ.injective.extend_apply]
    exact hfix a ha
  exact core_arithmetic_prop_of_prime_lem_102 p (Finset.map ρ N) (Function.extend ρ z 0) hw hT h_step_hyp_18228 hi h_val_hyp_268 h_le_hyp_10418 t (ρ r)

section ConvexMeasureNs544
variable {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)

theorem core_arithmetic_eq_of_zmod_lem_100 (hb : ∀ α, ConvexMeasureNs1910 n (b α)) {E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (s : ℤ) :
    ConvexMeasureConeNs2 (fun ω α => E α ω) (zmodDef_344 S n b E none (some (.inr j)) s) := by
  have coeff_ne_zero_of_val_lem : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  exact (Cone.convex_measure_eq_lem_2588 S hb (core_arithmetic_eq_lem_11714 hE coeff_ne_zero_of_val_lem _)).mono (core_arithmetic_eq_of_zmod_lem_74 E coeff_ne_zero_of_val_lem _)

theorem core_arithmetic_prop_of_zmod_lem_26 (hb : ∀ α, ConvexMeasureNs1910 n (b α)) {E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) {Θ : Type} {Z₀ : towerBound → Θ} (h_step_hyp_30520 : IsConvexMeasureEqPred184 (fun ω α => E α ω) Z₀)
    (w : OnePoint (ZMod p)) : ConvexMeasureConeNs2 Z₀ (IsPrimeExistsPred20 (zmodDef_344 S n b E none (some (.inr j))) w) := by
  induction w using OnePoint.rec with
  | infty => simp only [IsPrimeExistsPred20]; rw [OnePoint.elim_infty]; exact Chain2.zmod_eventually_lem_12 Z₀
  | coe a =>
    simp only [IsPrimeExistsPred20]
    exact (core_arithmetic_eq_of_zmod_lem_100 S j b hb hE _).mono h_step_hyp_30520

open Classical in
theorem core_arithmetic_prop_of_zmod_lem_10 (N : Finset (OnePoint (ZMod p))) {v : OnePoint (ZMod p)} (core_arithmetic_eq_lem_15176 : v ∉ N)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) {E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {Γ₁ Γ Θ : Type} [Fintype Γ] {T : towerBound → Γ₁} {R : towerBound → Γ} {Z₀ : towerBound → Θ} (hT : Loc T) (h_step_hyp_18228 : MatrixLinearNs1134 R)
    (hi : Indep Z₀ R) (h_step_hyp_30520 : IsConvexMeasureEqPred184 (fun ω α => E α ω) Z₀) (h_le_hyp_10418 : IsConvexMeasureEqPred184 T Z₀) (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert v N) (Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E none (some (.inr j)))) v
            (t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 T R))) r) ^ 2 =
      norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert v N) (Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E none (some (.inr j)))) v
        (t • IsMvpolyPolyIdealEqZeroPred12 W T)) r) ^ 2 + (t : ℝ) ^ 2 * H R :=
  core_arithmetic_eq_of_zmod_lem_136 N core_arithmetic_eq_lem_15176 _ hT h_step_hyp_18228 hi (fun w _ => core_arithmetic_prop_of_zmod_lem_26 S j b hb hE h_step_hyp_30520 w) h_le_hyp_10418 t r

end ConvexMeasureNs544

end AnalyticZeroFree.ConvexMeasureNs1320
