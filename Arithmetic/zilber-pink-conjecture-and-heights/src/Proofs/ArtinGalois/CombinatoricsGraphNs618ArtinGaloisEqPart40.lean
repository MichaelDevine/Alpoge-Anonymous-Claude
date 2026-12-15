module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ExpLe472
public import Proofs.CombinatoricsGraph.FieldSumExists184
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisGaloisPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_8314 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, ConvexMeasureNs1910 sc.n (a k)) {V : σ → towerBound → 𝓞 L} {x : w.W.M.F} (h : w.ArtinGaloisNs2986 sc a V x) :
    w.ArtinGaloisNs2986 sc (fun t : τ × (L ≃ₐ[ℚ] L) => a (e t.1, t.2)) (fun t => V (e t)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨h_step_hyp_57612, h_eq_hyp_6414⟩ := hE
  let e' : τ × (L ≃ₐ[ℚ] L) ≃ σ × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e (Equiv.refl _)
  have h_exp_le_hyp_114 : MatrixLinearNs1134 fun o k => E (e'.symm k) o := MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem (by convert h_step_hyp_57612) e'.symm.injective
  have hp' : ∀ α τ', card_abs_prod_le_lem (fun o => E (e'.symm (α, τ')) o ≠ w.matrix_linear_exists_lem_470 P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := h_eq_hyp_6414 (e.symm α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert h_exp_le_hyp_114, hp'⟩
  have hb := AnalyticZeroFree.ArtinGaloisNs2490.core_arithmetic_eq_of_prime_zmod_lem_10 w.combinatoricsGraphDef_32 P sc.n e' ha h_exp_le_hyp_114
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (core_arithmetic_prop_lem_1546 Finset.univ fun t : τ × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (e t.1, t.2)) (E t)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun k => w.combinatoricsGraphDef_32.cone_2 P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.zmodZmodDef P x)) hb').le.trans hd

theorem artin_galois_ne_of_card_lem (w : CombinatoricsGraphNs232 L) (convexMeasureDef_462 : L ≃ₐ[ℚ] L) {val_fld_1148 mvpolyPolyMvpolyDef_40 : ℕ} [NeZero val_fld_1148] [NeZero mvpolyPolyMvpolyDef_40]
    {X : towerBound → convexMeasureDef_696 w.D val_fld_1148} {Y : towerBound → convexMeasureDef_696 w.D mvpolyPolyMvpolyDef_40} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (π : 𝓞 L) {τ : ℝ}
    (h4 : 4 * (Fintype.card w.D : ℝ) * w.artinGaloisDef_1328 ^ 3 * NumberField.house (π : L) * mvpolyPolyMvpolyDef_40 ≤ τ * val_fld_1148) :
    card_abs_prod_le_lem (fun ω => w.artinGaloisDef_1058 1 (w.zmodDef_188 convexMeasureDef_462 X fun o => -(π * w.artinGaloisDef_1058 convexMeasureDef_462 Y o)) ω ≠
      w.artinGaloisDef_1058 1 X ω + (convexMeasureDef_462⁻¹ • (-π)) * w.artinGaloisDef_1058 1 Y ω) ≤ τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := convex_measure_iff_lem_102.1 h
  have hb := w.val_fld_6436.artin_galois_prop_of_galois_lem_18 convexMeasureDef_462
  set t : towerBound → 𝓞 L := fun o => -(π * w.artinGaloisDef_1058 convexMeasureDef_462 Y o) with h_step_hyp_29808
  have hi : Indep X t :=
    hXY.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X)
      (CombinatoricsGraphNs104.convex_measure_exists_lem_434 Y (fun y => -(π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) y)))
  have hc0 : 0 ≤ w.artinGaloisDef_1328 ^ 3 * NumberField.house (π : L) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hb.one_le) 3) (NumberField.house_nonneg _)
  have hB : ∀ o, coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (t o) ≤ ⌊w.artinGaloisDef_1328 ^ 3 * NumberField.house (π : L) * mvpolyPolyMvpolyDef_40⌋₊ := by
    intro o
    apply Nat.le_floor
    have hneg : coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (t o) = coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (π * w.artinGaloisDef_1058 convexMeasureDef_462 Y o) := by
      simp [h_step_hyp_29808, coreArithmeticDef_548, map_neg, Int.natAbs_neg]
    rw [hneg]
    refine (hb.core_arithmetic_le_lem_2758 π _).trans ?_
    have hY : (coreArithmeticDef_548 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (Y o)) : ℝ) ≤ mvpolyPolyMvpolyDef_40 := by
      exact_mod_cast (core_arithmetic_lt_lem_790 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (Y o)).le
    exact mul_le_mul_of_nonneg_left hY hc0
  have hw := card_ne_lem_10 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) hX hi hB
  have hsub : ∀ ω, (w.artinGaloisDef_1058 1 (w.zmodDef_188 convexMeasureDef_462 X t) ω ≠ w.artinGaloisDef_1058 1 X ω + (convexMeasureDef_462⁻¹ • (-π)) * w.artinGaloisDef_1058 1 Y ω) →
      core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (X ω) (t ω)) ≠ core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (X ω) + t ω := by
    intro ω coeff_ne_zero_of_val_lem heq
    apply coeff_ne_zero_of_val_lem
    have h1 : w.artinGaloisDef_1058 convexMeasureDef_462 (w.zmodDef_188 convexMeasureDef_462 X t) ω = w.artinGaloisDef_1058 convexMeasureDef_462 X ω + t ω := heq
    rw [w.artin_galois_eq_lem_4820 convexMeasureDef_462, w.artin_galois_eq_lem_4820 convexMeasureDef_462 X] at h1
    have h2 := congrArg (fun z => convexMeasureDef_462⁻¹ • z) h1
    simp only [inv_smul_smul, smul_add] at h2
    rw [h2, h_step_hyp_29808]
    simp only [w.artin_galois_eq_lem_4820 convexMeasureDef_462 Y, smul_neg, smul_mul', inv_smul_smul, neg_mul]
  refine (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 hsub).trans (hw.trans ?_)
  have hq : (0 : ℝ) < val_fld_1148 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne val_fld_1148)
  have hfl : (⌊w.artinGaloisDef_1328 ^ 3 * NumberField.house (π : L) * mvpolyPolyMvpolyDef_40⌋₊ : ℝ) ≤ w.artinGaloisDef_1328 ^ 3 * NumberField.house (π : L) * mvpolyPolyMvpolyDef_40 :=
    Nat.floor_le (mul_nonneg hc0 (Nat.cast_nonneg _))
  rw [div_le_iff₀ hq]
  have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hfl hD]

def absDef_434 (w : CombinatoricsGraphNs232 L) (convexMeasureDef_462 : L ≃ₐ[ℚ] L) (π : 𝓞 L) {σ : Type} [DecidableEq σ] {val_fld_1148 mvpolyPolyMvpolyDef_40 : σ → ℕ}
    (A : Finset σ) (U : ∀ α, towerBound → convexMeasureDef_696 w.D (val_fld_1148 α)) (IsArtinGaloisLtPred22 : ∀ α, towerBound → convexMeasureDef_696 w.D (mvpolyPolyMvpolyDef_40 α)) :
    ∀ k : σ ⊕ σ, towerBound → convexMeasureDef_696 w.D (AnalyticZeroFree.ArtinGaloisNs2490.IsAbsZmodMemPred val_fld_1148 mvpolyPolyMvpolyDef_40 k)
  | .inl β => if β ∈ A then w.zmodDef_188 convexMeasureDef_462 (U β) (fun o => -(π * w.artinGaloisDef_1058 convexMeasureDef_462 (IsArtinGaloisLtPred22 β) o)) else U β
  | .inr β => IsArtinGaloisLtPred22 β

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2490
