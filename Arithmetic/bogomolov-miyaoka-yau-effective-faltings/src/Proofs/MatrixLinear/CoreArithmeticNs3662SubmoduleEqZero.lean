import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

namespace Arithmetic2.CoreArithmeticNs3662

open Module
open scoped NNReal

namespace MatrixLinearNs1128

theorem submodule_eq_zero_lem {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (ν : V → ℝ≥0) {r : ℕ}
    (e : Fin r → V) (hr : r = 0) : convex_measure_eq_lem_7024 Ω ν e = 1 := by
  subst hr
  simp [convex_measure_eq_lem_7024]

theorem submodule_eq_zero_lem_56 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (ν ν' : V → ℝ≥0) :
    drop ν ν' (⊥ : Submodule Ω V) = 0 := by
  unfold drop
  rw [submodule_eq_zero_lem ν _ (finrank_bot Ω V), submodule_eq_zero_lem ν' _ (finrank_bot Ω V), sub_self]

theorem artin_galois_le_lem_1238 (hN : ArtinGaloisStruct36) {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
    [AddCommGroup V'] [Module Ω V'] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
    (f : V →ₗ[Ω] V') (W : Submodule Ω V) (φ : ℝ≥0) (hW : AbelianHeightsNs22 b ν W) (hW' : AbelianHeightsNs22 b ν' (W.map f))
    (hφ : 0 < φ) (hle : ∀ v ∈ W, ν' (f v) ≤ φ * ν v) :
    matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (coreArithmeticDef_68 ν f W) (ArtinGaloisStruct12 (W.map f))) + finrank Ω (W.map f) * matrixLinearDef_900 φ ≤
      matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω ν' (ArtinGaloisStruct12 (W.map f))) := by
  obtain ⟨hq, hex⟩ := (hN Ω V V' b).prop_fld_1910 ν f W hW
  have key : ∀ y ∈ W.map f, φ⁻¹ * ν' y ≤ coreArithmeticDef_68 ν f W y := by
    intro y hy
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl, h_le_hyp_120⟩ := hex y hy
    rw [← h_le_hyp_120, inv_mul_le_iff₀ hφ]
    exact hle v core_arithmetic_eq_lem_15176
  have h := (hN Ω V' V' b).prop_fld_60 (coreArithmeticDef_68 ν f W) ν' (W.map f) ⊥ φ⁻¹ hq hW' bot_le (inv_pos.mpr hφ) key
  rw [submodule_eq_zero_lem_56, finrank_bot, log_le_lem_40] at h
  simp only [drop] at h
  push_cast at h
  linarith

end MatrixLinearNs1128

open MatrixLinearNs1128 in
theorem matrix_linear_eq_lem_13830 : IsArtinGaloisEqPred46 := by
  intro hN hM _ hB hQ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' f W φ hν hν' hφ h_surj_hyp_32 hle
  have hML := hM L Ω t hb
  obtain ⟨hμ, h_step_hyp_35130⟩ := hQ L Ω t hb V V' V'' ν f W hν
  have hfin : FiniteDimensional Ω (W.map f) := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν'
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, mvpoly_poly_submodule_exists_lem_6⟩ := lin_indep_submodule_eq_lem_10 (W.map f)
  have h_step_hyp_38966 : MatrixLinearLocalNs (fun b => coreArithmeticDef_68 (ν b) f W) (Submodule.span Ω (Set.range (ArtinGaloisStruct12 (W.map f)))) := by
    rw [mvpoly_poly_submodule_exists_lem_6]; exact hμ
  have h_step_hyp_2100 : MatrixLinearLocalNs ν' (Submodule.span Ω (Set.range (ArtinGaloisStruct12 (W.map f)))) := by
    rw [mvpoly_poly_submodule_exists_lem_6]; exact hν'
  have h1 := (hB L Ω t hb V' V' V'' (fun b => coreArithmeticDef_68 (ν b) f W) _ _ h_step_hyp_38966 hi).1
  have h2 := (hB L Ω t hb V' V' V'' ν' _ _ h_step_hyp_2100 hi).1
  have h_le_hyp_10786 : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => (finrank Ω (W.map f) : ℝ) * matrixLinearDef_900 (φ b) :=
    ConvexMeasureNs18.map₂ hML.both (fun x _ => (finrank Ω (W.map f) : ℝ) * x) (by simp) h_surj_hyp_32 h_surj_hyp_32
  have hsum : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t =>
      matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (coreArithmeticDef_68 (ν b) f W) (ArtinGaloisStruct12 (W.map f))) + (finrank Ω (W.map f) : ℝ) * matrixLinearDef_900 (φ b) :=
    ConvexMeasureNs18.map₂ hML.both (fun x y => x + y) (by simp) h1 h_le_hyp_10786
  have hmono := hML.val_fld_2324.mono hML.both hsum h2 fun b =>
    artin_galois_le_lem_1238 hN b.1 (ν b) (ν' b) f W (φ b) (hν.1 b) (hν'.1 b) (hφ b) (hle b)
  have matrix_linear_le_lem_250 := hML.val_fld_2324.add _ _ h1 h_le_hyp_10786
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := hML.val_fld_2324.smul (finrank Ω (W.map f) : ℝ) _ h_surj_hyp_32
  rw [← h_step_hyp_35130]
  unfold submoduleDef_78
  have e1 : (integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t =>
      matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (coreArithmeticDef_68 (ν b) f W) (ArtinGaloisStruct12 (W.map f))) + (finrank Ω (W.map f) : ℝ) * matrixLinearDef_900 (φ b)) =
      integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (coreArithmeticDef_68 (ν b) f W) (ArtinGaloisStruct12 (W.map f)))) +
        (finrank Ω (W.map f) : ℝ) * integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (φ b)) := by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_560]
    exact matrix_linear_le_lem_250
  linarith

end Arithmetic2.CoreArithmeticNs3662
