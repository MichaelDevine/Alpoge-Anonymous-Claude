module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois678
public import Proofs.CoreArithmetic.FieldMapCoreArithmeticLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

theorem artin_galois_eq_of_inj_lem_14 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {A Γ Γ' Δ : Type} (f : A → Γ) (g : A → Δ)
    (hfg : Setoid.ker f = Setoid.ker g) (φ : Γ → Γ') (hφ : Function.Injective φ) (Y : towerBound → A) :
    IsMvpolyPolyIdealEqZeroPred12 W (fun o => φ (f (Y o))) = IsMvpolyPolyIdealEqZeroPred12 W (fun o => g (Y o)) := by
  have hk : ∀ x y : A, f x = f y ↔ g x = g y := fun x y => Setoid.ext_iff.mp hfg x y
  apply convex_measure_eq_lem_5488
  · intro o o' h
    exact congrArg φ ((hk (Y o) (Y o')).mpr h)
  · intro o o' h
    exact (hk (Y o) (Y o')).mp (hφ h)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

variable (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364) {X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364}

open Classical in
theorem ideal_eq_lem_424 (hX : MatrixLinearNs1134 fun o i => X i o) {p : CoreArithmeticNs226 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun i : κ × Fin D.N => (D.artinGaloisDef_678 i.1 p).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o =>
      (Ideal.Quotient.mk (D.idealDef_218 p) (w.artinGaloisDef_1058 D.σ (X i) o), injDef_126 (D.Ω i.1) (X i o), ()))) = D.artinGaloisDef_1078 X p := by
  classical
  have hm0 : w.m0 ≠ 0 := w.val_fld_6436.val_fld_5288.ne'
  haveI : NeZero w.m0 := ⟨hm0⟩
  have h_mem_hyp_18 : ∀ α, sumDef_204 α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.prop_fld_952 α]; simp only [ArtinGaloisNs2172.M, ArtinGaloisNs2172.N₀, mul_assoc]
  have h_ne_zero_hyp_1666 : ∀ α, w.m0 * D.M α * D.v₁ ≠ 0 := fun α => by rw [← h_mem_hyp_18 α]; exact NeZero.ne _
  have h_step_hyp_15424 : ∀ i : κ × Fin D.N, NeZero (D.M i.1) ∧ NeZero D.v₁ ∧ NeZero (D.v' i.1) := fun i => by
    have h := h_ne_zero_hyp_1666 i.1
    refine ⟨⟨fun h' => h (by rw [h', mul_zero, zero_mul])⟩, ⟨fun h' => h (by rw [h', mul_zero])⟩,
      ⟨fun h' => NeZero.ne matrix_linear_exists_lem_1364 (by rw [D.prop_fld_516 i.1, h', mul_zero])⟩⟩
  have hσ' : ∀ j, w.matrix_linear_eq_of_mvpoly_poly_lem D.σ j = (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) D.σ).toRingEquiv (w.matrix_linear_eq_of_mvpoly_poly_lem 1 j) := fun j => by
    simp only [Ext.matrix_linear_eq_of_mvpoly_poly_lem, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, MulSemiringAction.toAlgEquiv_apply,
      one_smul]
    rfl
  by_cases hPs : p ∈ D.Ps
  · have mvpoly_poly_submodule_exists_lem_6 := D.prop_fld_2152 p hPs
    have hι : p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
      rw [map_natCast]
      intro h
      rw [CharP.cast_eq_zero_iff (PrimeZmodPrimeStruct p.1.P) (p.1.P : ℕ)] at h
      have hle : ((p.1.P : ℕ) : ℝ) ≤ (w.m0 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
      linarith [w.val_fld_6436.val_fld_1710, mvpoly_poly_submodule_exists_lem_6.2.1]
    have e1 : ∀ i : κ × Fin D.N, IsMvpolyPolyIdealEqZeroPred12 w.W (fun o =>
        (Ideal.Quotient.mk (D.idealDef_218 p) (w.artinGaloisDef_1058 D.σ (X i) o), injDef_126 (D.Ω i.1) (X i o), ())) =
          IsMvpolyPolyIdealEqZeroPred12 w.W (D.artinGaloisDef_1000 X p i) := by
      intro i
      haveI := (h_step_hyp_15424 i).1; haveI := (h_step_hyp_15424 i).2.1; haveI := (h_step_hyp_15424 i).2.2
      exact artin_galois_eq_of_inj_lem_14 w.W (idealDef_38 (w.matrix_linear_eq_of_mvpoly_poly_lem D.σ) (D.idealDef_218 p) w.m0 (D.M i.1) (q := matrix_linear_exists_lem_1364))
        (fun x : convexMeasureDef_696 w.D matrix_linear_exists_lem_1364 => (p.1.ι (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_256 w.m0 (D.M i.1) x)),
          zmodDef_220 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
        (core_arithmetic_eq_of_ideal_lem_16 (sumDef_204 := sumDef_204 i.1) (h_mem_hyp_18 i.1) (D.prop_fld_516 i.1) (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (w.matrix_linear_eq_of_mvpoly_poly_lem D.σ) _ hσ' p.1.ι hι
          (fun a => mvpoly_poly_submodule_exists_lem_6.1 a) (by simp only [ArtinGaloisNs2172.idealDef_218, if_pos hPs]))
        (fun z => (z.1, z.2, ())) (fun z z' h => by simpa [Prod.ext_iff] using h) (X i)
    unfold ArtinGaloisNs2172.artinGaloisDef_1078
    rw [if_pos hPs]
    simp only [coreArithmeticDef_1216]
    congr 1
    funext i
    rw [e1 i]
    simp only [ArtinGaloisNs2172.artinGaloisDef_678, if_pos hPs]
  · have hP2 : p ∈ D.P₂ := (Finset.mem_union.mp hp).resolve_left hPs
    have e2 : ∀ i : κ × Fin D.N, IsMvpolyPolyIdealEqZeroPred12 w.W (fun o =>
        (Ideal.Quotient.mk (D.idealDef_218 p) (w.artinGaloisDef_1058 D.σ (X i) o), injDef_126 (D.Ω i.1) (X i o), ())) =
          IsMvpolyPolyIdealEqZeroPred12 w.W (D.artinGaloisDef_860 X i) := by
      intro i
      haveI := (h_step_hyp_15424 i).1; haveI := (h_step_hyp_15424 i).2.1; haveI := (h_step_hyp_15424 i).2.2
      exact artin_galois_eq_of_inj_lem_14 w.W (idealDef_38 (w.matrix_linear_eq_of_mvpoly_poly_lem D.σ) (D.idealDef_218 p) w.m0 (D.M i.1) (q := matrix_linear_exists_lem_1364))
        (fun x : convexMeasureDef_696 w.D matrix_linear_exists_lem_1364 => (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) D.N₀ (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_256 w.m0 (D.M i.1) x)),
          zmodDef_220 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
        (core_arithmetic_eq_of_ideal_lem_14 (sumDef_204 := sumDef_204 i.1) (h_mem_hyp_18 i.1) (D.prop_fld_516 i.1) (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (w.matrix_linear_eq_of_mvpoly_poly_lem D.σ) _ hσ'
          (N₀ := D.N₀) ⟨D.u i.1, rfl⟩ (by simp only [ArtinGaloisNs2172.idealDef_218, if_neg hPs]))
        (fun z => (z.1, z.2, ())) (fun z z' h => by simpa [Prod.ext_iff] using h) (X i)
    have hU := convex_measure_iff_lem_316.mp hX
    have h_step_hyp_26658 : CombinatoricsGraphNs454 (D.artinGaloisDef_860 X) := core_arithmetic_eq_lem_23552 hU.2 (fun i (x : convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) =>
      (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) D.N₀ (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_256 w.m0 (D.M i.1) x)), zmodDef_220 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
    have h_step_hyp_52250 : ∀ i, Loc (D.artinGaloisDef_860 X i) := h_step_hyp_26658.1
    unfold ArtinGaloisNs2172.artinGaloisDef_1078
    rw [if_neg hPs, ArtinGaloisNs2172.IsCoeffExistsPred14, ← zmod_exists_lem_20 w.W h_step_hyp_26658 h_step_hyp_52250, ← convex_measure_eq_lem_4372]
    simp only [coreArithmeticDef_1216]
    congr 1
    funext i
    rw [e2 i]
    simp only [ArtinGaloisNs2172.artinGaloisDef_678, if_neg hPs, if_pos hP2, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]

end AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs130
