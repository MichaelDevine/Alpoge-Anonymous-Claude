import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionInfPlaceSum
import Proofs.WittSubspace.DeductionMatrix738
import Proofs.WittSubspace.DeductionWittSubspaceEqPart4

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem witt_subspace_prop_of_inf_place_sum_lem (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (Y : InfinitePlace K → ℝ) : matrixLinearDef_20 S w A Y = ∑' a : S, w a * matrixDef_738 A (a : K) Y := by
  unfold matrixLinearDef_20 matrixDef_738
  exact tsum_congr fun a => by ring

theorem witt_subspace_eq_of_inf_place_lem_54 (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    IsAbsLtPred12 A y * matrixDef_738 A ((ε : K) * a) (fun v ↦ t * expInfPlaceDef y v) =
      infPlaceProdInfPlaceDef A ((ε : 𝓞 K) : K) * (IsAbsLtPred12 A (y + logEmbedding K (Additive.ofMul ε)) *
        matrixDef_738 A a (fun v ↦ t * expInfPlaceDef (y + logEmbedding K (Additive.ofMul ε)) v)) := by
  have hε : (ε : K) ≠ 0 := coe_ne_zero ε
  have hpos : ∀ v : InfinitePlace K, 0 < v (ε : K) := fun v => pos_iff.mpr hε
  have hu : ∀ v, expInfPlaceDef (y + logEmbedding K (Additive.ofMul ε)) v =
      expInfPlaceDef y v * v (ε : K) ^ 2 := by
    intro v
    unfold expInfPlaceDef
    rw [log_eq_of_inf_place_lem_10, Real.exp_add, two_mul, Real.exp_add, Real.exp_log (hpos v)]
    ring
  have hU : IsAbsLtPred12 A (y + logEmbedding K (Additive.ofMul ε)) =
      IsAbsLtPred12 A y * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    unfold IsAbsLtPred12
    rw [← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [log_eq_of_inf_place_lem_10, add_div, Real.exp_add]
    congr 1
    rw [show 2 * Real.log (v.1 (ε : K)) / 2 = Real.log (v.1 (ε : K)) by ring,
      Real.exp_log (hpos v.1)]
  have h_step_hyp_63322 : (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) =
      infPlaceProdInfPlaceDef A ((ε : 𝓞 K) : K) * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    unfold infPlaceProdInfPlaceDef
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← norm_embedding_of_isReal v.2, Real.norm_eq_abs]
    unfold IsZetaLseriesLtPred
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ v ∈ A, ((embedding_of_isReal v.2 ((ε : K) * a) : ℝ) : ℂ)) =
      (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) *
        ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_mul]
    push_cast
    ring
  have matrix_linear_eq_lem_5150 : (∑ v : InfinitePlace K, (v.mult : ℝ) * (t * expInfPlaceDef y v) * v ((ε : K) * a) ^ 2) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) *
        (t * expInfPlaceDef (y + logEmbedding K (Additive.ofMul ε)) v) * v a ^ 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hu, map_mul]
    ring
  unfold matrixDef_738
  rw [matrix_linear_eq_lem_5150, mvpoly_poly_tot_deg_le_lem_206, h_step_hyp_63322, hU]
  ring

theorem witt_subspace_eq_of_inf_place_ideal_lem (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * infPlaceProdInfPlaceDef A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    IsAbsLtPred12 A (y + logEmbedding K (Additive.ofMul ε)) *
        matrixLinearDef_20 (S : Set K) w A (fun v ↦ t * expInfPlaceDef (y + logEmbedding K (Additive.ofMul ε)) v) =
      IsAbsLtPred12 A y * matrixLinearDef_20 (S : Set K) w A (fun v ↦ t * expInfPlaceDef y v) := by
  have hmem : ∀ (u : (𝓞 K)ˣ) (a : K), a ∈ (S : Set K) → (u : K) * a ∈ (S : Set K) := by
    intro u a ha
    have h := Submodule.smul_mem (S : Submodule (𝓞 K) K) (u : 𝓞 K) ha
    rw [Algebra.smul_def] at h
    exact h
  have hinv : ∀ b : K, ((ε⁻¹ : (𝓞 K)ˣ) : K) * ((ε : K) * b) = b := by
    intro b
    rw [← mul_assoc, ← coe_mul, inv_mul_cancel]
    simp
  have hinv' : ∀ b : K, (ε : K) * (((ε⁻¹ : (𝓞 K)ˣ) : K) * b) = b := by
    intro b
    rw [← mul_assoc, ← coe_mul, mul_inv_cancel]
    simp
  let e : (S : Set K) ≃ (S : Set K) :=
    { toFun := fun a => ⟨(ε : K) * a, hmem ε a a.2⟩
      invFun := fun a => ⟨((ε⁻¹ : (𝓞 K)ˣ) : K) * a, hmem ε⁻¹ a a.2⟩
      left_inv := fun a => Subtype.ext (hinv a)
      right_inv := fun a => Subtype.ext (hinv' a) }
  rw [witt_subspace_prop_of_inf_place_sum_lem, witt_subspace_prop_of_inf_place_sum_lem,
    ← e.tsum_eq (fun a => w a * matrixDef_738 A (a : K) (fun v ↦ t * expInfPlaceDef y v)),
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  change _ = IsAbsLtPred12 A y * (w ((ε : K) * a) * matrixDef_738 A ((ε : K) * a) _)
  rw [mul_left_comm (IsAbsLtPred12 A y), witt_subspace_eq_of_inf_place_lem_54, ← mul_assoc (w _) (infPlaceProdInfPlaceDef _ _),
    hunit ε a a.2]
  ring

end ZetaLSeriesNs44

end Deduction
