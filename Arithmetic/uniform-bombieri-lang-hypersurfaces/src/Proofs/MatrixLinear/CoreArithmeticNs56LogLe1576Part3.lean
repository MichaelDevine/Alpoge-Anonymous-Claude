import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14
import Proofs.MatrixLinear.MatrixLinearNs1602ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs2242CoreArithmeticLe

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} {n : ℕ}

private lemma log_le_lem_1576 (U : MatrixLinearNs626 X n) (x : X) : 0 ≤ U.α x := by
  apply Real.log_nonneg
  have : 0 ≤ matrixNormSumDef (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private lemma matrix_linear_subset_lem_14 [TopologicalSpace X] (U : MatrixLinearNs626 X n) (ψ : X → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    U.matrix_linear_eventually_lem_2 ψ ⊆ U.matrix_linear_eventually_lem_2 (ψ + t • U.α) := by
  rintro f ⟨artin_galois_prop_lem_1672, zero, h_sum_hyp_258⟩
  refine ⟨artin_galois_prop_lem_1672, zero, lt_of_le_of_lt ?_ h_sum_hyp_258⟩
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_nonneg ht (log_le_lem_1576 U x)]

theorem matrix_linear_eq_lem_8526 : IsMatrixLinearEqPred1872 := by
  intro l cs _ _ n X X' _ _ U π e φ hU hπ hφ
  have mvpoly_poly_submodule_exists_lem_6 : U.IsMvpolyPolyAbsNeZeroPred2 := hU.1
  have h_supp_mem_hyp_54 : U.MatrixLinearNs220 U.α := (l.matrix_linear_prop_of_norm_lem_16 (n + 1) X U mvpoly_poly_submodule_exists_lem_6).2.2.2.2.2.2.1
  have h_eq_hyp_1204 : ∀ a b : ℝ, U.ConvexMeasureAlgebraNs (a • (φ + b • U.α)) := fun a b =>
    Submodule.smul_mem _ a (Submodule.add_mem _ hφ (Submodule.smul_mem _ b (Submodule.subset_span h_supp_mem_hyp_54)))
  have hfin := (l.val_fld_2340 (n + 1) X U mvpoly_poly_submodule_exists_lem_6).2
  obtain ⟨c, hc⟩ := MatrixLinearNs1602.matrix_linear_le_lem_442 l cs.separation U π e hU hπ
  have key := CoreArithmeticNs2242.core_arithmetic_eq_lem_22812 (n + 1) e
    (fun ε s => (((n + 1).factorial * dim ((U.pull π).matrix_linear_eventually_lem_2 (s • (φ ∘ π + ε • (U.pull π).α)))) : ℝ))
    (fun ε s => (((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • (φ + ε • U.α)))) : ℝ)) (fun _ _ => by positivity)
    ?_ ?_
  · exact key
  · intro ε _
    have hε : U.ConvexMeasureAlgebraNs (φ + ε • U.α) := by simpa using h_eq_hyp_1204 1 ε
    obtain ⟨C, hC⟩ := (hfin _ hε).2.2.2.2
    refine ⟨(n + 1).factorial * C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with s hs
    have := hC s hs
    have hfac : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc (((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • (φ + ε • U.α)))) : ℝ)
        ≤ (n + 1).factorial * (C * s ^ (n + 1)) := mul_le_mul_of_nonneg_left this hfac
      _ = (n + 1).factorial * C * s ^ (n + 1) := by ring
  · intro ε hε
    filter_upwards [eventually_ge_atTop (max 1 ((c : ℝ) / ε))] with s hs
    have h_norm_lt_hyp_12 : (c : ℝ) ≤ s * ε := (div_le_iff₀ hε).mp (le_trans (le_max_right _ _) hs)
    set ψ := s • (φ + ε • U.α) with hψ
    have h1 : dim ((U.pull π).matrix_linear_eventually_lem_2 (s • (φ ∘ π + ε • (U.pull π).α))) ≤ e * dim (U.matrix_linear_eventually_lem_2 (ψ + (c : ℝ) • U.α)) :=
      hc ψ (h_eq_hyp_1204 s ε)
    have h_eq_hyp_9734 : ψ + (c : ℝ) • U.α + (s * ε - c) • U.α = s • (φ + (2 * ε) • U.α) := by
      funext x
      simp only [hψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : U.matrix_linear_eventually_lem_2 (ψ + (c : ℝ) • U.α) ⊆ U.matrix_linear_eventually_lem_2 (s • (φ + (2 * ε) • U.α)) := by
      rw [← h_eq_hyp_9734]
      exact matrix_linear_subset_lem_14 U _ (by linarith)
    have := (hfin _ (h_eq_hyp_1204 s (2 * ε))).1
    have h3 : dim (U.matrix_linear_eventually_lem_2 (ψ + (c : ℝ) • U.α)) ≤ dim (U.matrix_linear_eventually_lem_2 (s • (φ + (2 * ε) • U.α))) :=
      Submodule.finrank_mono (Submodule.span_mono h2)
    have h4 : dim ((U.pull π).matrix_linear_eventually_lem_2 (s • (φ ∘ π + ε • (U.pull π).α))) ≤
        e * dim (U.matrix_linear_eventually_lem_2 (s • (φ + (2 * ε) • U.α))) := h1.trans (Nat.mul_le_mul_left e h3)
    have h5 : (dim ((U.pull π).matrix_linear_eventually_lem_2 (s • (φ ∘ π + ε • (U.pull π).α))) : ℝ) ≤
        e * dim (U.matrix_linear_eventually_lem_2 (s • (φ + (2 * ε) • U.α))) := by exact_mod_cast h4
    have hfac : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc (((n + 1).factorial * dim ((U.pull π).matrix_linear_eventually_lem_2 (s • (φ ∘ π + ε • (U.pull π).α)))) : ℝ)
        ≤ (n + 1).factorial * (e * dim (U.matrix_linear_eventually_lem_2 (s • (φ + (2 * ε) • U.α)))) :=
          mul_le_mul_of_nonneg_left h5 hfac
      _ = e * (((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • (φ + (2 * ε) • U.α)))) : ℝ) := by ring

end Arithmetic2.MilnorWood.CoreArithmeticNs56
