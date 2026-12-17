import Proofs.Measure.MeasureMvpolyLinIndep
import Proofs.Measure.MeasureMatrixDet11
import Proofs.Topology.EventuallyFilterIInfLe

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} {n : ℕ}

private lemma aux_le_lem_10145 (U : aux_sym_2191 X n) (x : X) : 0 ≤ U.α x := by
  apply Real.log_nonneg
  have : 0 ≤ aux_sym_1914 (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private lemma aux_subset_lem_32 [TopologicalSpace X] (U : aux_sym_2191 X n) (ψ : X → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    U.aux_decl_76 ψ ⊆ U.aux_decl_76 (ψ + t • U.α) := by
  rintro f ⟨aux_sym_5811, zero, h_step_42243⟩
  refine ⟨aux_sym_5811, zero, lt_of_le_of_lt ?_ h_step_42243⟩
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_nonneg ht (aux_le_lem_10145 U x)]

theorem aux_lem_20056 : auxDef_13282 := by
  intro l cs _ _ n X X' _ _ U π e φ hU hπ hφ
  have aux_sym_2720 : U.mvpolyEvalDef_9 := hU.1
  have h_step_31574 : U.AuxNs670 U.α := (l.aux_sym_11016 (n + 1) X U aux_sym_2720).2.2.2.2.2.2.1
  have h_step_6903 : ∀ a b : ℝ, U.AuxNs627 (a • (φ + b • U.α)) := fun a b =>
    Submodule.smul_mem _ a (Submodule.add_mem _ hφ (Submodule.smul_mem _ b (Submodule.subset_span h_step_31574)))
  have hfin := (l.fld_1041 (n + 1) X U aux_sym_2720).2
  obtain ⟨c, hc⟩ := MeasureMatrixNs31.aux_le_lem_1806 l cs.separation U π e hU hπ
  have key := EventuallyFilterNs2.filter_i_inf_le_of_eventually_lem (n + 1) e
    (fun ε s => (((n + 1).factorial * dim ((U.pull π).aux_decl_76 (s • (φ ∘ π + ε • (U.pull π).α)))) : ℝ))
    (fun ε s => (((n + 1).factorial * dim (U.aux_decl_76 (s • (φ + ε • U.α)))) : ℝ)) (fun _ _ => by positivity)
    ?_ ?_
  · exact key
  · intro ε _
    have hε : U.AuxNs627 (φ + ε • U.α) := by simpa using h_step_6903 1 ε
    obtain ⟨C, hC⟩ := (hfin _ hε).2.2.2.2
    refine ⟨(n + 1).factorial * C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with s hs
    have := hC s hs
    have hfac : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc (((n + 1).factorial * dim (U.aux_decl_76 (s • (φ + ε • U.α)))) : ℝ)
        ≤ (n + 1).factorial * (C * s ^ (n + 1)) := mul_le_mul_of_nonneg_left this hfac
      _ = (n + 1).factorial * C * s ^ (n + 1) := by ring
  · intro ε hε
    filter_upwards [eventually_ge_atTop (max 1 ((c : ℝ) / ε))] with s hs
    have h_step_11817 : (c : ℝ) ≤ s * ε := (div_le_iff₀ hε).mp (le_trans (le_max_right _ _) hs)
    set ψ := s • (φ + ε • U.α) with hψ
    have h1 : dim ((U.pull π).aux_decl_76 (s • (φ ∘ π + ε • (U.pull π).α))) ≤ e * dim (U.aux_decl_76 (ψ + (c : ℝ) • U.α)) :=
      hc ψ (h_step_6903 s ε)
    have h_step_55675 : ψ + (c : ℝ) • U.α + (s * ε - c) • U.α = s • (φ + (2 * ε) • U.α) := by
      funext x
      simp only [hψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : U.aux_decl_76 (ψ + (c : ℝ) • U.α) ⊆ U.aux_decl_76 (s • (φ + (2 * ε) • U.α)) := by
      rw [← h_step_55675]
      exact aux_subset_lem_32 U _ (by linarith)
    have := (hfin _ (h_step_6903 s (2 * ε))).1
    have h3 : dim (U.aux_decl_76 (ψ + (c : ℝ) • U.α)) ≤ dim (U.aux_decl_76 (s • (φ + (2 * ε) • U.α))) :=
      Submodule.finrank_mono (Submodule.span_mono h2)
    have h4 : dim ((U.pull π).aux_decl_76 (s • (φ ∘ π + ε • (U.pull π).α))) ≤
        e * dim (U.aux_decl_76 (s • (φ + (2 * ε) • U.α))) := h1.trans (Nat.mul_le_mul_left e h3)
    have h5 : (dim ((U.pull π).aux_decl_76 (s • (φ ∘ π + ε • (U.pull π).α))) : ℝ) ≤
        e * dim (U.aux_decl_76 (s • (φ + (2 * ε) • U.α))) := by exact_mod_cast h4
    have hfac : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc (((n + 1).factorial * dim ((U.pull π).aux_decl_76 (s • (φ ∘ π + ε • (U.pull π).α)))) : ℝ)
        ≤ (n + 1).factorial * (e * dim (U.aux_decl_76 (s • (φ + (2 * ε) • U.α)))) :=
          mul_le_mul_of_nonneg_left h5 hfac
      _ = e * (((n + 1).factorial * dim (U.aux_decl_76 (s • (φ + (2 * ε) • U.α)))) : ℝ) := by ring

end aux_sym_5167.aux_sym_7962.aux_sym_116
