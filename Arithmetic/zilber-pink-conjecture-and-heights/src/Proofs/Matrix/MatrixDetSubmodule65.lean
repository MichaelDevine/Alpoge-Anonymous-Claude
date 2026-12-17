import Proofs.Convex.ConvexDerivationMvpoly2
import Proofs.Matrix.MatrixSubmoduleLinearMapEq15
import Proofs.Derivation.DerivationMvpolyPoly68
import Proofs.Measure.MeasureIntegrableIntegralEq82

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_5475.Q
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475

theorem aux_sym_1335 : complexDef_17 := fun _ _ f D ho hf => complex_lem_373 f D ho hf

theorem aux_sym_7987 : complexDef_104 := by
  intro d ι _ K P hP
  obtain ⟨Q, h, h0, h1, h2⟩ := mvpoly_poly_ne_zero_lem_27 (K := K) P hP
  exact ⟨⟨Q, h, h0, fun j => (h2 j).1, fun j => let ⟨u, v, _, _, e⟩ := (h2 j).2.2.2; ⟨u, v, e⟩⟩, h1,
    fun j => (h2 j).2⟩

theorem aux_sym_2375 : auxDef_6420 := fun _ _ _ _ K a ha =>
  ⟨aux_sym_1491 K a, fun _ => Iff.rfl, fun _ h => aux_lem_8863 h, aux_mem_lem_894, fun _ h =>
    ⟨complex_deriv_mem_lem_4 ha h, aux_lem_28899 h, aux_lem_33101 ha h, complex_deriv_eq_of_derivation_lem ha h⟩⟩

theorem aux_sym_8562 : auxDef_5173 := fun _ _ _ _ _ _ _ ω ha h => lin_indep_complex_eq_lem_5 ha ω h

theorem complex_analytic_iff_lem_3 {d : Type} [Fintype d] {a : d → ℂ} {ψ : (d → ℂ) → ℂ} :
    ψ ∈ aux_sym_1491 ⊤ a ↔ AnalyticAt ℂ ψ a ∧ ∃ D ∈ 𝓝 a, complexDef_202 D ψ :=
  and_congr_right fun _ => ⟨fun ⟨P, h0, _, h⟩ => ⟨_, h, P, h0, fun _ k => k⟩,
    fun ⟨_, hD, P, h0, h⟩ => ⟨P, h0, fun _ _ => trivial, mem_of_superset hD h⟩⟩

theorem aux_decl_357 : auxDef_5453 := fun _ _ _ _ _ _ _ ha hξ hC _ h1 h2 h3 => eventually_nhds_eq_of_complex_lem_5 ha hξ hC (complex_analytic_iff_lem_3.2 ⟨h1, h2⟩) h3

theorem of_matrix_complex_lem_14 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (c : (d → ℂ) → Matrix n n ℂ)
    {w : d → ℂ} (h : (c w).det ≠ 0) (z : d → ℂ) : ∑ i, z i • aux_sym_165 c i w = 0 ↔ aux_sym_1133 ℂ c w z = 0 := by
  have e : ∑ i, z i • aux_sym_165 c i w = aux_sym_1133 ℂ c w z * (c w)⁻¹ := by
    simp only [aux_sym_165, ← Matrix.smul_mul, ← Finset.sum_mul]
    congr 1
    ext p q
    rw [Matrix.sum_apply]
    exact (sum_eq_of_complex_lem_59 (fderiv ℂ (fun y => c y p q) w) z).symm
  rw [e]
  refine ⟨fun k => ?_, fun k => by rw [k, Matrix.zero_mul]⟩
  rw [← nonsing_inv_mul_cancel_right (c w) (aux_sym_1133 ℂ c w z) h.isUnit, k, Matrix.zero_mul]

theorem aux_sym_3463 : auxDef_10593 := by
  intro u1 _ _ d n ι _ _ _ _ K a c D s μ ha hK hc h0 hr hμ hD ψ h1 h2 h3
  refine aux_lem_29618 ha D hK (aux_sym_165 c) s μ hr hμ (fun j => (of_matrix_complex_lem_14 c h0 _).2 (hD j)) (complex_analytic_iff_lem_3.2 ⟨h1, h2⟩) ?_
  filter_upwards [h3, (((u1 ℂ _ {a}).2.2 n c hc).1 a rfl).continuousAt.eventually_ne h0] with w aux_sym_5336 aux_sym_5555 z hz
  exact aux_sym_5336 z ((of_matrix_complex_lem_14 c aux_sym_5555 z).1 hz)

theorem aux_sym_5769 : auxDef_13154 := by
  intro _ _ _ aux_sym_498 d n _ _ _ _ c D a s μ ho hc ha aux_sym_5420 h0 hN hr hμ hD
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := aux_sym_498 d n c D ho aux_sym_5420 h0
  have mem : ∀ w ∈ D, ∀ j, aux_sym_165 c j w ∈ Submodule.span ℂ (Set.range fun i => aux_sym_165 c i a) := by
    intro w hw j
    refine mem_of_submodule_linear_map_lem_11 _ _ fun ν hν => ?_
    have := eventually_nhds_eq_zero_of_lin_indep_lem (aux_sym_165 c) s μ (fun l i => by
      simp only [sum_eq_of_matrix_linear_map_lem_3 l (aux_sym_165 c i _)]
      exact sum_mem_of_complex_finset_lem _ fun p => sum_mem_of_complex_finset_lem _ fun q => aux_lem_12045 (complex_analytic_iff_lem_3.2 ⟨aux_sym_8407 i p q a ha, hN i p q⟩) (aux_lem_8863 trivial))
      (mem_of_superset (ho.mem_nhds ha) fun y hy l i => ⟨(of_matrix_linear_map_lem_11 l fun p q => aux_sym_8407 i p q y hy).differentiableAt,
        fun k => by
          rw [deriv_eq_of_matrix_linear_map_lem l fun p q => (aux_sym_8407 k p q y hy).differentiableAt,
            deriv_eq_of_matrix_linear_map_lem l fun p q => (aux_sym_8407 i p q y hy).differentiableAt, ← map_sub, aux_sym_6691 y hy]⟩) hr hμ
      (fun ψ h1 h2 => hD ψ (complex_analytic_iff_lem_3.1 h1).1 (complex_analytic_iff_lem_3.1 h1).2 (by
        filter_upwards [h2, ho.mem_nhds ha] with y aux_sym_5336 aux_sym_5555 z hz
        exact aux_sym_5336 z ((of_matrix_complex_lem_14 c (h0 y aux_sym_5555) z).2 hz))) ν fun i => hν _ (Submodule.subset_span ⟨i, rfl⟩)
    exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun y => ν (aux_sym_165 c j y))
      (fun y hy => of_matrix_linear_map_lem_11 ν fun p q => aux_sym_8407 j p q y hy) hc ha (this.mono fun y k => k j) hw
  refine ⟨?_, mem⟩
  have aux_sym_3558 : ∀ j z, aux_sym_1133 ℂ (aux_sym_165 c j) a z ∈ Submodule.span ℂ (Set.range fun i => aux_sym_165 c i a) := fun j z =>
    mem_of_matrix_submodule_lem_11 _ (fun p q => (aux_sym_8407 j p q a ha).differentiableAt) 0
      (mem_of_superset (ho.mem_nhds ha) fun y hy => by simpa using mem y hy j) z
  have k : ∀ x : Matrix n n ℂ, (∀ j, x * aux_sym_165 c j a - aux_sym_165 c j a * x ∈ Submodule.span ℂ (Set.range fun i => aux_sym_165 c i a)) →
      ∀ y ∈ Submodule.span ℂ (Set.range fun i => aux_sym_165 c i a),
        x * y - y * x ∈ Submodule.span ℂ (Set.range fun i => aux_sym_165 c i a) := fun x h =>
    show Submodule.span ℂ (Set.range fun i => aux_sym_165 c i a) ≤ Submodule.comap
        (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x) (Submodule.span ℂ (Set.range fun i => aux_sym_165 c i a)) from
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h j)
  refine fun x hx => k x fun j => ?_
  have := neg_mem (k (aux_sym_165 c j a) (fun i => aux_sym_6691 a ha j i ▸ sub_mem (aux_sym_3558 _ _) (aux_sym_3558 _ _)) x hx)
  rwa [neg_sub] at this

end aux_sym_2832.aux_sym_5475.Q
