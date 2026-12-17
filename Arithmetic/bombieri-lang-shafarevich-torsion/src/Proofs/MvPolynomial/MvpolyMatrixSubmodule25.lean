import Proofs.MvPolynomial.MvpolyMatrixDet55
set_option autoImplicit false

namespace aux_sym_4033.aux_sym_8701
open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

theorem aux_lem_33248 : matrixTraceComplexDef → aux_decl_493 → matrixDetSubmoduleDef_5 → matrixSubmoduleComplexDef_2 → matrixDetLinearMapDef_2 → matrixLinearMapComplexDef_10 → matrixLinearMapComplexDef_13 := by
  intro aux_sym_2124 _ gp aux_sym_6833 hs hc n d r θ h
  obtain ⟨c, c0, hN⟩ := aux_sym_6833 r
  have inj := (aux_sym_2124 r).1.1
  refine ⟨c, c0, fun F ξ hF hξ => (map_eq_zero_iff aux_sym_317 inj).trans (h.ker F ξ hF hξ), hc n d r θ h, ?_⟩
  intro p Φ ξ η t₀ h_step_34482 aux_sym_10448 h_step_32192 aux_sym_2737 pos
  have pos' : 0 < matrixDetComplexDef_69 fun a => aux_sym_317 (θ (Φ t₀) (ξ a t₀)) := pos
  obtain ⟨y, on, sp, dt⟩ := (gp _ p fun a => aux_sym_317 (θ (Φ t₀) (ξ a t₀))).2.2.2.2.2 pos'
  have le : Submodule.span ℂ (Set.range fun a => aux_sym_317 (θ (Φ t₀) (ξ a t₀))) ≤
      (homogeneousSubmodule (Fin n) ℂ d).map (aux_sym_317 ∘ₗ θ (Φ t₀)) := Submodule.span_le.2 (by
    rintro _ ⟨a, rfl⟩
    exact ⟨ξ a t₀, (h_step_32192 a).2.self_of_nhds, rfl⟩)
  have ex : ∀ a, ∃ ζ, aux_sym_317 (θ (Φ t₀) ζ) = y a := fun a => by
    obtain ⟨ζ, -, e⟩ := le (sp.le (Submodule.subset_span ⟨a, rfl⟩))
    exact ⟨ζ, e⟩
  choose ζ hζ using ex
  obtain rfl : (fun a => aux_sym_317 (θ (Φ t₀) (ζ a))) = y := _root_.funext hζ
  have key := fun κ => hs n d r θ h p Φ ξ η t₀ (fun a => θ (Φ t₀) (ζ a)) κ h_step_34482 aux_sym_10448 h_step_32192 aux_sym_2737 pos' (fun a => ⟨on.1 a, ζ a, rfl⟩) dt
  refine ⟨key 0 (Finset.sum_nonneg fun a _ => sq_nonneg _), fun m => key _ (hN (θ (Φ t₀) η) p _ ?_ on (sp.ge m))⟩
  obtain ⟨ω, hω, e⟩ := le m
  have e' : θ (Φ t₀) ω = θ (Φ t₀) η := inj e
  rw [← e']
  exact h.nil _ ω ⟨h_step_34482.2.self_of_nhds, aux_sym_10448⟩ hω

end aux_sym_4033.aux_sym_8701
