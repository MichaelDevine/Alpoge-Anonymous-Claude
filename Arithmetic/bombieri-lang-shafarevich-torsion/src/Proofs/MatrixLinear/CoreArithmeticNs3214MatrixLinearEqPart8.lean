import Proofs.MatrixLinear.CoreArithmeticNs3214SuppCoeff
set_option autoImplicit false

namespace SmoothHypersurfaces.CoreArithmeticNs3214
open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

theorem matrix_linear_eq_lem_14050 : IsMatrixBijNormLePred → IsTendstoCoeffNormIffPred → LinIndepSubmoduleMatrixStruct2 → IsSubmoduleMatrixNormExistsPred → IsMatrixDetNormLtPred → IsMatrixTendstoEqPred → IsMatrixExistsPred132 := by
  intro polynomial_rings_eq_lem_1228 _ gp core_arithmetic_le_lem_4224 hs hc n d r θ h
  obtain ⟨c, c0, hN⟩ := core_arithmetic_le_lem_4224 r
  have inj := (polynomial_rings_eq_lem_1228 r).1.1
  refine ⟨c, c0, fun F ξ hF hξ => (map_eq_zero_iff suppCoeffDef inj).trans (h.ker F ξ hF hξ), hc n d r θ h, ?_⟩
  intro p Φ ξ η t₀ h_step_hyp_39016 matrix_linear_le_lem_2338 h_step_hyp_36478 derivCoeffSumDef pos
  have pos' : 0 < matrixDetDef_84 fun a => suppCoeffDef (θ (Φ t₀) (ξ a t₀)) := pos
  obtain ⟨y, on, sp, dt⟩ := (gp _ p fun a => suppCoeffDef (θ (Φ t₀) (ξ a t₀))).2.2.2.2.2 pos'
  have le : Submodule.span ℂ (Set.range fun a => suppCoeffDef (θ (Φ t₀) (ξ a t₀))) ≤
      (homogeneousSubmodule (Fin n) ℂ d).map (suppCoeffDef ∘ₗ θ (Φ t₀)) := Submodule.span_le.2 (by
    rintro _ ⟨a, rfl⟩
    exact ⟨ξ a t₀, (h_step_hyp_36478 a).2.self_of_nhds, rfl⟩)
  have ex : ∀ a, ∃ ζ, suppCoeffDef (θ (Φ t₀) ζ) = y a := fun a => by
    obtain ⟨ζ, -, e⟩ := le (sp.le (Submodule.subset_span ⟨a, rfl⟩))
    exact ⟨ζ, e⟩
  choose ζ hζ using ex
  obtain rfl : (fun a => suppCoeffDef (θ (Φ t₀) (ζ a))) = y := _root_.funext hζ
  have key := fun κ => hs n d r θ h p Φ ξ η t₀ (fun a => θ (Φ t₀) (ζ a)) κ h_step_hyp_39016 matrix_linear_le_lem_2338 h_step_hyp_36478 derivCoeffSumDef pos' (fun a => ⟨on.1 a, ζ a, rfl⟩) dt
  refine ⟨key 0 (Finset.sum_nonneg fun a _ => sq_nonneg _), fun m => key _ (hN (θ (Φ t₀) η) p _ ?_ on (sp.ge m))⟩
  obtain ⟨ω, hω, e⟩ := le m
  have e' : θ (Φ t₀) ω = θ (Φ t₀) η := inj e
  rw [← e']
  exact h.nil _ ω ⟨h_step_hyp_39016.2.self_of_nhds, matrix_linear_le_lem_2338⟩ hω

end SmoothHypersurfaces.CoreArithmeticNs3214
