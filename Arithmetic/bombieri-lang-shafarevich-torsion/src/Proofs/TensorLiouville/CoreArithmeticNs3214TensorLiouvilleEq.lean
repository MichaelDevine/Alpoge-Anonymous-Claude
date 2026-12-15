import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126

set_option autoImplicit false
noncomputable section
open UniformSpace
open Matrix hiding vec
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
theorem tensor_liouville_eq_lem_756 : IsNormLePred → IsMatrixAbsExistsPred2 → IsTensorLiouvilleExistsPred68 → IsTensorLiouvilleExistsPred46 → IsTensorLiouvilleExistsPred60 → IsMatrixExistsPred158 := by
  rintro of h_step_hyp_15438 combinatorics_graph_eq_lem_5482 polynomial_rings_eq_lem_1228 mvpolyPolyDef_182 n N d J _ θ ⟨m, Γ, Z, ε, K, hθ⟩ k a b U G lin_indep_exists_lem s hs
  have h := fun t ht => hθ (G t) (combinatorics_graph_eq_lem_5482 n N k d a b J U G lin_indep_exists_lem t ht)
  have pj : ∀ t ∈ U, MatrixLinearNs80 d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  obtain ⟨O, schemesCurvesDef_228, h_mem_hyp_836, Φ, μ', mt, coreArithmeticDef_2782⟩ := mvpolyPolyDef_182 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) lin_indep_exists_lem pj s hs
  obtain ⟨rk, hig⟩ := h_step_hyp_15438 n (Fin m → ℂ) Γ (Z (G s)) (K (G s)) (E k) O (fun t => Z (G t)) (fun t => K (G t)) Φ μ' ∅ mt
  generalize (K (G s)).artinGaloisDef_56 = r at rk
  have ex : ∀ t, ∃ β : Fin r → Completion (K (G t)).S, t ∈ O → ∃ ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] ComplexAnalyticStruct16, (K (G t)).P.IsFrame β ∧
      ∀ ξ μ, IsTensorLiouvilleExistsPred34 d (G t) ξ (ε (G t)) μ → θ (G t) ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (suppCoeffDef (matrixLinearDef_1188 β ((K (G t)).sumDef_80 μ))) := fun t => by
    by_cases ht : t ∈ O
    · obtain ⟨β, p⟩ := (h t (h_mem_hyp_836 ht)).2 r (rk t ht).1
      exact ⟨β, fun _ => p⟩
    · exact ⟨fun _ => 0, fun x => absurd x ht⟩
  choose β hβ using ex
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ t ht).elim fun _ p => p.1
  refine ⟨r, O, θ', _, schemesCurvesDef_228, hi, fun t ht v w => ?_⟩
  obtain ⟨ι, fr, hι⟩ := hβ t ht
  have key : ∀ v, mvpolyPolyDef_720 d θ G t v = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (suppCoeffDef (θ' t v)) := fun v => by
    obtain ⟨μ, hμ⟩ := (polynomial_rings_eq_lem_1228.2 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) lin_indep_exists_lem pj t (h_mem_hyp_836 ht) v).1
    have c := (of n _ Γ _ (K (G t)) r (β t) fr _ μ ((rk t ht).2 v) ((polynomial_rings_eq_lem_1228.1 n N d J _ _ _ _ (pj t (h_mem_hyp_836 ht))).2.2 μ hμ).1).2.1 (coreArithmeticDef_2782 t ht v μ hμ)
    rw [(e t ht v).trans c]
    exact hι _ μ hμ
  rw [key, key, inner_smul_left, inner_smul_right, ι.inner_map_map, ← mul_assoc, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
end ProjectiveVarieties.CoreArithmeticNs3214
