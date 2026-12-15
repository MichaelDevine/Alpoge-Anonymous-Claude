import Proofs.TensorLiouville.CoreArithmeticNs3214Det6

set_option autoImplicit false
noncomputable section
open UniformSpace
open Matrix hiding vec
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
theorem tensor_liouville_eq_lem_80 : TensorLiouvilleStruct12 → IsMatrixExistsPred258 := by
  rintro o n N d a J _ θ ha ⟨m, 𝒢, Z, Y, ε, Γ, π, Ω, K, hθ⟩ k U G lin_indep_exists_lem s hs
  have polynomial_rings_eq_lem_1228 := o.MatrixLinearNs2568
  have h := fun t (ht : t ∈ U) => hθ (G t) (by
    obtain ⟨Z', ε', p⟩ := o.PolynomialRingsNs1896 n N _ d a 0 J _ _ lin_indep_exists_lem t ht
    obtain ⟨e, γ, -, c⟩ := lin_indep_exists_lem.canonical
    obtain ⟨Γ', q, -⟩ := o.MatrixLinearNs1718 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pj : ∀ t ∈ U, MatrixLinearNs80 d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  have up := fun t (ht : t ∈ U) => (o.CoreArithmeticNs3740 n a _ _ _ _ _ (h t ht).2.1).2.2.2.2.1
  obtain ⟨O, schemesCurvesDef_228, h_mem_hyp_836, Φ, μ', mt, coreArithmeticDef_2782, IsMvpolyPolyCoeffNeZeroPred⟩ := o.MatrixLinearNs988 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) lin_indep_exists_lem pj rfl
    (fun t => Γ (G t)) (fun t ht => (h t ht).2.1.idealMatrixDetDef) s hs
  choose Ψ hΨ using fun t : O => o.MatrixLinearNs1676 n a _ _ _ _ _ (h t (h_mem_hyp_836 t.2)).2.1 _ _ _ _ _ (Φ t) (h s hs).2.1 (IsMvpolyPolyCoeffNeZeroPred t)
  have mt' := (o.CoreArithmeticNs416 n (Z (G s)) (E k) O (fun t => Z (G t)) Φ μ' mt).2 a (Γ (G s)) (Y (G s)) (π (G s)) (Ω (G s))
    (fun t => Γ (G t)) (fun t => Y (G t)) (fun t => π (G t)) (fun t => Ω (G t)) Ψ (h s hs).2.1 (fun t ht => (h t (h_mem_hyp_836 ht)).2.1) hΨ
  obtain ⟨rk, hig⟩ := o.CoreArithmeticNs370 n (Fin m → ℂ) 𝒢 (Y (G s)) (K (G s)) (E k) O (fun t => Y (G t)) (fun t => K (G t)) Ψ
    (fun t v => μ' t v ∘ π (G t)) ∅ mt'
  generalize (K (G s)).artinGaloisDef_56 = r at rk
  have ex : ∀ t, ∃ β : Fin r → Completion (K (G t)).S, t ∈ O → ∃ ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] ComplexAnalyticStruct16,
      (K (G t)).P.IsFrame β ∧ ∀ ξ μ, IsTensorLiouvilleExistsPred34 d (G t) ξ (ε (G t)) μ →
        θ (G t) ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (suppCoeffDef (matrixLinearDef_1188 β ((K (G t)).sumDef_80 (μ ∘ π (G t))))) := fun t => by
    by_cases ht : t ∈ O
    · obtain ⟨β, p⟩ := (h t (h_mem_hyp_836 ht)).2.2 r (rk t ht).1
      exact ⟨β, fun _ => p⟩
    · exact ⟨fun _ => 0, fun x => absurd x ht⟩
  choose β hβ using ex
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ t ht).elim fun _ p => p.1
  refine ⟨r, O, θ', _, schemesCurvesDef_228, hi, fun t ht v w => ?_⟩
  obtain ⟨ι, fr, hι⟩ := hβ t ht
  have key : ∀ v, mvpolyPolyDef_720 d θ G t v = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (suppCoeffDef (θ' t v)) := fun v => by
    obtain ⟨μ, hμ⟩ := (polynomial_rings_eq_lem_1228.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) lin_indep_exists_lem pj t (h_mem_hyp_836 ht) v).1
    have IsCoreArithmeticLtPred24 : IsConvexMeasureExistsPred22 (μ' t v ∘ π (G t) - μ ∘ π (G t)) := (up t (h_mem_hyp_836 ht) (μ' t v - μ)).2.1 (coreArithmeticDef_2782 t ht v μ hμ)
    have c := (o.ConvexMeasureNs388 n _ 𝒢 _ (K (G t)) r (β t) fr _ (μ ∘ π (G t)) ((rk t ht).2 v)
      ((up t (h_mem_hyp_836 ht) μ).1 ((polynomial_rings_eq_lem_1228.1 n N d J _ _ _ _ (pj t (h_mem_hyp_836 ht))).2.2 μ hμ).1)).2.1 IsCoreArithmeticLtPred24
    rw [(e t ht v).trans c]
    exact hι _ μ hμ
  rw [key, key, inner_smul_left, inner_smul_right, ι.inner_map_map, ← mul_assoc, map_inv₀, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
end ProjectiveVarieties.CoreArithmeticNs3214
