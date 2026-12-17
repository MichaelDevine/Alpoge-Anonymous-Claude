import Proofs.MvPolynomial.MvpolyMatrixDet30

set_option autoImplicit false
noncomputable section
open UniformSpace
open Matrix hiding vec
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
theorem aux_lem_26067 : complexNormDef → matrixLinearMapComplexDef_2 → auxDef_13457 → complexAnalyticDerivDef_12 → auxDef_11816 → matrixLinearMapComplexDef_15 := by
  rintro of h_step_13632 aux_sym_9551 aux_sym_2124 aux_sym_1403 n N d J _ θ ⟨m, Γ, Z, ε, K, hθ⟩ k a b U G aux_sym_425 s hs
  have h := fun t ht => hθ (G t) (aux_sym_9551 n N k d a b J U G aux_sym_425 t ht)
  have pj : ∀ t ∈ U, AuxNs244 d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  obtain ⟨O, aux_sym_2887, h_step_10270, Φ, μ', mt, aux_sym_10413⟩ := aux_sym_1403 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) aux_sym_425 pj s hs
  obtain ⟨rk, hig⟩ := h_step_13632 n (Fin m → ℂ) Γ (Z (G s)) (K (G s)) (E k) O (fun t => Z (G t)) (fun t => K (G t)) Φ μ' ∅ mt
  generalize (K (G s)).aux_sym_332 = r at rk
  have ex : ∀ t, ∃ β : Fin r → Completion (K (G t)).S, t ∈ O → ∃ ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] complexDef_525, (K (G t)).P.AuxNs564 β ∧
      ∀ ξ μ, auxDef_6963 d (G t) ξ (ε (G t)) μ → θ (G t) ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (aux_sym_317 (auxDef_10385 β ((K (G t)).aux_sym_1211 μ))) := fun t => by
    by_cases ht : t ∈ O
    · obtain ⟨β, p⟩ := (h t (h_step_10270 ht)).2 r (rk t ht).1
      exact ⟨β, fun _ => p⟩
    · exact ⟨fun _ => 0, fun x => absurd x ht⟩
  choose β hβ using ex
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ t ht).elim fun _ p => p.1
  refine ⟨r, O, θ', _, aux_sym_2887, hi, fun t ht v w => ?_⟩
  obtain ⟨ι, fr, hι⟩ := hβ t ht
  have key : ∀ v, aux_sym_5344 d θ G t v = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (aux_sym_317 (θ' t v)) := fun v => by
    obtain ⟨μ, hμ⟩ := (aux_sym_2124.2 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) aux_sym_425 pj t (h_step_10270 ht) v).1
    have c := (of n _ Γ _ (K (G t)) r (β t) fr _ μ ((rk t ht).2 v) ((aux_sym_2124.1 n N d J _ _ _ _ (pj t (h_step_10270 ht))).2.2 μ hμ).1).2.1 (aux_sym_10413 t ht v μ hμ)
    rw [(e t ht v).trans c]
    exact hι _ μ hμ
  rw [key, key, inner_smul_left, inner_smul_right, ι.inner_map_map, ← mul_assoc, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
end aux_sym_7646.aux_sym_8701
