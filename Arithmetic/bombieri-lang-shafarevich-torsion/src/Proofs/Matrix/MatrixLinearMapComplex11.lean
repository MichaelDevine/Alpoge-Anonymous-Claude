import Proofs.MvPolynomial.MvpolyMatrixDet28

set_option autoImplicit false
noncomputable section
open UniformSpace
open Matrix hiding vec
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
theorem aux_lem_2290 : AuxStruct87 → matrixLinearMapComplexDef_27 := by
  rintro o n N d a J _ θ ha ⟨m, 𝒢, Z, Y, ε, Γ, π, Ω, K, hθ⟩ k U G aux_sym_425 s hs
  have aux_sym_2124 := o.aux_sym_9640
  have h := fun t (ht : t ∈ U) => hθ (G t) (by
    obtain ⟨Z', ε', p⟩ := o.aux_sym_9015 n N _ d a 0 J _ _ aux_sym_425 t ht
    obtain ⟨e, γ, -, c⟩ := aux_sym_425.canonical
    obtain ⟨Γ', q, -⟩ := o.aux_sym_6754 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pj : ∀ t ∈ U, AuxNs244 d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  have up := fun t (ht : t ∈ U) => (o.aux_sym_10278 n a _ _ _ _ _ (h t ht).2.1).2.2.2.2.1
  obtain ⟨O, aux_sym_2887, h_step_10270, Φ, μ', mt, aux_sym_10413, aux_sym_638⟩ := o.AuxNs2556 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) aux_sym_425 pj rfl
    (fun t => Γ (G t)) (fun t ht => (h t ht).2.1.aux_sym_3187) s hs
  choose Ψ hΨ using fun t : O => o.aux_sym_6529 n a _ _ _ _ _ (h t (h_step_10270 t.2)).2.1 _ _ _ _ _ (Φ t) (h s hs).2.1 (aux_sym_638 t)
  have mt' := (o.AuxNs794 n (Z (G s)) (E k) O (fun t => Z (G t)) Φ μ' mt).2 a (Γ (G s)) (Y (G s)) (π (G s)) (Ω (G s))
    (fun t => Γ (G t)) (fun t => Y (G t)) (fun t => π (G t)) (fun t => Ω (G t)) Ψ (h s hs).2.1 (fun t ht => (h t (h_step_10270 ht)).2.1) hΨ
  obtain ⟨rk, hig⟩ := o.AuxNs713 n (Fin m → ℂ) 𝒢 (Y (G s)) (K (G s)) (E k) O (fun t => Y (G t)) (fun t => K (G t)) Ψ
    (fun t v => μ' t v ∘ π (G t)) ∅ mt'
  generalize (K (G s)).aux_sym_332 = r at rk
  have ex : ∀ t, ∃ β : Fin r → Completion (K (G t)).S, t ∈ O → ∃ ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] complexDef_525,
      (K (G t)).P.AuxNs564 β ∧ ∀ ξ μ, auxDef_6963 d (G t) ξ (ε (G t)) μ →
        θ (G t) ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (aux_sym_317 (auxDef_10385 β ((K (G t)).aux_sym_1211 (μ ∘ π (G t))))) := fun t => by
    by_cases ht : t ∈ O
    · obtain ⟨β, p⟩ := (h t (h_step_10270 ht)).2.2 r (rk t ht).1
      exact ⟨β, fun _ => p⟩
    · exact ⟨fun _ => 0, fun x => absurd x ht⟩
  choose β hβ using ex
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ t ht).elim fun _ p => p.1
  refine ⟨r, O, θ', _, aux_sym_2887, hi, fun t ht v w => ?_⟩
  obtain ⟨ι, fr, hι⟩ := hβ t ht
  have key : ∀ v, aux_sym_5344 d θ G t v = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (aux_sym_317 (θ' t v)) := fun v => by
    obtain ⟨μ, hμ⟩ := (aux_sym_2124.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) aux_sym_425 pj t (h_step_10270 ht) v).1
    have aux_sym_3044 : auxDef_2403 (μ' t v ∘ π (G t) - μ ∘ π (G t)) := (up t (h_step_10270 ht) (μ' t v - μ)).2.1 (aux_sym_10413 t ht v μ hμ)
    have c := (o.aux_sym_1772 n _ 𝒢 _ (K (G t)) r (β t) fr _ (μ ∘ π (G t)) ((rk t ht).2 v)
      ((up t (h_step_10270 ht) μ).1 ((aux_sym_2124.1 n N d J _ _ _ _ (pj t (h_step_10270 ht))).2.2 μ hμ).1)).2.1 aux_sym_3044
    rw [(e t ht v).trans c]
    exact hι _ μ hμ
  rw [key, key, inner_smul_left, inner_smul_right, ι.inner_map_map, ← mul_assoc, map_inv₀, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
end aux_sym_7646.aux_sym_8701
