import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.ArtinGalois.ArtinGaloisNs308ProdMemMatrix

set_option autoImplicit false
namespace UniformPoints2.ArtinGaloisNs308
open MvPolynomial
theorem polynomial_rings_prop_lem_16 {K L : Type} [Field K] [Field L] (φ : K →+* L) {m C N s r : ℕ} {κ : Fin C → K} {ξ : Fin N → K} {η : Fin s ⊕ Fin r → K} {f : Option (Fin r) → K} (h : PolynomialRingsNs2228 m κ ξ η f) :
    PolynomialRingsNs2228 m (φ ∘ κ) (φ ∘ ξ) (φ ∘ η) (φ ∘ f) := ⟨h.1, h.2.1, (map_ne_zero φ).2 h.2.2.1, fun o => ⟨(Sum.comp_elim φ κ (η ∘ .inr)).subst (motive := fun y => SmoothHypersurfaces.EffectiveForm.WittSubspaceNs1056 C y (φ (η o))) (mvpoly_poly_exists_of_ideal_prime_lem φ (h.2.2.2.1 o).1),
      (Sum.comp_elim φ κ ξ).subst (motive := fun y => SmoothHypersurfaces.EffectiveForm.IsArtinGaloisExistsPred460 C y (φ (η o))) (mvpoly_poly_ne_zero_lem_320 φ (h.2.2.2.1 o).2)⟩, fun o => (Sum.comp_elim φ κ η).subst (motive := fun y => SmoothHypersurfaces.EffectiveForm.IsArtinGaloisExistsPred460 C y (φ (f o))) (mvpoly_poly_ne_zero_lem_320 φ (h.2.2.2.2 o))⟩
theorem snd (core_arithmetic_eq_lem_6828 : UniformPoints2.IsComputableExistsPred164) (polynomial_rings_eq_lem_4332 : UniformPoints2.IsPolynomialRingsExistsPred454) (lq : UniformPoints2.IsComputableExistsPred186) (artin_galois_eq_lem_1482 : UniformPoints2.IsPolynomialRingsEventuallyPred26) (abelianHeightsDef_160 : UniformPoints2.IsMvpolyPolyTotDegEventuallyPred) (polynomial_rings_eq_lem_1414 : UniformPoints2.IsPolynomialRingsEqPred1386) : UniformPoints2.IsLogNeZeroPred6 := fun qs => by
  obtain ⟨E, IsSumEqPred54, lq⟩ := lq
  obtain ⟨R, kl⟩ := core_arithmetic_eq_lem_6828 E IsSumEqPred54
  refine (qs E R kl).imp fun c h => ⟨h.1, fun σ k _ _ _ K L _ _ _ _ j m C N s r κ ξ η f ⟨φ⟩ l artin_galois_eq_lem_276 Ω _ _ ρ e p g => ?_⟩
  let χ : K →+* ℂ := φ.comp j
  let ψ : k →+* ℂ := χ.comp (algebraMap k K)
  have h_step_hyp_13224 : ψ = φ.comp (algebraMap k L) := RingHom.ext fun a => congrArg φ (j.commutes a)
  have H : PolynomialRingsNs2228 m (ψ ∘ κ) (φ ∘ ξ) (χ ∘ η) (χ ∘ f) := by
    rw [h_step_hyp_13224]
    exact polynomial_rings_prop_lem_16 φ artin_galois_eq_lem_276.2.2.2.1
  obtain ⟨n, ln, o⟩ := h.2 σ m C N s r _ (ψ ∘ ρ ∘ e) _ _ _ H l
  have mvpolyPolyMvpolyDef_202 : Sum.elim (ψ ∘ κ) (pre (ψ ∘ ρ ∘ e) n) = ψ ∘ Sum.elim κ (pre (ρ ∘ e) n) := (Sum.comp_elim ψ κ (pre (ρ ∘ e) n)).symm
  have tensor_liouville_eq_lem : ∀ i, IsConvexMeasureExistsPred2 N (ψ ∘ κ) (ψ ∘ ρ ∘ e) i = ψ ∘ IsConvexMeasureExistsPred2 N κ (ρ ∘ e) i := fun i => funext fun _ => by simp only [IsConvexMeasureExistsPred2, Function.comp, map_sum, map_mul]
  have cf := (abelianHeightsDef_160 k K χ _ (Sum.elim κ (pre (ρ ∘ e) n))).2
  have e0 := fun x Q => wittWittMvpolyDef_10 (ι := Fin N) ψ (ψ := ψ) (RingHom.comp_id ψ).symm x Q
  simp only [CoreArithmeticNs96, mvpolyPolyMvpolyDef_202, tensor_liouville_eq_lem] at o
  obtain ⟨A, a, b, o⟩ | ⟨u, o⟩ | ⟨P, b, o⟩ | ⟨b, -, a, o⟩ := o
  · obtain ⟨Q, -, rfl⟩ := (cf _).1 n A b
    refine (a ?_).elim
    rw [artin_galois_eq_lem_276.2.2.1.eq_zero_of_aeval_eq_zero Q ((wittWittMvpolyDef_10 χ rfl _ Q).1 ((congrArg (eval · _) (funext fun i => map_div₀ χ _ _)).trans o)), map_zero]
  · exact (artin_galois_eq_lem_276.2.2.2.2 u (polynomial_rings_eq_lem_1414 k K χ _ _ s r η n m (f u) artin_galois_eq_lem_276.1 artin_galois_eq_lem_276.2.1 o)).elim
  · obtain ⟨Q, d, rfl⟩ := (cf _).1 n P b
    obtain ⟨a, i, -, o⟩ | ⟨a, o⟩ := o
    · exact (o ((e0 _ Q).2 (g i ((wittWittMvpolyDef_10 φ h_step_hyp_13224 ξ Q).1 a)))).elim
    · exact ⟨n, ln, Q, fun z => a ((wittWittMvpolyDef_10 φ h_step_hyp_13224 ξ Q).2 z), d, fun i w => (e0 _ Q).1 (o i w)⟩
  · rw [((kl.2 b).1 n).resolve_left a] at o
    exact ((artin_galois_eq_lem_1482 E Ω ℂ (ψ.comp ρ) e).1 b n o (polynomial_rings_eq_lem_4332 E Ω ℚ (fun S => (p S).map fun f => f.toRingHom.toRatAlgHom) lq)).elim
end UniformPoints2.ArtinGaloisNs308
