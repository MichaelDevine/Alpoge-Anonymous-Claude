module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs474
open MvPolynomial Arithmetic2.V.EffectiveForm

variable (S : MatrixLinearNs708)

private theorem polynomial_rings_eq_lem_4380 {e : ℕ} {Ω : Type} [Field Ω] [Algebra S.E Ω] {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} {w : Fin (S.r + 1) → S.E} (hξ : ξ o = 1)
    (hgen : General e ξ T w) : w o = 1 := by
  have h := hgen.1 (X o - 1) (by simp [hξ])
  simpa [sub_eq_zero] using h

theorem polynomial_rings_mem_lem_308 {g e : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.PolynomialRingsNs1212 g P o ξ T) {x : S.G.CoreArithmeticNs62 S.E}
    {w : Fin (S.r + 1) → S.E}
    (hx : x.ConvexMeasureNs74 w) (hgen : General e ξ T w) : x ∈ S.abelianHeightsDef_224 P := by
  have hξ : ξ o = 1 := hP.1.2.1
  have hw : w o = 1 := polynomial_rings_eq_lem_4380 S hξ hgen
  exact (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 hP.2.1 hx hξ hw).2 hgen.1

theorem polynomial_rings_eq_lem_5140 {g e : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (hP : S.PolynomialRingsNs1212 g P o ξ T) {τ : S.E ≃ₐ[S.k] S.E}
    (hloc : ∀ x, x ∈ S.abelianHeightsDef_224 P ↔ S.arithmeticAction τ x ∈ S.abelianHeightsDef_224 P)
    {x : S.G.CoreArithmeticNs62 S.E} {w : Fin (S.r + 1) → S.E} (hx : x.ConvexMeasureNs74 w) (hgen : General e ξ T w) :
    (S.arithmeticAction τ x).ConvexMeasureNs74 (fun l => τ (w l)) ∧ General e ξ T (fun l => τ (w l)) := by
  have hξ : ξ o = 1 := hP.1.2.1
  have hw : w o = 1 := polynomial_rings_eq_lem_4380 S hξ hgen
  have h_step_hyp_2630 : (S.arithmeticAction τ x).ConvexMeasureNs74 (fun l => τ (w l)) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx
  refine ⟨h_step_hyp_2630, ?_, ?_⟩
  · have hmem := (hloc x).1 (polynomial_rings_mem_lem_308 S hP hx hgen)
    exact (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 hP.2.1 h_step_hyp_2630 hξ (by rw [hw, map_one])).1 hmem
  · rintro ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩
    refine hgen.2 ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, ?_⟩
    have mvpoly_poly_coeff_eq_lem_106 : aeval (fun t : T => τ (w t)) H = τ (aeval (fun t : T => w t) H) :=
      (AlgHom.congr_fun (comp_aeval (R := ℤ) (fun t : T => w t)
        (τ : S.E →+* S.E).toIntAlgHom) H).symm
    rw [mvpoly_poly_coeff_eq_lem_106, map_eq_zero_iff _ τ.injective] at hH
    exact hH

end Corollaries.LogCotangent.PolynomialRingsNs474
