module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs2198

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PolynomialRingsNs1938
variable (S : MatrixLinearNs708)

theorem PolynomialRingsStruct244 {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.CoreArithmeticNs62 K₀} (IsConvexMeasureExistsPred82 : S.abelianHeightsDef_224 Z = Set.univ) {ζ : Fin (S.r + 1) → K₀} (hζ : Z.ConvexMeasureNs74 ζ)
    {T₀ : Finset (Fin (S.r + 1))} (hT : AlgebraicIndependent S.E fun t : T₀ => ζ t) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra S.k K₂) (_ : Algebra S.E K₂) (_ : IsScalarTower S.k S.E K₂)
      (i i' : K₀ →ₐ[S.E] K₂) (s s' : K₂),
      AlgebraicIndependent S.E (Sum.elim (Sum.elim (fun t : T₀ => i (ζ t)) fun _ : Unit => s)
        (Sum.elim (fun t : T₀ => i' (ζ t)) fun _ : Unit => s')) ∧
      ∀ b b' : Fin (S.r + 1), ζ b ≠ 0 → ζ b' ≠ 0 →
        (∀ j, aeval (fun l => s * (i (ζ l) / i (ζ b))) (S.ρ j) = 0) ∧
        (∀ j, aeval (fun l => s' * (i' (ζ l) / i' (ζ b'))) (S.ρ j) = 0) ∧
        ∀ (p q : S.G.CoreArithmeticNs62 S.E) (x y : Fin (S.r + 1) → S.E), p.ConvexMeasureNs74 x → q.ConvexMeasureNs74 y → x b ≠ 0 → y b' ≠ 0 →
          PolynomialRingsNs808 S.E (Sum.elim (fun l => s * (i (ζ l) / i (ζ b))) fun l => s' * (i' (ζ l) / i' (ζ b')))
            (Sum.elim x y) := by
  classical
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let artinGaloisDef_162 := FractionRing (MvPolynomial Unit S.E)
  let core_arithmetic_eq_lem_17984 : artinGaloisDef_162 := algebraMap (MvPolynomial Unit S.E) artinGaloisDef_162 (X ())
  obtain ⟨L₁, _, _, _, _, i₀, j₀, h₀⟩ := MatrixLinearNs2620.InjStruct32 S.k S.E K₀ artinGaloisDef_162
  obtain ⟨K₂, _, _, _, _, i₁, i₁', h₁⟩ := MatrixLinearNs2620.InjStruct32 S.k S.E L₁ L₁
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, i₁.comp i₀, i₁'.comp i₀, i₁ (j₀ core_arithmetic_eq_lem_17984),
    i₁' (j₀ core_arithmetic_eq_lem_17984), ?_, fun b b' hb hb' => ?_⟩
  · have hs : AlgebraicIndependent S.E fun _ : Unit => core_arithmetic_eq_lem_17984 :=
      (MvPolynomial.algebraicIndependent_X Unit S.E).map'
        (f := IsScalarTower.toAlgHom S.E (MvPolynomial Unit S.E) artinGaloisDef_162) (IsFractionRing.injective _ _)
    have h1 := MatrixLinearNs1694.matrix_linear_eq_of_inj_lem_6 i₀ j₀ h₀ hT hs
    have h2 := MatrixLinearNs1694.matrix_linear_eq_of_inj_lem_6 i₁ i₁' h₁ h1 h1
    convert h2 using 1
    funext v
    rcases v with (t | u) | (t | u) <;> rfl
  have h_le_hyp_5052 : core_arithmetic_eq_lem_17984 ≠ 0 := fun h => X_ne_zero (R := S.E) () (IsFractionRing.injective _ artinGaloisDef_162 (h.trans (map_zero _).symm))
  have abelianHeightsDef_556 : ∀ (f : K₀ →ₐ[S.E] K₂) (c : K₂), c ≠ 0 → ∀ (o : Fin (S.r + 1)), ζ o ≠ 0 →
      ∀ j, aeval (fun l => c * (f (ζ l) / f (ζ o))) (S.ρ j) = 0 := by
    intro f c hc o ho j
    have hm := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (f.restrictScalars S.k) hζ
    have hfo : f (ζ o) ≠ 0 := (map_ne_zero f).2 ho
    have h := hm.smul (div_ne_zero hc hfo)
    have e : (fun l => c * (f (ζ l) / f (ζ o))) = (c / f (ζ o)) • fun l => (f.restrictScalars S.k) (ζ l) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, AlgHom.coe_restrictScalars']
      ring
    rw [e]
    exact PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 S.homogeneous h j
  refine ⟨abelianHeightsDef_556 _ _ ((map_ne_zero i₁).2 ((map_ne_zero j₀).2 h_le_hyp_5052)) b hb,
    abelianHeightsDef_556 _ _ ((map_ne_zero i₁').2 ((map_ne_zero j₀).2 h_le_hyp_5052)) b' hb', fun p q x y hp hq hx hy => ?_⟩
  have matrix_linear_le_lem_796 : ∀ (p : S.G.CoreArithmeticNs62 S.E) (x : Fin (S.r + 1) → S.E) (o : Fin (S.r + 1)), p.ConvexMeasureNs74 x → x o ≠ 0 → ζ o ≠ 0 →
      PolynomialRingsNs2198 S.E (fun l => i₀ ((ζ o)⁻¹ * ζ l) * j₀ core_arithmetic_eq_lem_17984) fun l => (x o)⁻¹ * x l * x o := by
    intro p x o hp hx ho
    have h_step_hyp_16092 : Z.Specialises S.E p := ArtinGaloisNs2158.polynomial_rings_prop_lem_248 S IsConvexMeasureExistsPred82 S.E p
    have hξ := hζ.smul (inv_ne_zero ho)
    have hx' := hp.smul (inv_ne_zero hx)
    have hs1 := (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 (b := o) hξ hx' (by simp [ho]) (by simp [hx])).1 h_step_hyp_16092
    have J := (polynomial_rings_eq_lem_7348 hs1).mvpoly_poly_eq_lem_28 i₀ j₀ h₀ (mvpoly_poly_eq_lem_2500 (x o))
    have J' := J.aeval (fun l : Fin (S.r + 1) => X (Sum.inl l) * X (Sum.inr ()))
    simpa using J'
  have J := (matrix_linear_le_lem_796 p x b hp hx hb).mvpoly_poly_eq_lem_28 i₁ i₁' h₁ (matrix_linear_le_lem_796 q y b' hq hy hb')
  have e1 : (Sum.elim (fun l => i₁ (j₀ core_arithmetic_eq_lem_17984) * ((i₁.comp i₀) (ζ l) / (i₁.comp i₀) (ζ b)))
      fun l => i₁' (j₀ core_arithmetic_eq_lem_17984) * ((i₁'.comp i₀) (ζ l) / (i₁'.comp i₀) (ζ b'))) =
      Sum.elim (fun l => i₁ (i₀ ((ζ b)⁻¹ * ζ l) * j₀ core_arithmetic_eq_lem_17984)) fun l => i₁' (i₀ ((ζ b')⁻¹ * ζ l) * j₀ core_arithmetic_eq_lem_17984) := by
    funext v
    rcases v with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply, map_mul, map_inv₀] <;> ring
  have e2 : Sum.elim x y = Sum.elim (fun l => (x b)⁻¹ * x l * x b) fun l => (y b')⁻¹ * y l * y b' := by
    funext v
    rcases v with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> field_simp
  rw [e1, e2]
  exact J.polynomial_rings_eq_lem_2828

end PolynomialRingsNs1938
end Corollaries.LogCotangent
