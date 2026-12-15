import Proofs.SchemesCurves.AbelianSettingMatrixLinearNe

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial Corollaries.LogCotangent SchemesCurvesNs818

namespace SchemesCurvesNs746

theorem schemes_curves_iff_lem_204 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (a : N × AddSubgroup N)
    (P : M) : (f.symm a.1).toMul⁻¹ * P ∈ matrixLinearDef_40 f a.2 ↔ f (.ofMul P) - a.1 ∈ a.2 := by
  rw [schemes_curves_iff_of_ideal_scheme_lem_32, ofMul_mul, ofMul_inv, ofMul_toMul, map_add, map_neg, f.apply_symm_apply, neg_add_eq_sub]

theorem schemes_curves_prop_lem_670 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) {Γ : Subgroup M} (hΓ : Γ.FG) :
    (Γ.toAddSubgroup.map f.toAddMonoidHom).FG := by
  obtain ⟨S, hS⟩ := (Subgroup.fg_iff_add_fg Γ).1 hΓ
  classical
  exact ⟨S.image f, by rw [Finset.coe_image, ← hS, AddMonoidHom.map_closure]; rfl⟩

end SchemesCurvesNs746

open SchemesCurvesNs746 in
theorem schemes_curves_eq_lem_3520 : SchemesCurvesNs746 := by
  intro artin_galois_iff_of_mvpoly_poly_lem_72 val_fld_2044 cut presentation projective K _ A X hX Γ hΓ
  obtain ⟨m, ⟨c⟩⟩ := artin_galois_iff_of_mvpoly_poly_lem_72 K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (matrix_linear_ne_zero_lem_18 c)
  obtain ⟨n', σ, h_le_hyp_13238, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_454 val_fld_2044 presentation c
  haveI : IsAlgClosure K Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := projective K r (Fin n) (Fin n') ρ hρ ω G span closed hΛ Algebraic2
    (fun i => map (algebraMap K Algebraic2) (σ i)) (fun i => (h_le_hyp_13238 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (schemes_curves_prop_lem_670 f hΓ)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, matrixLinearDef_40 f a.2), fun P => ?_⟩
  have on : (f (.ofMul P)).ArtinGaloisNs2186 (fun i => map (algebraMap K Algebraic2) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [← ideal_iff_lem_104 hf hσ P]
    simp only [PolynomialRingsNs1216.CoreArithmeticNs62.ArtinGaloisNs2186, aeval_map_algebraMap]
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (schemes_curves_iff_lem_204 f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (schemes_curves_iff_lem_204 f a P).1 h⟩

end AbelianSetting
