import Proofs.AbelianHeights.PolynomialRingsNs4PolynomialRingsLe

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs4

open MvPolynomial Module

namespace MatrixLinearNs1152

def mvpolyPolyMvpolyDef_44 (F : Type) [Field F] (q D : ℕ) : MvPolynomial (Fin q) F →ₗ[F] (IsPolynomialRingsLePred30 q D → F) :=
  LinearMap.pi fun ν => lcoeff F ν.1

theorem deg_eq_of_mvpoly_poly_lem_10 {q D : ℕ} {ν : Fin q →₀ ℕ} (h : ν ∈ IsPolynomialRingsLePred30 q D) : ν.degree = D := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
  rw [Finset.Nat.mem_antidiagonalTuple] at ht
  rw [Finsupp.degree_eq_sum]
  simpa using ht

theorem submodule_eq_of_mvpoly_poly_lem_12 {F : Type} [Field F] {q D : ℕ} {β : Type} (e : β → MvPolynomial (Fin q) F)
    (h_mem_hyp_2074 : ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D → g ∈ Submodule.span F (Set.range e)) :
    Submodule.span F (Set.range (mvpolyPolyMvpolyDef_44 F q D ∘ e)) = ⊤ := by
  rw [Set.range_comp, Submodule.span_image, eq_top_iff, ← (Pi.basisFun F (IsPolynomialRingsLePred30 q D)).span_eq,
    Submodule.span_le]
  rintro _ ⟨ν, rfl⟩
  refine ⟨monomial ν.1 1, h_mem_hyp_2074 _ (isHomogeneous_monomial _ (deg_eq_of_mvpoly_poly_lem_10 ν.2)), ?_⟩
  ext ν'
  change (monomial ν.1 (1 : F)).coeff ν'.1 = Pi.basisFun F (IsPolynomialRingsLePred30 q D) ν ν'
  rw [coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
  split_ifs with zmodDef_48 hsub hsub
  · rfl
  · exact absurd (Subtype.ext zmodDef_48.symm) hsub
  · exact absurd (congrArg Subtype.val hsub).symm zmodDef_48
  · rfl

end MatrixLinearNs1152

open MatrixLinearNs1152 in
theorem matrix_linear_eq_lem_9750 : MatrixLinearNs1152 := by
  intro F _ q D β e _ h_mem_hyp_2074
  obtain ⟨κ, a, -, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' F (mvpolyPolyMvpolyDef_44 F q D ∘ e)
  have htop : Submodule.span F (Set.range ((mvpolyPolyMvpolyDef_44 F q D ∘ e) ∘ a)) = ⊤ :=
    mvpoly_poly_submodule_exists_lem_6.trans (submodule_eq_of_mvpoly_poly_lem_12 e h_mem_hyp_2074)
  let σ := (Pi.basisFun F (IsPolynomialRingsLePred30 q D)).indexEquiv (Basis.mk hli htop.ge)
  refine ⟨a ∘ σ, ?_⟩
  have hrows : LinearIndependent F (Matrix.of fun μ ν : IsPolynomialRingsLePred30 q D => (e ((a ∘ σ) μ)).coeff ν).row :=
    hli.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hrows
  exact hrows

end Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs4
