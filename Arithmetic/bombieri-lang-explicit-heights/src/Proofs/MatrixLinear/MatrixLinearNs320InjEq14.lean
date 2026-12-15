module
public import Proofs.MatrixLinear.MatrixLinearNs320MatrixLinearNs2472

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open MvPolynomial Module

variable {K : Type} [Field K] {q N : ℕ}

private theorem inj_eq_lem_14 : Function.Injective (PolynomialRingsNs1082.IsCardLePred2 (q := q) (N := N)) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  simpa [PolynomialRingsNs1082.IsCardLePred2] using DFunLike.congr_fun h i

private theorem inj_supp_deg_mem_lem (μ : PolynomialRingsNs1082 q N) : μ.IsCardLePred2.degree = N := by
  rw [Finsupp.degree_eq_sum]
  simpa [PolynomialRingsNs1082.IsCardLePred2] using μ.2

private def mvpolyPolyMvpolyDef_44 : MvPolynomial (Fin q) K →ₗ[K] (PolynomialRingsNs1082 q N → K) :=
  LinearMap.pi fun μ => lcoeff K μ.IsCardLePred2

private theorem sum_eq_lem_1926 (g : MvPolynomial (Fin q) K) (μ : PolynomialRingsNs1082 q N) :
    mvpolyPolyMvpolyDef_44 g μ = g.coeff μ.IsCardLePred2 := rfl

private theorem sum_exists_lem_64 (c : PolynomialRingsNs1082 q N → K) :
    ∃ g : MvPolynomial (Fin q) K, g.IsHomogeneous N ∧ mvpolyPolyMvpolyDef_44 g = c := by
  classical
  refine ⟨∑ μ, monomial μ.IsCardLePred2 (c μ), ?_, ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun μ _ => isHomogeneous_monomial _ (inj_supp_deg_mem_lem μ)
  · funext ν
    simp only [sum_eq_lem_1926, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      rw [ite_eq_right_iff]
      exact fun h => absurd (inj_eq_lem_14 h) hμ
    · simp

private theorem submodule_eq_of_mvpoly_poly_lem_14 {β : Type} (e : β → MvPolynomial (Fin q) K)
    (he : ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Submodule.span K (Set.range e)) :
    Submodule.span K (Set.range fun b => mvpolyPolyMvpolyDef_44 (N := N) (e b)) = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨g, hg, rfl⟩ := sum_exists_lem_64 c
  have := Submodule.mem_map_of_mem (f := mvpolyPolyMvpolyDef_44 (N := N)) (he g hg)
  rwa [Submodule.map_span, ← Set.range_comp] at this

theorem matrix_linear_eq_lem_10516 : MvpolyPolySubmoduleStruct6 := by
  intro K _ q N β e _ he
  classical
  obtain ⟨s, hs, h_mem_hyp_2074, hli⟩ := exists_linearIndependent K (Set.range fun b => mvpolyPolyMvpolyDef_44 (N := N) (e b))
  have : Finite s := hli.finite
  let _ := Fintype.ofFinite s
  have hcard : Fintype.card (PolynomialRingsNs1082 q N) = Fintype.card s := by
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe, h_mem_hyp_2074, submodule_eq_of_mvpoly_poly_lem_14 e he, finrank_top, Module.finrank_fintype_fun_eq_card] at h
    exact h
  let σ := Fintype.equivOfCardEq hcard
  choose IsCoreArithmeticExistsPred526 prop_fld_1984 using fun k => hs (σ k).2
  refine ⟨IsCoreArithmeticExistsPred526, ?_⟩
  have hcols : LinearIndependent K (IsMatrixCoeffMatrixLePred (e ∘ IsCoreArithmeticExistsPred526)).col := by
    have hcol : (IsMatrixCoeffMatrixLePred (e ∘ IsCoreArithmeticExistsPred526)).col = Subtype.val ∘ σ := by
      funext k μ
      rw [Function.comp_apply, ← prop_fld_1984 k]
      rfl
    rw [hcol]
    exact hli.comp σ σ.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
