module
public import Proofs.NumberField.NumberFieldMvpolyMatrix105

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open MvPolynomial Module

variable {K : Type} [Field K] {q N : ℕ}

private theorem aux_injective_lem_11 : Function.Injective (AuxNs3235.finsuppDef_2 (q := q) (N := N)) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  simpa [AuxNs3235.finsuppDef_2] using DFunLike.congr_fun h i

private theorem aux_eq_lem_5845 (μ : AuxNs3235 q N) : μ.finsuppDef_2.degree = N := by
  rw [Finsupp.degree_eq_sum]
  simpa [AuxNs3235.finsuppDef_2] using μ.2

private def aux_sym_1286 : MvPolynomial (Fin q) K →ₗ[K] (AuxNs3235 q N → K) :=
  LinearMap.pi fun μ => lcoeff K μ.finsuppDef_2

private theorem aux_eq_lem_12223 (g : MvPolynomial (Fin q) K) (μ : AuxNs3235 q N) :
    aux_sym_1286 g μ = g.coeff μ.finsuppDef_2 := rfl

private theorem aux_sym_3218 (c : AuxNs3235 q N → K) :
    ∃ g : MvPolynomial (Fin q) K, g.IsHomogeneous N ∧ aux_sym_1286 g = c := by
  classical
  refine ⟨∑ μ, monomial μ.finsuppDef_2 (c μ), ?_, ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun μ _ => isHomogeneous_monomial _ (aux_eq_lem_5845 μ)
  · funext ν
    simp only [aux_eq_lem_12223, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ
      rw [ite_eq_right_iff]
      exact fun h => absurd (aux_injective_lem_11 h) hμ
    · simp

private theorem submodule_eq_of_mvpoly_lem_2 {β : Type} (e : β → MvPolynomial (Fin q) K)
    (he : ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Submodule.span K (Set.range e)) :
    Submodule.span K (Set.range fun b => aux_sym_1286 (N := N) (e b)) = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨g, hg, rfl⟩ := aux_sym_3218 c
  have := Submodule.mem_map_of_mem (f := aux_sym_1286 (N := N)) (he g hg)
  rwa [Submodule.map_span, ← Set.range_comp] at this

theorem aux_lem_24816 : mvpolyDetSubmoduleDef_2 := by
  intro K _ q N β e _ he
  classical
  obtain ⟨s, hs, h_step_26873, hli⟩ := exists_linearIndependent K (Set.range fun b => aux_sym_1286 (N := N) (e b))
  have : Finite s := hli.finite
  let _ := Fintype.ofFinite s
  have hcard : Fintype.card (AuxNs3235 q N) = Fintype.card s := by
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe, h_step_26873, submodule_eq_of_mvpoly_lem_2 e he, finrank_top, Module.finrank_fintype_fun_eq_card] at h
    exact h
  let σ := Fintype.equivOfCardEq hcard
  choose aux_sym_10991 aux_sym_9291 using fun k => hs (σ k).2
  refine ⟨aux_sym_10991, ?_⟩
  have hcols : LinearIndependent K (matrixCoeffDef_6 (e ∘ aux_sym_10991)).col := by
    have hcol : (matrixCoeffDef_6 (e ∘ aux_sym_10991)).col = Subtype.val ∘ σ := by
      funext k μ
      rw [Function.comp_apply, ← aux_sym_9291 k]
      rfl
    rw [hcol]
    exact hli.comp σ σ.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero

end aux_sym_5167.AuxNs409.AuxNs952
