module
public import Proofs.WittSubspace.WittSubspaceNs836AbsEqPred42

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.WittSubspaceNs836

open MvPolynomial Matrix

public theorem mvpoly_poly_eq_lem_1410 : WittSubspaceNs52 := by
  intro K ι _ _ d m z hz
  classical
  let Q : MvPolynomial (Fin d) K := ∏ j, ∑ j', X j' * C (eval (z j) (m j'))
  have hQ : Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ h => hz j ?_
    have := congrArg (eval (Pi.single j 1)) h
    simpa [Pi.single_apply] using this
  obtain ⟨c, hc⟩ : ∃ c, eval c Q ≠ 0 := by
    by_contra h
    push_neg at h
    exact hQ (MvPolynomial.funext fun x => by simpa using h x)
  refine ⟨c, fun j => ?_⟩
  have hc' : ∏ j, ∑ j', c j' * eval (z j) (m j') ≠ 0 := by simpa [Q] using hc
  have := Finset.prod_ne_zero_iff.mp hc' j (Finset.mem_univ _)
  simpa [map_sum] using this

public theorem matrix_linear_eq_lem_1372 : LinIndepMatrixDetStruct4 := by
  intro K L _ r v core_arithmetic_eq_lem_15176
  classical
  let w : L → Fin r → K := fun l i => v i l
  have h_mem_hyp_2074 : Submodule.span K (Set.range w) = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨f, core_arithmetic_eq_zero_lem_46, det_exists_lem_30⟩ :=
      (Submodule.span K (Set.range w)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr coeff_ne_zero_of_val_lem)
    apply core_arithmetic_eq_zero_lem_46
    have hc : ∀ i, f (fun j => if i = j then 1 else 0) = 0 := by
      have hsum : ∑ i, f (fun j => if i = j then 1 else 0) • v i = 0 := by
        funext l
        have hl : f (w l) = 0 := det_exists_lem_30 (Submodule.subset_span ⟨l, rfl⟩)
        rw [LinearMap.pi_apply_eq_sum_univ] at hl
        simpa [w, Finset.sum_apply, mul_comm] using hl
      exact Fintype.linearIndependent_iff.mp core_arithmetic_eq_lem_15176 _ hsum
    exact LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [hc]
  obtain ⟨s, h_step_hyp_14074, hss, hsi⟩ := exists_linearIndependent K (Set.range w)
  rw [h_mem_hyp_2074] at hss
  let b : Module.Basis s K (Fin r → K) := .mk hsi (by rw [Subtype.range_coe, hss])
  haveI : Fintype s := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card s = r := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ i, ∃ l, w l = ((e i : s) : Fin r → K) := fun i => h_step_hyp_14074 (e i).2
  choose col hcol using hmem
  refine ⟨col, ?_⟩
  have hli : LinearIndependent K (Matrix.of fun i i' => v i (col i')).col := by
    have : (Matrix.of fun i i' => v i (col i')).col = fun i' => ((e i' : s) : Fin r → K) := by
      funext i'
      rw [← hcol i']
      rfl
    rw [this]
    exact hsi.comp _ e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hli)).ne_zero

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.WittSubspaceNs836
