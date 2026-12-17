module
public import Proofs.MvPolynomial.MvpolyPolyMatrix120

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs3220

open MvPolynomial

private lemma eq_zero_of_mvpoly_lem_26 {K : Type} [Field K] {g : MvPolynomial (Fin 0) K}
    (hg : g.IsHomogeneous 1) : g = 0 := by
  by_contra aux_sym_8036
  have h := hg.totalDegree aux_sym_8036
  rw [eq_C_of_isEmpty g, totalDegree_C] at h
  exact absurd h (by decide)

theorem aux_lem_26265 : auxDef_4304 := by
  intro m ι K _ _ _ f _ _ g hg
  rw [eq_zero_of_mvpoly_lem_26 hg]
  exact Ideal.zero_mem _

end aux_sym_5167.AuxNs409.AuxNs3220
