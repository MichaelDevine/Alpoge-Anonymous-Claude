module
public import Proofs.ArtinGalois.PolynomialRingsNs1968MvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem matrix_eq_lem_1532 : MvpolyPolyStruct46 := by
  intro ι R F _ _ _ _ _ T ρ x hx diff_det_eq_of_matrix_lem_6
  classical
  set M : Matrix {l // l ∉ T} {l // l ∉ T} F := fun i j => aeval x (pderiv (j : ι) (ρ i))
  have hM : M.det = 0 :=
    (AlgHom.map_det (aeval x) (Matrix.of fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i))).symm.trans diff_det_eq_of_matrix_lem_6
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  set v : ι → F := fun l => if h : l ∈ T then 0 else w ⟨l, h⟩
  have core_arithmetic_eq_lem_15176 : v = 0 := by
    refine hx.2 v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
    have artin_galois_le_lem_3434 := congrFun hw ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at artin_galois_le_lem_3434
    rw [← artin_galois_le_lem_3434]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    simp [v, mul_comm]
    exact Finset.sum_congr rfl fun l _ => by simp [l.2]
  apply hw0
  funext j
  have hj := congrFun core_arithmetic_eq_lem_15176 j
  simpa [v, j.2] using hj

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
