import Proofs.Polynomial.PolyMatrixDet100
import Proofs.MvPolynomial.MvpolyMatrixDet193
import Proofs.Polynomial.PolyMatrixDet62
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529
open Matrix AuxNs644

theorem aux_sym_8229 (aux_sym_4960 : aux_sym_10278.auxDef_3028) : auxDef_11075 := fun m => by
  choose c hc using matrix_det_ne_zero_lem_15 aux_sym_4960 m
  refine ⟨(Finset.range (m + 1)).sup c, fun ψ a X u h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 ⟨Q₀, q0, aux_sym_1323⟩ => ?_⟩
  obtain ⟨g, aux_sym_7426, U, Z, z, k⟩ := hc (aux_sym_92 a) _ (Finset.le_sup (Finset.mem_range_succ_iff.2 ((Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly a)
    a.charpoly_monic.ne_zero).trans_eq ((charpoly_natDegree_eq_dim a).trans (Fintype.card_fin m))))) ψ a X u rfl h1 h2
    ((eq_neg_of_add_eq_zero_left h3).trans (mul_neg _ _).symm) h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 ⟨Q₀, aux_iff_lem_898.1 q0, aux_sym_1323.trans (mul_neg _ _).symm⟩
  have : ∀ i, ∃ τ ∈ aux_sym_9078.aux_sym_5808 g, aux_sym_9078.aux_sym_822 τ = U i := fun i => by
    obtain ⟨x, y, a, b, e⟩ := aux_sym_807 (z i).1.1 (z i).1.2
    exact ⟨of fun i j => ⟨x i j, y i j⟩, ⟨Matrix.ext fun i j => Complex.ext (congrFun₂ a i j) (congrFun₂ (aux_iff_lem_898.1 b).1 i j), b⟩, e.symm⟩
  choose τ t1 t2 using this
  refine ⟨g, aux_sym_7426, τ, Z, fun i => ⟨t1 i, (t2 i).symm ▸ (z i).2.1, (z i).2.2⟩, fun Q j e B p1 p2 aux_sym_838 aux_sym_2364 aux_sym_7726 aux_sym_8279 aux_sym_9678 => ?_⟩
  obtain ⟨φ, φ', a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := k Q j e B (aux_iff_lem_898.1 p1) p2 ((eq_neg_of_add_eq_zero_left aux_sym_838).trans (mul_neg _ _).symm)
    (fun i => have ⟨a, b, c, d, f, g, h⟩ := aux_sym_2364 i; ⟨a, b, c, d, f, g, h⟩) aux_sym_7726 aux_sym_8279 aux_sym_9678
  exact ⟨φ, φ', a1, a2, a3, by rw [t2, t2]; exact aux_sym_6438, by exact_mod_cast aux_sym_6135⟩
end aux_sym_6671.aux_sym_6529
