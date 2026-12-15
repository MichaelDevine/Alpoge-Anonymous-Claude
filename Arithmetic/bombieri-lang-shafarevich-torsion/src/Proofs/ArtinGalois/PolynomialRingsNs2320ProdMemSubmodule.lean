import Proofs.PolynomialRings.UniformPoints2MvpolyPolySupp
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.PolynomialRings.PolynomialRingsNs2320MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.PolynomialRingsNs2320
open MvPolynomial IntermediateField Set
open Filter hiding map

theorem prod_mem_of_submodule_lem_12 (d0 : UniformPoints2.IsMvpolyPolyCoeffIffPred4) (artin_galois_eq_lem_276 : UniformPoints2.IsMvpolyPolyNePred4) : UniformPoints2.IsMvpolyPolyExistsPred266 := by
  intro k K _ _ _ _ fg ι _ _ ac ne τ y tb R hR
  have s : ∀ c : K, matrix_linear_eq_of_mvpoly_poly_lem_4 c R = ev (RingHom.id K) c R := fun c => polynomial_rings_exists_lem_12 c R
  obtain ⟨g, B, E, nz⟩ := cont_eq_lem ((s _).symm.trans_ne (hR 0))
  obtain ⟨δ, h_le_hyp_2858⟩ := (d0 k K fg ι ac ne (Option τ) y tb B).2.1 fun z => nz K (RingHom.id K) 0 (by rw [z, map_zero])
  have matrixLinearDef_936 : ∀ c, g.eval (algebraMap k K c) ≠ 0 := fun c z => hR c (by rw [s, E, z, map_zero, zero_mul])
  refine ⟨δ, B, h_le_hyp_2858, fun c => ⟨_, inv_ne_zero (matrixLinearDef_936 c), fun O o => ?_⟩, ?_⟩
  · have b : ∀ β, O.valuation (B.coeff β) ≤ mvpolyPolySuppDef_90 O B := fun β => by
      by_cases u : β ∈ B.support
      · exact Finset.le_sup (f := fun α => O.valuation (B.coeff α)) u
      · rw [notMem_support_iff.1 u, map_zero]
        exact zero_le
    have : mvpolyPolySuppDef_90 O (matrix_linear_eq_of_mvpoly_poly_lem_4 (algebraMap k K c) R) ≤ O.valuation (g.eval (algebraMap k K c)) * mvpolyPolySuppDef_90 O B := Finset.sup_le fun α _ => by
      rw [s, E, coeff_C_mul, map_mul]
      exact mul_le_mul' le_rfl (val _ b (O.valuation_le_one ⟨_, o.1 c⟩) α)
    rw [pow_zero, mul_one, map_inv₀]
    exact (mul_le_mul' le_rfl this).trans_eq (inv_mul_cancel_left₀ ((map_ne_zero _).2 (matrixLinearDef_936 c)) _)
  obtain ⟨c₀, c0, P, polynomial_rings_eq_lem_3520, coreArithmeticDef_660⟩ := h_le_hyp_2858
  have := tb.isAlgebraic_field
  have := (fg.top (adjoin k (range y))).fin
  have : Fintype (K →ₐ[adjoin k (range y)] AlgebraicClosure K) := minpoly.AlgHom.fintype _ _ _
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial ι k →ₐ[k] AlgebraicClosure K, φ = aeval (algebraMap K (AlgebraicClosure K) ∘ y) := ⟨_, rfl⟩
  have inj : Function.Injective φ.toRingHom := hφ ▸
    tb.1.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective
  have key : ∀ t, ∏ σ : K →ₐ[adjoin k (range y)] AlgebraicClosure K, ev σ.toRingHom t B = C c₀ * ev φ.toRingHom t P := fun t => by
    have := congrArg (ev (RingHom.id _) t) coreArithmeticDef_660
    rw [val_iff_lem_8, finprod_eq_prod_of_fintype, map_prod, map_mul, matrix_linear_eq_lem_2896, mvpolyPolyMvpolyDef_202, ← hφ] at this
    simpa only [witt_subspace_eq_lem_746, RingHom.id_comp, RingHom.id_apply] using this
  have h2 : ∀ t, ev φ.toRingHom t P ≠ 0 := fun t =>
    right_ne_zero_of_mul ((key t).symm.trans_ne (Finset.prod_ne_zero_iff.2 fun σ _ => nz _ _ _))
  filter_upwards [deriv_val_exists_of_mvpoly_poly_lem (k := k) inj polynomial_rings_eq_lem_3520.1 h2, matrix_linear_le_lem_12 (P := P) fun z => h2 0 (by rw [z, map_zero])] with c p1 p2
  have supp_coeff_eq_lem_16 : PolynomialRingsNs64 k y δ (ev (RingHom.id K) (algebraMap k K c) B) := ⟨c₀, c0, _, ⟨p1, p2.trans polynomial_rings_eq_lem_3520.2⟩, by
    have q : φ.toRingHom (algebraMap k _ c) = algebraMap k _ c := φ.commutes c
    rw [val_iff_lem_8, finprod_eq_prod_of_fintype, mvpolyPolyMvpolyDef_202, ← hφ, witt_eq_lem_238, RingHom.comp_id, q, ← key]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have q' : σ.toRingHom (algebraMap k K c) = algebraMap k _ c := (σ.restrictScalars k).commutes c
    rw [witt_eq_lem_238, RingHom.comp_id, q']⟩
  have a := artin_galois_eq_lem_276 k K fg ι ac ne τ y tb
  have := (a.2 _ 0 δ (a.1 _ (matrixLinearDef_936 c))).1 _ supp_coeff_eq_lem_16
  rwa [zero_add, ← E, ← s] at this

end UniformPoints2.PolynomialRingsNs2320
