import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem WittSubspaceNs224.matrix_linear_eq_lem_6048 (cl : LinearRecurrenceNs64) {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    (P : Place k F) (N : ℤ) : ∃ J : F →ₗ[k] k, ∀ f, J f = P.mvpoly_poly_tot_deg_exists_lem P.polynomial_rings_exists_lem_18 N f := by
  obtain ⟨φ, hφ, -⟩ := cl.val_fld_4782 k F P P.polynomial_rings_exists_lem_18 (P.matrix_linear_exists_lem_1188 cl.val_fld_3306)
  have e : ∀ f, (φ f).coeff N = P.mvpoly_poly_tot_deg_exists_lem P.polynomial_rings_exists_lem_18 N f := fun f => by
    have h : (Function.support fun i => P.mvpoly_poly_tot_deg_exists_lem P.polynomial_rings_exists_lem_18 i f).IsPWO := by
      refine (BddBelow.isWF ⟨P.nat_deg_exists_lem f, fun i hi => ?_⟩).isPWO
      by_contra h
      exact hi (if_pos (not_le.1 h))
    rw [hφ, Place.sum_exists_lem_8, dif_pos h]
  refine ⟨⟨⟨fun f => (φ f).coeff N, fun f g => by simp⟩, fun c f => ?_⟩, e⟩
  simp only [RingHom.id_apply]
  rw [Algebra.smul_def, map_mul, φ.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul]

theorem core_arithmetic_eq_lem_18016 : IsArtinGaloisEqPred716 := by
  intro cl hm hH hR matrix_eq_zero_lem_168 L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n m r e hn he on hd
  obtain ⟨res, red⟩ := hR L Ω F t ht hg X b S M hM
  choose J hJ' using fun (β : S.CoreArithmeticNs3758) (N : ℤ) => WittSubspaceNs224.matrix_linear_eq_lem_6048 cl β.2 N
  have : Finite {p : S.CoreArithmeticNs3758 × ℕ // p.1 ∈ S.coreArithmeticDef_324 ∧ p.2 ∈ Finset.Icc 1 (m p.1)} := by
    refine Set.Finite.subset (S.coreArithmeticDef_324 ×ˢ Finset.range (S.coreArithmeticDef_324.sup m + 1)).finite_toSet fun p hp => ?_
    have h1 := Finset.le_sup (f := m) hp.1
    have h2 := (Finset.mem_Icc.1 hp.2).2
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hp.1, Finset.mem_range.2 (by omega)⟩)
  obtain ⟨φ, hφ, coeff_ne_zero_of_val_lem⟩ := hH L (∀ i, S.K i) {p : S.CoreArithmeticNs3758 × ℕ // p.1 ∈ S.coreArithmeticDef_324 ∧ p.2 ∈ Finset.Icc 1 (m p.1)} r
    (fun l => M.norm_le_lem_972 X n (e l))
    (fun p => J p.1.1 p.1.2 ∘ₗ LinearMap.mulRight L (S.gen p.1.1 ^ n) ∘ₗ LinearMap.proj p.1.1.1) fun τ => by
      obtain ⟨y, hy, hc⟩ := matrix_eq_zero_lem_168 L S n m (fun β N => if h : _ then τ ⟨(β, N), h⟩ else 0) hd
      refine ⟨y, ?_, fun p => ?_⟩
      · obtain ⟨q, hq, h1, rfl⟩ := hm.combinatorics_graph_eq_lem_462 L Ω F t ht hg X b S M hM hB n hn y hy
        obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he ▸ hq)
        choose x' hx' using fun l => res _ ((sum_le_lem_1456 on x l).trans h1)
        refine (Submodule.mem_span_range_iff_exists_fun L).2 ⟨x', funext fun v => ?_⟩
        rw [((red n v).2.2.2.2 r e).2 x x' (fun l => ?_) hx', Finset.sum_apply]
        · rfl
        · exact (((red n v).2.2.2.1 (by omega)).2 _ (he ▸ Submodule.subset_span ⟨l, rfl⟩)).trans (sum_le_lem_1328 on l).le
      · have := hc _ p.2.1 _ p.2.2
        rw [dif_pos p.2] at this
        exact (hJ' _ _ _).trans this
  refine ⟨φ, hφ, fun p => ⟨fun h0 => coeff_ne_zero_of_val_lem p ?_, ?_⟩⟩
  · simp [h0]
  · by_contra h
    exact coeff_ne_zero_of_val_lem p ((hJ' _ _ _).trans (if_pos (not_le.1 h)))

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
