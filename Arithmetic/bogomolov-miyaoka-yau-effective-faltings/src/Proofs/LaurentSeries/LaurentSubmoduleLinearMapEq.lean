import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem AuxNs1492.aux_eq_lem_7092 (cl : AuxNs2638) {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    (P : aux_sym_9762 k F) (N : ℤ) : ∃ J : F →ₗ[k] k, ∀ f, J f = P.aux_decl_4 P.aux_sym_350 N f := by
  obtain ⟨φ, hφ, -⟩ := cl.fld_2096 k F P P.aux_sym_350 (P.aux_eq_lem_12895 cl.fld_1474)
  have e : ∀ f, (φ f).coeff N = P.aux_decl_4 P.aux_sym_350 N f := fun f => by
    have h : (Function.support fun i => P.aux_decl_4 P.aux_sym_350 i f).IsPWO := by
      refine (BddBelow.isWF ⟨P.aux_sym_61 f, fun i hi => ?_⟩).isPWO
      by_contra h
      exact hi (if_pos (not_le.1 h))
    rw [hφ, aux_sym_9762.aux_decl_412, dif_pos h]
  refine ⟨⟨⟨fun f => (φ f).coeff N, fun f g => by simp⟩, fun c f => ?_⟩, e⟩
  simp only [RingHom.id_apply]
  rw [Algebra.smul_def, map_mul, φ.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul]

theorem aux_lem_23358 : auxDef_4407 := by
  intro cl hm hH hR aux_sym_5952 L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n m r e hn he on hd
  obtain ⟨res, red⟩ := hR L Ω F t ht hg X b S M hM
  choose J hJ' using fun (β : S.aux_sym_10325) (N : ℤ) => AuxNs1492.aux_eq_lem_7092 cl β.2 N
  have : Finite {p : S.aux_sym_10325 × ℕ // p.1 ∈ S.aux_sym_1207 ∧ p.2 ∈ Finset.Icc 1 (m p.1)} := by
    refine Set.Finite.subset (S.aux_sym_1207 ×ˢ Finset.range (S.aux_sym_1207.sup m + 1)).finite_toSet fun p hp => ?_
    have h1 := Finset.le_sup (f := m) hp.1
    have h2 := (Finset.mem_Icc.1 hp.2).2
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hp.1, Finset.mem_range.2 (by omega)⟩)
  obtain ⟨φ, hφ, aux_sym_8036⟩ := hH L (∀ i, S.K i) {p : S.aux_sym_10325 × ℕ // p.1 ∈ S.aux_sym_1207 ∧ p.2 ∈ Finset.Icc 1 (m p.1)} r
    (fun l => M.aux_sym_8801 X n (e l))
    (fun p => J p.1.1 p.1.2 ∘ₗ LinearMap.mulRight L (S.gen p.1.1 ^ n) ∘ₗ LinearMap.proj p.1.1.1) fun τ => by
      obtain ⟨y, hy, hc⟩ := aux_sym_5952 L S n m (fun β N => if h : _ then τ ⟨(β, N), h⟩ else 0) hd
      refine ⟨y, ?_, fun p => ?_⟩
      · obtain ⟨q, hq, h1, rfl⟩ := hm.aux_sym_1139 L Ω F t ht hg X b S M hM hB n hn y hy
        obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he ▸ hq)
        choose x' hx' using fun l => res _ ((aux_lem_31098 on x l).trans h1)
        refine (Submodule.mem_span_range_iff_exists_fun L).2 ⟨x', funext fun v => ?_⟩
        rw [((red n v).2.2.2.2 r e).2 x x' (fun l => ?_) hx', Finset.sum_apply]
        · rfl
        · exact (((red n v).2.2.2.1 (by omega)).2 _ (he ▸ Submodule.subset_span ⟨l, rfl⟩)).trans (aux_eq_lem_14122 on l).le
      · have := hc _ p.2.1 _ p.2.2
        rw [dif_pos p.2] at this
        exact (hJ' _ _ _).trans this
  refine ⟨φ, hφ, fun p => ⟨fun h0 => aux_sym_8036 p ?_, ?_⟩⟩
  · simp [h0]
  · by_contra h
    exact aux_sym_8036 p ((hJ' _ _ _).trans (if_pos (not_le.1 h)))

end aux_sym_5167.AuxNs6291.AuxNs417
