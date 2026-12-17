module
public import Proofs.Polynomial.PolyRingHomSubalgebra
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly89
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R S : Type} [CommRing R] [CommRing S]

def polyFinsetCoeffDef_13 (n : ℕ) (G P : R[X]) : R := ∑ j ∈ Finset.range n, ((P * X ^ j) %ₘ G).coeff j

def polyDef_28 (n m : ℕ) (G : R[X][Y]) (π : R[X]) (P : R[X][Y]) : R[X] :=
  polyFinsetCoeffDef_13 m (π.map C - C X) ((polyFinsetCoeffDef_13 n G P).map C)

private theorem poly_lem_60 {m : ℕ} (hm : 0 < m) {π : R[X]} (hπ : AuxNs5820 m π) :
    (π.map C - C X : R[X][X]).Monic := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact monic_of_subsingleton _
  refine (hπ.aux_decl_332.map C).sub_of_left ?_
  rw [degree_C X_ne_zero, degree_map_eq_of_injective C_injective, degree_eq_natDegree hπ.aux_decl_332.ne_zero,
    hπ.poly_eq_lem_2]
  exact_mod_cast hm

theorem eq_of_poly_ring_hom_lem_52 (f : R →+* S) (n : ℕ) {G : R[X]} (hG : G.Monic) (P : R[X]) :
    polyFinsetCoeffDef_13 n (G.map f) (P.map f) = f (polyFinsetCoeffDef_13 n G P) := by
  simp only [polyFinsetCoeffDef_13, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← coeff_map, map_modByMonic f hG, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

theorem eq_of_poly_ring_hom_lem_44 (f : R →+* S) {n m : ℕ} (hm : 0 < m) {G : R[X][Y]} (hG : G.Monic) {π : R[X]}
    (hπ : AuxNs5820 m π) (P : R[X][Y]) :
    polyDef_28 n m (G.map (mapRingHom f)) (π.map f) (P.map (mapRingHom f)) = (polyDef_28 n m G π P).map f := by
  unfold polyDef_28
  have e1 : ((π.map f).map C - C X : S[X][X]) = (π.map C - C X).map (mapRingHom f) := by
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, map_C, coe_mapRingHom, Polynomial.map_X,
      mapRingHom_comp_C]
  have e2 : ((mapRingHom f) (polyFinsetCoeffDef_13 n G P)).map C = ((polyFinsetCoeffDef_13 n G P).map C).map (mapRingHom f) := by
    rw [Polynomial.map_map, mapRingHom_comp_C, coe_mapRingHom, Polynomial.map_map]
  rw [eq_of_poly_ring_hom_lem_52 (mapRingHom f) n hG P, e1, e2, eq_of_poly_ring_hom_lem_52 (mapRingHom f) m (poly_lem_60 hm hπ),
    coe_mapRingHom]

theorem trace_aeval_eq_of_poly_lem {k K : Type} [Field k] [Field K] [Algebra k K] (pb : PowerBasis k K) (P : k[X]) :
    Algebra.trace k K (aeval pb.gen P) = polyFinsetCoeffDef_13 pb.dim (minpoly k pb.gen) P := by
  classical
  have h_step_16576 := minpoly.monic pb.isIntegral_gen
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace, polyFinsetCoeffDef_13, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlt : ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).natDegree < pb.dim := by
    exact (natDegree_modByMonic_lt _ h_step_16576 (minpoly.ne_one _ _)).trans_eq pb.natDegree_minpoly
  have hsum : aeval pb.gen P * pb.basis j =
      ∑ i : Fin pb.dim, ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).coeff i • pb.basis i := by
    have e : aeval pb.gen P * pb.gen ^ (j : ℕ) = aeval pb.gen ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen) := by
      rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _), map_mul, map_pow, aeval_X]
    simp only [pb.coe_basis]
    rw [e, aeval_eq_sum_range' hlt,
      Fin.sum_univ_eq_sum_range (fun i => ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).coeff i • pb.gen ^ i)]
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hsum, Basis.repr_sum_self]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {x y : K} {G : k[X][Y]} {n m : ℕ} {π : k[X]}

theorem AuxNs2547.aeval_lem_62 (h : AuxNs2547 x y G) (hm : 0 < m) (hπ : AuxNs5820 m π) :
    Transcendental k (aeval x π) :=
  h.transcendental.aeval π (by rw [hπ.poly_eq_lem_2]; omega) (by rw [hπ.aux_decl_332.leadingCoeff]; exact one_mem _)

private theorem alg_hom_aeval_of_poly_lem (x : K) (π : k[X]) :
    (π.map C - C X).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom =
      π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π)) := by
  rw [Polynomial.map_sub, Polynomial.map_map, map_C]
  congr 2
  · ext c
    simp
  · simp

private theorem alg_hom_aeval_eq_zero_of_poly_lem (x : K) (π : k[X]) :
    aeval x (π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π))) = 0 := by
  rw [map_sub, aeval_map_algebraMap, aeval_C, AdjoinSimple.algebraMap_gen, sub_self]

private theorem alg_hom_aeval_lem_3 (hx : Transcendental k x) (hm : 0 < m) (hπ : AuxNs5820 m π) :
    Irreducible (π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π))) := by
  set f : RatFunc k := algebraMap k[X] (RatFunc k) π with hf
  have hfC : ¬∃ c, f = RatFunc.C c := by
    rintro ⟨c, hc⟩
    rw [hf, ← RatFunc.algebraMap_C] at hc
    have := congrArg natDegree (IsFractionRing.injective k[X] (RatFunc k) hc)
    rw [natDegree_C, hπ.poly_eq_lem_2] at this
    omega
  let ι : RatFunc k →ₐ[k] K := (k⟮x⟯).val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom
  have hι : ι f = aeval x π := by
    simp [ι, hf, RatFunc.algEquivOfTranscendental_algebraMap]
  have aux_sym_5060 : k⟮f⟯.map ι = k⟮aeval x π⟯ := by
    rw [adjoin_map, Set.image_singleton, hι]
  let φ : k⟮f⟯ ≃ₐ[k] k⟮aeval x π⟯ := (equivMap k⟮f⟯ ι).trans (equivOfEq aux_sym_5060)
  have hφ : ∀ u, (φ u : K) = ι u := fun u => rfl
  have hirr := (MulEquiv.irreducible_iff (mapEquiv φ.toRingEquiv).toMulEquiv).2 (f.irreducible_minpolyX hfC)
  have hnum : f.num = π := by rw [hf, RatFunc.num_algebraMap]
  have hden : f.denom = 1 := by rw [hf, RatFunc.denom_algebraMap]
  convert hirr using 1
  rw [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, mapEquiv_apply, RatFunc.minpolyX, hnum, hden,
    Polynomial.map_one, mul_one, Polynomial.map_sub, Polynomial.map_map, map_C]
  congr 2
  · ext c
    simp
  · ext
    simp [hφ, ← hι]

private theorem aeval_eq_lem_129 (hx : Transcendental k x) (hm : 0 < m) (hπ : AuxNs5820 m π) :
    minpoly k⟮aeval x π⟯ x = (π.map C - C X).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom := by
  have h_step_16576 := (poly_lem_60 hm hπ).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom
  rw [alg_hom_aeval_of_poly_lem] at h_step_16576 ⊢
  exact (minpoly.eq_of_irreducible_of_monic (alg_hom_aeval_lem_3 hx hm hπ) (alg_hom_aeval_eq_zero_of_poly_lem x π) h_step_16576).symm

private theorem aeval_lem_35 (hm : 0 < m) (hπ : AuxNs5820 m π) : IsIntegral k⟮aeval x π⟯ x := by
  have h_step_16576 := (poly_lem_60 hm hπ).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom
  rw [alg_hom_aeval_of_poly_lem] at h_step_16576
  exact ⟨_, h_step_16576, by rw [← aeval_def]; exact alg_hom_aeval_eq_zero_of_poly_lem x π⟩

private theorem finrank_eq_lem_84 (hx : Transcendental k x) (hm : 0 < m) (hπ : AuxNs5820 m π) :
    finrank k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ = m := by
  rw [adjoin.finrank (aeval_lem_35 hm hπ), aeval_eq_lem_129 hx hm hπ,
    (poly_lem_60 hm hπ).natDegree_map, natDegree_sub_C, natDegree_map_eq_of_injective C_injective,
    hπ.poly_eq_lem_2]

private theorem aeval_eq_of_poly_lem_48 (x : K) (π : k[X]) :
    (k⟮aeval x π⟯⟮x⟯).restrictScalars k = k⟮x⟯ := by
  rw [adjoin_simple_adjoin_simple]
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (Set.subset_insert _ _))
  rintro _ (rfl | rfl)
  · rw [← AdjoinSimple.algebraMap_gen k x, aeval_algebraMap_apply]
    exact SetLike.coe_mem _
  · exact mem_adjoin_simple_self k _

private def polyRingHomAevalDef_3 (x : K) (π : k[X]) : k⟮x⟯ ≃+* k⟮aeval x π⟯⟮x⟯ :=
  have hmem : ∀ a : K, a ∈ k⟮x⟯ ↔ a ∈ k⟮aeval x π⟯⟮x⟯ := fun a => by
    rw [← aeval_eq_of_poly_lem_48 x π, mem_restrictScalars]
  { toFun := fun a => ⟨a, (hmem a).1 a.2⟩
    invFun := fun b => ⟨b, (hmem b).2 b.2⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
    map_mul' := fun _ _ => Subtype.ext (by simp)
    map_add' := fun _ _ => Subtype.ext (by simp) }

private theorem AuxNs2547.poly_trace_eq_lem_5 (h : AuxNs2547 x y G) (P : k[X][Y]) :
    Algebra.trace k⟮x⟯ K (aevalAeval x y P) = aeval (AdjoinSimple.gen k x) (polyFinsetCoeffDef_13 G.natDegree G P) := by
  obtain ⟨pb, hgen, hdim⟩ := h.aux_lem_24493
  rw [← poly_alg_hom_eq_lem_3, ← hgen, trace_aeval_eq_of_poly_lem, hgen, h.aux_eq_lem_276, hdim, eq_of_poly_ring_hom_lem_52 _ _ h.monic]
  rfl

private theorem AuxNs2547.finrank_aeval_eq_lem (h : AuxNs2547 x y G) (hn : AuxNs5820 n G) :
    finrank k⟮aeval x π⟯⟮x⟯ K = n := by
  rw [← Algebra.finrank_eq_of_equiv_equiv (polyRingHomAevalDef_3 x π) (RingEquiv.refl K) (by ext; rfl),
    ← h.natDegree_eq, hn.poly_eq_lem_2]

theorem AuxNs2547.finrank_aeval_eq_lem_2 (h : AuxNs2547 x y G) (hn : AuxNs5820 n G) (aux_sym_1930 : 0 < n) (hm : 0 < m)
    (hπ : AuxNs5820 m π) : finrank k⟮aeval x π⟯ K = n * m := by
  have hE := h.finrank_aeval_eq_lem (π := π) hn
  rw [← Module.finrank_mul_finrank k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ K, finrank_eq_lem_84 h.transcendental hm hπ,
    hE, mul_comm]

theorem AuxNs2547.trace_alg_hom_of_poly_lem (h : AuxNs2547 x y G) (hn : AuxNs5820 n G) (aux_sym_1930 : 0 < n) (hm : 0 < m)
    (hπ : AuxNs5820 m π) (P : k[X][Y]) :
    algebraMap k⟮aeval x π⟯ K (Algebra.trace k⟮aeval x π⟯ K (aevalAeval x y P)) =
      aeval (aeval x π) (polyDef_28 n m G π P) := by
  have hint := aeval_lem_35 (x := x) hm hπ
  have := adjoin.finiteDimensional hint
  have hE := h.finrank_aeval_eq_lem (π := π) hn
  have : FiniteDimensional k⟮aeval x π⟯⟮x⟯ K := Module.finite_of_finrank_pos (by rw [hE]; exact aux_sym_1930)
  set Q := polyFinsetCoeffDef_13 n G P
  have : Module.Free k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ := Module.Free.of_divisionRing _ _
  have : Module.Free k⟮aeval x π⟯⟮x⟯ K := Module.Free.of_divisionRing _ _
  have aux_sym_7472 : Algebra.trace k⟮aeval x π⟯⟮x⟯ K (aevalAeval x y P) =
      aeval (AdjoinSimple.gen k⟮aeval x π⟯ x) (Q.map (algebraMap k k⟮aeval x π⟯)) := by
    apply (algebraMap k⟮aeval x π⟯⟮x⟯ K).injective
    rw [Algebra.trace_eq_of_equiv_equiv (polyRingHomAevalDef_3 x π).symm (RingEquiv.refl K) (by ext; rfl),
      RingEquiv.symm_symm, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, aeval_map_algebraMap]
    change algebraMap k⟮x⟯ K _ = _
    rw [RingEquiv.refl_apply, h.poly_trace_eq_lem_5, hn.poly_eq_lem_2, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hQ : Q.map (algebraMap k k⟮aeval x π⟯) = (Q.map C).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    ext c
    simp
  have hpb := trace_aeval_eq_of_poly_lem (adjoin.powerBasis hint) (Q.map (algebraMap k k⟮aeval x π⟯))
  rw [adjoin.powerBasis_gen, minpoly_gen, adjoin.powerBasis_dim, aeval_eq_lem_129 h.transcendental hm hπ,
    (poly_lem_60 hm hπ).natDegree_map, natDegree_sub_C, natDegree_map_eq_of_injective C_injective,
    hπ.poly_eq_lem_2, hQ, eq_of_poly_ring_hom_lem_52 _ _ (poly_lem_60 hm hπ)] at hpb
  rw [← Algebra.trace_trace (S := k⟮aeval x π⟯⟮x⟯), aux_sym_7472, hQ, hpb, ← AdjoinSimple.algebraMap_gen k (aeval x π),
    aeval_algebraMap_apply]
  rfl

end aux_sym_5167.aux_sym_3096
