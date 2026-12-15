module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3424
public import Proofs.ArtinGalois.CurveReductionAlgebraArtinGaloisNs2758
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart23

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R S : Type} [CommRing R] [CommRing S]

def coeffSumDef_14 (n : ℕ) (G P : R[X]) : R := ∑ j ∈ Finset.range n, ((P * X ^ j) %ₘ G).coeff j

def IsArtinGaloisLtPred10 (n m : ℕ) (G : R[X][Y]) (π : R[X]) (P : R[X][Y]) : R[X] :=
  coeffSumDef_14 m (π.map C - C X) ((coeffSumDef_14 n G P).map C)

private theorem artin_galois_prop_lem_1176 {m : ℕ} (hm : 0 < m) {π : R[X]} (hπ : CoreArithmeticNs3424 m π) :
    (π.map C - C X : R[X][X]).Monic := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact monic_of_subsingleton _
  refine (hπ.coeff_le_lem_2.map C).sub_of_left ?_
  rw [degree_C X_ne_zero, degree_map_eq_of_injective C_injective, degree_eq_natDegree hπ.coeff_le_lem_2.ne_zero,
    hπ.coeff_nat_deg_eq_lem]
  exact_mod_cast hm

theorem artin_galois_eq_lem_8894 (f : R →+* S) (n : ℕ) {G : R[X]} (hG : G.Monic) (P : R[X]) :
    coeffSumDef_14 n (G.map f) (P.map f) = f (coeffSumDef_14 n G P) := by
  simp only [coeffSumDef_14, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← coeff_map, map_modByMonic f hG, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

theorem artin_galois_eq_lem_7910 (f : R →+* S) {n m : ℕ} (hm : 0 < m) {G : R[X][Y]} (hG : G.Monic) {π : R[X]}
    (hπ : CoreArithmeticNs3424 m π) (P : R[X][Y]) :
    IsArtinGaloisLtPred10 n m (G.map (mapRingHom f)) (π.map f) (P.map (mapRingHom f)) = (IsArtinGaloisLtPred10 n m G π P).map f := by
  unfold IsArtinGaloisLtPred10
  have e1 : ((π.map f).map C - C X : S[X][X]) = (π.map C - C X).map (mapRingHom f) := by
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, map_C, coe_mapRingHom, Polynomial.map_X,
      mapRingHom_comp_C]
  have e2 : ((mapRingHom f) (coeffSumDef_14 n G P)).map C = ((coeffSumDef_14 n G P).map C).map (mapRingHom f) := by
    rw [Polynomial.map_map, mapRingHom_comp_C, coe_mapRingHom, Polynomial.map_map]
  rw [artin_galois_eq_lem_8894 (mapRingHom f) n hG P, e1, e2, artin_galois_eq_lem_8894 (mapRingHom f) m (artin_galois_prop_lem_1176 hm hπ),
    coe_mapRingHom]

theorem artin_galois_eq_lem_3570 {k K : Type} [Field k] [Field K] [Algebra k K] (pb : PowerBasis k K) (P : k[X]) :
    Algebra.trace k K (aeval pb.gen P) = coeffSumDef_14 pb.dim (minpoly k pb.gen) P := by
  classical
  have h_step_hyp_18768 := minpoly.monic pb.isIntegral_gen
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace, coeffSumDef_14, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlt : ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).natDegree < pb.dim := by
    exact (natDegree_modByMonic_lt _ h_step_hyp_18768 (minpoly.ne_one _ _)).trans_eq pb.natDegree_minpoly
  have hsum : aeval pb.gen P * pb.basis j =
      ∑ i : Fin pb.dim, ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).coeff i • pb.basis i := by
    have e : aeval pb.gen P * pb.gen ^ (j : ℕ) = aeval pb.gen ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen) := by
      rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _), map_mul, map_pow, aeval_X]
    simp only [pb.coe_basis]
    rw [e, aeval_eq_sum_range' hlt,
      Fin.sum_univ_eq_sum_range (fun i => ((P * X ^ (j : ℕ)) %ₘ minpoly k pb.gen).coeff i • pb.gen ^ i)]
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hsum, Basis.repr_sum_self]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {x y : K} {G : k[X][Y]} {n m : ℕ} {π : k[X]}

theorem ArtinGaloisNs1122.artin_galois_prop_lem_2520 (h : ArtinGaloisNs1122 x y G) (hm : 0 < m) (hπ : CoreArithmeticNs3424 m π) :
    Transcendental k (aeval x π) :=
  h.transcendental.aeval π (by rw [hπ.coeff_nat_deg_eq_lem]; omega) (by rw [hπ.coeff_le_lem_2.leadingCoeff]; exact one_mem _)

private theorem artin_galois_eq_lem_1228 (x : K) (π : k[X]) :
    (π.map C - C X).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom =
      π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π)) := by
  rw [Polynomial.map_sub, Polynomial.map_map, map_C]
  congr 2
  · ext c
    simp
  · simp

private theorem artin_galois_eq_zero_lem_930 (x : K) (π : k[X]) :
    aeval x (π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π))) = 0 := by
  rw [map_sub, aeval_map_algebraMap, aeval_C, AdjoinSimple.algebraMap_gen, sub_self]

private theorem irred_prop_lem_30 (hx : Transcendental k x) (hm : 0 < m) (hπ : CoreArithmeticNs3424 m π) :
    Irreducible (π.map (algebraMap k k⟮aeval x π⟯) - C (AdjoinSimple.gen k (aeval x π))) := by
  set f : RatFunc k := algebraMap k[X] (RatFunc k) π with hf
  have hfC : ¬∃ c, f = RatFunc.C c := by
    rintro ⟨c, hc⟩
    rw [hf, ← RatFunc.algebraMap_C] at hc
    have := congrArg natDegree (IsFractionRing.injective k[X] (RatFunc k) hc)
    rw [natDegree_C, hπ.coeff_nat_deg_eq_lem] at this
    omega
  let ι : RatFunc k →ₐ[k] K := (k⟮x⟯).val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom
  have hι : ι f = aeval x π := by
    simp [ι, hf, RatFunc.algEquivOfTranscendental_algebraMap]
  have mvpoly_poly_coeff_eq_lem_106 : k⟮f⟯.map ι = k⟮aeval x π⟯ := by
    rw [adjoin_map, Set.image_singleton, hι]
  let φ : k⟮f⟯ ≃ₐ[k] k⟮aeval x π⟯ := (equivMap k⟮f⟯ ι).trans (equivOfEq mvpoly_poly_coeff_eq_lem_106)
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

private theorem artin_galois_eq_lem_8650 (hx : Transcendental k x) (hm : 0 < m) (hπ : CoreArithmeticNs3424 m π) :
    minpoly k⟮aeval x π⟯ x = (π.map C - C X).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom := by
  have h_step_hyp_18768 := (artin_galois_prop_lem_1176 hm hπ).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom
  rw [artin_galois_eq_lem_1228] at h_step_hyp_18768 ⊢
  exact (minpoly.eq_of_irreducible_of_monic (irred_prop_lem_30 hx hm hπ) (artin_galois_eq_zero_lem_930 x π) h_step_hyp_18768).symm

private theorem artin_galois_eq_lem_4836 (hm : 0 < m) (hπ : CoreArithmeticNs3424 m π) : IsIntegral k⟮aeval x π⟯ x := by
  have h_step_hyp_18768 := (artin_galois_prop_lem_1176 hm hπ).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom
  rw [artin_galois_eq_lem_1228] at h_step_hyp_18768
  exact ⟨_, h_step_hyp_18768, by rw [← aeval_def]; exact artin_galois_eq_zero_lem_930 x π⟩

private theorem finrank_iff_lem_16 (hx : Transcendental k x) (hm : 0 < m) (hπ : CoreArithmeticNs3424 m π) :
    finrank k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ = m := by
  rw [adjoin.finrank (artin_galois_eq_lem_4836 hm hπ), artin_galois_eq_lem_8650 hx hm hπ,
    (artin_galois_prop_lem_1176 hm hπ).natDegree_map, natDegree_sub_C, natDegree_map_eq_of_injective C_injective,
    hπ.coeff_nat_deg_eq_lem]

private theorem artin_galois_eq_lem_7908 (x : K) (π : k[X]) :
    (k⟮aeval x π⟯⟮x⟯).restrictScalars k = k⟮x⟯ := by
  rw [adjoin_simple_adjoin_simple]
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (Set.subset_insert _ _))
  rintro _ (rfl | rfl)
  · rw [← AdjoinSimple.algebraMap_gen k x, aeval_algebraMap_apply]
    exact SetLike.coe_mem _
  · exact mem_adjoin_simple_self k _

private def IsArtinGaloisIffPred90 (x : K) (π : k[X]) : k⟮x⟯ ≃+* k⟮aeval x π⟯⟮x⟯ :=
  have hmem : ∀ a : K, a ∈ k⟮x⟯ ↔ a ∈ k⟮aeval x π⟯⟮x⟯ := fun a => by
    rw [← artin_galois_eq_lem_7908 x π, mem_restrictScalars]
  { toFun := fun a => ⟨a, (hmem a).1 a.2⟩
    invFun := fun b => ⟨b, (hmem b).2 b.2⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
    map_mul' := fun _ _ => Subtype.ext (by simp)
    map_add' := fun _ _ => Subtype.ext (by simp) }

private theorem ArtinGaloisNs1122.nat_deg_eq_lem_190 (h : ArtinGaloisNs1122 x y G) (P : k[X][Y]) :
    Algebra.trace k⟮x⟯ K (aevalAeval x y P) = aeval (AdjoinSimple.gen k x) (coeffSumDef_14 G.natDegree G P) := by
  obtain ⟨pb, hgen, hdim⟩ := h.combinatorics_graph_prop_of_finrank_sum_lem
  rw [← artin_galois_eq_lem_234, ← hgen, artin_galois_eq_lem_3570, hgen, h.matrix_linear_eq_of_lin_indep_nat_deg_lem, hdim, artin_galois_eq_lem_8894 _ _ h.monic]
  rfl

private theorem ArtinGaloisNs1122.finrank_eq_lem_48 (h : ArtinGaloisNs1122 x y G) (hn : CoreArithmeticNs3424 n G) :
    finrank k⟮aeval x π⟯⟮x⟯ K = n := by
  rw [← Algebra.finrank_eq_of_equiv_equiv (IsArtinGaloisIffPred90 x π) (RingEquiv.refl K) (by ext; rfl),
    ← h.natDegree_eq, hn.coeff_nat_deg_eq_lem]

theorem ArtinGaloisNs1122.finrank_eq_lem_136 (h : ArtinGaloisNs1122 x y G) (hn : CoreArithmeticNs3424 n G) (core_arithmetic_le_lem_1142 : 0 < n) (hm : 0 < m)
    (hπ : CoreArithmeticNs3424 m π) : finrank k⟮aeval x π⟯ K = n * m := by
  have hE := h.finrank_eq_lem_48 (π := π) hn
  rw [← Module.finrank_mul_finrank k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ K, finrank_iff_lem_16 h.transcendental hm hπ,
    hE, mul_comm]

theorem ArtinGaloisNs1122.artin_galois_eq_lem_1220 (h : ArtinGaloisNs1122 x y G) (hn : CoreArithmeticNs3424 n G) (core_arithmetic_le_lem_1142 : 0 < n) (hm : 0 < m)
    (hπ : CoreArithmeticNs3424 m π) (P : k[X][Y]) :
    algebraMap k⟮aeval x π⟯ K (Algebra.trace k⟮aeval x π⟯ K (aevalAeval x y P)) =
      aeval (aeval x π) (IsArtinGaloisLtPred10 n m G π P) := by
  have hint := artin_galois_eq_lem_4836 (x := x) hm hπ
  have := adjoin.finiteDimensional hint
  have hE := h.finrank_eq_lem_48 (π := π) hn
  have : FiniteDimensional k⟮aeval x π⟯⟮x⟯ K := Module.finite_of_finrank_pos (by rw [hE]; exact core_arithmetic_le_lem_1142)
  set Q := coeffSumDef_14 n G P
  have : Module.Free k⟮aeval x π⟯ k⟮aeval x π⟯⟮x⟯ := Module.Free.of_divisionRing _ _
  have : Module.Free k⟮aeval x π⟯⟮x⟯ K := Module.Free.of_divisionRing _ _
  have core_arithmetic_prop_lem_2620 : Algebra.trace k⟮aeval x π⟯⟮x⟯ K (aevalAeval x y P) =
      aeval (AdjoinSimple.gen k⟮aeval x π⟯ x) (Q.map (algebraMap k k⟮aeval x π⟯)) := by
    apply (algebraMap k⟮aeval x π⟯⟮x⟯ K).injective
    rw [Algebra.trace_eq_of_equiv_equiv (IsArtinGaloisIffPred90 x π).symm (RingEquiv.refl K) (by ext; rfl),
      RingEquiv.symm_symm, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, aeval_map_algebraMap]
    change algebraMap k⟮x⟯ K _ = _
    rw [RingEquiv.refl_apply, h.nat_deg_eq_lem_190, hn.coeff_nat_deg_eq_lem, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hQ : Q.map (algebraMap k k⟮aeval x π⟯) = (Q.map C).map (aeval (AdjoinSimple.gen k (aeval x π))).toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    ext c
    simp
  have hpb := artin_galois_eq_lem_3570 (adjoin.powerBasis hint) (Q.map (algebraMap k k⟮aeval x π⟯))
  rw [adjoin.powerBasis_gen, minpoly_gen, adjoin.powerBasis_dim, artin_galois_eq_lem_8650 h.transcendental hm hπ,
    (artin_galois_prop_lem_1176 hm hπ).natDegree_map, natDegree_sub_C, natDegree_map_eq_of_injective C_injective,
    hπ.coeff_nat_deg_eq_lem, hQ, artin_galois_eq_lem_8894 _ _ (artin_galois_prop_lem_1176 hm hπ)] at hpb
  rw [← Algebra.trace_trace (S := k⟮aeval x π⟯⟮x⟯), core_arithmetic_prop_lem_2620, hQ, hpb, ← AdjoinSimple.algebraMap_gen k (aeval x π),
    aeval_algebraMap_apply]
  rfl

end Arithmetic2.CurveReduction
