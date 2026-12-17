module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly47
public import Proofs.IntermediateField.IntermediateFieldPolyTraceEq8
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq14

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

private theorem Frame.of_poly_lem_231 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.AuxNs19 y) (P : F[X][Y]) : η.AuxNs19 (aevalAeval η.T y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine IsIntegral.mul ?_ (hy.pow n)
    have hmem : aeval η.T a ∈ Algebra.adjoin F {η.T} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨a, rfl⟩
    exact isIntegral_algebraMap (x := (⟨_, hmem⟩ : Algebra.adjoin F {η.T}))

theorem Frame.AuxNs19.poly_lt_lem_7 {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {η : Frame F K} {y : K} {G : F[X][Y]} (h : AuxNs2547 η.T y G) {u : K} (hu : η.AuxNs19 u) :
    ∃ N : F[X][Y], N.degree < G.natDegree ∧ aevalAeval η.T y N = u * aevalAeval η.T y (derivative G) := by
  have hy : η.AuxNs19 y := Frame.aux_iff_lem_7.2 ⟨G, h.monic, h.aeval_eq_zero⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : Algebra.IsSeparable F⟮η.T⟯ K := Algebra.IsSeparable.of_integral _ _
  have key := poly_trace_eq_lem (K := F⟮η.T⟯) h.aux_eq_lem_9330 u
  rw [h.aux_eq_lem_276, h.monic.natDegree_map] at key
  have hw : ∀ j, η.AuxNs19 (u * aevalAeval η.T y (polyDef_83 G j)) := fun j =>
    IsIntegral.mul hu (Frame.of_poly_lem_231 hy _)
  refine ⟨∑ j ∈ Finset.range G.natDegree,
    monomial j (η.polyTraceDef (u * aevalAeval η.T y (polyDef_83 G j))), ?_, ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.1 hj
    exact coeff_monomial_of_ne _ (by omega)
  · rw [← poly_alg_hom_eq_lem_3 η.T y (derivative G), ← derivative_map, key, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eq_of_poly_ring_hom_lem_15, poly_alg_hom_eq_lem_3, Frame.AuxNs19.aux_sym_4869 (hw j),
      ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    congr 1
    rw [← aeval_algebraMap_apply,
      AdjoinSimple.algebraMap_gen]

private theorem aeval_injective_lem_2 {F K : Type} [Field F] [Field K] [Algebra F K] {x : K}
    (hx : Transcendental F x) : Function.Injective (aeval (R := F) (AdjoinSimple.gen F x)) := by
  refine Function.Injective.of_comp (f := algebraMap F⟮x⟯ K) ?_
  convert transcendental_iff_injective.1 hx using 1
  ext p
  rw [Function.comp_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} (C : AuxNs3311 la X e) (A B : s.σ.Γ)

private theorem aux_lem_11925 (c : s.σ.Γ) : AuxNs2547 (C.aux_sym_10431 c) (C.aux_sym_2797 c) (C.G c) :=
  (C.aux_sym_4741 c).aux_lem_11925

private theorem poly_eq_lem_56 (c : s.σ.Γ) : (C.G c).natDegree = s.σ.auxDef_1669 :=
  (C.aux_sym_4741 c).poly_eq_lem_2 s.σ.two_le

theorem aux_exists_lem_162 (j : Fin 3) :
    ∃ N, C.AuxNs1638 A N (C.auxDef_13943 A B j * C.aux_sym_382 A) ∧ AuxNs5989 s.σ.auxDef_1669 N := by
  have hB : AuxNs5568 _ _ _ := C.aux_sym_4741 B
  have hs : auxDef_11738 e (la B) j ∈ X.aux_sym_4787 4 := hB.mem j
  obtain ⟨N, hN, hT, he⟩ := (C.aux_sym_4741 A).aux_lem_4793 s.σ.two_le hs
  exact ⟨N, ⟨hN, he.symm⟩, hT⟩

theorem AuxNs1638.aux_lem_392 {N N' : X.F[X][Y]} {u : X.K} (h : C.AuxNs1638 A N u)
    (h' : C.AuxNs1638 A N' u) : N = N' := by
  refine sub_eq_zero.1 ((C.aux_lem_11925 A).eq_zero_of_poly_lem_7 ?_ (by rw [map_sub, h.eq, h'.eq, sub_self]))
  rw [C.poly_eq_lem_56 A]
  exact (degree_sub_le _ _).trans_lt (max_lt h.degree_lt h'.degree_lt)

theorem of_poly_lem_186 (N : X.F[X][Y]) :
    C.AuxNs1638 A (N %ₘ C.G A) (aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) N) := by
  have hp := C.aux_lem_11925 A
  refine ⟨?_, ?_⟩
  · rw [← C.poly_eq_lem_56 A]
    exact (degree_modByMonic_lt N hp.monic).trans_eq (degree_eq_natDegree hp.monic.ne_zero)
  · conv_rhs => rw [← modByMonic_add_div N (C.G A)]
    rw [map_add, map_mul, hp.aeval_eq_zero, zero_mul, add_zero]

theorem alg_hom_lem_101 : algebraMap X.K X.L (C.aux_sym_2205 A B) =
    polyDef_216 (fun i => algebraMap X.K X.L (auxDef_11738 e (la B) i))
      ((C.G B).map (mapRingHom (algebraMap X.F X.aux_sym_354))) /
        algebraMap X.K X.L (auxDef_11738 e (la A) 0) ^ s.σ.auxDef_1669 := by
  rw [polyDef_216, natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.aux_sym_354).injective),
    C.poly_eq_lem_56 B, derivative_map, AuxNs353.alg_hom_of_poly_lem_10, auxDef_2065, auxDef_13601, ← map_div₀, ← map_div₀,
    ← AuxNs353.alg_hom_eq_of_poly_lem_7, aux_sym_2205, auxDef_13943, map_mul, map_pow, map_div₀, div_pow,
    div_mul_eq_mul_div]
  rfl

theorem aux_lem_31316 : (C.aux_sym_288 (.inl A)).AuxNs314 s.σ.auxDef_1669 (C.aux_sym_2205 A B) := by
  refine Frame.of_alg_hom_lem_103 X.aux_sym_354 X.L fun P => ?_
  have hA : AuxNs5568 _ _ _ := C.aux_sym_4741 A
  have hB : AuxNs5568 _ _ _ := C.aux_sym_4741 B
  have hmem := hB.poly_mem_lem_16
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.aux_sym_354).injective),
    C.poly_eq_lem_56 B] at hmem
  have h2 := (hA.aux_iff_lem_296 s.σ.auxDef_1669 _).1 hmem
  rw [← C.alg_hom_lem_101 A B, auxDef_2065, ← map_div₀] at h2
  change algebraMap X.K X.L (C.aux_sym_2205 A B) ∈
    aux_sym_2217 ((s.σ.auxDef_1669 : ℤ) • (aux_sym_3308 X.aux_sym_354 (algebraMap X.K X.L (C.aux_sym_288 (.inl A)).T))⁻) at h2
  set a := P.aux_sym_61 (algebraMap X.K X.L (C.aux_sym_288 (.inl A)).T)
  have aux_sym_2099 : min 0 a = -max (-a) 0 := by omega
  rcases eq_or_ne (algebraMap X.K X.L (C.aux_sym_2205 A B)) 0 with h0 | h0
  · rw [h0, aux_sym_360.aux_sym_61, map_zero, WithZero.log_zero, neg_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (min_le_left _ _)
  · have h3 := (aux_iff_lem_1910 h0).1 h2 P
    rw [Finsupp.smul_apply, smul_eq_mul, negPart_def, Finsupp.sup_apply, Finsupp.neg_apply,
      Finsupp.zero_apply, aux_eq_lem_1001] at h3
    rw [aux_sym_2099]
    linarith

theorem poly_coeff_lem_18 {N : X.F[X][Y]} (hN : C.AuxNs1638 A N (C.aux_sym_2205 A B * C.aux_sym_382 A)) :
    (-1) ^ s.σ.auxDef_1669 * (C.polyDef_171 A B).coeff 0 * C.aux_sym_8326 A =
      resultant (C.G A) N s.σ.auxDef_1669 s.σ.auxDef_1669 := by
  have hp := C.aux_lem_11925 A
  have hreg : (C.aux_sym_288 (.inl A)).AuxNs19 (C.aux_sym_2205 A B) := (C.aux_lem_31316 A B).1
  have aux_sym_8921 : (C.aux_sym_288 (.inl A)).aux_sym_327 = s.σ.auxDef_1669 := by
    rw [aux_eq_lem_11154, AuxNs1294.auxDef_922, Sum.elim_inl, mul_one]
  have hnorm : Algebra.norm X.F⟮C.aux_sym_10431 A⟯ (C.aux_sym_2205 A B) =
      (-1) ^ s.σ.auxDef_1669 * aeval (AdjoinSimple.gen X.F (C.aux_sym_10431 A)) ((C.polyDef_171 A B).coeff 0) := by
    have := hreg.aux_lem_503
    rw [aux_sym_8921] at this
    exact this
  have hres := hp.poly_norm_lem_3 N (natDegree_le_of_degree_le hN.degree_lt.le)
  have hdisc := hp.poly_norm_lem_3 (derivative (C.G A)) (natDegree_derivative_le _)
  rw [C.poly_eq_lem_56 A] at hres hdisc
  rw [hN.eq, map_mul, hnorm] at hres
  apply aeval_injective_lem_2 hp.transcendental
  rw [map_mul, map_mul, map_pow, map_neg, map_one, hres]
  rw [← hdisc]
  rfl

theorem aux_ne_zero_lem_217 : C.aux_sym_8326 A ≠ 0 := by
  intro h0
  have hp := C.aux_lem_11925 A
  have := hp.aux_lem_142
  have hdisc := hp.poly_norm_lem_3 (derivative (C.G A)) (natDegree_derivative_le _)
  rw [C.poly_eq_lem_56 A] at hdisc
  change aeval _ (C.aux_sym_8326 A) = _ at hdisc
  rw [h0, map_zero] at hdisc
  exact Algebra.norm_ne_zero_iff.2 (C.aux_sym_4741 A).aux_sym_356.2.1 hdisc.symm

end AuxNs3311

end aux_sym_5167.aux_sym_3096
