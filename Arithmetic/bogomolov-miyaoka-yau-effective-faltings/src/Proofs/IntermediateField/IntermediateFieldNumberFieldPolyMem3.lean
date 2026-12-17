module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationDefs2
import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)} {W : ValuationSubring K} {y : K} {G : F[X][Y]}

private theorem AuxNs4021.aux_sym_8037 (h : η.AuxNs4021 l W y G) {Q : F[X]} (hQ : polyCoeffDef_8 l Q) :
    aeval η.T Q ∈ W :=
  h.aux_mem_lem_2403 (aeval_mem_of_poly_lem_13 hQ)

private theorem AuxNs4021.coeff_lem_20 (h : η.AuxNs4021 l W y G) (j : ℕ) : polyCoeffDef_8 l (G.coeff j) := by
  have hP := h.aux_sym_3472
  have hlt : (G - X ^ G.natDegree).natDegree < η.aux_sym_327 := by
    rw [Frame.aux_sym_327, ← hP.natDegree_eq]
    by_cases h0 : G - X ^ G.natDegree = 0
    · rw [h0, natDegree_zero]
      exact hP.poly_lt_lem
    · rw [natDegree_lt_iff_degree_lt h0, ← degree_eq_natDegree hP.monic.ne_zero]
      exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hP.monic.ne_zero]) hP.monic.ne_zero
        (by rw [hP.monic.leadingCoeff, leadingCoeff_X_pow])
  have hW : aevalAeval η.T y (G - X ^ G.natDegree) ∈ W := by
    rw [map_sub, hP.aeval_eq_zero, map_pow, aevalAeval_Y, zero_sub]
    exact neg_mem (pow_mem h.aux_sym_5524 _)
  have hc := h.poly_fld_3 _ hlt hW j
  by_cases hj : j = G.natDegree
  · intro i
    rw [hj, hP.monic.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · simpa [coeff_X_pow, hj] using hc

theorem AuxNs4021.aux_mem_lem_326 (h : η.AuxNs4021 l W y G) {u : K} (hu : η.AuxNs19 u)
    (ht : ∀ j, j < η.aux_sym_327 → polyCoeffDef_8 l (η.polyTraceDef (u * y ^ j))) : u ∈ η.aux_decl_438 l := by
  have hP := h.aux_sym_3472
  have hy : η.AuxNs19 y := aux_lem_7314 h.aux_mem_lem_2516
  refine h.aux_lem_19938 hu ?_
  obtain ⟨pb, hgen, hdim⟩ := hP.aux_lem_24493
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have aux_sym_2075 : ∀ i, (minpolyDiv F⟮η.T⟯ y).coeff i ∈ W := by
    set N := (minpolyDiv F⟮η.T⟯ y).natDegree + 1
    suffices ∀ k i, N ≤ i + k → (minpolyDiv F⟮η.T⟯ y).coeff i ∈ W from fun i => this N i (by omega)
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
    | succ k ih =>
      intro i hi
      rw [coeff_minpolyDiv, hP.aux_eq_lem_276, coeff_map]
      refine add_mem ?_ (mul_mem (ih (i + 1) (by omega)) h.aux_sym_5524)
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      exact h.aux_sym_8037 (h.coeff_lem_20 _)
  rw [← pb.basis.traceDual.sum_repr u]
  refine Subring.sum_mem W.toSubring fun i _ => ?_
  rw [Basis.traceDual_repr_apply, Basis.traceDual_powerBasis_eq, Algebra.smul_def,
    Algebra.traceForm_apply, PowerBasis.coe_basis, hgen, hP.aux_eq_lem_276, derivative_map, poly_alg_hom_eq_lem_3,
    div_eq_mul_inv]
  refine mul_mem ?_ (mul_mem (aux_sym_2075 _) h.fld_1143)
  have hi : (i : ℕ) < η.aux_sym_327 := by
    have h2 := i.2
    rw [Frame.aux_sym_327, ← hP.natDegree_eq, ← hdim]
    exact h2
  rw [AuxNs19.aux_sym_4869 (IsIntegral.mul hu (IsIntegral.pow hy _)), ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]
  exact h.aux_sym_8037 (ht _ hi)

omit [NumberField F] in
theorem of_poly_lem_53 (h : AuxNs2547 η.T y G) (hG : AuxNs5989 G.natDegree G) : η.AuxNs314 1 y := by
  refine of_poly_coeff_lem_9 h.monic h.aeval_eq_zero fun j => ?_
  rcases eq_or_ne (G.coeff j) 0 with h0 | h0
  · simp [h0]
  · have := hG _ j (leadingCoeff_ne_zero.2 h0)
    omega

end Frame

end aux_sym_5167.aux_sym_3096
