module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs1820
import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart23

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)} {W : ValuationSubring K} {y : K} {G : F[X][Y]}

private theorem ArtinGaloisNs1820.artin_galois_mem_of_mvpoly_poly_lem_90 (h : η.ArtinGaloisNs1820 l W y G) {Q : F[X]} (hQ : IsPrimeSpectrumCoeffValLePred l Q) :
    aeval η.T Q ∈ W :=
  h.artin_galois_mem_lem_1214 (val_le_lem_218 hQ)

private theorem ArtinGaloisNs1820.coeff_eq_lem_256 (h : η.ArtinGaloisNs1820 l W y G) (j : ℕ) : IsPrimeSpectrumCoeffValLePred l (G.coeff j) := by
  have hP := h.CombinatoricsGraphNs350
  have hlt : (G - X ^ G.natDegree).natDegree < η.degree_2 := by
    rw [Frame.degree_2, ← hP.natDegree_eq]
    by_cases h0 : G - X ^ G.natDegree = 0
    · rw [h0, natDegree_zero]
      exact hP.nat_deg_lt_lem
    · rw [natDegree_lt_iff_degree_lt h0, ← degree_eq_natDegree hP.monic.ne_zero]
      exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hP.monic.ne_zero]) hP.monic.ne_zero
        (by rw [hP.monic.leadingCoeff, leadingCoeff_X_pow])
  have hW : aevalAeval η.T y (G - X ^ G.natDegree) ∈ W := by
    rw [map_sub, hP.aeval_eq_zero, map_pow, aevalAeval_Y, zero_sub]
    exact neg_mem (pow_mem h.artin_galois_mem_lem_666 _)
  have hc := h.nat_deg_lt_fld _ hlt hW j
  by_cases hj : j = G.natDegree
  · intro i
    rw [hj, hP.monic.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · simpa [coeff_X_pow, hj] using hc

theorem ArtinGaloisNs1820.artin_galois_mem_lem_172 (h : η.ArtinGaloisNs1820 l W y G) {u : K} (hu : η.LinearRecurrenceNs u)
    (ht : ∀ j, j < η.degree_2 → IsPrimeSpectrumCoeffValLePred l (η.artinGaloisDef_116 (u * y ^ j))) : u ∈ η.valPrimeDef l := by
  have hP := h.CombinatoricsGraphNs350
  have hy : η.LinearRecurrenceNs y := artin_galois_eq_lem_2256 h.artin_galois_mem_lem_1272
  refine h.ideal_prime_norm_iff_lem hu ?_
  obtain ⟨pb, hgen, hdim⟩ := hP.combinatorics_graph_prop_of_finrank_sum_lem
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have log_height_le_lem_26 : ∀ i, (minpolyDiv F⟮η.T⟯ y).coeff i ∈ W := by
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
      rw [coeff_minpolyDiv, hP.matrix_linear_eq_of_lin_indep_nat_deg_lem, coeff_map]
      refine add_mem ?_ (mul_mem (ih (i + 1) (by omega)) h.artin_galois_mem_lem_666)
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      exact h.artin_galois_mem_of_mvpoly_poly_lem_90 (h.coeff_eq_lem_256 _)
  rw [← pb.basis.traceDual.sum_repr u]
  refine Subring.sum_mem W.toSubring fun i _ => ?_
  rw [Basis.traceDual_repr_apply, Basis.traceDual_powerBasis_eq, Algebra.smul_def,
    Algebra.traceForm_apply, PowerBasis.coe_basis, hgen, hP.matrix_linear_eq_of_lin_indep_nat_deg_lem, derivative_map, artin_galois_eq_lem_234,
    div_eq_mul_inv]
  refine mul_mem ?_ (mul_mem (log_height_le_lem_26 _) h.deriv_mem_fld_2)
  have hi : (i : ℕ) < η.degree_2 := by
    have h2 := i.2
    rw [Frame.degree_2, ← hP.natDegree_eq, ← hdim]
    exact h2
  rw [LinearRecurrenceNs.prod_mem_lem_156 (IsIntegral.mul hu (IsIntegral.pow hy _)), ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]
  exact h.artin_galois_mem_of_mvpoly_poly_lem_90 (ht _ hi)

omit [NumberField F] in
theorem coeff_abs_eq_of_nat_deg_lem (h : ArtinGaloisNs1122 η.T y G) (hG : ArtinGaloisNs2758 G.natDegree G) : η.MatrixLinearNs102 1 y := by
  refine artin_galois_prop_of_coeff_nat_deg_lem_6 h.monic h.aeval_eq_zero fun j => ?_
  rcases eq_or_ne (G.coeff j) 0 with h0 | h0
  · simp [h0]
  · have := hG _ j (leadingCoeff_ne_zero.2 h0)
    omega

end Frame

end Arithmetic2.CurveReduction
