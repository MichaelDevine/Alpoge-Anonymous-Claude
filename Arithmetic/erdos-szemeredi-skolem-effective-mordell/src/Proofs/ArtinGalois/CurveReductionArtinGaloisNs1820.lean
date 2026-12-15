module
public import Proofs.ArtinGalois.CurveReductionPrimeSpectrumCoeff
public import Proofs.ArtinGalois.CurveReductionAlgebraArtinGaloisNs2758
import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart23

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)}

variable (η l) in
structure ArtinGaloisNs1820 (W : ValuationSubring K) (y : K) (G : F[X][Y]) : Prop where
  CombinatoricsGraphNs350 : ArtinGaloisNs1122 η.T y G
  artin_galois_mem_lem_718 : ∀ c : F, l.valuation F c ≤ 1 → algebraMap F K c ∈ W
  core_arithmetic_mem_lem_746 : η.T ∈ W
  artin_galois_mem_lem_666 : y ∈ W
  nat_deg_lt_fld : ∀ A : F[X][Y], A.natDegree < η.degree_2 → aevalAeval η.T y A ∈ W →
    ∀ j, IsPrimeSpectrumCoeffValLePred l (A.coeff j)
  deriv_mem_fld_2 : (aevalAeval η.T y (derivative G))⁻¹ ∈ W

variable {W : ValuationSubring K} {y : K} {G : F[X][Y]}

private theorem ArtinGaloisNs1820.abs_le_lem_56 (h : η.ArtinGaloisNs1820 l W y G) : η.IsValAbsLePred4 l ≤ W.toSubring := by
  refine Subring.closure_le.2 ?_
  rintro _ (⟨c, hc, rfl⟩ | rfl)
  · exact h.artin_galois_mem_lem_718 c hc
  · exact h.core_arithmetic_mem_lem_746

theorem ArtinGaloisNs1820.artin_galois_mem_lem_1214 (h : η.ArtinGaloisNs1820 l W y G) {u : K} (hu : u ∈ η.valPrimeDef l) : u ∈ W := by
  obtain ⟨p, hm, hp⟩ := ideal_prime_norm_iff_lem.1 hu
  have hW : IsIntegral W u :=
    ⟨p.map (Subring.inclusion h.abs_le_lem_56), hm.map _, by rw [eval₂_map]; exact hp⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hW
  exact hw ▸ w.2

private theorem val_iff_lem_10 (x : F) :
    l.valuation F x ≤ 1 ↔ NumberField.HeightOneSpectrum.adicAbv F l x ≤ 1 := by
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)]

private theorem prime_spectrum_iff_lem_2 (Q : F[X]) :
    IsPrimeSpectrumCoeffValLePred l Q ↔ Q.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 ≤ 1 := by
  refine ⟨fun h => ?_, fun h i => (val_iff_lem_10 _).2 ?_⟩
  · obtain ⟨i, hi⟩ := Q.exists_eq_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1
    rw [hi, one_pow, mul_one]
    exact (val_iff_lem_10 _).1 (h i)
  · simpa using (Q.le_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) zero_le_one i).trans h

private theorem artin_galois_prop_of_coeff_lem_4 {D q : F[X]} (hD : IsPrimeSpectrumCoeffValLePred l D) {i : ℕ} (hi : D.coeff i = 1)
    (e : ℕ) (h : IsPrimeSpectrumCoeffValLePred l (D ^ e * q)) : IsPrimeSpectrumCoeffValLePred l q := by
  have hna := NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv F l
  have h1 : D.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 = 1 :=
    le_antisymm ((prime_spectrum_iff_lem_2 D).1 hD) (by simpa [hi] using D.le_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) zero_le_one i)
  have key : ∀ e, (D ^ e * q).gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 =
      q.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ', mul_assoc, gaussNorm_mul hna one_pos, h1, one_mul, ih]
  rw [prime_spectrum_iff_lem_2] at h ⊢
  rwa [key] at h

private theorem card_coeff_eq_of_matrix_lem {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι L)
    (c : L) (j : ℕ) : (c • M).charpoly.coeff j = c ^ (Fintype.card ι - j) * M.charpoly.coeff j := by
  rcases le_or_gt j (Fintype.card ι) with hj | hj
  · have h_step_hyp_32032 : (c • M).charpoly.reverse = M.charpoly.reverse.comp (C c * X) := by
      rw [Matrix.reverse_charpoly, Matrix.reverse_charpoly, Matrix.charpolyRev, Matrix.charpolyRev,
        ← coe_compRingHom_apply, RingHom.map_det]
      congr 1
      refine Matrix.ext fun a b => ?_
      by_cases hab : a = b <;> simp [hab, sub_comp, mul_comp, C_mul] <;> ring
    have := congrArg (coeff · (Fintype.card ι - j)) h_step_hyp_32032
    simp only [coeff_reverse, comp_C_mul_X_coeff, Matrix.charpoly_natDegree_eq_dim,
      revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj] at this
    rw [this, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt, mul_zero] <;>
      rwa [Matrix.charpoly_natDegree_eq_dim]

private theorem coeff_eq_lem_242 {D : F[X]} {u : K} (hu : η.LinearRecurrenceNs u) (core_arithmetic_eq_lem_15176 : η.LinearRecurrenceNs (aeval η.T D * u))
    (j : ℕ) : (η.coeffSumDef (aeval η.T D * u)).coeff j = D ^ (η.degree_2 - j) * (η.coeffSumDef u).coeff j := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen F η.T) : F[X] →ₐ[F] F⟮η.T⟯) := by
    refine Function.Injective.of_comp (f := algebraMap F⟮η.T⟯ K) ?_
    convert transcendental_iff_injective.1 η.transcendental using 1
    ext p
    exact (aeval_algebraMap_apply K _ p).symm.trans (by rw [AdjoinSimple.algebraMap_gen])
  have e : ∀ {w : K}, η.LinearRecurrenceNs w → ∀ j, aeval (AdjoinSimple.gen F η.T) ((η.coeffSumDef w).coeff j) =
      (Algebra.lmul F⟮η.T⟯ K w).charpoly.coeff j := fun hw j => by
    rw [← hw.artin_galois_prop_lem_2818, coeff_map]
    rfl
  have h_step_hyp_36800 : aeval η.T D * u = aeval (AdjoinSimple.gen F η.T) D • u := by
    rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  let b := Module.finBasis F⟮η.T⟯ K
  apply hinj
  rw [e core_arithmetic_eq_lem_15176, h_step_hyp_36800, map_smul, ← LinearMap.charpoly_toMatrix _ b, map_smul, card_coeff_eq_of_matrix_lem, Fintype.card_fin,
    LinearMap.charpoly_toMatrix, map_mul, map_pow, e hu]
  rfl

omit [NumberField F] in
private theorem abelian_heights_exists_lem_114 (hp : ArtinGaloisNs1122 η.T y G) (u : K) :
    ∃ D : F[X], aeval η.T D ≠ 0 ∧ ∃ A : F[X][Y], aeval η.T D * u = aevalAeval η.T y A := by
  obtain ⟨pb, hgen, -⟩ := hp.combinatorics_graph_prop_of_finrank_sum_lem
  have hu : u ∈ Algebra.adjoin F⟮η.T⟯ {y} := by rw [← hgen, pb.adjoin_gen_eq_top]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨1, by simp, Y, by simp⟩
  | algebraMap r =>
    obtain ⟨a, b, hr⟩ := (mem_adjoin_simple_iff _ _).1 r.2
    by_cases hb : aeval η.T b = 0
    · exact ⟨1, by simp, 0, by simp [IntermediateField.algebraMap_apply, hr, hb]⟩
    · exact ⟨b, hb, C a, by rw [aevalAeval_C, IntermediateField.algebraMap_apply, hr, mul_div_cancel₀ _ hb]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨D, hD, A, hA⟩ := hx
    obtain ⟨D', hD', A', hA'⟩ := hx'
    refine ⟨D * D', by rw [map_mul]; exact mul_ne_zero hD hD', C D' * A + C D * A', ?_⟩
    simp only [map_add, map_mul, aevalAeval_C]
    rw [← hA, ← hA']
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨D, hD, A, hA⟩ := hx
    obtain ⟨D', hD', A', hA'⟩ := hx'
    refine ⟨D * D', by rw [map_mul]; exact mul_ne_zero hD hD', A * A', ?_⟩
    rw [map_mul, map_mul, ← hA, ← hA']
    ring

private theorem mvpoly_poly_coeff_exists_lem_42 (hp : ArtinGaloisNs1122 η.T y G) (u : K) :
    ∃ D : F[X], IsPrimeSpectrumCoeffValLePred l D ∧ (∃ i, D.coeff i = 1) ∧
      ∃ A : F[X][Y], A.natDegree < η.degree_2 ∧ aeval η.T D * u = aevalAeval η.T y A := by
  obtain ⟨D, hD, A, hA⟩ := abelian_heights_exists_lem_114 hp u
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  obtain ⟨i, hi, hmax⟩ := D.support.exists_max_image (fun i => l.valuation F (D.coeff i))
    (nonempty_support_iff.2 hD0)
  have hci : D.coeff i ≠ 0 := mem_support_iff.1 hi
  have absDef_164 : ∀ B : F[X][Y], aevalAeval η.T y (B %ₘ G) = aevalAeval η.T y B := fun B => by
    conv_rhs => rw [← modByMonic_add_div B G]
    rw [map_add, map_mul, hp.aeval_eq_zero, zero_mul, add_zero]
  refine ⟨C (D.coeff i)⁻¹ * D, fun j => ?_, ⟨i, by simp [hci]⟩, (C (C (D.coeff i)⁻¹) * A) %ₘ G, ?_, ?_⟩
  · rw [coeff_C_mul, map_mul, map_inv₀, mul_comm, ← div_eq_mul_inv,
      div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hci))]
    by_cases hj : j ∈ D.support
    · exact hmax j hj
    · rw [notMem_support_iff.1 hj, map_zero]
      exact zero_le
  · have val_fld_2938 : G ≠ 1 := fun h1 => by simpa [h1] using hp.nat_deg_lt_lem
    exact (natDegree_modByMonic_lt _ hp.monic val_fld_2938).trans_eq hp.natDegree_eq
  · rw [absDef_164, map_mul, map_mul, aevalAeval_C, aeval_C, mul_assoc, hA]

private theorem artin_galois_mem_of_coeff_lem_12 (hy : y ∈ η.valPrimeDef l) {A : F[X][Y]}
    (hA : ∀ j, IsPrimeSpectrumCoeffValLePred l (A.coeff j)) : aevalAeval η.T y A ∈ η.valPrimeDef l := by
  rw [A.as_sum_range_C_mul_X_pow, map_sum]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  exact Subring.mul_mem _ (val_le_lem_218 (hA j)) (Subring.pow_mem _ hy _)

private theorem ArtinGaloisNs1820.artin_galois_mem_lem_488 (h : η.ArtinGaloisNs1820 l W y G) : y ∈ η.valPrimeDef l := by
  have hG := h.CombinatoricsGraphNs350.monic
  refine coeff_eq_zero_lem_80.2 ⟨G, hG, fun j => ?_, h.CombinatoricsGraphNs350.aeval_eq_zero⟩
  rcases eq_or_ne j G.natDegree with rfl | hj
  · intro i
    rw [hG.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · have zmodDef_48 : aevalAeval η.T y G.eraseLead = -(y ^ G.natDegree) := by
      have e := congrArg (aevalAeval η.T y) G.eraseLead_add_monomial_natDegree_leadingCoeff
      rw [map_add, h.CombinatoricsGraphNs350.aeval_eq_zero, hG.leadingCoeff, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
        aevalAeval_C, aevalAeval_Y, map_one, one_mul] at e
      linear_combination e
    have IsPolyCoeffNatDegLePred6 : G.eraseLead.natDegree < η.degree_2 := by
      refine lt_of_lt_of_eq ?_ h.CombinatoricsGraphNs350.natDegree_eq
      rcases G.eraseLead_natDegree_lt_or_eraseLead_eq_zero with hlt | h0
      · exact hlt
      · rw [h0, natDegree_zero]
        exact h.CombinatoricsGraphNs350.nat_deg_lt_lem
    have := h.nat_deg_lt_fld _ IsPolyCoeffNatDegLePred6 (by rw [zmodDef_48]; exact neg_mem (pow_mem h.artin_galois_mem_lem_666 _)) j
    rwa [eraseLead_coeff_of_ne _ hj] at this

theorem ArtinGaloisNs1820.ideal_prime_norm_iff_lem (h : η.ArtinGaloisNs1820 l W y G) {u : K} (hu : η.LinearRecurrenceNs u) (hW : u ∈ W) :
    u ∈ η.valPrimeDef l := by
  obtain ⟨D, hD, ⟨i, hi⟩, A, h_mem_hyp_2284, hA⟩ := mvpoly_poly_coeff_exists_lem_42 (l := l) h.CombinatoricsGraphNs350 u
  have h_step_hyp_6494 : aeval η.T D ∈ W := h.artin_galois_mem_lem_1214 (val_le_lem_218 hD)
  have h_step_hyp_34548 := h.nat_deg_lt_fld A h_mem_hyp_2284 (by rw [← hA]; exact mul_mem h_step_hyp_6494 hW)
  have core_arithmetic_eq_lem_15176 : aeval η.T D * u ∈ η.valPrimeDef l := hA ▸ artin_galois_mem_of_coeff_lem_12 h.artin_galois_mem_lem_488 h_step_hyp_34548
  refine coeff_eq_zero_lem_80.2 ⟨η.coeffSumDef u, artin_galois_eq_zero_lem_814 u, fun j => ?_, hu.artin_galois_eq_zero_lem_124⟩
  have := coeff_prop_lem_48 core_arithmetic_eq_lem_15176 j
  rw [coeff_eq_lem_242 hu (artin_galois_eq_lem_2256 core_arithmetic_eq_lem_15176)] at this
  exact artin_galois_prop_of_coeff_lem_4 hD hi _ this

theorem ArtinGaloisNs1820.artin_galois_mem_lem_1272 (h : η.ArtinGaloisNs1820 l W y G) : y ∈ η.valPrimeDef l :=
  h.ideal_prime_norm_iff_lem (polynomial_rings_iff_of_coeff_lem.2 ⟨G, h.CombinatoricsGraphNs350.monic, h.CombinatoricsGraphNs350.aeval_eq_zero⟩) h.artin_galois_mem_lem_666

end Frame

end Arithmetic2.CurveReduction
