module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart8
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart7
public import Proofs.WittSubspace.CurveReductionFinPlaceIff

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs1470

private theorem coeff_mem_of_prime_spectrum_lem {g d : ℕ} {X : SchemesCurvesNs262 g d} {l : HeightOneSpectrum (𝓞 X.F)}
    (r : WittSubspaceNs820 X.K X.convex_measure_eq_lem_122 X.L l) {p : X.F[X]} {q : r.reduction.matrixLinearDef_1540[X]}
    (hpq : q.map (algebraMap _ X.convex_measure_eq_lem_122) = p.map (algebraMap X.F X.convex_measure_eq_lem_122)) (i : ℕ) :
    algebraMap X.F X.L (p.coeff i) ∈ r.reduction.W := by
  have h := congrArg (fun t => t.coeff i) hpq
  simp only [coeff_map] at h
  rw [IsScalarTower.algebraMap_apply X.F X.convex_measure_eq_lem_122 X.L, ← h]
  exact ValuationSubring.mem_comap.1 (q.coeff i).2

private theorem artin_galois_mem_of_coeff_lem {g d : ℕ} {X : SchemesCurvesNs262 g d} {W : ValuationSubring X.L} {x : X.K}
    (hx : algebraMap X.K X.L x ∈ W) {p : X.F[X]} (hp : ∀ i, algebraMap X.F X.L (p.coeff i) ∈ W) :
    algebraMap X.K X.L (aeval x p) ∈ W := by
  rw [aeval_eq_sum_range, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  exact mul_mem (hp i) (pow_mem hx _)

private theorem artin_galois_mem_of_val_lem_10 {L : Type} [Field L] (W : ValuationSubring L) {a b : L} (ha : a ∈ W)
    (hb : W.valuation b = 1) : a / b ∈ W := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  rw [map_div₀, hb, div_one]
  exact ha

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} {C : ArtinGaloisNs1470 la X e}
  {f : CoreArithmeticStruct508 s.σ.g → X.K} {b : CoreArithmeticNs1012 s X.F} {P : CoreArithmeticNs244 X.F} {J : ℝ} (he : X.CoreArithmeticNs26 J e)
  {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
include he

theorem ArtinGaloisNs666.matrix_linear_le_lem_42 {N : X.F[X][Y]} {u : X.K} (h : C.ArtinGaloisNs666 (C.pair l).1 N u)
    (hu : algebraMap X.K X.L u ∈ (X.place l hl).reduction.W) : ∀ z ∈ coeffDef_48 N, FinitePlace.mk l z ≤ 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [fin_place_val_iff_of_prime_spectrum_lem_10]
  by_cases hN : N = 0
  · simp [hN]
  have hg := C.artin_galois_prop_lem_800 he hl
  have IsPolyCoeffNatDegLePred6 : N.natDegree < (C.matrixDef_10 (.inl (C.pair l).1)).degree_2 := by
    rw [C.witt_subspace_le_lem_918, ArtinGaloisNs502.coreArithmeticDef_238, Sum.elim_inl, mul_one]
    exact (natDegree_lt_iff_degree_lt hN).2 h.degree_lt
  have hmem : aevalAeval (C.matrixDef_10 (.inl (C.pair l).1)).T (C.artinGaloisDef_428 (C.pair l).1) N ∈
      (X.place l hl).reduction.W.comap (algebraMap X.K X.L) := by
    change algebraMap X.K X.L (aevalAeval (C.artinGaloisDef_1550 (C.pair l).1) (C.artinGaloisDef_428 (C.pair l).1) N) ∈
      (X.place l hl).reduction.W
    rw [h.eq]
    exact hu
  exact hg.nat_deg_lt_fld N IsPolyCoeffNatDegLePred6 hmem j i

theorem ArtinGaloisNs1794.matrix_linear_le_lem_42 (h : C.ArtinGaloisNs1794 (C.pair l).1 (C.pair l).2 P) (hb : C.ArtinGaloisNs766 f b)
    (hf : ∀ i, f i ∈ X.submodule_eq_lem_8 l hl i.1.1) (hU : FinitePlace.mk l b.U ≤ 1) :
    ∀ z ∈ P.core_arithmetic_le_lem_12 b (C.pair l).1 s.artinGaloisDef_754, FinitePlace.mk l z ≤ 1 := by
  obtain ⟨e', G, G', matrix_linear_eq_zero_lem_1192, hG, -, -⟩ := C.coreArithmeticDef_826 l hl
  have hr := C.core_arithmetic_eq_of_log_prime_lem he hl (C.pair l).1 matrix_linear_eq_zero_lem_1192 hG
  have hp := C.artin_galois_eq_lem_4474 he hl
  obtain ⟨m, n, hm, hmn, hmm, hnn⟩ := hp.coprime
  have key : ∀ z : X.F, algebraMap X.F X.L z ∈ (X.place l hl).reduction.W → FinitePlace.mk l z ≤ 1 :=
    fun z hz => (fin_place_val_iff_of_prime_spectrum_lem_10 l z).2 (((X.place l hl).liesOver z).1 hz)
  have h_measurable_hyp_88 : algebraMap X.K X.L (C.matrixDef_20 (C.pair l).1) ∈ (X.place l hl).reduction.W :=
    (ValuationSubring.valuation_le_one_iff _ _).1 hr.val_fld_516.le
  have hX : algebraMap X.K X.L (C.artinGaloisDef_1550 (C.pair l).1) ∈ (X.place l hl).reduction.W := hr.isPrimitive.mem
  have h_eq_hyp_6736 : (n ^ s.artinGaloisDef_754).map (algebraMap _ X.convex_measure_eq_lem_122) = P.n.map (algebraMap X.F X.convex_measure_eq_lem_122) := by
    rw [h.n_eq, Polynomial.map_pow, Polynomial.map_pow, hnn]
  have h_eq_hyp_3966 : (m ^ s.artinGaloisDef_754).map (algebraMap _ X.convex_measure_eq_lem_122) =
      (P.coeffDef_66 ^ s.artinGaloisDef_754).map (algebraMap X.F X.convex_measure_eq_lem_122) := by
    rw [h.artin_galois_eq_lem_7540, Polynomial.map_pow, Polynomial.map_pow, hmm]
  have hn := coeff_mem_of_prime_spectrum_lem (X.place l hl) h_eq_hyp_6736
  have hpn := coeff_mem_of_prime_spectrum_lem (X.place l hl) h_eq_hyp_3966
  have h_eq_hyp_4880 (j : Fin 3) : algebraMap X.K X.L (C.artinGaloisDef_1590 (C.pair l).1 (C.pair l).2 j * C.matrixDef_20 (C.pair l).1) ∈
      (X.place l hl).reduction.W := by
    rw [map_mul]
    exact mul_mem (hp.polynomial_rings_mem_of_val_lem_8 j) h_measurable_hyp_88
  intro z hz
  simp only [CoreArithmeticNs244.core_arithmetic_le_lem_12, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with rfl | ((((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz) | ⟨i, hz⟩)
  · exact hU
  · obtain ⟨⟨i, j⟩, rfl⟩ := hz
    rw [hb.mvpolyPolyDef_636]
    exact key _ (hr.coeff_mem j i)
  · exact h.num.matrix_linear_le_lem_42 he hl (h_eq_hyp_4880 1) z hz
  · exact h.den.matrix_linear_le_lem_42 he hl (h_eq_hyp_4880 0) z hz
  · refine h.polar.matrix_linear_le_lem_42 he hl ?_ z hz
    rw [map_div₀]
    refine artin_galois_mem_of_val_lem_10 _ (artin_galois_mem_of_coeff_lem hX hn) ?_
    rw [map_pow, map_pow, hr.val_fld_516, one_pow]
  · refine h.wronskian.matrix_linear_le_lem_42 he hl ?_ z hz
    rw [map_div₀]
    refine artin_galois_mem_of_val_lem_10 _ ?_ ?_
    · rw [map_mul, map_mul]
      exact mul_mem (artin_galois_mem_of_coeff_lem hX hn) (artin_galois_mem_of_coeff_lem hX hpn)
    · rw [artin_galois_eq_lem_2974 C _ _ h.num h.den]
      simp only [map_mul, map_pow]
      rw [hr.val_fld_516, hp.prop_fld_1366, hp.core_arithmetic_eq_lem_19474]
      simp
  · obtain ⟨i, rfl⟩ := hz
    exact key _ (hn i)
  · obtain ⟨i, rfl⟩ := hz
    have hd : (m ^ s.artinGaloisDef_754).map (algebraMap _ X.convex_measure_eq_lem_122) ∣
        1 - P.a.map (algebraMap X.F X.convex_measure_eq_lem_122) * (n ^ s.artinGaloisDef_754).map (algebraMap _ X.convex_measure_eq_lem_122) := by
      rw [h_eq_hyp_3966, h_eq_hyp_6736]
      simpa [Polynomial.map_sub, Polynomial.map_mul] using Polynomial.map_dvd (algebraMap X.F X.convex_measure_eq_lem_122) h.artin_galois_eq_lem_1140
    have IsPolyCoeffNatDegLePred6 : (P.a.map (algebraMap X.F X.convex_measure_eq_lem_122)).degree < ((m ^ s.artinGaloisDef_754).map (algebraMap _ X.convex_measure_eq_lem_122)).degree := by
      rw [h_eq_hyp_3966, degree_map, degree_map]
      exact h.degree_lt
    obtain ⟨c, hc⟩ := coeff_mem_of_coprime_deg_lem (algebraMap _ X.convex_measure_eq_lem_122) (hm.pow _) hmn.pow IsPolyCoeffNatDegLePred6 hd i
    rw [coeff_map] at hc
    apply key
    rw [IsScalarTower.algebraMap_apply X.F X.convex_measure_eq_lem_122 X.L, ← hc]
    exact ValuationSubring.mem_comap.1 c.2
  · obtain ⟨i, rfl⟩ := hz
    exact key _ (hpn i)
  · obtain ⟨⟨j, k⟩, rfl⟩ := hz
    rw [hb.mvpolyPolyDef_636]
    have h_step_hyp_26672 := C.artin_galois_prop_lem_1964 (C.pair l).1 (b.coreArithmeticDef_472 (C.pair l).1 (s.basis i))
    refine key _ ((hr.matrix_linear_prop_of_finrank_lem_4.coeff_iff_of_deg_lem_4 X.transcendental (X.place l hl).isPrimitive
      hr.isPrimitive (y := C.matrixDef_20 (C.pair l).1 ^ (i.1.1 * s.σ.coreArithmeticDef_362)) ?_ (hf i).1 h_step_hyp_26672.degree_lt ?_).1 (hf i) k j)
    · rw [map_pow, map_pow, hr.val_fld_516, one_pow]
    · rw [h_step_hyp_26672.eq, hb.coreArithmeticDef_472]

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
