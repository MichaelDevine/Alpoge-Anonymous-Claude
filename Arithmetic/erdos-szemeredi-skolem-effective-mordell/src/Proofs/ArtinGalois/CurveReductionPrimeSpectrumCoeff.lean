module
public import Proofs.ArtinGalois.CurveReductionPow

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def IsPrimeSpectrumCoeffValLePred (l : HeightOneSpectrum (𝓞 F)) (Q : F[X]) : Prop := ∀ i, l.valuation F (Q.coeff i) ≤ 1

namespace Frame

variable {η : Frame F K} {l : HeightOneSpectrum (𝓞 F)}

variable (η l) in
def IsValAbsLePred4 : Subring K := Subring.closure (algebraMap F K '' {c | l.valuation F c ≤ 1} ∪ {η.T})

variable (η l) in
def valPrimeDef : Subring K := (integralClosure (η.IsValAbsLePred4 l) K).toSubring

theorem ideal_prime_norm_iff_lem {u : K} : u ∈ η.valPrimeDef l ↔ IsIntegral (η.IsValAbsLePred4 l) u := Iff.rfl

private theorem val_iff_lem_306 {Q : F[X]} :
    IsPrimeSpectrumCoeffValLePred l Q ↔ Q ∈ lifts (l.valuation F).integer.subtype := by
  simp [lifts_iff_coeff_lifts, IsPrimeSpectrumCoeffValLePred, Valuation.mem_integer_iff]

variable (η l) in
private def valDef_30 : (l.valuation F).integer[X] →+* K :=
  (aeval η.T).toRingHom.comp (mapRingHom (l.valuation F).integer.subtype)

private theorem poly_abs_eq_lem : η.IsValAbsLePred4 l = (valDef_30 η l).range := by
  apply le_antisymm
  · refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨C ⟨c, hc⟩, by simp [valDef_30]⟩
    · rintro _ rfl
      exact ⟨X, by simp [valDef_30]⟩
  · rintro _ ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using add_mem hp hq
    | monomial n a =>
      simp only [valDef_30, RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_monomial,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial]
      refine mul_mem ?_ (pow_mem ?_ _)
      · exact Subring.subset_closure (Or.inl ⟨a, a.2, rfl⟩)
      · exact Subring.subset_closure (Or.inr rfl)

variable (η l) in
private def mvpolyPolyDef_20 : (l.valuation F).integer[X] →+* η.IsValAbsLePred4 l :=
  (valDef_30 η l).codRestrict _ fun p => poly_abs_eq_lem (η := η) ▸ ⟨p, rfl⟩

private theorem surj_eq_lem_6 : Function.Surjective (mvpolyPolyDef_20 η l) := by
  rintro ⟨u, hu⟩
  rw [poly_abs_eq_lem] at hu
  obtain ⟨p, rfl⟩ := hu
  exact ⟨p, rfl⟩

private theorem artin_galois_eq_lem_6862 :
    (algebraMap (η.IsValAbsLePred4 l) K).comp (mvpolyPolyDef_20 η l) = valDef_30 η l := rfl

omit [NumberField F] in
private theorem artin_galois_eq_lem_9636 (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = P.eval₂ (aeval x).toRingHom y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem val_abs_eq_lem {u : K} : u ∈ η.IsValAbsLePred4 l ↔ ∃ Q : F[X], IsPrimeSpectrumCoeffValLePred l Q ∧ aeval η.T Q = u := by
  rw [poly_abs_eq_lem]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.map (l.valuation F).integer.subtype, val_iff_lem_306.2 (mem_lifts _ |>.2 ⟨p, rfl⟩), rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨p, rfl⟩ := (mem_lifts _).1 (val_iff_lem_306.1 hQ)
    exact ⟨p, rfl⟩

theorem coeff_eq_zero_lem_80 {u : K} : u ∈ η.valPrimeDef l ↔
    ∃ P : F[X][Y], P.Monic ∧ (∀ j, IsPrimeSpectrumCoeffValLePred l (P.coeff j)) ∧ aevalAeval η.T u P = 0 := by
  constructor
  · rintro ⟨p, hp, matrix_linear_eq_of_mvpoly_poly_lem_12⟩
    have hl : p ∈ lifts (mvpolyPolyDef_20 η l) :=
      (lifts_iff_coeff_lifts _).2 fun n => surj_eq_lem_6 _
    obtain ⟨q, hqp, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
    refine ⟨q.map (mapRingHom (l.valuation F).integer.subtype), hq.map _, fun j => ?_, ?_⟩
    · rw [coeff_map]
      exact val_iff_lem_306.2 ((mem_lifts _).2 ⟨_, rfl⟩)
    · rw [artin_galois_eq_lem_9636, eval₂_map, ← matrix_linear_eq_of_mvpoly_poly_lem_12, ← hqp, eval₂_map]
      rfl
  · rintro ⟨P, hP, hc, h0⟩
    have hl : P ∈ lifts (mapRingHom (l.valuation F).integer.subtype) :=
      (lifts_iff_coeff_lifts _).2 fun n => (mem_lifts _).1 (val_iff_lem_306.1 (hc n))
    obtain ⟨q, h_ideal_hyp_104, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hP
    refine ⟨q.map (mvpolyPolyDef_20 η l), hq.map _, ?_⟩
    rw [eval₂_map, artin_galois_eq_lem_6862, ← h0, artin_galois_eq_lem_9636, ← h_ideal_hyp_104, eval₂_map]
    rfl

private theorem artin_galois_le_lem_2702 : η.IsValAbsLePred4 l ≤ η.valPrimeDef l :=
  fun u hu => isIntegral_algebraMap (x := (⟨u, hu⟩ : η.IsValAbsLePred4 l))

theorem val_le_lem_218 {Q : F[X]} (hQ : IsPrimeSpectrumCoeffValLePred l Q) : aeval η.T Q ∈ η.valPrimeDef l :=
  artin_galois_le_lem_2702 (val_abs_eq_lem.2 ⟨Q, hQ, rfl⟩)

theorem artin_galois_mem_of_val_lem_32 {c : F} (hc : l.valuation F c ≤ 1) {u : K} (hu : u ∈ η.valPrimeDef l) :
    c • u ∈ η.valPrimeDef l := by
  rw [Algebra.smul_def]
  exact mul_mem (artin_galois_le_lem_2702 (Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩))) hu

private theorem artin_galois_le_lem_3604 : η.IsValAbsLePred4 l ≤ (Algebra.adjoin F {η.T}).toSubring := by
  refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
  · rintro _ ⟨c, -, rfl⟩
    exact Subalgebra.algebraMap_mem _ c
  · rintro _ rfl
    exact Algebra.self_mem_adjoin_singleton F η.T

private theorem artin_galois_mem_lem_1274 {a : K} (ha : a ∈ η.IsValAbsLePred4 l) : a ∈ F⟮η.T⟯ := by
  refine (Subring.closure_le (t := F⟮η.T⟯.toSubalgebra.toSubring)).2 (Set.union_subset ?_ ?_) ha
  · rintro _ ⟨c, -, rfl⟩
    exact IntermediateField.algebraMap_mem _ c
  · rintro _ rfl
    exact mem_adjoin_simple_self F η.T

omit [NumberField F] in
private theorem artin_galois_exists_lem_862 (Q : F[X]) : (aeval (AdjoinSimple.gen F η.T) Q : K) = aeval η.T Q :=
  (aeval_algHom_apply F⟮η.T⟯.val (AdjoinSimple.gen F η.T) Q).symm

theorem artin_galois_eq_lem_2256 {u : K} (hu : u ∈ η.valPrimeDef l) : η.LinearRecurrenceNs u := by
  obtain ⟨p, hp, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hu
  exact ⟨p.map (Subring.inclusion artin_galois_le_lem_3604), hp.map _, by rw [eval₂_map]; exact matrix_linear_eq_of_mvpoly_poly_lem_12⟩

theorem artin_galois_eq_lem_7770 {Q : F[X]} (h : aeval η.T Q ∈ η.valPrimeDef l) : IsPrimeSpectrumCoeffValLePred l Q := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 (P : F[X][Y]) : aeval η.T (P.eval Q) = P.eval₂ (aeval η.T).toRingHom (aeval η.T Q) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [eval_add, map_add, eval₂_add, hp, hq]
    | monomial n a => simp
  obtain ⟨P, hP, hc, h0⟩ := coeff_eq_zero_lem_80.1 h
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : P.eval Q = 0 :=
    transcendental_iff_injective.1 η.transcendental (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← artin_galois_eq_lem_9636, h0, map_zero])
  have hl : P ∈ lifts (mapRingHom (l.valuation F).integer.subtype) :=
    (lifts_iff_coeff_lifts _).2 fun n => (mem_lifts _).1 (val_iff_lem_306.1 (hc n))
  obtain ⟨q, h_ideal_hyp_104, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hP
  let := Polynomial.algebra (R := (l.valuation F).integer) (A := F)
  have hint : IsIntegral (l.valuation F).integer[X] Q :=
    ⟨q, hq, by rw [← witt_subspace_prop_of_mvpoly_poly_lem_138, ← h_ideal_hyp_104, eval_map]; rfl⟩
  exact fun i => (Valuation.integer.integers _).mem_of_integral (hint.coeff i)

theorem artin_galois_eq_lem_9058 {u : K} (hu : u ∈ η.valPrimeDef l) : IsPrimeSpectrumCoeffValLePred l (η.artinGaloisDef_116 u) := by
  refine artin_galois_eq_lem_7770 (η := η) ?_
  have h : IsIntegral (η.IsValAbsLePred4 l) (Algebra.trace F⟮η.T⟯ K u : K) :=
    artin_galois_prop_lem_298 _ (fun _ ha => artin_galois_mem_lem_1274 ha) hu
  rwa [(artin_galois_eq_lem_2256 hu).prod_mem_lem_156, artin_galois_exists_lem_862] at h

theorem coeff_prop_lem_48 {u : K} (hu : u ∈ η.valPrimeDef l) (j : ℕ) :
    IsPrimeSpectrumCoeffValLePred l ((η.coeffSumDef u).coeff j) := by
  refine artin_galois_eq_lem_7770 (η := η) ?_
  have h : IsIntegral (η.IsValAbsLePred4 l) ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) :=
    coeff_prop_lem_28 _ (fun _ ha => artin_galois_mem_lem_1274 ha) hu j
  rwa [← (artin_galois_eq_lem_2256 hu).artin_galois_prop_lem_2818, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    artin_galois_exists_lem_862] at h

end Frame

end Arithmetic2.CurveReduction
