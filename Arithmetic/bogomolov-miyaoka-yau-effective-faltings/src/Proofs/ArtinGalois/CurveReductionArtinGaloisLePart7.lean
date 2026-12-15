module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart15
public import Proofs.MatrixLinear.CurveReductionSubmoduleEq24
public import Proofs.ArtinGalois.CurveReductionArtinGalois962

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380]

variable {t f : L}

private theorem artin_galois_le_lem_1674 {K M : Type} [Field K] [Field M] [Algebra K M] (P : CoreArithmeticNs226 K M) {x : M}
    (hx : P.1 x ≤ 1) (q : K[X]) : P.1 (aeval x q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine mul_le_one' ?_ (pow_le_one' hx _)
  rcases eq_or_ne (q.coeff i) 0 with h | h
  · simp [h]
  · exact (P.2.2 _ h).le

private theorem artin_galois_le_of_coeff_lem_2 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {q : K[X]} (hq : q.Monic) (hc : ∀ i, v (q.coeff i) ≤ 1) {y : K} (hy : q.eval y = 0) :
    v y ≤ 1 := by
  have hl : q ∈ lifts v.integer.subtype := (lifts_iff_coeff_lifts q).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨q', hq', -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hq
  refine (Valuation.integer.integers v).mem_of_integral ⟨q', hm, ?_⟩
  rw [← hy, ← hq', eval_map]
  rfl

private theorem witt_subspace_eq_lem_996 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (x y : B)
    (G : A[X][X]) : aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  have h : ((aevalAeval x y : A[X][X] →ₐ[A] B) : A[X][X] →+* B) =
      (evalRingHom y).comp (mapRingHom (aeval x : A[X] →ₐ[A] B).toRingHom) :=
    ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun φ : A[X][X] →+* B => φ G) h

omit [IsAlgClosed coreArithmeticDef_352] in
theorem ArtinGaloisNs1984.mvpoly_poly_coeff_eq_zero_lem_16 (ht : R.ArtinGaloisNs1984 t) (hf : f ∈ artinGaloisDef_962 k t) (hW : f ∈ R.W) :
    ∃ p : R.matrixLinearDef_1540[X][X], p.Monic ∧ aevalAeval t f p = 0 := by
  classical
  have matrix_linear_mem_lem_1702 : Transcendental k t := matrix_linear_eq_lem_2086 ht.transcendental
  obtain ⟨n, y, hy⟩ := ht.finrank_matrix_exists_of_submodule_lem
  let _ : Algebra k[X] L := (aeval t : k[X] →ₐ[k] L).toRingHom.toAlgebra
  let _ : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom.toAlgebra
  have : IsScalarTower k[X] k⟮t⟯ L := IsScalarTower.of_algebraMap_eq fun q => by
    change aeval t q = algebraMap k⟮t⟯ L (aeval (AdjoinSimple.gen k t) q)
    rw [← aeval_algebraMap_apply]
    rfl
  have : IsFractionRing k[X] k⟮t⟯ :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors k[X])
      (AlgEquiv.ofRingEquiv (f := (RatFunc.algEquivOfTranscendental t matrix_linear_mem_lem_1702).toRingEquiv) fun q => by
        change RatFunc.algEquivOfTranscendental t matrix_linear_mem_lem_1702 (algebraMap k[X] (RatFunc k) q) = _
        rw [RatFunc.algEquivOfTranscendental_algebraMap]
        rfl)
  have hint : IsIntegral k[X] f := by
    let A : Subalgebra k L := (aeval t : k[X] →ₐ[k] L).range
    have htA : t ∈ A := ⟨X, aeval_X t⟩
    obtain ⟨q, hqm, hq⟩ := artin_galois_prop_lem_2654 A (fun P hP => hf P (hP t htA)) ⟨t, htA, matrix_linear_mem_lem_1702⟩
    let φ : k[X] →+* A := ((aeval t : k[X] →ₐ[k] L).rangeRestrict : k[X] →+* A)
    have hl : q ∈ lifts φ := (lifts_iff_coeff_lifts q).2 fun i =>
      (aeval t : k[X] →ₐ[k] L).rangeRestrict_surjective (q.coeff i)
    obtain ⟨q', h_eq_hyp_948, -, h_step_hyp_6460⟩ := lifts_and_natDegree_eq_and_monic hl hqm
    refine ⟨q', h_step_hyp_6460, ?_⟩
    rw [← h_eq_hyp_948, eval₂_map] at hq
    exact hq
  have artin_galois_exists_of_submodule_matrix_lem := minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hint
  have hcoeff : ∀ i j, ((minpoly k[X] f).coeff i).coeff j ∈ R.matrixLinearDef_1540 := fun i j => by
    have h1 := hy.coeff_mem_lem_166 hW i
    rw [artin_galois_exists_of_submodule_matrix_lem, coeff_map] at h1
    have h2 : ((algebraMap k[X] k⟮t⟯ ((minpoly k[X] f).coeff i) : k⟮t⟯) : L) =
        aeval t ((minpoly k[X] f).coeff i) := (IsScalarTower.algebraMap_apply k[X] k⟮t⟯ L _).symm
    rw [h2] at h1
    exact ValuationSubring.mem_comap.mpr (val_iff_lem_396.mpr
      (((coeff_exists_lem_12 ht.transcendental _).1 j).trans (val_iff_lem_396.mp h1)))
  have hl : minpoly k[X] f ∈ lifts (mapRingHom (algebraMap R.matrixLinearDef_1540 k)) :=
    (lifts_iff_coeff_lifts _).2 fun i => by
      obtain ⟨c, hc, -⟩ := mvpoly_poly_eq_lem_2190 (hcoeff i)
      exact ⟨c, hc⟩
  obtain ⟨p, h_ideal_eq_hyp_16, -, matrix_linear_eq_lem_7668⟩ := lifts_and_natDegree_eq_and_monic hl (minpoly.monic hint)
  refine ⟨p, matrix_linear_eq_lem_7668, ?_⟩
  have hE : ((aevalAeval t f : R.matrixLinearDef_1540[X][X] →ₐ[R.matrixLinearDef_1540] L) : R.matrixLinearDef_1540[X][X] →+* L) =
      (eval₂RingHom (algebraMap k[X] L) f).comp (mapRingHom (mapRingHom (algebraMap R.matrixLinearDef_1540 k))) := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aevalAeval_C, RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom,
        eval₂_C]
      change _ = aeval t _
      rw [aeval_map_algebraMap]
    · simp
  have h3 := congrArg (fun φ : R.matrixLinearDef_1540[X][X] →+* L => φ p) hE
  simp only [RingHom.coe_coe, RingHom.comp_apply, coe_mapRingHom, coe_eval₂RingHom] at h3
  rw [h3, h_ideal_eq_hyp_16, ← aeval_def, minpoly.aeval]

omit [IsAlgClosed coreArithmeticDef_352] in
theorem ArtinGaloisNs1984.artin_galois_mem_lem_1358 (ht : R.ArtinGaloisNs1984 t) (hf : f ∈ artinGaloisDef_962 k t) :
    R.combinatoricsGraphDef_30 f ∈ artinGaloisDef_962 coreArithmeticDef_352 (R.combinatoricsGraphDef_30 t) := by
  by_cases hW : f ∈ R.W
  · obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := ht.mvpoly_poly_coeff_eq_zero_lem_16 hf hW
    have h := (artin_galois_mem_lem_418 ht.mem hW p).2
    rw [hp, polynomial_rings_eq_zero_lem_280] at h
    intro P hP
    rw [witt_subspace_eq_lem_996] at h
    refine artin_galois_le_of_coeff_lem_2 P.1 ((matrix_linear_eq_lem_7668.map _).map _) (fun i => ?_) h.symm
    rw [coeff_map]
    exact artin_galois_le_lem_1674 P hP _
  · rw [artin_galois_eq_zero_lem_152 hW]
    exact zero_mem _

omit [IsAlgClosed coreArithmeticDef_352] in
theorem ArtinGaloisNs1984.matrix_linear_mem_of_coeff_lem (ht : R.ArtinGaloisNs1984 t) (hf : f ∈ artinGaloisDef_962 k t) (hW : f ∈ R.W) {P : CoreArithmeticNs226 k L}
    (hP : P.1 t ≤ 1) (core_arithmetic_eq_lem_15176 : P.ev t ∈ R.matrixLinearDef_1540) : P.ev f ∈ R.matrixLinearDef_1540 := by
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := ht.mvpoly_poly_coeff_eq_zero_lem_16 hf hW
  obtain ⟨φ, hφ⟩ := P.mvpoly_poly_submodule_exists_lem_20
  let ι : k →+* P.1.valuationSubring :=
    (algebraMap k L).codRestrict P.1.valuationSubring fun a => (Valuation.mem_valuationSubring_iff _ _).2 (by
      rcases eq_or_ne a 0 with rfl | h
      · simp
      · exact (P.2.2 a h).le)
  have h_step_hyp_1850 : ∀ a, φ (ι a) = a := fun a => (hφ _).trans (P.mvpoly_poly_eq_lem_994 (by simp [ι]))
  let a : R.matrixLinearDef_1540 := ⟨P.ev t, core_arithmetic_eq_lem_15176⟩
  let E : R.matrixLinearDef_1540[X][X] →+* P.1.valuationSubring :=
    eval₂RingHom (eval₂RingHom (ι.comp R.matrixLinearDef_1540.subtype) ⟨t, hP⟩) ⟨f, hf P hP⟩
  have hE : ∀ u, (E u : L) = aevalAeval t f u := by
    have h : P.1.valuationSubring.subtype.comp E =
        ((aevalAeval t f : R.matrixLinearDef_1540[X][X] →ₐ[R.matrixLinearDef_1540] L) : R.matrixLinearDef_1540[X][X] →+* L) := by
      refine ringHom_ext (fun b => ?_) (by simp [E])
      simp only [RingHom.comp_apply, E, coe_eval₂RingHom, eval₂_C, RingHom.coe_coe, aevalAeval_C]
      rw [aeval_def, hom_eval₂]
      rfl
    exact fun u => congrArg (fun φ : R.matrixLinearDef_1540[X][X] →+* L => φ u) h
  have h_step_hyp_46572 : φ.comp E = (eval₂RingHom (algebraMap R.matrixLinearDef_1540 k) (P.ev f)).comp (mapRingHom (evalRingHom a)) := by
    refine ringHom_ext (fun b => ?_) ?_
    · simp only [RingHom.comp_apply, E, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C, coe_evalRingHom]
      rw [hom_eval₂]
      have hc : φ.comp (ι.comp R.matrixLinearDef_1540.subtype) = algebraMap R.matrixLinearDef_1540 k :=
        RingHom.ext fun c => h_step_hyp_1850 c
      rw [hc, hφ]
      exact eval₂_at_apply (algebraMap R.matrixLinearDef_1540 k) a
    · simp [E, hφ]
  have h0 : eval₂ (algebraMap R.matrixLinearDef_1540 k) (P.ev f) (p.map (evalRingHom a)) = 0 := by
    have h := congrArg (fun g : R.matrixLinearDef_1540[X][X] →+* k => g p) h_step_hyp_46572
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom] at h
    rw [← h, hφ, hE, hp]
    exact P.mvpoly_poly_eq_lem_994 (by simp)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨_, matrix_linear_eq_lem_7668.map _, h0⟩
  rw [← hb]
  exact b.2

end MatrixLinearNs112

end Arithmetic2.CurveReduction
