module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq12
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq13
public import Proofs.IntermediateField.IntermediateFieldValuationPoly15

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}
variable [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288]

variable {t f : L}

private theorem aeval_le_of_poly_lem_3 {K M : Type} [Field K] [Field M] [Algebra K M] (P : aux_sym_360 K M) {x : M}
    (hx : P.1 x ≤ 1) (q : K[X]) : P.1 (aeval x q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine mul_le_one' ?_ (pow_le_one' hx _)
  rcases eq_or_ne (q.coeff i) 0 with h | h
  · simp [h]
  · exact (P.2.2 _ h).le

private theorem le_of_valuation_poly_lem {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {q : K[X]} (hq : q.Monic) (hc : ∀ i, v (q.coeff i) ≤ 1) {y : K} (hy : q.eval y = 0) :
    v y ≤ 1 := by
  have hl : q ∈ lifts v.integer.subtype := (lifts_iff_coeff_lifts q).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨q', hq', -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hq
  refine (Valuation.integer.integers v).mem_of_integral ⟨q', hm, ?_⟩
  rw [← hy, ← hq', eval_map]
  rfl

private theorem aeval_eval_eq_lem_2 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (x y : B)
    (G : A[X][X]) : aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  have h : ((aevalAeval x y : A[X][X] →ₐ[A] B) : A[X][X] →+* B) =
      (evalRingHom y).comp (mapRingHom (aeval x : A[X] →ₐ[A] B).toRingHom) :=
    ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun φ : A[X][X] →+* B => φ G) h

omit [IsAlgClosed aux_sym_1352] in
theorem AuxNs4300.aux_lem_5575 (ht : R.AuxNs4300 t) (hf : f ∈ valuationSubalgebraDef k t) (hW : f ∈ R.W) :
    ∃ p : R.algHomComapDef_15[X][X], p.Monic ∧ aevalAeval t f p = 0 := by
  classical
  have aux_sym_6778 : Transcendental k t := aux_lem_4948 ht.transcendental
  obtain ⟨n, y, hy⟩ := ht.aux_exists_lem_370
  let _ : Algebra k[X] L := (aeval t : k[X] →ₐ[k] L).toRingHom.toAlgebra
  let _ : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom.toAlgebra
  have : IsScalarTower k[X] k⟮t⟯ L := IsScalarTower.of_algebraMap_eq fun q => by
    change aeval t q = algebraMap k⟮t⟯ L (aeval (AdjoinSimple.gen k t) q)
    rw [← aeval_algebraMap_apply]
    rfl
  have : IsFractionRing k[X] k⟮t⟯ :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors k[X])
      (AlgEquiv.ofRingEquiv (f := (RatFunc.algEquivOfTranscendental t aux_sym_6778).toRingEquiv) fun q => by
        change RatFunc.algEquivOfTranscendental t aux_sym_6778 (algebraMap k[X] (RatFunc k) q) = _
        rw [RatFunc.algEquivOfTranscendental_algebraMap]
        rfl)
  have hint : IsIntegral k[X] f := by
    let A : Subalgebra k L := (aeval t : k[X] →ₐ[k] L).range
    have htA : t ∈ A := ⟨X, aeval_X t⟩
    obtain ⟨q, hqm, hq⟩ := of_subalgebra_lem_49 A (fun P hP => hf P (hP t htA)) ⟨t, htA, aux_sym_6778⟩
    let φ : k[X] →+* A := ((aeval t : k[X] →ₐ[k] L).rangeRestrict : k[X] →+* A)
    have hl : q ∈ lifts φ := (lifts_iff_coeff_lifts q).2 fun i =>
      (aeval t : k[X] →ₐ[k] L).rangeRestrict_surjective (q.coeff i)
    obtain ⟨q', h_step_5571, -, h_step_5646⟩ := lifts_and_natDegree_eq_and_monic hl hqm
    refine ⟨q', h_step_5646, ?_⟩
    rw [← h_step_5571, eval₂_map] at hq
    exact hq
  have aux_sym_2099 := minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hint
  have hcoeff : ∀ i j, ((minpoly k[X] f).coeff i).coeff j ∈ R.algHomComapDef_15 := fun i j => by
    have h1 := hy.coeff_lem_48 hW i
    rw [aux_sym_2099, coeff_map] at h1
    have h2 : ((algebraMap k[X] k⟮t⟯ ((minpoly k[X] f).coeff i) : k⟮t⟯) : L) =
        aeval t ((minpoly k[X] f).coeff i) := (IsScalarTower.algebraMap_apply k[X] k⟮t⟯ L _).symm
    rw [h2] at h1
    exact ValuationSubring.mem_comap.mpr (aux_iff_lem_1694.mpr
      (((alg_hom_coeff_le_of_poly_lem ht.transcendental _).1 j).trans (aux_iff_lem_1694.mp h1)))
  have hl : minpoly k[X] f ∈ lifts (mapRingHom (algebraMap R.algHomComapDef_15 k)) :=
    (lifts_iff_coeff_lifts _).2 fun i => by
      obtain ⟨c, hc, -⟩ := alg_hom_eq_of_coeff_lem_3 (hcoeff i)
      exact ⟨c, hc⟩
  obtain ⟨p, h_step_10501, -, aux_sym_6094⟩ := lifts_and_natDegree_eq_and_monic hl (minpoly.monic hint)
  refine ⟨p, aux_sym_6094, ?_⟩
  have hE : ((aevalAeval t f : R.algHomComapDef_15[X][X] →ₐ[R.algHomComapDef_15] L) : R.algHomComapDef_15[X][X] →+* L) =
      (eval₂RingHom (algebraMap k[X] L) f).comp (mapRingHom (mapRingHom (algebraMap R.algHomComapDef_15 k))) := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aevalAeval_C, RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom,
        eval₂_C]
      change _ = aeval t _
      rw [aeval_map_algebraMap]
    · simp
  have h3 := congrArg (fun φ : R.algHomComapDef_15[X][X] →+* L => φ p) hE
  simp only [RingHom.coe_coe, RingHom.comp_apply, coe_mapRingHom, coe_eval₂RingHom] at h3
  rw [h3, h_step_10501, ← aeval_def, minpoly.aeval]

omit [IsAlgClosed aux_sym_1352] in
theorem AuxNs4300.aux_mem_lem_2701 (ht : R.AuxNs4300 t) (hf : f ∈ valuationSubalgebraDef k t) :
    R.aux_sym_269 f ∈ valuationSubalgebraDef aux_sym_1352 (R.aux_sym_269 t) := by
  by_cases hW : f ∈ R.W
  · obtain ⟨p, aux_sym_6094, hp⟩ := ht.aux_lem_5575 hf hW
    have h := (mem_of_poly_lem_5 ht.mem hW p).2
    rw [hp, aux_eq_zero_lem_1071] at h
    intro P hP
    rw [aeval_eval_eq_lem_2] at h
    refine le_of_valuation_poly_lem P.1 ((aux_sym_6094.map _).map _) (fun i => ?_) h.symm
    rw [coeff_map]
    exact aeval_le_of_poly_lem_3 P hP _
  · rw [aux_eq_zero_lem_384 hW]
    exact zero_mem _

omit [IsAlgClosed aux_sym_1352] in
theorem AuxNs4300.aux_sym_911 (ht : R.AuxNs4300 t) (hf : f ∈ valuationSubalgebraDef k t) (hW : f ∈ R.W) {P : aux_sym_360 k L}
    (hP : P.1 t ≤ 1) (aux_sym_6589 : P.ev t ∈ R.algHomComapDef_15) : P.ev f ∈ R.algHomComapDef_15 := by
  obtain ⟨p, aux_sym_6094, hp⟩ := ht.aux_lem_5575 hf hW
  obtain ⟨φ, hφ⟩ := P.aux_eq_lem_7928
  let ι : k →+* P.1.valuationSubring :=
    (algebraMap k L).codRestrict P.1.valuationSubring fun a => (Valuation.mem_valuationSubring_iff _ _).2 (by
      rcases eq_or_ne a 0 with rfl | h
      · simp
      · exact (P.2.2 a h).le)
  have h_step_1607 : ∀ a, φ (ι a) = a := fun a => (hφ _).trans (P.aux_sym_4299 (by simp [ι]))
  let a : R.algHomComapDef_15 := ⟨P.ev t, aux_sym_6589⟩
  let E : R.algHomComapDef_15[X][X] →+* P.1.valuationSubring :=
    eval₂RingHom (eval₂RingHom (ι.comp R.algHomComapDef_15.subtype) ⟨t, hP⟩) ⟨f, hf P hP⟩
  have hE : ∀ u, (E u : L) = aevalAeval t f u := by
    have h : P.1.valuationSubring.subtype.comp E =
        ((aevalAeval t f : R.algHomComapDef_15[X][X] →ₐ[R.algHomComapDef_15] L) : R.algHomComapDef_15[X][X] →+* L) := by
      refine ringHom_ext (fun b => ?_) (by simp [E])
      simp only [RingHom.comp_apply, E, coe_eval₂RingHom, eval₂_C, RingHom.coe_coe, aevalAeval_C]
      rw [aeval_def, hom_eval₂]
      rfl
    exact fun u => congrArg (fun φ : R.algHomComapDef_15[X][X] →+* L => φ u) h
  have h_step_41144 : φ.comp E = (eval₂RingHom (algebraMap R.algHomComapDef_15 k) (P.ev f)).comp (mapRingHom (evalRingHom a)) := by
    refine ringHom_ext (fun b => ?_) ?_
    · simp only [RingHom.comp_apply, E, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C, coe_evalRingHom]
      rw [hom_eval₂]
      have hc : φ.comp (ι.comp R.algHomComapDef_15.subtype) = algebraMap R.algHomComapDef_15 k :=
        RingHom.ext fun c => h_step_1607 c
      rw [hc, hφ]
      exact eval₂_at_apply (algebraMap R.algHomComapDef_15 k) a
    · simp [E, hφ]
  have h0 : eval₂ (algebraMap R.algHomComapDef_15 k) (P.ev f) (p.map (evalRingHom a)) = 0 := by
    have h := congrArg (fun g : R.algHomComapDef_15[X][X] →+* k => g p) h_step_41144
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom] at h
    rw [← h, hφ, hE, hp]
    exact P.aux_sym_4299 (by simp)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨_, aux_sym_6094.map _, h0⟩
  rw [← hb]
  exact b.2

end AuxNs353

end aux_sym_5167.aux_sym_3096
