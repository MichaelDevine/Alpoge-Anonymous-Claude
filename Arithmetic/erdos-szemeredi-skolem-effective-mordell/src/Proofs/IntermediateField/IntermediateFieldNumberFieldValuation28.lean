module
public import Proofs.IntermediateField.IntermediateFieldPolyLinearMapEq2

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def polyCoeffDef_8 (l : HeightOneSpectrum (𝓞 F)) (Q : F[X]) : Prop := ∀ i, l.valuation F (Q.coeff i) ≤ 1

namespace Frame

variable {η : Frame F K} {l : HeightOneSpectrum (𝓞 F)}

variable (η l) in
def algHomSubringDef_7 : Subring K := Subring.closure (algebraMap F K '' {c | l.valuation F c ≤ 1} ∪ {η.T})

variable (η l) in
def aux_decl_438 : Subring K := (integralClosure (η.algHomSubringDef_7 l) K).toSubring

theorem aux_lem_19938 {u : K} : u ∈ η.aux_decl_438 l ↔ IsIntegral (η.algHomSubringDef_7 l) u := Iff.rfl

private theorem iff_of_poly_lem_17 {Q : F[X]} :
    polyCoeffDef_8 l Q ↔ Q ∈ lifts (l.valuation F).integer.subtype := by
  simp [lifts_iff_coeff_lifts, polyCoeffDef_8, Valuation.mem_integer_iff]

variable (η l) in
private def polyRingHomAevalDef_4 : (l.valuation F).integer[X] →+* K :=
  (aeval η.T).toRingHom.comp (mapRingHom (l.valuation F).integer.subtype)

private theorem aux_eq_lem_2177 : η.algHomSubringDef_7 l = (polyRingHomAevalDef_4 η l).range := by
  apply le_antisymm
  · refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨C ⟨c, hc⟩, by simp [polyRingHomAevalDef_4]⟩
    · rintro _ rfl
      exact ⟨X, by simp [polyRingHomAevalDef_4]⟩
  · rintro _ ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using add_mem hp hq
    | monomial n a =>
      simp only [polyRingHomAevalDef_4, RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_monomial,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial]
      refine mul_mem ?_ (pow_mem ?_ _)
      · exact Subring.subset_closure (Or.inl ⟨a, a.2, rfl⟩)
      · exact Subring.subset_closure (Or.inr rfl)

variable (η l) in
private def auxDef_74 : (l.valuation F).integer[X] →+* η.algHomSubringDef_7 l :=
  (polyRingHomAevalDef_4 η l).codRestrict _ fun p => aux_eq_lem_2177 (η := η) ▸ ⟨p, rfl⟩

private theorem aux_sym_2146 : Function.Surjective (auxDef_74 η l) := by
  rintro ⟨u, hu⟩
  rw [aux_eq_lem_2177] at hu
  obtain ⟨p, rfl⟩ := hu
  exact ⟨p, rfl⟩

private theorem alg_hom_eq_lem_263 :
    (algebraMap (η.algHomSubringDef_7 l) K).comp (auxDef_74 η l) = polyRingHomAevalDef_4 η l := rfl

omit [NumberField F] in
private theorem aeval_eval_eq_lem_9 (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = P.eval₂ (aeval x).toRingHom y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem poly_aeval_iff_lem {u : K} : u ∈ η.algHomSubringDef_7 l ↔ ∃ Q : F[X], polyCoeffDef_8 l Q ∧ aeval η.T Q = u := by
  rw [aux_eq_lem_2177]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.map (l.valuation F).integer.subtype, iff_of_poly_lem_17.2 (mem_lifts _ |>.2 ⟨p, rfl⟩), rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨p, rfl⟩ := (mem_lifts _).1 (iff_of_poly_lem_17.1 hQ)
    exact ⟨p, rfl⟩

theorem poly_coeff_iff_lem_4 {u : K} : u ∈ η.aux_decl_438 l ↔
    ∃ P : F[X][Y], P.Monic ∧ (∀ j, polyCoeffDef_8 l (P.coeff j)) ∧ aevalAeval η.T u P = 0 := by
  constructor
  · rintro ⟨p, hp, aux_sym_398⟩
    have hl : p ∈ lifts (auxDef_74 η l) :=
      (lifts_iff_coeff_lifts _).2 fun n => aux_sym_2146 _
    obtain ⟨q, hqp, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
    refine ⟨q.map (mapRingHom (l.valuation F).integer.subtype), hq.map _, fun j => ?_, ?_⟩
    · rw [coeff_map]
      exact iff_of_poly_lem_17.2 ((mem_lifts _).2 ⟨_, rfl⟩)
    · rw [aeval_eval_eq_lem_9, eval₂_map, ← aux_sym_398, ← hqp, eval₂_map]
      rfl
  · rintro ⟨P, hP, hc, h0⟩
    have hl : P ∈ lifts (mapRingHom (l.valuation F).integer.subtype) :=
      (lifts_iff_coeff_lifts _).2 fun n => (mem_lifts _).1 (iff_of_poly_lem_17.1 (hc n))
    obtain ⟨q, h_step_38416, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hP
    refine ⟨q.map (auxDef_74 η l), hq.map _, ?_⟩
    rw [eval₂_map, alg_hom_eq_lem_263, ← h0, aeval_eval_eq_lem_9, ← h_step_38416, eval₂_map]
    rfl

private theorem aux_le_lem_7608 : η.algHomSubringDef_7 l ≤ η.aux_decl_438 l :=
  fun u hu => isIntegral_algebraMap (x := (⟨u, hu⟩ : η.algHomSubringDef_7 l))

theorem aeval_mem_of_poly_lem_13 {Q : F[X]} (hQ : polyCoeffDef_8 l Q) : aeval η.T Q ∈ η.aux_decl_438 l :=
  aux_le_lem_7608 (poly_aeval_iff_lem.2 ⟨Q, hQ, rfl⟩)

theorem aux_mem_lem_1726 {c : F} (hc : l.valuation F c ≤ 1) {u : K} (hu : u ∈ η.aux_decl_438 l) :
    c • u ∈ η.aux_decl_438 l := by
  rw [Algebra.smul_def]
  exact mul_mem (aux_le_lem_7608 (Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩))) hu

private theorem aux_le_lem_10241 : η.algHomSubringDef_7 l ≤ (Algebra.adjoin F {η.T}).toSubring := by
  refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
  · rintro _ ⟨c, -, rfl⟩
    exact Subalgebra.algebraMap_mem _ c
  · rintro _ rfl
    exact Algebra.self_mem_adjoin_singleton F η.T

private theorem aux_mem_lem_2517 {a : K} (ha : a ∈ η.algHomSubringDef_7 l) : a ∈ F⟮η.T⟯ := by
  refine (Subring.closure_le (t := F⟮η.T⟯.toSubalgebra.toSubring)).2 (Set.union_subset ?_ ?_) ha
  · rintro _ ⟨c, -, rfl⟩
    exact IntermediateField.algebraMap_mem _ c
  · rintro _ rfl
    exact mem_adjoin_simple_self F η.T

omit [NumberField F] in
private theorem aeval_eq_of_poly_lem_58 (Q : F[X]) : (aeval (AdjoinSimple.gen F η.T) Q : K) = aeval η.T Q :=
  (aeval_algHom_apply F⟮η.T⟯.val (AdjoinSimple.gen F η.T) Q).symm

theorem aux_lem_7314 {u : K} (hu : u ∈ η.aux_decl_438 l) : η.AuxNs19 u := by
  obtain ⟨p, hp, aux_sym_398⟩ := hu
  exact ⟨p.map (Subring.inclusion aux_le_lem_10241), hp.map _, by rw [eval₂_map]; exact aux_sym_398⟩

theorem of_poly_aeval_lem_17 {Q : F[X]} (h : aeval η.T Q ∈ η.aux_decl_438 l) : polyCoeffDef_8 l Q := by
  have aux_sym_398 (P : F[X][Y]) : aeval η.T (P.eval Q) = P.eval₂ (aeval η.T).toRingHom (aeval η.T Q) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [eval_add, map_add, eval₂_add, hp, hq]
    | monomial n a => simp
  obtain ⟨P, hP, hc, h0⟩ := poly_coeff_iff_lem_4.1 h
  have aux_sym_5102 : P.eval Q = 0 :=
    transcendental_iff_injective.1 η.transcendental (by rw [aux_sym_398, ← aeval_eval_eq_lem_9, h0, map_zero])
  have hl : P ∈ lifts (mapRingHom (l.valuation F).integer.subtype) :=
    (lifts_iff_coeff_lifts _).2 fun n => (mem_lifts _).1 (iff_of_poly_lem_17.1 (hc n))
  obtain ⟨q, h_step_38416, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hP
  let := Polynomial.algebra (R := (l.valuation F).integer) (A := F)
  have hint : IsIntegral (l.valuation F).integer[X] Q :=
    ⟨q, hq, by rw [← aux_sym_5102, ← h_step_38416, eval_map]; rfl⟩
  exact fun i => (Valuation.integer.integers _).mem_of_integral (hint.coeff i)

theorem aux_lem_28610 {u : K} (hu : u ∈ η.aux_decl_438 l) : polyCoeffDef_8 l (η.polyTraceDef u) := by
  refine of_poly_aeval_lem_17 (η := η) ?_
  have h : IsIntegral (η.algHomSubringDef_7 l) (Algebra.trace F⟮η.T⟯ K u : K) :=
    trace_of_subring_lem _ (fun _ ha => aux_mem_lem_2517 ha) hu
  rwa [(aux_lem_7314 hu).aux_sym_4869, aeval_eq_of_poly_lem_58] at h

theorem coeff_lem_76 {u : K} (hu : u ∈ η.aux_decl_438 l) (j : ℕ) :
    polyCoeffDef_8 l ((η.polyFinsetCoeffDef u).coeff j) := by
  refine of_poly_aeval_lem_17 (η := η) ?_
  have h : IsIntegral (η.algHomSubringDef_7 l) ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) :=
    coeff_of_subring_lem _ (fun _ ha => aux_mem_lem_2517 ha) hu j
  rwa [← (aux_lem_7314 hu).aeval_lem_73, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_eq_of_poly_lem_58] at h

end Frame

end aux_sym_5167.aux_sym_3096
