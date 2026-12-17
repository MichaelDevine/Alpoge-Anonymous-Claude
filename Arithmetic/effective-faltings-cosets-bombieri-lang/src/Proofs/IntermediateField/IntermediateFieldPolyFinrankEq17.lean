module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial IntermediateField

namespace AuxNs4027

variable {K : Type} [Field K]

theorem aux_eq_lem_4406 {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (g : A →ₐ[K] B) (x y : A) (p : K[X][X]) :
    g (aevalAeval x y p) = aevalAeval (g x) (g y) p := by
  have h := (aevalAevalEquiv K B).apply_symm_apply (g.comp (aevalAeval x y))
  rw [← AlgHom.comp_apply, ← h]
  simp

theorem aeval_eval_eq_of_poly_lem_10 {A : Type} [CommRing A] [Algebra K A] (x y : A) (p : K[X][X]) :
    p.eval₂ (aeval x).toRingHom y = aevalAeval x y p := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [eval₂_add, hp, hr, map_add]
  | monomial n a _ => simp [eval₂_mul, eval₂_pow]

theorem alg_hom_eq_lem_153 {z : RatFunc K} {a : K}
    (h : z ^ 3 = algebraMap K (RatFunc K) a) : ∃ r : K, z = algebraMap K (RatFunc K) r := by
  have hz : IsIntegral K[X] z :=
    ⟨X ^ 3 - C (C a), monic_X_pow_sub_C _ (by norm_num), by simp [h, RatFunc.algebraMap_C]⟩
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  have hp : p ^ 3 = C a := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] using h
  have hd : p.natDegree = 0 := by
    have := congrArg natDegree hp
    rw [natDegree_pow, natDegree_C] at this
    omega
  refine ⟨p.coeff 0, ?_⟩
  conv_lhs => rw [eq_C_of_natDegree_eq_zero hd]
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

def aux_sym_8728 (c : K) : RatFunc K := algebraMap K[X] (RatFunc K) (C c * X ^ 3)

theorem alg_hom_eq_lem_287 (c : K) : aux_sym_8728 c = algebraMap K (RatFunc K) c * RatFunc.X ^ 3 := by
  simp [aux_sym_8728, RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]

theorem aux_eq_lem_14019 {c : K} (hc : c ≠ 0) : ¬∃ a, aux_sym_8728 c = RatFunc.C a := by
  rintro ⟨a, ha⟩
  have := congrArg (fun f => f.num.natDegree) ha
  simp only [aux_sym_8728, RatFunc.num_algebraMap, RatFunc.num_C, natDegree_C] at this
  rw [natDegree_C_mul_X_pow 3 c hc] at this
  omega

theorem poly_alg_hom_injective_lem_4 {c : K} (hc : c ≠ 0) :
    Function.Injective (aeval (aux_sym_8728 c) : K[X] →ₐ[K] RatFunc K) :=
  transcendental_iff_injective.mp (RatFunc.transcendental_of_ne_C _ (aux_eq_lem_14019 hc))

def subst {c : K} (hc : c ≠ 0) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (aeval (aux_sym_8728 c))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (poly_alg_hom_injective_lem_4 hc))

theorem alg_hom_lem_166 {c : K} (hc : c ≠ 0) (p : K[X]) :
    subst hc (algebraMap K[X] (RatFunc K) p) = aeval (aux_sym_8728 c) p := by
  rw [subst, RatFunc.liftAlgHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one,
    div_one]

abbrev polyAlgHomDef_3 (R : K[X][X]) : (RatFunc K)[X] := R.map (algebraMap K[X] (RatFunc K))

theorem of_poly_lem_78 {R : K[X][X]} (hm : R.Monic) (hi : Irreducible R) :
    Irreducible (polyAlgHomDef_3 R) :=
  hm.irreducible_iff_irreducible_map_fraction_map.mp hi

theorem eval_lem_29 {R : K[X][X]} {c : K} (hc : c ≠ 0) {q : K[X]}
    (h : aevalAeval (C c * X ^ 3) q R = 0) :
    (polyAlgHomDef_3 R).eval₂ (subst hc : RatFunc K →+* RatFunc K)
      (algebraMap K[X] (RatFunc K) q) = 0 := by
  have hcomp : ((subst hc : RatFunc K →+* RatFunc K).comp (algebraMap K[X] (RatFunc K))) =
      (aeval (aux_sym_8728 c)).toRingHom := by
    exact RingHom.ext fun p => alg_hom_lem_166 hc p
  rw [eval₂_map, hcomp, aeval_eval_eq_of_poly_lem_10]
  have := aux_eq_lem_4406 (IsScalarTower.toAlgHom K K[X] (RatFunc K)) (C c * X ^ 3) q R
  rw [h, map_zero] at this
  simpa [aux_sym_8728] using this.symm

variable {R : K[X][X]} {c : K} {q : K[X]}

def auxDef_9137 (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) :
    AdjoinRoot (polyAlgHomDef_3 R) →ₐ[K] RatFunc K :=
  AdjoinRoot.liftAlgHom (polyAlgHomDef_3 R) (subst hc) (algebraMap K[X] (RatFunc K) q) (eval_lem_29 hc h)

theorem aux_eq_lem_7423 (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) :
    auxDef_9137 hc h (AdjoinRoot.of (polyAlgHomDef_3 R) RatFunc.X) = aux_sym_8728 c := by
  rw [auxDef_9137, AdjoinRoot.liftAlgHom_of, ← RatFunc.algebraMap_X, alg_hom_lem_166, aeval_X]

theorem finrank_eq_lem_59 (hc : c ≠ 0) : Module.finrank K⟮aux_sym_8728 c⟯ (RatFunc K) = 3 := by
  rw [RatFunc.finrank_eq_max_natDegree, aux_sym_8728, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    natDegree_C_mul_X_pow 3 c hc, natDegree_one]
  rfl

theorem poly_alg_hom_lem_30 (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree) (hc : c ≠ 0)
    (h : aevalAeval (C c * X ^ 3) q R = 0) :
    algebraMap K[X] (RatFunc K) q ∉ K⟮aux_sym_8728 c⟯ := by
  intro hq
  have hle : K⟮aux_sym_8728 c⟯ ≤ (subst hc).fieldRange := by
    rw [adjoin_simple_le_iff]
    refine ⟨RatFunc.X, ?_⟩
    rw [← RatFunc.algebraMap_X]
    exact (alg_hom_lem_166 hc X).trans (aeval_X _)
  obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.mp (hle hq)
  have h0 := eval_lem_29 hc h
  rw [← hg] at h0
  have h_step_51736 : (subst hc : RatFunc K →+* RatFunc K) ((polyAlgHomDef_3 R).eval g) = 0 := by
    rw [← eval₂_at_apply]; exact h0
  have aux_sym_5102 : (polyAlgHomDef_3 R).IsRoot g :=
    (map_eq_zero_iff _ (subst hc : RatFunc K →+* RatFunc K).injective).mp h_step_51736
  have hirr := of_poly_lem_78 hm hi
  have h1 := degree_eq_one_of_irreducible_of_root hirr aux_sym_5102
  rw [degree_eq_natDegree hirr.ne_zero, hm.natDegree_map] at h1
  norm_cast at h1
  omega

theorem surjective_of_poly_lem (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree)
    (hc : c ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0) : Function.Surjective (auxDef_9137 hc h) := by
  have : Fact (Irreducible (polyAlgHomDef_3 R)) := ⟨of_poly_lem_78 hm hi⟩
  set F := K⟮aux_sym_8728 c⟯
  set Q := algebraMap K[X] (RatFunc K) q
  have hfin : Module.finrank F (RatFunc K) = 3 := finrank_eq_lem_59 hc
  have : FiniteDimensional F (RatFunc K) := Module.finite_of_finrank_pos (by omega)
  have hdvd : Module.finrank F F⟮Q⟯ ∣ 3 :=
    hfin ▸ ⟨_, (Module.finrank_mul_finrank F F⟮Q⟯ (RatFunc K)).symm⟩
  have aux_sym_8036 : Module.finrank F F⟮Q⟯ ≠ 1 := by
    rw [ne_eq, IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff, mem_bot]
    rintro ⟨y, hy⟩
    refine poly_alg_hom_lem_30 hm hi hd hc h ?_
    rw [show algebraMap K[X] (RatFunc K) q = Q from rfl, ← hy]
    exact y.2
  have h3 : Module.finrank F F⟮Q⟯ = 3 :=
    (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left aux_sym_8036
  have htop : F⟮Q⟯ = ⊤ := eq_of_le_of_finrank_eq le_top (by rw [h3, finrank_top', hfin])
  have hF : F ≤ (auxDef_9137 hc h).fieldRange := by
    rw [adjoin_simple_le_iff]
    exact ⟨_, aux_eq_lem_7423 hc h⟩
  have hle : (F⟮Q⟯).restrictScalars K ≤ (auxDef_9137 hc h).fieldRange := by
    rw [restrictScalars_adjoin, adjoin_le_iff]
    refine Set.union_subset (fun y hy => hF hy) ?_
    rw [Set.singleton_subset_iff]
    exact ⟨AdjoinRoot.root _, by simp [auxDef_9137, Q]⟩
  intro y
  have hy : y ∈ (F⟮Q⟯).restrictScalars K := by
    rw [mem_restrictScalars, htop]
    trivial
  exact AlgHom.mem_fieldRange.mp (hle hy)

theorem aux_lem_7838 (hm : R.Monic) (hi : Irreducible R) (hd : 2 ≤ R.natDegree) {c' : K}
    {q' : K[X]} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : aevalAeval (C c * X ^ 3) q R = 0)
    (h' : aevalAeval (C c' * X ^ 3) q' R = 0) : ∃ r : K, c = c' * r ^ 3 := by
  have : Fact (Irreducible (polyAlgHomDef_3 R)) := ⟨of_poly_lem_78 hm hi⟩
  obtain ⟨e, he⟩ := surjective_of_poly_lem hm hi hd hc' h' RatFunc.X
  have h1 : algebraMap K (AdjoinRoot (polyAlgHomDef_3 R)) c' * e ^ 3 =
      AdjoinRoot.of (polyAlgHomDef_3 R) RatFunc.X := by
    apply (auxDef_9137 hc' h' : AdjoinRoot (polyAlgHomDef_3 R) →+* RatFunc K).injective
    simp only [RingHom.coe_coe, map_mul, map_pow, AlgHom.commutes, he, aux_eq_lem_7423, alg_hom_eq_lem_287]
  have h2 := congrArg (auxDef_9137 hc h) h1
  rw [map_mul, map_pow, AlgHom.commutes, aux_eq_lem_7423, alg_hom_eq_lem_287] at h2
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have aux_sym_1661 : algebraMap K (RatFunc K) c' ≠ 0 := by simpa using hc'
  have hw : (auxDef_9137 hc h e / RatFunc.X) ^ 3 = algebraMap K (RatFunc K) (c / c') := by
    rw [div_pow, map_div₀, div_eq_div_iff (pow_ne_zero 3 hX) aux_sym_1661, mul_comm, h2]
  obtain ⟨r, hr⟩ := alg_hom_eq_lem_153 hw
  have h3 : algebraMap K (RatFunc K) (r ^ 3) = algebraMap K (RatFunc K) (c / c') := by
    rw [map_pow, ← hr, hw]
  have h4 := (algebraMap K (RatFunc K)).injective h3
  refine ⟨r, ?_⟩
  rw [h4]
  field_simp

end AuxNs4027

theorem aux_sym_7750 : AuxNs4027 := fun _ _ _ _ _ hm hi hd hc hc' h h' =>
  AuxNs4027.aux_lem_7838 hm hi hd hc hc' h h'

end aux_sym_5167.AuxNs288.AuxNs2543
