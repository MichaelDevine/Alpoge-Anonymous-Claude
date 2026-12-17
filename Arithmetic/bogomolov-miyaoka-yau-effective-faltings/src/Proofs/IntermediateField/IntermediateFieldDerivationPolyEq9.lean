module
public import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule9

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

theorem aux_eq_lem_14274 {x : F} (hx : auxDef_12956 k x) : aux_sym_1376 k x x = 1 := by
  have := hx.2
  have h : ∃ d : Derivation k F F, d x = 1 := derivation_eq_lem_39 hx.1
  unfold aux_sym_1376
  split_ifs
  exact h.choose_spec


theorem eq_of_derivation_lem_793 {x : F} (hx : auxDef_12956 k x) (d : Derivation k F F) :
    d = d x • aux_sym_1376 k x :=
  sub_eq_zero.1 (eq_zero_of_derivation_lem_18 hx.2 _ (by simp [aux_eq_lem_14274 hx]))


theorem aux_eq_lem_9095 {x t : F} (hx : auxDef_12956 k x) (ht : auxDef_12956 k t) (f : F) :
    aux_sym_1376 k x f = aux_sym_1376 k x t * aux_sym_1376 k t f := by
  simpa using
    congrArg (fun d : Derivation k F F => d f) (eq_of_derivation_lem_793 ht (aux_sym_1376 k x))


omit [IsAlgClosed k] [aux_sym_6047 k F] in
private theorem aux_mem_lem_2172 {p : ℕ} [ExpChar F p] (y : F) :
    y ^ p ∈ (frobenius F p).fieldRange :=
  ⟨y, rfl⟩

private theorem of_prime_lem_33 {p : ℕ} [hp : Fact p.Prime] [CharP k p] {t : F}
    (ht : Transcendental k t) (h : ∀ y : F, y ^ p ≠ t) : Algebra.IsSeparable k⟮t⟯ F := by
  open Polynomial in
  have := aux_lem_9664 ht
  have : ExpChar k p := .prime hp.out
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  have : ExpChar F p := .prime hp.out
  obtain ⟨s, -, _⟩ := aux_lem_1681 (k := k) (F := F)
  let E : Subfield F := (frobenius F p).fieldRange
  have mem : ∀ y : F, y ^ p ∈ E := aux_mem_lem_2172
  have root : ∀ y : F, aeval y (X ^ p - C (⟨_, mem y⟩ : E)) = 0 := fun y => by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have int : ∀ y : F, IsIntegral E y := fun y => ⟨_, monic_X_pow_sub_C _ hp.out.ne_zero, root y⟩
  have h_step_27328 : E⟮s⟯ = ⊤ := eq_top_iff.2 fun y _ => by
    have base : ∀ z : k⟮s⟯, (z : F) ∈ E⟮s⟯ := fun z =>
      (adjoin_simple_le_iff (K := E⟮s⟯.toSubfield.toIntermediateField (K := k) fun a => by
        obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.out.pos
        rw [map_pow]
        exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩)).2 (mem_adjoin_simple_self E s) z.2
    have hy : y ∈ adjoin k⟮s⟯ Set.univ := subset_adjoin _ _ trivial
    rw [adjoin_eq_adjoin_pow_expChar_of_isSeparable' k⟮s⟯ F Set.univ p] at hy
    refine (adjoin_le_iff (T := E⟮s⟯.toSubfield.toIntermediateField base)).2 ?_ hy
    rintro _ ⟨z, -, rfl⟩
    exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩
  have : FiniteDimensional E (⊤ : IntermediateField E F) :=
    h_step_27328 ▸ adjoin.finiteDimensional (int s)
  have aux_sym_4779 : Irreducible (X ^ p - C (⟨_, mem t⟩ : E)) :=
    X_pow_sub_C_irreducible_of_prime hp.out fun b e => by
      obtain ⟨y, hy⟩ := b.2
      refine h y ((frobenius F p).injective ?_)
      rw [← frobenius_def, hy]
      exact congrArg Subtype.val e
  have h_step_4111 : (minpoly E t).natDegree = p := by
    rw [← minpoly.eq_of_irreducible_of_monic aux_sym_4779 (root t) (monic_X_pow_sub_C _ hp.out.ne_zero),
      natDegree_X_pow_sub_C]
  have h_step_55825 : (minpoly E s).natDegree ≤ p := (natDegree_le_natDegree (minpoly.min E s
    (monic_X_pow_sub_C _ hp.out.ne_zero) (root s))).trans natDegree_X_pow_sub_C.le
  have aux_sym_1867 : E⟮t⟯ = ⊤ := eq_of_le_of_finrank_le le_top (by
    rwa [← h_step_27328, adjoin.finrank (int s), adjoin.finrank (int t), h_step_4111])
  have gen : ∀ M : Subfield F, (∀ y, y ^ p ∈ M) → t ∈ M → ∀ y, y ∈ M := fun M hM h_step_14942 y =>
    (adjoin_simple_le_iff (K := M.toIntermediateField (K := E) fun ⟨_, z, e⟩ => e ▸ hM z)).2 h_step_14942
      (aux_sym_1867.ge trivial)
  let K := separableClosure k⟮t⟯ F
  have all : ∀ n, (∀ y : F, y ^ p ^ n ∈ K) → ∀ y, y ∈ K := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine fun hn => ih (gen (K.toSubfield.comap (iterateFrobenius F p n)) (fun y => ?_) ?_)
      · change (y ^ p) ^ p ^ n ∈ K
        rw [← pow_mul, ← pow_succ']
        exact hn y
      · exact pow_mem (K.algebraMap_mem (AdjoinSimple.gen k t)) _
  have : ExpChar K p := expChar_of_injective_ringHom ((algebraMap k⟮t⟯ K).comp
    (algebraMap k k⟮t⟯)).injective p
  refine (separableClosure.eq_top_iff _ _).1 (eq_top_iff.2 fun y _ =>
    all (IsPurelyInseparable.exponent K F) (fun z => ?_) y)
  obtain ⟨w, hw⟩ := IsPurelyInseparable.exponent_def' K p z
  exact hw ▸ w.2

theorem aux_iff_lem_1412 {x t : F} (hx : auxDef_12956 k x) :
    auxDef_12956 k t ↔ aux_sym_1376 k x t ≠ 0 := by
  refine ⟨fun ht e => ?_, fun h => ?_⟩
  · have := aux_eq_lem_9095 hx ht x
    rw [aux_eq_lem_14274 hx, e, zero_mul] at this
    exact one_ne_zero this
  have tr : Transcendental k t := alg_hom_iff_lem_7.2 fun ⟨a, e⟩ => h (e ▸ (aux_sym_1376 k x).map_algebraMap a)
  refine ⟨tr, ?_⟩
  have := aux_lem_9664 tr
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' k
  · infer_instance
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  refine of_prime_lem_33 tr fun y e => h ?_
  rw [← e, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]


theorem aux_lem_28459 (P : aux_sym_360 k F) : auxDef_12956 k P.u :=
  ⟨aux_lem_5289 P P.exp_ne_zero_lem_2.2.1, aux_lem_27349 P P.exp_ne_zero_lem_2.2.1⟩


theorem aux_exists_lem_353 : ∃ x : F, auxDef_12956 k x :=
  aux_lem_1681

end AuxNs4718
