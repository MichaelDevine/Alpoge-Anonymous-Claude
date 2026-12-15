module
public import Proofs.ArtinGalois.ArtinGaloisNs2170DerivCoeffExists

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

theorem artin_galois_eq_lem_9070 {x : F} (hx : IsDerivCoeffExistsPred2 k x) : matrixLinearDef_196 k x x = 1 := by
  have := hx.2
  have h : ∃ d : Derivation k F F, d x = 1 := polynomial_rings_eq_lem_6832 hx.1
  unfold matrixLinearDef_196
  split_ifs
  exact h.choose_spec


theorem artin_galois_eq_lem_10390 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (d : Derivation k F F) :
    d = d x • matrixLinearDef_196 k x :=
  sub_eq_zero.1 (artin_galois_eq_zero_of_separable_lem_2 hx.2 _ (by simp [artin_galois_eq_lem_9070 hx]))


theorem artin_galois_eq_lem_5720 {x t : F} (hx : IsDerivCoeffExistsPred2 k x) (ht : IsDerivCoeffExistsPred2 k t) (f : F) :
    matrixLinearDef_196 k x f = matrixLinearDef_196 k x t * matrixLinearDef_196 k t f := by
  simpa using
    congrArg (fun d : Derivation k F F => d f) (artin_galois_eq_lem_10390 ht (matrixLinearDef_196 k x))


omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
private theorem artin_galois_mem_lem_1108 {p : ℕ} [ExpChar F p] (y : F) :
    y ^ p ∈ (frobenius F p).fieldRange :=
  ⟨y, rfl⟩

private theorem separable_prop_of_prime_lem {p : ℕ} [hp : Fact p.Prime] [CharP k p] {t : F}
    (ht : Transcendental k t) (h : ∀ y : F, y ^ p ≠ t) : Algebra.IsSeparable k⟮t⟯ F := by
  open Polynomial in
  have := separable_exists_lem_6 ht
  have : ExpChar k p := .prime hp.out
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  have : ExpChar F p := .prime hp.out
  obtain ⟨s, -, _⟩ := card_dvd_lem (k := k) (F := F)
  let E : Subfield F := (frobenius F p).fieldRange
  have mem : ∀ y : F, y ^ p ∈ E := artin_galois_mem_lem_1108
  have root : ∀ y : F, aeval y (X ^ p - C (⟨_, mem y⟩ : E)) = 0 := fun y => by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have int : ∀ y : F, IsIntegral E y := fun y => ⟨_, monic_X_pow_sub_C _ hp.out.ne_zero, root y⟩
  have h_step_hyp_30966 : E⟮s⟯ = ⊤ := eq_top_iff.2 fun y _ => by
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
    h_step_hyp_30966 ▸ adjoin.finiteDimensional (int s)
  have complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : Irreducible (X ^ p - C (⟨_, mem t⟩ : E)) :=
    X_pow_sub_C_irreducible_of_prime hp.out fun b e => by
      obtain ⟨y, hy⟩ := b.2
      refine h y ((frobenius F p).injective ?_)
      rw [← frobenius_def, hy]
      exact congrArg Subtype.val e
  have h_nat_deg_eq_hyp_2 : (minpoly E t).natDegree = p := by
    rw [← minpoly.eq_of_irreducible_of_monic complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (root t) (monic_X_pow_sub_C _ hp.out.ne_zero),
      natDegree_X_pow_sub_C]
  have h_nat_deg_le_hyp_118 : (minpoly E s).natDegree ≤ p := (natDegree_le_natDegree (minpoly.min E s
    (monic_X_pow_sub_C _ hp.out.ne_zero) (root s))).trans natDegree_X_pow_sub_C.le
  have core_arithmetic_eq_lem_3956 : E⟮t⟯ = ⊤ := eq_of_le_of_finrank_le le_top (by
    rwa [← h_step_hyp_30966, adjoin.finrank (int s), adjoin.finrank (int t), h_nat_deg_eq_hyp_2])
  have gen : ∀ M : Subfield F, (∀ y, y ^ p ∈ M) → t ∈ M → ∀ y, y ∈ M := fun M hM h_le_hyp_4090 y =>
    (adjoin_simple_le_iff (K := M.toIntermediateField (K := E) fun ⟨_, z, e⟩ => e ▸ hM z)).2 h_le_hyp_4090
      (core_arithmetic_eq_lem_3956.ge trivial)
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

theorem artin_galois_iff_lem_552 {x t : F} (hx : IsDerivCoeffExistsPred2 k x) :
    IsDerivCoeffExistsPred2 k t ↔ matrixLinearDef_196 k x t ≠ 0 := by
  refine ⟨fun ht e => ?_, fun h => ?_⟩
  · have := artin_galois_eq_lem_5720 hx ht x
    rw [artin_galois_eq_lem_9070 hx, e, zero_mul] at this
    exact one_ne_zero this
  have tr : Transcendental k t := artin_galois_iff_lem_116.2 fun ⟨a, e⟩ => h (e ▸ (matrixLinearDef_196 k x).map_algebraMap a)
  refine ⟨tr, ?_⟩
  have := separable_exists_lem_6 tr
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' k
  · infer_instance
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  refine separable_prop_of_prime_lem tr fun y e => h ?_
  rw [← e, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]


theorem artin_galois_exists_lem_894 (P : CoreArithmeticNs226 k F) : IsDerivCoeffExistsPred2 k P.u :=
  ⟨artin_galois_exists_lem_162 P P.artin_galois_ne_zero_lem_570.2.1, separable_ne_zero_lem P P.artin_galois_ne_zero_lem_570.2.1⟩


theorem artin_galois_eq_lem_6456 : ∃ x : F, IsDerivCoeffExistsPred2 k x :=
  card_dvd_lem

end ArtinGaloisNs2170
