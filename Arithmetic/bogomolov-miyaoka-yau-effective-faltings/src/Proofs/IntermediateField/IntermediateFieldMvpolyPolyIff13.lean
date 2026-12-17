module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe7

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace aux_sym_6463.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem exp_iff_lem_10 {D : aux_sym_4569 k F} {f : F} : f ∈ aux_sym_2217 D ↔ ∀ P, P.1 f ≤ WithZero.exp (D P) := Iff.rfl

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_iff_lem_1910 {D : aux_sym_4569 k F} {f : F} (hf : f ≠ 0) : f ∈ aux_sym_2217 D ↔ ∀ P, -D P ≤ P.aux_sym_61 f := forall_congr' fun P => by
  change P.1 f ≤ _ ↔ _
  rw [aux_sym_360.aux_sym_61, neg_le_neg_iff, WithZero.log_le_iff_le_exp ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_le_lem_9854 {D E : aux_sym_4569 k F} (h : D ≤ E) : aux_sym_2217 D ≤ aux_sym_2217 E := fun _ hf P => (hf P).trans (WithZero.exp_le_exp.2 (h P))

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_mem_lem_1376 {D E : aux_sym_4569 k F} {f g : F} (hf : f ∈ aux_sym_2217 D) (hg : g ∈ aux_sym_2217 E) :
    f * g ∈ aux_sym_2217 (D + E) := fun v => by
  change v.1 (f * g) ≤ _
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add]
  exact mul_le_mul' (hf v) (hg v)

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_sym_360.aux_eq_lem_12141 (P : aux_sym_360 k F) {f : F} (hf : f ≠ 0) : P.1 f = WithZero.exp (-P.aux_sym_61 f) := by
  rw [aux_sym_360.aux_sym_61, neg_neg, WithZero.exp_log ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_sym_360.aux_lem_136 (P : aux_sym_360 k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.aux_sym_61 (f * g) = P.aux_sym_61 f + P.aux_sym_61 g := by
  rw [aux_sym_360.aux_sym_61, map_mul, WithZero.log_mul ((map_ne_zero _).2 hf) ((map_ne_zero _).2 hg), neg_add]
  rfl

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_sym_360.aux_eq_lem_11419 (P : aux_sym_360 k F) (f : F) (n : ℤ) : P.aux_sym_61 (f ^ n) = n * P.aux_sym_61 f := by
  rw [aux_sym_360.aux_sym_61, map_zpow₀, WithZero.log_zpow, aux_sym_360.aux_sym_61, smul_eq_mul, mul_neg]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_sym_360.alg_hom_eq_zero_lem_20 (P : aux_sym_360 k F) (a : k) : P.aux_sym_61 (algebraMap k F a) = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp [aux_sym_360.aux_sym_61]
  · simp [aux_sym_360.aux_sym_61, P.2.2 a h]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_sym_360.aux_lem_29087 (P : aux_sym_360 k F) (f : F) : 0 ≤ P.aux_sym_61 f ↔ P.1 f ≤ 1 := by
  rcases eq_or_ne f 0 with rfl | h
  · simp [aux_sym_360.aux_sym_61]
  · rw [P.aux_eq_lem_12141 h, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_sym_360.aux_lem_281 (P : aux_sym_360 k F) {f : F} (hf : f ≠ 0) : 0 < P.aux_sym_61 f ↔ P.1 f < 1 := by
  rw [P.aux_eq_lem_12141 hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_sym_360.exp_ne_zero_lem_2 (P : aux_sym_360 k F) : P.1 P.u = WithZero.exp (-1) ∧ P.aux_sym_61 P.u = 1 ∧ P.u ≠ 0 := ⟨exp_eq_lem_65 P, by rw [aux_sym_360.aux_sym_61, exp_eq_lem_65, WithZero.log_exp, neg_neg], aux_ne_zero_lem_611 P⟩

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_sym_360.aux_eq_lem_13716 {P Q : aux_sym_360 k F} (h : ∀ f, P.1 f ≤ 1 → Q.1 f ≤ 1) : P = Q := aux_eq_lem_9699 h

omit [aux_sym_6047 k F] in
theorem alg_hom_iff_lem_7 {f : F} : Transcendental k f ↔ f ∉ Set.range (algebraMap k F) := ⟨fun h ⟨a, e⟩ => h (e ▸ isAlgebraic_algebraMap a), fun h => of_alg_hom_lem_20 fun a e => h ⟨a, e⟩⟩

omit [IsAlgClosed k] in
theorem aux_lem_9664 {t : F} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ F := aux_lem_17199 ht

theorem aux_lem_1681 : ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F := aux_exists_lem_40

theorem aux_lem_27349 (P : aux_sym_360 k F) {t : F} (ht : P.aux_sym_61 t = 1) : Algebra.IsSeparable k⟮t⟯ F := by
  have t0 : t ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at ht
  refine aux_lem_31462 (aux_lem_13161 P t0 ((P.aux_lem_281 t0).1 (by omega)).ne) fun p hp x e => hp ?_
  rw [← e, ← zpow_natCast, aux_sym_360.aux_eq_lem_11419] at ht
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) ht

theorem aux_sym_360.aux_lem_12156 (P : aux_sym_360 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap k F (P.ev f)) < 1 := by
  rw [aux_sym_360.ev, dif_pos (alg_hom_lt_lem_2 P hf)]
  exact (alg_hom_lt_lem_2 P hf).choose_spec

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_sym_360.aux_sym_4299 (P : aux_sym_360 k F) {f : F} {a : k} (ha : P.1 (f - algebraMap k F a) < 1) :
    P.ev f = a := by
  rw [aux_sym_360.ev, dif_pos ⟨a, ha⟩]
  exact eq_of_alg_hom_lem_251 P (Exists.choose_spec (p := fun a : k => P.1 (f - algebraMap k F a) < 1) ⟨a, ha⟩) ha

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_sym_360.aux_eq_zero_lem_1553 (P : aux_sym_360 k F) {f : F} (hf : 1 < P.1 f) : P.ev f = 0 := dif_neg fun ⟨_, h⟩ => hf.not_ge (le_of_alg_hom_lem_39 P h)

theorem aux_sym_360.aux_iff_lem_914 (P : aux_sym_360 k F) {f : F} (hf : P.1 f ≤ 1) : P.ev f = 0 ↔ P.1 f < 1 :=
  ⟨fun e => by simpa [e] using P.aux_lem_12156 hf, fun e => P.aux_sym_4299 (by simpa using e)⟩

theorem aux_sym_360.aux_sym_3258 (P : aux_sym_360 k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f + g) = P.ev f + P.ev g := P.aux_sym_4299 (by
  rw [map_add, add_sub_add_comm]
  exact P.1.map_add_lt (aux_sym_360.aux_lem_12156 P hf) (aux_sym_360.aux_lem_12156 P hg))

theorem aux_sym_360.aux_sym_3137 (P : aux_sym_360 k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f * g) = P.ev f * P.ev g := P.aux_sym_4299 (by
  rw [map_mul, show f * g - _ = (f - algebraMap k F (P.ev f)) * g +
    algebraMap k F (P.ev f) * (g - algebraMap k F (P.ev g)) by ring]
  refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_right' hg).trans_lt (aux_sym_360.aux_lem_12156 P hf)
  · exact (mul_le_of_le_one_left' (alg_hom_le_lem_19 P _)).trans_lt (aux_sym_360.aux_lem_12156 P hg))

theorem aux_sym_360.aux_eq_lem_7928 (P : aux_sym_360 k F) : ∃ φ : P.1.valuationSubring →+* k, ∀ f, φ f = P.ev f :=
  ⟨{ toFun f := P.ev f
     map_one' := P.aux_sym_4299 (by simp)
     map_zero' := P.aux_sym_4299 (by simp)
     map_mul' f g := P.aux_sym_3137 f.2 g.2
     map_add' f g := P.aux_sym_3258 f.2 g.2 }, fun _ => rfl⟩

theorem aux_sym_360.aeval_lem_50 (P : aux_sym_360 k F) {σ : Type} (f : σ → F) (hf : ∀ i, P.1 (f i) ≤ 1)
    (G : MvPolynomial σ k) : P.1 (MvPolynomial.aeval f G) ≤ 1 ∧
      P.ev (MvPolynomial.aeval f G) = MvPolynomial.eval (fun i => P.ev (f i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    exact ⟨alg_hom_le_lem_19 P a, P.aux_sym_4299 (by simp)⟩
  | add p q hp hq =>
    rw [map_add (MvPolynomial.aeval f), map_add (MvPolynomial.eval _)]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [aux_sym_360.aux_sym_3258 P hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul (MvPolynomial.eval _), MvPolynomial.aeval_X, MvPolynomial.eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' hp.1 (hf i)), by
      rw [aux_sym_360.aux_sym_3137 P hp.1 (hf i), hp.2]⟩

theorem aux_lem_11728 (O : ValuationSubring F) (hO : O ≠ ⊤) (hk : ∀ a : k, algebraMap k F a ∈ O) :
    ∃ P : aux_sym_360 k F, ∀ f, f ∈ O ↔ P.1 f ≤ 1 := by
  obtain ⟨t, ht, _⟩ := aux_lem_1681 (k := k) (F := F)
  have := aux_lem_17199 ht
  suffices ∃ P : aux_sym_360 k F, P.1.valuationSubring = O from this.imp fun P e f => by rw [← e]; rfl
  rcases O.mem_or_inv_mem t with h | h
  · exact eq_of_alg_hom_lem_23 ht O hO hk h
  · have e : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
      (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
      (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k t⁻¹)))
    have ht' : Transcendental k t⁻¹ := fun c => ht (IsAlgebraic.inv_iff.1 c)
    have := aux_lem_17199 ht'
    have : Algebra.IsSeparable k⟮t⁻¹⟯ F := by rwa [e]
    exact eq_of_alg_hom_lem_23 ht' O hO hk h

theorem le_of_ideal_subalgebra_lem (A : Subalgebra k F) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : aux_sym_360 k F, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : F) < 1 := by
  obtain ⟨O, h2, h3⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring) I h1
  have h4 : ∀ f ∈ I, (f : F) ≠ 0 → (f : F)⁻¹ ∉ O := fun f hf h =>
    (O.mem_nonunits_iff_or.1 (h3 ⟨f, hf, rfl⟩)).resolve_left h
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨P, hP⟩ := aux_lem_11728 (k := k) O (fun e => h4 x hx (fun c => x0 (Subtype.ext c))
    (e ▸ trivial)) fun a => h2 (A.algebraMap_mem a)
  refine ⟨P, fun f hf => (hP f).1 (h2 hf), fun f hf => ?_⟩
  rcases eq_or_ne (f : F) 0 with e | e
  · simp [e]
  · have := h4 f hf e
    rwa [hP, not_le, map_inv₀, one_lt_inv₀ (zero_lt_iff.2 ((map_ne_zero _).2 e))] at this

theorem aux_lem_5192 {t : F} (ht : Transcendental k t) (a : k) :
    ∃ P : aux_sym_360 k F, P.1 (t - algebraMap k F a) < 1 := by
  have h0 : t - algebraMap k F a ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  let x : Algebra.adjoin k {t} := ⟨t - algebraMap k F a,
    sub_mem (Algebra.self_mem_adjoin_singleton k t) (Subalgebra.algebraMap_mem _ a)⟩
  obtain ⟨P, -, h⟩ := le_of_ideal_subalgebra_lem (Algebra.adjoin k {t}) (Ideal.span {x})
    (fun e => h0 (congrArg Subtype.val (Ideal.span_singleton_eq_bot.1 e))) fun e => by
      obtain ⟨⟨y, hy⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨q, rfl⟩ := hy
      have : (Polynomial.X - Polynomial.C a) * q = 1 := transcendental_iff_injective.1 ht (by
        simpa using congrArg Subtype.val e)
      simpa using congrArg (Polynomial.eval a) this
  exact ⟨P, h x (Ideal.mem_span_singleton_self x)⟩

instance h_step_27901 : Infinite (aux_sym_360 k F) := by
  obtain ⟨t, ht, -⟩ := aux_sym_6047.ex (k := k) (F := F)
  choose P hP using aux_lem_5192 ht
  exact Infinite.of_injective P fun a b e => eq_of_alg_hom_lem_251 (P b) (e ▸ hP a) (hP b)

theorem lead (D : aux_sym_4569 k F) (P : aux_sym_360 k F) : ∃ l : aux_sym_2217 D →ₗ[k] k,
    (∀ f : aux_sym_2217 D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : aux_sym_2217 D, l f = 0 ↔ (f : F) ∈ aux_sym_2217 (D - aux_sym_283 P) := by
  classical
  have e : ∀ f, P.1 (f * P.u ^ D P) = P.1 f / WithZero.exp (D P) := fun f => by
    rw [map_mul, map_zpow₀, exp_eq_lem_65 P, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      WithZero.exp_neg, div_eq_mul_inv]
  have aux_sym_2730 : ∀ f : aux_sym_2217 D, P.1 (f * P.u ^ D P) ≤ 1 := fun f => by
    rw [e, div_le_one₀ WithZero.exp_pos]
    exact exp_iff_lem_10.1 f.2 P
  refine ⟨⟨⟨fun f => P.ev (f * P.u ^ D P), fun f g => by
    rw [Submodule.coe_add, add_mul, aux_sym_360.aux_sym_3258 P (aux_sym_2730 f) (aux_sym_2730 g)]⟩, fun a f => by
      dsimp only
      rw [Submodule.coe_smul, Algebra.smul_def, mul_assoc, aux_sym_360.aux_sym_3137 P (alg_hom_le_lem_19 P a) (aux_sym_2730 f),
        P.aux_sym_4299 (a := a) (by simp)]
      rfl⟩, fun _ => rfl, fun f => ?_⟩
  refine (aux_sym_360.aux_iff_lem_914 P (aux_sym_2730 f)).trans ?_
  rw [e, div_lt_one₀ WithZero.exp_pos, exp_iff_lem_10]
  refine ⟨fun c v => ?_, fun c => (c P).trans_lt (WithZero.exp_lt_exp.2 (by simp))⟩
  rcases eq_or_ne v P with rfl | aux_sym_6589
  · rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    simpa using c
  · simpa [Finsupp.single_eq_of_ne aux_sym_6589] using exp_iff_lem_10.1 f.2 v

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem approx (S : Finset (aux_sym_360 k F)) (a : aux_sym_360 k F → F) (n : aux_sym_360 k F → ℤ) :
    ∃ f : F, ∀ P ∈ S, P.1 (f - a P) = WithZero.exp (n P) := exp_eq_of_finset_lem S a n

theorem of_subalgebra_lem_49 (A : Subalgebra k F) {f : F}
    (h : ∀ P : aux_sym_360 k F, (∀ a ∈ A, P.1 a ≤ 1) → P.1 f ≤ 1) (hA : ∃ t ∈ A, Transcendental k t) :
    IsIntegral A f := by
  have h1 : f ∈ (integralClosure (Subring.closure (A : Set F)) F).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨O, hO⟩
    rcases eq_or_ne O ⊤ with rfl | c
    · trivial
    obtain ⟨P, hP⟩ := aux_lem_11728 (k := k) O c fun a => hO (A.algebraMap_mem a)
    exact (hP f).2 (h P fun a ha => (hP a).1 (hO ha))
  rw [show Subring.closure (A : Set F) = A.toSubring from Subring.closure_eq A.toSubring] at h1
  exact h1

end aux_sym_6463.V

end
