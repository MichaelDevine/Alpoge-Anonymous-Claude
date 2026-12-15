module
public import Proofs.ArtinGalois.VAbsLe1042

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace ArtinGaloisNs1868.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_iff_lem_392 {D : CoreArithmeticNs1746 k F} {f : F} : f ∈ matrixDef_200 D ↔ ∀ P, P.1 f ≤ WithZero.exp (D P) := Iff.rfl

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_iff_lem_798 {D : CoreArithmeticNs1746 k F} {f : F} (hf : f ≠ 0) : f ∈ matrixDef_200 D ↔ ∀ P, -D P ≤ P.nat_deg_exists_lem f := forall_congr' fun P => by
  change P.1 f ≤ _ ↔ _
  rw [CoreArithmeticNs226.nat_deg_exists_lem, neg_le_neg_iff, WithZero.log_le_iff_le_exp ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_le_lem_3462 {D E : CoreArithmeticNs1746 k F} (h : D ≤ E) : matrixDef_200 D ≤ matrixDef_200 E := fun _ hf P => (hf P).trans (WithZero.exp_le_exp.2 (h P))

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_mem_lem_690 {D E : CoreArithmeticNs1746 k F} {f g : F} (hf : f ∈ matrixDef_200 D) (hg : g ∈ matrixDef_200 E) :
    f * g ∈ matrixDef_200 (D + E) := fun v => by
  change v.1 (f * g) ≤ _
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add]
  exact mul_le_mul' (hf v) (hg v)

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem CoreArithmeticNs226.sum_eq_zero_lem_206 (P : CoreArithmeticNs226 k F) {f : F} (hf : f ≠ 0) : P.1 f = WithZero.exp (-P.nat_deg_exists_lem f) := by
  rw [CoreArithmeticNs226.nat_deg_exists_lem, neg_neg, WithZero.exp_log ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem CoreArithmeticNs226.artin_galois_ne_zero_lem_4 (P : CoreArithmeticNs226 k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.nat_deg_exists_lem (f * g) = P.nat_deg_exists_lem f + P.nat_deg_exists_lem g := by
  rw [CoreArithmeticNs226.nat_deg_exists_lem, map_mul, WithZero.log_mul ((map_ne_zero _).2 hf) ((map_ne_zero _).2 hg), neg_add]
  rfl

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem CoreArithmeticNs226.artin_galois_eq_zero_lem_668 (P : CoreArithmeticNs226 k F) (f : F) (n : ℤ) : P.nat_deg_exists_lem (f ^ n) = n * P.nat_deg_exists_lem f := by
  rw [CoreArithmeticNs226.nat_deg_exists_lem, map_zpow₀, WithZero.log_zpow, CoreArithmeticNs226.nat_deg_exists_lem, smul_eq_mul, mul_neg]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem CoreArithmeticNs226.artin_galois_ne_zero_lem_566 (P : CoreArithmeticNs226 k F) (a : k) : P.nat_deg_exists_lem (algebraMap k F a) = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp [CoreArithmeticNs226.nat_deg_exists_lem]
  · simp [CoreArithmeticNs226.nat_deg_exists_lem, P.2.2 a h]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem CoreArithmeticNs226.val_eq_zero_lem_16 (P : CoreArithmeticNs226 k F) (f : F) : 0 ≤ P.nat_deg_exists_lem f ↔ P.1 f ≤ 1 := by
  rcases eq_or_ne f 0 with rfl | h
  · simp [CoreArithmeticNs226.nat_deg_exists_lem]
  · rw [P.sum_eq_zero_lem_206 h, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem CoreArithmeticNs226.val_lt_lem_2 (P : CoreArithmeticNs226 k F) {f : F} (hf : f ≠ 0) : 0 < P.nat_deg_exists_lem f ↔ P.1 f < 1 := by
  rw [P.sum_eq_zero_lem_206 hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem CoreArithmeticNs226.artin_galois_ne_zero_lem_570 (P : CoreArithmeticNs226 k F) : P.1 P.u = WithZero.exp (-1) ∧ P.nat_deg_exists_lem P.u = 1 ∧ P.u ≠ 0 := ⟨artin_galois_ne_zero_lem_522 P, by rw [CoreArithmeticNs226.nat_deg_exists_lem, artin_galois_ne_zero_lem_522, WithZero.log_exp, neg_neg], artin_galois_ne_zero_lem_454 P⟩

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem CoreArithmeticNs226.artin_galois_iff_lem_710 {P Q : CoreArithmeticNs226 k F} (h : ∀ f, P.1 f ≤ 1 → Q.1 f ≤ 1) : P = Q := artin_galois_ne_zero_lem_516 h

omit [CoreArithmeticNs2252 k F] in
theorem artin_galois_iff_lem_116 {f : F} : Transcendental k f ↔ f ∉ Set.range (algebraMap k F) := ⟨fun h ⟨a, e⟩ => h (e ▸ isAlgebraic_algebraMap a), fun h => deg_le_lem_8 fun a e => h ⟨a, e⟩⟩

omit [IsAlgClosed k] in
theorem separable_exists_lem_6 {t : F} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ F := artin_galois_eq_lem_5360 ht

theorem card_dvd_lem : ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F := separable_prop_lem_2

theorem separable_ne_zero_lem (P : CoreArithmeticNs226 k F) {t : F} (ht : P.nat_deg_exists_lem t = 1) : Algebra.IsSeparable k⟮t⟯ F := by
  have t0 : t ≠ 0 := fun e => by simp [e, CoreArithmeticNs226.nat_deg_exists_lem] at ht
  refine separable_prop_lem_36 (artin_galois_eq_lem_4078 P t0 ((P.val_lt_lem_2 t0).1 (by omega)).ne) fun p hp x e => hp ?_
  rw [← e, ← zpow_natCast, CoreArithmeticNs226.artin_galois_eq_zero_lem_668] at ht
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) ht

theorem CoreArithmeticNs226.schemes_curves_le_lem_178 (P : CoreArithmeticNs226 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap k F (P.ev f)) < 1 := by
  rw [CoreArithmeticNs226.ev, dif_pos (artin_galois_lt_lem_138 P hf)]
  exact (artin_galois_lt_lem_138 P hf).choose_spec

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem CoreArithmeticNs226.mvpoly_poly_eq_lem_994 (P : CoreArithmeticNs226 k F) {f : F} {a : k} (ha : P.1 (f - algebraMap k F a) < 1) :
    P.ev f = a := by
  rw [CoreArithmeticNs226.ev, dif_pos ⟨a, ha⟩]
  exact artin_galois_eq_lem_8752 P (Exists.choose_spec (p := fun a : k => P.1 (f - algebraMap k F a) < 1) ⟨a, ha⟩) ha

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem CoreArithmeticNs226.artin_galois_iff_lem_592 (P : CoreArithmeticNs226 k F) {f : F} (hf : 1 < P.1 f) : P.ev f = 0 := dif_neg fun ⟨_, h⟩ => hf.not_ge (artin_galois_le_lem_1170 P h)

theorem CoreArithmeticNs226.artin_galois_iff_lem_356 (P : CoreArithmeticNs226 k F) {f : F} (hf : P.1 f ≤ 1) : P.ev f = 0 ↔ P.1 f < 1 :=
  ⟨fun e => by simpa [e] using P.schemes_curves_le_lem_178 hf, fun e => P.mvpoly_poly_eq_lem_994 (by simpa using e)⟩

theorem CoreArithmeticNs226.matrix_linear_eq_lem_3936 (P : CoreArithmeticNs226 k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f + g) = P.ev f + P.ev g := P.mvpoly_poly_eq_lem_994 (by
  rw [map_add, add_sub_add_comm]
  exact P.1.map_add_lt (CoreArithmeticNs226.schemes_curves_le_lem_178 P hf) (CoreArithmeticNs226.schemes_curves_le_lem_178 P hg))

theorem CoreArithmeticNs226.matrix_linear_prop_lem_644 (P : CoreArithmeticNs226 k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f * g) = P.ev f * P.ev g := P.mvpoly_poly_eq_lem_994 (by
  rw [map_mul, show f * g - _ = (f - algebraMap k F (P.ev f)) * g +
    algebraMap k F (P.ev f) * (g - algebraMap k F (P.ev g)) by ring]
  refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_right' hg).trans_lt (CoreArithmeticNs226.schemes_curves_le_lem_178 P hf)
  · exact (mul_le_of_le_one_left' (abs_le_lem_1042 P _)).trans_lt (CoreArithmeticNs226.schemes_curves_le_lem_178 P hg))

theorem CoreArithmeticNs226.mvpoly_poly_submodule_exists_lem_20 (P : CoreArithmeticNs226 k F) : ∃ φ : P.1.valuationSubring →+* k, ∀ f, φ f = P.ev f :=
  ⟨{ toFun f := P.ev f
     map_one' := P.mvpoly_poly_eq_lem_994 (by simp)
     map_zero' := P.mvpoly_poly_eq_lem_994 (by simp)
     map_mul' f g := P.matrix_linear_prop_lem_644 f.2 g.2
     map_add' f g := P.matrix_linear_eq_lem_3936 f.2 g.2 }, fun _ => rfl⟩

theorem CoreArithmeticNs226.artin_galois_mem_of_mvpoly_poly_lem_72 (P : CoreArithmeticNs226 k F) {σ : Type} (f : σ → F) (hf : ∀ i, P.1 (f i) ≤ 1)
    (G : MvPolynomial σ k) : P.1 (MvPolynomial.aeval f G) ≤ 1 ∧
      P.ev (MvPolynomial.aeval f G) = MvPolynomial.eval (fun i => P.ev (f i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    exact ⟨abs_le_lem_1042 P a, P.mvpoly_poly_eq_lem_994 (by simp)⟩
  | add p q hp hq =>
    rw [map_add (MvPolynomial.aeval f), map_add (MvPolynomial.eval _)]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [CoreArithmeticNs226.matrix_linear_eq_lem_3936 P hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul (MvPolynomial.eval _), MvPolynomial.aeval_X, MvPolynomial.eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' hp.1 (hf i)), by
      rw [CoreArithmeticNs226.matrix_linear_prop_lem_644 P hp.1 (hf i), hp.2]⟩

theorem coeff_exists_of_nat_deg_lem_2 (O : ValuationSubring F) (hO : O ≠ ⊤) (hk : ∀ a : k, algebraMap k F a ∈ O) :
    ∃ P : CoreArithmeticNs226 k F, ∀ f, f ∈ O ↔ P.1 f ≤ 1 := by
  obtain ⟨t, ht, _⟩ := card_dvd_lem (k := k) (F := F)
  have := artin_galois_eq_lem_5360 ht
  suffices ∃ P : CoreArithmeticNs226 k F, P.1.valuationSubring = O from this.imp fun P e f => by rw [← e]; rfl
  rcases O.mem_or_inv_mem t with h | h
  · exact val_eq_of_separable_lem ht O hO hk h
  · have e : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
      (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
      (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k t⁻¹)))
    have ht' : Transcendental k t⁻¹ := fun c => ht (IsAlgebraic.inv_iff.1 c)
    have := artin_galois_eq_lem_5360 ht'
    have : Algebra.IsSeparable k⟮t⁻¹⟯ F := by rwa [e]
    exact val_eq_of_separable_lem ht' O hO hk h

theorem artin_galois_le_of_ideal_lem_6 (A : Subalgebra k F) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : CoreArithmeticNs226 k F, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : F) < 1 := by
  obtain ⟨O, h2, h3⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring) I h1
  have h4 : ∀ f ∈ I, (f : F) ≠ 0 → (f : F)⁻¹ ∉ O := fun f hf h =>
    (O.mem_nonunits_iff_or.1 (h3 ⟨f, hf, rfl⟩)).resolve_left h
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨P, hP⟩ := coeff_exists_of_nat_deg_lem_2 (k := k) O (fun e => h4 x hx (fun c => x0 (Subtype.ext c))
    (e ▸ trivial)) fun a => h2 (A.algebraMap_mem a)
  refine ⟨P, fun f hf => (hP f).1 (h2 hf), fun f hf => ?_⟩
  rcases eq_or_ne (f : F) 0 with e | e
  · simp [e]
  · have := h4 f hf e
    rwa [hP, not_le, map_inv₀, one_lt_inv₀ (zero_lt_iff.2 ((map_ne_zero _).2 e))] at this

theorem prime_spectrum_ideal_prop_lem {t : F} (ht : Transcendental k t) (a : k) :
    ∃ P : CoreArithmeticNs226 k F, P.1 (t - algebraMap k F a) < 1 := by
  have h0 : t - algebraMap k F a ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  let x : Algebra.adjoin k {t} := ⟨t - algebraMap k F a,
    sub_mem (Algebra.self_mem_adjoin_singleton k t) (Subalgebra.algebraMap_mem _ a)⟩
  obtain ⟨P, -, h⟩ := artin_galois_le_of_ideal_lem_6 (Algebra.adjoin k {t}) (Ideal.span {x})
    (fun e => h0 (congrArg Subtype.val (Ideal.span_singleton_eq_bot.1 e))) fun e => by
      obtain ⟨⟨y, hy⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨q, rfl⟩ := hy
      have : (Polynomial.X - Polynomial.C a) * q = 1 := transcendental_iff_injective.1 ht (by
        simpa using congrArg Subtype.val e)
      simpa using congrArg (Polynomial.eval a) this
  exact ⟨P, h x (Ideal.mem_span_singleton_self x)⟩

instance h_step_hyp_31634 : Infinite (CoreArithmeticNs226 k F) := by
  obtain ⟨t, ht, -⟩ := CoreArithmeticNs2252.ex (k := k) (F := F)
  choose P hP using prime_spectrum_ideal_prop_lem ht
  exact Infinite.of_injective P fun a b e => artin_galois_eq_lem_8752 (P b) (e ▸ hP a) (hP b)

theorem lead (D : CoreArithmeticNs1746 k F) (P : CoreArithmeticNs226 k F) : ∃ l : matrixDef_200 D →ₗ[k] k,
    (∀ f : matrixDef_200 D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : matrixDef_200 D, l f = 0 ↔ (f : F) ∈ matrixDef_200 (D - IsConvexMeasureExistsPred2 P) := by
  classical
  have e : ∀ f, P.1 (f * P.u ^ D P) = P.1 f / WithZero.exp (D P) := fun f => by
    rw [map_mul, map_zpow₀, artin_galois_ne_zero_lem_522 P, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      WithZero.exp_neg, div_eq_mul_inv]
  have IsCoreArithmeticLePred110 : ∀ f : matrixDef_200 D, P.1 (f * P.u ^ D P) ≤ 1 := fun f => by
    rw [e, div_le_one₀ WithZero.exp_pos]
    exact artin_galois_iff_lem_392.1 f.2 P
  refine ⟨⟨⟨fun f => P.ev (f * P.u ^ D P), fun f g => by
    rw [Submodule.coe_add, add_mul, CoreArithmeticNs226.matrix_linear_eq_lem_3936 P (IsCoreArithmeticLePred110 f) (IsCoreArithmeticLePred110 g)]⟩, fun a f => by
      dsimp only
      rw [Submodule.coe_smul, Algebra.smul_def, mul_assoc, CoreArithmeticNs226.matrix_linear_prop_lem_644 P (abs_le_lem_1042 P a) (IsCoreArithmeticLePred110 f),
        P.mvpoly_poly_eq_lem_994 (a := a) (by simp)]
      rfl⟩, fun _ => rfl, fun f => ?_⟩
  refine (CoreArithmeticNs226.artin_galois_iff_lem_356 P (IsCoreArithmeticLePred110 f)).trans ?_
  rw [e, div_lt_one₀ WithZero.exp_pos, artin_galois_iff_lem_392]
  refine ⟨fun c v => ?_, fun c => (c P).trans_lt (WithZero.exp_lt_exp.2 (by simp))⟩
  rcases eq_or_ne v P with rfl | core_arithmetic_eq_lem_15176
  · rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    simpa using c
  · simpa [Finsupp.single_eq_of_ne core_arithmetic_eq_lem_15176] using artin_galois_iff_lem_392.1 f.2 v

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem approx (S : Finset (CoreArithmeticNs226 k F)) (a : CoreArithmeticNs226 k F → F) (n : CoreArithmeticNs226 k F → ℤ) :
    ∃ f : F, ∀ P ∈ S, P.1 (f - a P) = WithZero.exp (n P) := artin_galois_mem_lem_502 S a n

theorem artin_galois_prop_lem_2654 (A : Subalgebra k F) {f : F}
    (h : ∀ P : CoreArithmeticNs226 k F, (∀ a ∈ A, P.1 a ≤ 1) → P.1 f ≤ 1) (hA : ∃ t ∈ A, Transcendental k t) :
    IsIntegral A f := by
  have h1 : f ∈ (integralClosure (Subring.closure (A : Set F)) F).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨O, hO⟩
    rcases eq_or_ne O ⊤ with rfl | c
    · trivial
    obtain ⟨P, hP⟩ := coeff_exists_of_nat_deg_lem_2 (k := k) O c fun a => hO (A.algebraMap_mem a)
    exact (hP f).2 (h P fun a ha => (hP a).1 (hO ha))
  rw [show Subring.closure (A : Set F) = A.toSubring from Subring.closure_eq A.toSubring] at h1
  exact h1

end ArtinGaloisNs1868.V

end
