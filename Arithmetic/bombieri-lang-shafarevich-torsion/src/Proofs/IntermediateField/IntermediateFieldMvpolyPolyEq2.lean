import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMapDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.W
open MvPolynomial IntermediateField AuxNs aux_sym_10004.AuxNs3998
open aux_sym_10583 (aux_sym_138 aux_sym_79 aux_sym_407)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x : Fin 3 → Ω} {f : aux_sym_328 κ 2} {q : aux_sym_7951 Ω 2} {u : Ω} {φ : Ω →ₐ[κ] Ω}

theorem aux_lem_15158 {M : Type} [Field M] (j : M →+* Ω) (n : ℕ) (P : aux_sym_7951 M 2) :
    homogeneousComponent n (MvPolynomial.map j P) = MvPolynomial.map j (homogeneousComponent n P) :=
  MvPolynomial.ext _ _ fun α => by simp [coeff_homogeneousComponent, coeff_map, apply_ite j]
theorem aux_sym_7070 {s : Set Ω} {t : Ω} (ht : t ∉ aux_decl_224 κ s) {y : Fin 3 → Ω} (hy : ∀ i, y i ∈ s) (P : aux_sym_7951 (adjoin κ s) 2)
    (h : aeval (t • y) P = 0) (n : ℕ) : eval y (homogeneousComponent n (MvPolynomial.map (algebraMap _ Ω) P)) = 0 := by
  rw [aux_lem_15158]
  exact (map_eval (algebraMap (adjoin κ s) Ω) (fun i => ⟨y i, subset_adjoin _ _ (hy i)⟩) _).symm.trans
    ((congrArg _ (aux_decl_453 (mt aux_sym_6566.2 ht) (fun i => ⟨y i, subset_adjoin _ _ (hy i)⟩) P h n)).trans (map_zero _))
theorem AuxNs4042.aux_sym_294 (h : AuxNs4042 κ x) {t : Ω} (ht : t ∉ aux_decl_224 κ (Set.range x)) : AlgebraicIndependent κ (t • x) :=
  algebraicIndependent_iff.2 fun P e => P.sum_homogeneousComponent.symm.trans (Finset.sum_eq_zero fun n _ => by_contra fun c =>
    h _ (AuxNs781.mvpoly_eq_lem_164 (homogeneousComponent_isHomogeneous n P) c).1 (by
      have := aux_sym_7070 ht (fun i => ⟨i, rfl⟩) (MvPolynomial.map (algebraMap κ _) P) ((aeval_map_algebraMap _ _ _).trans e) n
      rwa [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq, aux_lem_15158, eval_map] at this))
variable [IsAlgClosed κ] [CharZero κ] [IsAlgClosed Ω]
theorem aux_exists_lem_220 (h : AuxStruct23 f x φ u) : ∃ q, aux_sym_1473 f x φ q u := by
  have aux_sym_6909 := AuxNs4042.aux_lem_22866 h.lift.ind
  obtain ⟨A, a1, a2⟩ : ∃ A : aux_sym_7951 κ⟮u⟯ 2, AuxNs781 A ∧ aeval x A = 0 := by
    by_contra! c
    have n := aux_sym_6909.aux_sym_82 0
    have up : ∀ a b : Ω, a ∈ aux_decl_224 κ {b, u} → a ∈ aux_decl_224 κ⟮u⟯ {b} := fun a b e => by
      rw [aux_sym_6566, Set.pair_comm, ← adjoin_simple_adjoin_simple] at e
      exact aux_sym_6566.2 e
    have m := aux_lem_26977 (aux_subset_lem_108 n) (aux_sym_6566.2 h.alg)
    by_cases k : x 1 / x 0 ∈ aux_decl_224 κ {u}
    · exact AuxNs4042.aux_subset_lem_11 c (x 2 / x 0) ((aux_subset_lem_108 n).trans (aux_lem_26977 (Set.pair_subset
        (up _ _ (aux_lem_26977 (Set.singleton_subset_iff.2 (aux_lem_17425 _ (.inr rfl))) k)) (aux_lem_17425 _ rfl))))
    · exact AuxNs4042.aux_subset_lem_11 c (x 1 / x 0) ((aux_subset_lem_108 n).trans (aux_lem_26977 (Set.pair_subset (aux_lem_17425 _ rfl) (up _ _ (aux_sym_105 (mt aux_lem_22276.1 h.aux_sym_6519) k
        (Set.insert_subset (aux_lem_17425 _ (.inr rfl)) (Set.pair_subset (aux_lem_17425 _ (.inl rfl)) m)))))))
  have aux_sym_5055 := (aux_lem_3786 (algebraMap _ Ω) a1).1
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_lem_9106 x _ aux_sym_5055.1 ((aeval_map_algebraMap Ω x A).trans a2)
  have aux_sym_8277 := aux_sym_5055.aux_sym_339 aux_sym_1492
  have one : aux_decl_138 q ⊆ aux_decl_224 κ {u} := (aux_sym_111 aux_sym_5055.1 fun σ _ k => (_root_.map_dvd (aux_decl_78 σ) aux_sym_1492).trans (dvd_of_eq (by
    rw [MvPolynomial.map_map]
    exact congrArg (MvPolynomial.map · A) (RingHom.ext fun a => k _ (aux_lem_12645 a.2))))).trans (aux_lem_26977 subset_rfl)
  have aux_sym_6313 := (aux_lem_3786 (φ : Ω →+* Ω) aux_sym_8277).1
  have ap : φ ∘ x = f.aux_sym_387 x := funext h.lift.app
  exact ⟨q, h.lift.ind, ap, bijective_of_alg_hom_lem h.lift, aux_sym_1323, aux_sym_8277, aux_sym_4257, one, fun c _ => aux_sym_6566.2 (h.lift.alg c),
    aux_lem_13051 aux_sym_1323 aux_sym_8277 ((aux_sym_10091 Ω f).mvpoly_eq_lem_14 aux_sym_6313).1 (aux_lem_10481 aux_sym_8277.1 one) ((aux_lem_10481 aux_sym_6313.1 (by
      rintro _ ⟨α, β, rfl⟩
      exact aux_sym_10330 φ q α β ▸ aux_lem_26977 (Set.singleton_subset_iff.2 (aux_sym_6566.2 h.keep)) (aux_lem_14677 φ (one ⟨α, β, rfl⟩)))).up f) aux_sym_4257
      ((aux_eq_lem_1156 f x _).trans (by rw [← ap, eval_eq_of_alg_hom_lem, show eval x q = 0 from aux_sym_4257, map_zero])) fun k => aux_sym_6909.aux_subset_lem_11 u (k.trans (aux_lem_26977 subset_rfl))⟩

omit [IsAlgClosed κ] in
theorem aux_iff_lem_1920 (w : aux_sym_1473 f x φ q u) (hu : u ∈ aux_decl_224 κ (aux_sym_138 x)) (aux_sym_8463 : Transcendental κ u) (y : Fin 3 → κ) :
    Base x u y ↔ eval (algebraMap κ Ω ∘ y) q = 0 := by
  have aux_sym_6909 := AuxNs4042.aux_lem_22866 w.ind
  refine ⟨fun h => by_contra fun n => ?_, fun h P e => ?_⟩
  · obtain ⟨O, aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := aux_sym_10583.D.aux_sym_2728 (k := κ) (fun o : Option (Fin 3) => o.elim u x)
      (P := aux_sym_407 κ fun o : Option (Fin 3) => o.elim u fun i => algebraMap κ Ω (y i)) (RingHom.ker_isPrime _) h
    have ev : ∀ (z : Option (Fin 3) → Ω) (p : Polynomial κ), aeval z (Polynomial.aeval (X none) p) = Polynomial.aeval (z none) p :=
      fun z p => by rw [← Polynomial.aeval_algHom_apply, aeval_X]
    have m1 : ∀ a ∈ κ⟮u⟯, a ∈ O := fun a ha => by
      obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff κ a).1 ha
      have i : Polynomial.aeval u r ∈ O := by
        rw [Polynomial.aeval_eq_sum_range]
        exact sum_mem fun i _ => Algebra.smul_def (r.coeff i) (u ^ i) ▸ mul_mem (aux_sym_9003 _) (pow_mem (aux_sym_6212 none) i)
      by_cases z : Polynomial.aeval u s = 0
      · rw [z, div_zero]; exact zero_mem _
      have := not_lt.1 (mt (aux_sym_2337 (Polynomial.aeval (X none) s)).2 fun c => z ((ev _ s).symm.trans c))
      rw [ev] at this
      exact div_eq_mul_inv (Polynomial.aeval u r) _ ▸ mul_mem i ((O.valuation_le_one_iff _).1 (by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ this))
    have aux_sym_1112 : ∀ a, IsAlgebraic κ⟮u⟯ a → a ∈ O := fun a ha =>
      (aux_sym_10583.D.aux_iff_lem_1041 κ⟮u⟯.toSubalgebra a).1 ha.isIntegral O m1
    obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 w.form.1
    have e : ∀ z, eval z q / q.coeff β = ∑ α ∈ q.support, q.coeff α / q.coeff β * ∏ i, z i ^ α i := fun z => by
      rw [eval_eq', Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => mul_div_right_comm _ _ _
    have a1 : IsAlgebraic κ⟮u⟯ (eval (algebraMap κ Ω ∘ y) q / q.coeff β) := by
      rw [e]
      exact (algebraicClosure κ⟮u⟯ Ω).sum_mem (fun α _ => mul_mem (aux_sym_6566.1 (w.one ⟨α, β, rfl⟩)).isIntegral (prod_mem fun i _ =>
        pow_mem (isIntegral_algebraMap (x := algebraMap κ κ⟮u⟯ (y i))) _)) |>.isAlgebraic
    have a2 : O.valuation (eval (algebraMap κ Ω ∘ y) q / q.coeff β - eval x q / q.coeff β) < 1 := by
      rw [e, e, ← Finset.sum_sub_distrib]
      refine O.valuation.map_sum_lt one_ne_zero fun α _ => ?_
      rw [← mul_sub, map_mul]
      refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (aux_sym_1112 _ (aux_sym_6566.1 (w.one ⟨α, β, rfl⟩))))).trans_lt ?_
      have k := (aux_sym_2337 (C (∏ i, y i ^ α i) - ∏ i, X (some i) ^ α i)).1 (by simp [aux_sym_407, RingHom.mem_ker])
      simp only [map_sub, map_prod, map_pow, aeval_C, aeval_X] at k
      exact k
    rw [w.on, zero_div, sub_zero] at a2
    have a3 := (O.valuation_le_one_iff _).2 (aux_sym_1112 _ a1.inv)
    rw [map_inv₀] at a3
    exact a2.not_ge ((inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (div_ne_zero n hβ)))).1 a3)
  obtain ⟨S, hS⟩ : ∃ S : ∀ (M : Type) [Field M] [Algebra κ M], M → aux_sym_7951 M 2, ∀ (M : Type) [Field M] [Algebra κ M] (a : M),
    S M a = aeval (fun o : Option (Fin 3) => o.elim (C a) X) P := ⟨_, fun _ _ _ _ => rfl⟩
  have s1 : ∀ (M : Type) [Field M] [Algebra κ M] (j : M →ₐ[κ] Ω) a, MvPolynomial.map (j : M →+* Ω) (S M a) = S Ω (j a) :=
    fun M _ _ j a => by
      rw [hS, hS]
      exact (comp_aeval_apply _ (mapAlgHom j) P).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  have s2 : ∀ z, eval z (S Ω u) = aeval (fun o : Option (Fin 3) => o.elim u z) P := fun z => by
    rw [hS]
    exact (comp_aeval_apply _ ((aeval z).restrictScalars κ) P).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  have aux_sym_7098 := s1 _ (adjoin κ (insert u (aux_sym_138 x))).val ⟨u, subset_adjoin _ _ (.inl rfl)⟩
  have n := aux_sym_6909.aux_sym_82 0
  have aux_sym_9858 := aux_sym_7070 (s := insert u (aux_sym_138 x)) (fun k => aux_lem_6202 w.ind (aux_lem_26977 (Set.insert_subset hu (aux_lem_17425 _)) k)) (y := (x 0)⁻¹ • x)
    (fun i => .inr ⟨i, 0, (div_eq_inv_mul _ _).symm⟩) (S _ ⟨u, subset_adjoin _ _ (.inl rfl)⟩) (by
      rw [smul_inv_smul₀ n, aeval_def, ← eval_map]; exact (congrArg _ aux_sym_7098).trans ((s2 x).trans e))
  refine (s2 _).symm.trans ?_
  rw [← (S Ω u).sum_homogeneousComponent, map_sum]
  refine Finset.sum_eq_zero fun m _ => by_contra fun c => c (aux_decl_63 (aux_lem_13051 (s := aux_decl_224 κ {u}) w.prime w.form (AuxNs781.mvpoly_eq_lem_164
    (homogeneousComponent_isHomogeneous m _) fun z => c (by rw [z, map_zero])).1 (aux_lem_10481 w.form.1 w.one)
    (fun σ k => ⟨1, one_ne_zero, by rw [← aux_lem_15158, s1, k u (aux_lem_17425 _ rfl), map_one, one_mul]⟩)
    ((aeval_eq_lem_68 w.form.2 _ _).trans (mul_eq_zero_of_right _ w.on)) ((congrArg (fun G => eval _ (homogeneousComponent m G)) aux_sym_7098).symm.trans (aux_sym_9858 m))
    fun k => (aux_sym_6909.smul (inv_ne_zero n)).aux_subset_lem_11 u (k.trans (aux_lem_26977 subset_rfl))) h)

theorem aux_lem_7506 : auxDef_765 := fun aux_sym_3549 _ _ _ _ _ _ _ _ _ _ _ _ _ _ h y e => (aux_exists_lem_220 h).elim fun _ w =>
  (aux_iff_lem_1920 w (aux_sym_6566.2 h.alg) h.aux_sym_6519 y).2 (w.aux_decl_16 aux_sym_3549 y ((aux_iff_lem_1920 w (aux_sym_6566.2 h.alg) h.aux_sym_6519 _).1 e))
theorem aux_lem_14857 : auxDef_9524 := fun aux_sym_3549 den _ _ _ _ _ _ _ _ _ _ d _ _ _ _ l h => (aux_exists_lem_220 h).elim fun _ w => w.aux_decl_413 aux_sym_3549 den d l

theorem aux_lem_18927 (aux_sym_3549 : algHomPrimeDef_11) (den : AuxNs6173.auxDef_4243) (d2 : 2 ≤ f.d) {b : ℕ} (aux_sym_7269 : ∀ s : Set Ω, s.Finite → ∃ t, t ∉ aux_decl_224 κ s) (m : auxDef_76 f b q)
    (c : ¬ aux_decl_138 q ⊆ aux_decl_224 κ ∅) : auxDef_4963 f := by
  obtain ⟨t, ht⟩ := aux_sym_7269 _ (aux_lem_7397 q)
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_215 m.1 m.2.1 ht
  obtain ⟨s, hs⟩ := aux_sym_7269 _ (Set.finite_range y)
  have ind := (aux_lem_8129 m.1 m.2.1 c aux_sym_2778 y2).aux_sym_294 hs
  have e : eval (s • y) q = 0 := (aeval_eq_lem_68 m.2.1.2 _ _).trans (mul_eq_zero_of_right _ aux_sym_2778)
  generalize s • y = x at ind e
  obtain ⟨σ, hσ⟩ := aux_sym_10583.D.aux_decl_416 (k := κ) (y := x) (y' := f.aux_sym_387 x) (Ideal.ext fun P => by
    simp only [aux_sym_407, RingHom.mem_ker, ← f.aeval_eq_lem_87, map_eq_zero_iff _ ind, map_eq_zero_iff _ f.aux_injective_lem_156])
  obtain ⟨l, aux_sym_7933, hl⟩ := eval_eq_zero_of_alg_hom_lem aux_sym_3549 d2 b ind (φ := σ.toAlgHom) hσ σ.bijective
  obtain ⟨u, -, -, hu⟩ := mem_of_eval_lem_3 d2 ind m e
  refine aux_sym_1473.aux_decl_413 aux_sym_3549 den d2 aux_sym_7933 ⟨ind, ?_, alg_hom_bijective_lem_2 σ.bijective l, m.1, m.2.1, e, hu, (subset_of_eval_lem d2 (.aux_lem_22866 ind) m e).trans (aux_lem_26977 ?_), hl q m e⟩
  · rw [aux_sym_328.aux_eq_lem_9012]
    clear hl aux_sym_7933
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', ← ih, ← aux_sym_2216, ← hσ, pow_succ]; rfl
  · rintro _ ⟨i, j, rfl⟩
    exact aux_lem_12645 (div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩))

omit [IsAlgClosed κ] [CharZero κ] in
theorem alg_hom_eventually_eq_zero_lem : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (j : (ℕ → κ) →ₐ[κ] Ω),
    (∀ a, j a = 0 → ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), a k = 0) ∧ ∀ s : Set Ω, s.Finite → ∃ t, t ∉ aux_decl_224 κ s := by
  let F := Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) κ
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial ℕ F))
  let j := (algebraMap F Ω).comp (Filter.Germ.coeRingHom (Filter.hyperfilter ℕ : Filter ℕ))
  letI : Algebra κ Ω := (j.comp (algebraMap κ (ℕ → κ))).toAlgebra
  refine ⟨Ω, _, inferInstance, _, ⟨j, fun _ => rfl⟩, fun a h => Filter.Germ.coe_eq.1 ((map_eq_zero (algebraMap F Ω)).1 h),
    fun s hs => by_contra fun c => ?_⟩
  have inj : Function.Injective (algebraMap (MvPolynomial ℕ F) Ω) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial ℕ F) (FractionRing (MvPolynomial ℕ F)) Ω]
    exact (algebraMap (FractionRing (MvPolynomial ℕ F)) Ω).injective.comp (IsFractionRing.injective (MvPolynomial ℕ F) _)
  have ind : AlgebraicIndependent κ fun n : ℕ => algebraMap (MvPolynomial ℕ F) Ω (X n) := algebraicIndependent_iff.2 fun P e =>
    MvPolynomial.map_injective ((Filter.Germ.coeRingHom (Filter.hyperfilter ℕ : Filter ℕ)).comp (algebraMap κ (ℕ → κ))) (RingHom.injective _)
      (inj (by
        rw [map_zero, map_zero, ← e]
        clear e
        induction P using MvPolynomial.induction_on with
        | C a => rw [map_C, aeval_C]; exact (IsScalarTower.algebraMap_apply F (MvPolynomial ℕ F) Ω _).symm
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]))
  exact Set.infinite_range_of_injective ind.injective (hs.finite_of_encard_le ((Matroid.Indep.encard_le_eRk_of_subset
    (M := AlgebraicIndependent.matroid κ Ω) ind.to_subtype_range fun t _ => not_not.1 (not_exists.1 c t)).trans
    ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))))
omit [IsAlgClosed κ] [CharZero κ] in
theorem aux_decl_232 {m : ℕ} (p : ℕ → aux_sym_7951 κ 2) (h : ∀ k, (p k).IsHomogeneous m) :
    ∃ P : aux_sym_7951 (ℕ → κ) 2, P.IsHomogeneous m ∧ ∀ α k, P.coeff α k = (p k).coeff α := by
  classical
  have d : ∀ α : Fin 3 →₀ ℕ, α ∈ Finset.finsuppAntidiag Finset.univ m ↔ α.degree = m := fun α => by simp [Finsupp.degree_eq_sum]
  refine ⟨∑ α ∈ Finset.finsuppAntidiag Finset.univ m, monomial α fun k => (p k).coeff α,
    .sum _ _ _ fun α a => isHomogeneous_monomial _ ((d α).1 a), fun α k => ?_⟩
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', d]
  split_ifs with e
  exacts [rfl, ((h k).coeff_eq_zero e).symm]

theorem aux_sym_208 (aux_sym_3549 : algHomPrimeDef_11) (den : AuxNs6173.auxDef_4243) : auxDef_9071 := by
  intro κ _ _ _ f d2 b E m
  obtain ⟨Ω, _, _, _, j, aux_sym_3336, aux_sym_7269⟩ := alg_hom_eventually_eq_zero_lem (κ := κ)
  have us : ∀ (g : aux_sym_328 κ 2) r, up κ g r = g.pull r := fun g r => congrArg (bind₁ · r) (funext fun i => MvPolynomial.map_id _)
  choose P p1 p2 aux_sym_838 using fun n => (aux_sym_3549.1 κ 2 (f.pow n)).1 E m.1
  have dg : ∀ n, (P n).totalDegree ≤ b := fun n => (m.2.2 n).elim fun r h =>
    (totalDegree_le_of_dvd_of_isDomain ((aux_sym_838 n r).1 (us _ r ▸ h.2.2)) h.1.1).trans h.2.1
  obtain ⟨e, he⟩ := Finite.exists_infinite_fiber fun n => (⟨_, Nat.lt_succ_of_le (dg n)⟩ : Fin (b + 1))
  obtain ⟨i, aux_sym_7635, aux_sym_4725⟩ : ∃ i : ℕ → ℕ, i.Injective ∧ ∀ k, (P (i k)).totalDegree = e := ⟨fun k => (@Infinite.natEmbedding _ he k).1,
    Subtype.val_injective.comp (@Infinite.natEmbedding _ he).injective, fun k => congrArg Fin.val (@Infinite.natEmbedding _ he k).2⟩
  have nz : ∀ {n : ℕ} {p : ℕ → aux_sym_7951 κ 2} {Q : aux_sym_7951 (ℕ → κ) 2}, (∀ k, p k ≠ 0) → Q.IsHomogeneous n → (∀ α k, Q.coeff α k = (p k).coeff α) →
      AuxNs781 (MvPolynomial.map (j : _ →+* Ω) Q) ∧ (MvPolynomial.map (j : _ →+* Ω) Q).totalDegree = n := fun {n p Q} a c d =>
    AuxNs781.mvpoly_eq_lem_164 (c.map _) fun z => by
      obtain ⟨k, hk⟩ := ((Filter.eventually_all_finset Q.support).2 fun α _ =>
        aux_sym_3336 (Q.coeff α) ((coeff_map _ _ _).symm.trans (congrArg (·.coeff α) z))).exists
      exact a k (MvPolynomial.ext _ _ fun α => (d α k).symm.trans ((em _).elim (hk α) fun c => congrFun (notMem_support_iff.1 c) k))
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_decl_232 (fun k => P (i k)) fun k => aux_sym_4725 k ▸ (p2 _ m.2.1).2
  have aux_sym_3294 := (nz (fun k => (p1 _).ne_zero) aux_sym_1323 aux_sym_1492).1
  have aux_sym_3308 : ∀ s, ∃ r, AuxNs781 r ∧ r.totalDegree ≤ b ∧ MvPolynomial.map (j : _ →+* Ω) Q ∣ up Ω (f.pow s) r := fun s => by
    have h1 : ∀ k, (P (i k + s) * X 0 ^ (b - (P (i k + s)).totalDegree)).IsHomogeneous b := fun k => by
      simpa only [Nat.add_sub_cancel' (dg _)] using (p2 (i k + s) m.2.1).2.mul (isHomogeneous_X_pow 0 (b - (P (i k + s)).totalDegree))
    have h2 := fun k => mul_ne_zero (p1 (i k + s)).ne_zero (pow_ne_zero (b - (P (i k + s)).totalDegree) (X_ne_zero 0))
    choose c hc using fun k => (aux_sym_838 (i k) ((f.pow s).pull (P (i k + s) * X 0 ^ (b - (P (i k + s)).totalDegree)))).1 (by
      rw [← aux_sym_328.aux_eq_lem_10283, ← aux_sym_328.aux_eq_lem_181]; exact (aux_sym_838 _ _).2 (dvd_mul_right _ _))
    obtain ⟨R, r1, r2⟩ := aux_decl_232 _ h1
    obtain ⟨D, -, d1⟩ := aux_decl_232 (m := (f.pow s).d * b - e) c fun k => by
      obtain ⟨a, a'⟩ := AuxNs781.mvpoly_eq_lem_164 (h1 k) (h2 k)
      obtain ⟨g, g'⟩ := (f.pow s).mvpoly_eq_lem_14 a
      have g1 := g.aux_sym_339 (Dvd.intro_left _ (hc k).symm)
      rw [hc, a', totalDegree_mul_of_isDomain (p1 _).ne_zero g1.1, aux_sym_4725] at g'
      exact (Nat.eq_sub_of_add_eq' g') ▸ g1.2
    refine ⟨_, (nz h2 r1 r2).1, (nz h2 r1 r2).2.le, MvPolynomial.map (j : _ →+* Ω) D, ?_⟩
    have k : ∀ {p : ℕ → aux_sym_7951 κ 2} {Q : aux_sym_7951 (ℕ → κ) 2}, (∀ α k, Q.coeff α k = (p k).coeff α) → ∀ k,
        MvPolynomial.map (Pi.evalRingHom (fun _ => κ) k) Q = p k := fun h k => MvPolynomial.ext _ _ fun α => (coeff_map _ _ _).trans (h α k)
    rw [← map_mul, show Q * D = bind₁ (fun l => MvPolynomial.map (algebraMap κ _) ((f.pow s).F l)) R from
      MvPolynomial.ext _ _ fun α => funext fun n => (coeff_map (Pi.evalRingHom (fun _ => κ) n) _ α).symm.trans (.trans (by
        rw [map_mul, k aux_sym_1492, k d1, ← hc, map_bind₁, k r2, ← us]
        simp only [MvPolynomial.map_map]; rfl) (coeff_map (Pi.evalRingHom (fun _ => κ) n) _ α)), map_bind₁]
    simp only [up, MvPolynomial.map_map, AlgHom.comp_algebraMap]
  refine or_iff_not_imp_right.2 fun nm => ?_
  have ind : ∀ G : aux_sym_7951 Ω 2, G ∣ MvPolynomial.map (j : _ →+* Ω) Q → ∃ A : aux_sym_7951 κ 2,
      Associated (MvPolynomial.map (algebraMap κ Ω) A) G := fun G => by
    induction G using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun _ => ⟨0, by rw [map_zero]⟩
    | h₂ G h => exact fun _ => ⟨1, map_one (MvPolynomial.map (algebraMap κ Ω)) ▸ (associated_one_iff_isUnit.2 h).symm⟩
    | h₃ G p _ hp ih =>
      intro d
      have d' := (dvd_mul_right p G).trans d
      obtain ⟨A, -, a⟩ := const (κ := κ) (aux_sym_3294.aux_sym_339 d') (not_not.1 (mt (aux_lem_18927 aux_sym_3549 den d2 aux_sym_7269 ⟨hp, aux_sym_3294.aux_sym_339 d', fun s =>
        (aux_sym_3308 s).imp fun _ h => ⟨h.1, h.2.1, d'.trans h.2.2⟩⟩) nm))
      obtain ⟨A', a'⟩ := ih ((dvd_mul_left G p).trans d)
      exact ⟨A * A', map_mul (MvPolynomial.map (algebraMap κ Ω)) A A' ▸ a.mul_mul a'⟩
  obtain ⟨A, v, aux_sym_6589⟩ := ind _ dvd_rfl
  obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 v.isUnit
  have aux_sym_2105 : A ≠ 0 := fun z => aux_sym_3294.1 (by rw [← aux_sym_6589, z, map_zero, zero_mul])
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 aux_sym_2105
  have co : ∀ α, j (Q.coeff α) = c * algebraMap κ Ω (A.coeff α) := fun α => by
    rw [← coeff_map, ← coeff_C_mul, ← hc, mul_comm, aux_sym_6589, coeff_map]; rfl
  have ev : ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), ∀ α, A.coeff β * Q.coeff α k = Q.coeff β k * A.coeff α := by
    classical
    refine ((Filter.eventually_all_finset (Q.support ∪ A.support)).2 fun α _ => aux_sym_3336 (A.coeff β • Q.coeff α - A.coeff α • Q.coeff β)
      (by rw [map_sub, map_smul, map_smul, co, co, Algebra.smul_def, Algebra.smul_def]; ring)).mono fun k h α => ?_
    by_cases e : α ∈ Q.support ∪ A.support
    · exact (sub_eq_zero.1 (h α e)).trans (mul_comm _ _)
    · simp only [Finset.mem_union, not_or, notMem_support_iff] at e
      simp [e.1, e.2]
  refine aux_sym_860 aux_sym_3549 m.1 m.2.1 aux_sym_2105 (Set.Infinite.image aux_sym_7635.injOn fun c => Filter.notMem_hyperfilter_of_finite c ev) ?_
  rintro _ ⟨k, hk, rfl⟩
  have e1 : P (i k) * C (A.coeff β) = C ((P (i k)).coeff β) * A := MvPolynomial.ext _ _ fun α => by
    rw [mul_comm, coeff_C_mul, coeff_C_mul, ← aux_sym_1492, ← aux_sym_1492]; exact hk α
  exact (aux_sym_838 _ _).2 (((p1 _).dvd_or_dvd (Dvd.intro _ e1)).resolve_left fun d => (p1 _).not_unit (isUnit_of_dvd_unit d (IsUnit.map C
    (Ne.isUnit fun z => mul_ne_zero (p1 _).ne_zero (C_ne_zero.2 hβ) (by rw [e1, z, map_zero, zero_mul])))))

end
end aux_sym_10004.W
