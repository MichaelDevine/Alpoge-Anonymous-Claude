import Proofs.IntermediateField.IntermediateFieldMvpolyPoly58
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.W
open MvPolynomial IntermediateField AuxNs aux_sym_10004.AuxNs3998
open aux_sym_10583 (aux_sym_138 aux_sym_79 aux_sym_407)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x y : Fin 3 → Ω} {f : aux_sym_328 κ 2} {q q' A : aux_sym_7951 Ω 2} {b : ℕ} {s : Set Ω} {u : Ω}

theorem aux_decl_63 {G G' : aux_sym_7951 Ω 2} (d : G ∣ G') (e : eval y G = 0) : eval y G' = 0 := zero_dvd_iff.1 (e ▸ _root_.map_dvd (eval y) d)
theorem aux_lem_12998 {G : aux_sym_7951 Ω 2} (h : G ≠ 0) : {a : Associates (aux_sym_7951 Ω 2) | a ∣ Associates.mk G}.Finite := by
  haveI := UniqueFactorizationMonoid.fintypeSubtypeDvd _ (Associates.mk_ne_zero.2 h)
  exact Finite.of_fintype {a // a ∣ Associates.mk G}
theorem eq_of_alg_hom_lem_210 (σ τ : Ω →ₐ[κ] Ω) (q : aux_sym_7951 Ω 2) : aux_decl_78 σ (aux_decl_78 τ q) = aux_decl_78 (σ * τ) q := MvPolynomial.map_map _ _ _
theorem aux_sym_10330 (σ : Ω →ₐ[κ] Ω) (q : aux_sym_7951 Ω 2) (α β) : (aux_decl_78 σ q).coeff α / (aux_decl_78 σ q).coeff β = σ (q.coeff α / q.coeff β) := by
  rw [coeff_map, coeff_map, map_div₀]; rfl
theorem aux_sym_7622.aux_sym_148 (h : aux_sym_7622 κ s A) (σ : Ω →ₐ[κ] Ω) (e : ∀ a ∈ s, σ a = a) : Associated (aux_decl_78 σ A) A := by
  obtain ⟨c, c0, d⟩ := h σ e
  exact d ▸ associated_unit_mul_left _ _ (c0.isUnit.map C)
theorem aux_sym_7622.up (h : aux_sym_7622 κ s A) (f : aux_sym_328 κ 2) : aux_sym_7622 κ s (up Ω f A) := fun σ e => (h σ e).imp fun c h =>
  ⟨h.1, by rw [eq_of_alg_hom_lem_134, h.2, map_mul, algHom_C, algebraMap_eq]⟩
theorem aux_lem_10762 (s : Set Ω) (A : aux_sym_7951 κ 2) : aux_sym_7622 κ s (MvPolynomial.map (algebraMap κ Ω) A) := fun σ _ =>
  ⟨1, one_ne_zero, by rw [MvPolynomial.map_map, AlgHom.comp_algebraMap, map_one, one_mul]⟩
theorem aux_sym_2216 (σ : Ω →ₐ[κ] Ω) (f : aux_sym_328 κ 2) (y : Fin 3 → Ω) : σ ∘ f.aux_sym_387 y = f.aux_sym_387 (σ ∘ y) :=
  funext fun _ => comp_aeval_apply _ _ _
theorem aux_lem_14677 (σ : Ω →ₐ[κ] Ω) {a : Ω} (h : a ∈ aux_decl_224 κ {u}) : σ a ∈ aux_decl_224 κ {σ u} := by
  rw [aux_sym_6566, ← Set.image_singleton, ← adjoin_map]
  exact (aux_sym_6566.1 h).ringHom_of_comp_eq (equivMap _ σ) σ (equivMap _ σ).injective (by ext; rfl)
theorem subset_of_alg_hom_lem_3 (σ : Ω →ₐ[κ] Ω) (h : aux_decl_138 q ⊆ aux_decl_224 κ {u}) : aux_decl_138 (aux_decl_78 σ q) ⊆ aux_decl_224 κ {σ u} := by
  rintro _ ⟨α, β, rfl⟩
  rw [aux_sym_10330]
  exact aux_lem_14677 σ (h ⟨α, β, rfl⟩)
theorem aux_lem_7397 (q : aux_sym_7951 Ω 2) : (aux_decl_138 q).Finite := by
  classical
  have h : ∀ α, q.coeff α ∈ insert 0 (q.coeffs : Set Ω) := fun α => (em _).imp_right (coeff_mem_coeffs α)
  exact ((q.coeffs.finite_toSet.insert 0).image2 (· / ·) (q.coeffs.finite_toSet.insert 0)).subset
    fun _ ⟨α, β, e⟩ => ⟨_, h α, _, h β, e.symm⟩
theorem aux_lem_6202 (h : AlgebraicIndependent κ x) : x 0 ∉ aux_decl_224 κ (aux_sym_138 x) := fun c => by
  have n := (AuxNs4042.aux_lem_22866 h).aux_sym_82 0
  have := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid κ Ω) h.to_subtype_range (by
    rintro _ ⟨i, rfl⟩
    exact aux_lem_26977 (aux_subset_lem_108 n) (mul_div_cancel₀ (x i) n ▸ aux_sym_6566.2 ((aux_sym_6566.1 c).mul (aux_sym_6566.1 (aux_lem_17425 _ ⟨i, 0, rfl⟩)))))).trans
    ((Matroid.eRk_closure_eq _ _).trans_le ((Matroid.eRk_le_encard _ _).trans (Set.encard_insert_le _ _)))
  rw [h.injective.encard_range, Set.encard_singleton, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact absurd this (by decide)
theorem aux_decl_453 {M : Type} [Field M] [Algebra M Ω] {t : Ω} (ht : Transcendental M t) (y : Fin 3 → M) (P : aux_sym_7951 M 2)
    (h : aeval (t • algebraMap M Ω ∘ y) P = 0) (n : ℕ) : eval y (homogeneousComponent n P) = 0 := by
  rw [← coeff_eq_of_mvpoly_lem_22, ← Polynomial.coeff_map, _root_.transcendental_iff.1 ht ((aux_sym_6580 P).map (eval y)), Polynomial.coeff_zero]
  rw [← h]
  clear h
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_6580]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, Polynomial.map_mul, hp]; simp [aux_sym_6580]; exact .inl (mul_comm _ _)
theorem aux_eq_lem_9608 {H T : Type} (c : H → T) (fin : (Set.range c).Finite) (θ : H → H) (h : ∀ a b, c (θ a) = c (θ b) → c a = c b)
    (b : H) : ∃ a, c (θ a) = c b := by
  haveI := fin.to_subtype
  obtain ⟨a, e⟩ := Finite.surjective_of_injective (f := fun t : Set.range c => ⟨c (θ t.2.choose), _, rfl⟩) (fun t t' e =>
    Subtype.ext (t.2.choose_spec.symm.trans ((h _ _ (congrArg Subtype.val e)).trans t'.2.choose_spec))) ⟨_, b, rfl⟩
  exact ⟨_, congrArg Subtype.val e⟩

variable [CharZero κ] [IsAlgClosed Ω]
theorem aux_sym_111 {G : aux_sym_7951 Ω 2} (h : G ≠ 0) (d : ∀ σ : Ω →ₐ[κ] Ω, Function.Bijective σ → (∀ a ∈ s, σ a = a) → aux_decl_78 σ q ∣ G) :
    aux_decl_138 q ⊆ aux_decl_224 κ s := by
  rintro _ ⟨α, β, rfl⟩
  refine aux_sym_6566.2 (of_alg_hom_lem_146 (((aux_lem_12998 h).image fun a => (Quot.out a).coeff α / (Quot.out a).coeff β).subset ?_))
  rintro _ ⟨σ, rfl⟩
  exact ⟨_, Associates.mk_dvd_mk.2 (d (σ.restrictScalars κ).toAlgHom σ.bijective fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩),
    (aux_eq_lem_10600 (Associates.mk_eq_mk_iff_associated.1 (Quot.out_eq _).symm) α β).trans (aux_sym_10330 _ q α β)⟩
theorem aux_lem_13051 (hq : Prime q) (h : AuxNs781 q) (hA : AuxNs781 A) (hs : aux_sym_7622 κ s q) (hs' : aux_sym_7622 κ s A) (e : eval y q = 0) (e' : eval y A = 0)
    (n : ¬ aux_sym_138 y ⊆ aux_decl_224 κ s) : q ∣ A := by_contra fun c => n (aux_sym_1126 s h hA (hq.irreducible.isRelPrime_iff_not_dvd.2 c) hs hs' e e')
omit [CharZero κ] in
theorem aux_sym_215 (hq : Prime q) (h : AuxNs781 q) {t : Ω} (ht : t ∉ aux_decl_224 κ s) : ∃ y, eval y q = 0 ∧ ¬ aux_sym_138 y ⊆ aux_decl_224 κ s := by
  have d : 0 < q.totalDegree := Nat.pos_of_ne_zero fun e => hq.not_unit (by
    rw [totalDegree_eq_zero_iff_eq_C.1 e] at hq ⊢
    exact (Ne.isUnit fun c => hq.ne_zero (by rw [c, map_zero])).map C)
  have l : ((∑ i : Fin 3, C (t ^ i.1) * X i : aux_sym_7951 Ω 2) ^ q.totalDegree).IsHomogeneous q.totalDegree := by
    simpa only [one_mul] using (IsHomogeneous.sum Finset.univ _ _ fun (i : Fin 3) _ => (isHomogeneous_X Ω i).C_mul (t ^ i.1)).pow q.totalDegree
  by_contra! c
  generalize hp : (∑ i : Fin 3, C (t ^ i.1) * X i : aux_sym_7951 Ω 2) ^ q.totalDegree = p at l
  refine absurd (X_injective (aux_sym_328.aux_injective_lem_156 ⟨![q, p, p], _, d, fun i => by fin_cases i; exacts [h.2, l, l], fun y e =>
    funext fun j => by_contra fun n => ht (aux_lem_26977 (c y (e 0)) (aux_sym_6566.2 ⟨∑ i : Fin 3, Polynomial.monomial i.1
      ⟨y i / y j, subset_adjoin _ _ ⟨i, j, rfl⟩⟩, fun z => n ?_, ?_⟩))⟩
    ((bind₁_X_right ![q, p, p] 1).trans (bind₁_X_right ![q, p, p] 2).symm))) (show (1 : Fin 3) ≠ 2 by decide)
  · simpa [Polynomial.coeff_monomial, Fin.val_inj, Subtype.ext_iff] using congrArg (·.coeff j.1) z
  · have := pow_eq_zero_iff d.ne' |>.1 ((map_pow _ _ _).symm.trans ((congrArg (eval y) hp).trans (e 1)))
    simp only [map_sum, map_mul, eval_C, eval_X, Polynomial.aeval_monomial] at this ⊢
    rw [← zero_div (y j), ← this, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (mul_div_assoc _ _ _).symm
variable [IsAlgClosed κ]
omit [CharZero κ] [IsAlgClosed Ω] in
theorem const (h : AuxNs781 q) (c : aux_decl_138 q ⊆ aux_decl_224 κ ∅) : ∃ A : aux_sym_7951 κ 2, AuxNs781 A ∧ Associated (MvPolynomial.map (algebraMap κ Ω) A) q := by
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 h.1
  obtain ⟨A, e⟩ : C (q.coeff β)⁻¹ * q ∈ Set.range (MvPolynomial.map (algebraMap κ Ω)) := mem_range_map_iff_coeffs_subset.2 fun a ha => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
    rw [coeff_C_mul, ← div_eq_inv_mul]
    exact minpoly.mem_range_of_degree_eq_one κ _ (IsAlgClosed.degree_eq_one_of_irreducible κ
      (minpoly.irreducible (aux_lem_22276.1 (c ⟨α, β, rfl⟩)).isIntegral))
  have a : Associated (MvPolynomial.map (algebraMap κ Ω) A) q := e ▸ associated_unit_mul_left _ _ ((inv_ne_zero hβ).isUnit.map C)
  exact ⟨A, (AuxNs781.mvpoly_eq_lem_164 (.of_map (algebraMap κ Ω).injective (h.aux_sym_339 a.dvd).2) fun z =>
    a.ne_zero_iff.2 h.1 (by rw [z, map_zero])).1, a⟩
omit [IsAlgClosed κ] in
theorem aux_lem_8129 (hq : Prime q) (h : AuxNs781 q) (c : ¬ aux_decl_138 q ⊆ aux_decl_224 κ ∅) (e : eval y q = 0) (n : ¬ aux_sym_138 y ⊆ aux_decl_224 κ (aux_decl_138 q)) : AuxNs4042 κ y :=
  fun A a z => c (aux_sym_111 (aux_lem_3786 _ a).1.1 fun σ _ k => (_root_.map_dvd (aux_decl_78 σ) (aux_lem_13051 hq h (aux_lem_3786 _ a).1 (aux_lem_10481 h.1 subset_rfl)
    (aux_lem_10762 _ A) e ((eval_map _ _ _).trans z) n)).trans ((aux_lem_10762 ∅ A).aux_sym_148 σ k).dvd)
theorem aux_sym_5438 (h : AuxNs4042 κ x) {p p' : aux_sym_7951 Ω 2} (hp : Prime p) (hp' : Prime p') (e : eval x p = 0) (e' : eval x p' = 0) (hq : Prime q)
    (aux_sym_8277 : AuxNs781 q) (hu : aux_decl_138 q ⊆ aux_decl_224 κ {u}) (d : p ∣ up Ω f q) (d' : p' ∣ up Ω f q) : Associated p p' := by_contra fun n => by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  obtain ⟨r, hr⟩ := (hp.irreducible.isRelPrime_iff_not_dvd.2 fun c => n (hp.associated_of_dvd hp' c)).mul_dvd d d'
  obtain ⟨c, hc⟩ := mvpoly_lem_4 hq hq.squarefree dvd_rfl
  have j := h.aux_sym_211 f
  rw [aux_sym_328.aux_sym_211, RingHom.map_det] at j
  have g := Matrix.eq_zero_of_vecMul_eq_zero j (v := fun i => eval (f.aux_sym_387 x) (pderiv i q)) (funext fun i => by
    have := congrArg (eval x) ((aux_sym_10091 Ω f).mvpoly_sum_eq_lem_11 q i)
    rw [show (aux_sym_10091 Ω f).pull = up Ω f from rfl, hr] at this
    simpa [e, e', aux_eq_lem_1156, Matrix.vecMul, dotProduct, Derivation.leibniz] using this.symm)
  exact hc (aux_lem_13051 (s := aux_decl_138 q) hq aux_sym_8277 (AuxNs781.mvpoly_eq_lem_164 aux_sym_8277.2.pderiv fun z => hc (z ▸ dvd_zero q)).1 (aux_lem_10481 aux_sym_8277.1 subset_rfl)
    (fun σ k => (ne_zero_of_alg_hom_lem_5 σ aux_sym_8277.1 k).imp fun c h => ⟨h.1, by rw [← pderiv_map, h.2, pderiv_C_mul]⟩)
    (aux_eq_lem_1156 f x q ▸ aux_decl_63 d e) (congrFun g c) fun k => (h.aux_sym_387 f).aux_subset_lem_11 u (k.trans (aux_lem_26977 hu)))

theorem subset_of_eval_lem (d2 : 2 ≤ f.d) (h : AuxNs4042 κ x) (m : auxDef_76 f b q) (e : eval x q = 0) : aux_decl_138 q ⊆ aux_decl_224 κ (aux_sym_138 x) := by
  obtain ⟨G, aux_sym_6713, g⟩ := aux_sym_2025 d2 b (h.smul (inv_ne_zero (h.aux_sym_82 0)))
  refine aux_sym_111 aux_sym_6713 fun σ a k => g _ (of_alg_hom_lem_199 a m) ?_
  rw [show (x 0)⁻¹ • x = σ ∘ ((x 0)⁻¹ • x) from funext fun i => (k _ ⟨i, 0, (div_eq_inv_mul _ _).symm⟩).symm, eval_eq_of_alg_hom_lem,
    show eval ((x 0)⁻¹ • x) q = 0 from (aeval_eq_lem_68 m.2.1.2 _ _).trans (mul_eq_zero_of_right _ e), map_zero]
omit [CharZero κ] [IsAlgClosed Ω] in
theorem aux_lem_24133 (h : AuxNs4042 κ x) (aux_sym_8277 : AuxNs781 q) (e : eval x q = 0) : ¬ aux_decl_138 q ⊆ aux_decl_224 κ ∅ := fun c =>
  (const aux_sym_8277 c).elim fun A a => h A a.1 ((eval_map _ _ _).symm.trans (aux_decl_63 a.2.symm.dvd e))
theorem mem_of_eval_lem_3 (d2 : 2 ≤ f.d) (h : AlgebraicIndependent κ x) (m : auxDef_76 f b q) (e : eval x q = 0) :
    ∃ u ∈ aux_decl_138 q, u ∉ aux_decl_224 κ ∅ ∧ aux_decl_138 q ⊆ aux_decl_224 κ {u} := by
  have n := aux_lem_24133 (.aux_lem_22866 h) m.2.1 e
  obtain ⟨u, u1, aux_sym_8753⟩ := Set.not_subset.1 n
  refine ⟨u, u1, aux_sym_8753, fun d hd => by_contra fun c => ?_⟩
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_215 m.1 m.2.1 fun k => aux_lem_6202 h (aux_lem_26977 (subset_of_eval_lem d2 (.aux_lem_22866 h) m e) k)
  have p := aux_lem_8129 m.1 m.2.1 n aux_sym_2778 y2
  have w := (subset_of_eval_lem d2 p m aux_sym_2778).trans (aux_lem_26977 (aux_subset_lem_108 (p.aux_sym_82 0)))
  exact y2 fun a ha => aux_lem_26977 (Set.pair_subset (aux_lem_17425 _ hd) (aux_lem_17425 _ u1))
    (aux_sym_105 aux_sym_8753 c (Set.insert_subset (aux_subset_lem_108 (p.aux_sym_82 0) ha) (Set.pair_subset (w hd) (w u1))))
theorem aux_decl_445 (aux_sym_3549 : algHomPrimeDef_11) (hq : Prime q) (hq' : Prime q') (d : q ∣ up Ω f q') : aux_decl_138 q' ⊆ adjoin κ (aux_decl_138 q) := by
  rintro _ ⟨α, β, rfl⟩
  obtain ⟨p, p1, -, p2⟩ := (aux_sym_3549.1 Ω 2 (aux_sym_10091 Ω f)).1 q hq
  obtain ⟨c, hc⟩ := aux_sym_35 (κ := adjoin κ (aux_decl_138 q)) (a := q'.coeff α / q'.coeff β) fun σ =>
    (aux_sym_10330 (σ.restrictScalars κ).toAlgHom q' α β).symm.trans (aux_eq_lem_10600 ((p1.associated_of_dvd hq' ((p2 _).1 d)).symm.trans
      (p1.associated_of_dvd (prime_of_alg_hom_lem_2 σ.bijective hq') ((p2 _).1 (((aux_lem_10481 hq.ne_zero subset_rfl).aux_sym_148 _ fun c hc =>
        σ.commutes ⟨c, subset_adjoin _ _ hc⟩).symm.dvd.trans ((_root_.map_dvd _ d).trans (eq_of_alg_hom_lem_134 _ f q').dvd))))) α β)
  exact hc ▸ c.2

theorem eval_eq_zero_of_alg_hom_lem (aux_sym_3549 : algHomPrimeDef_11) (d2 : 2 ≤ f.d) (b : ℕ) (h : AlgebraicIndependent κ x) {φ : Ω →ₐ[κ] Ω} (hφ : φ ∘ x = f.aux_sym_387 x)
    (bi : Function.Bijective φ) : ∃ l, 0 < l ∧ ∀ q, auxDef_76 f b q → eval x q = 0 → q ∣ up Ω (f.pow l) (aux_decl_78 (φ ^ l) q) := by
  obtain ⟨G, aux_sym_6713, g⟩ := aux_sym_2025 d2 b (.aux_lem_22866 h)
  have ex : ∀ q, auxDef_76 f b q → eval x q = 0 → ∃ q', (auxDef_76 f b q' ∧ eval x q' = 0) ∧ q ∣ up Ω f (aux_decl_78 φ q') := fun q m e => by
    obtain ⟨p, p1, aux_sym_838, p2⟩ := (aux_sym_3549.1 Ω 2 (aux_sym_10091 Ω f)).1 q m.1
    have k : aux_decl_78 φ (aux_decl_78 (AlgEquiv.ofBijective φ bi).symm.toAlgHom p) = p :=
      MvPolynomial.ext _ _ fun α => by rw [coeff_map, coeff_map]; exact (AlgEquiv.ofBijective φ bi).apply_symm_apply _
    have d : q ∣ up Ω f p := (p2 p).2 dvd_rfl
    refine ⟨_, ⟨of_alg_hom_lem_199 (AlgEquiv.ofBijective φ bi).symm.bijective ⟨p1, aux_sym_838 m.2.1, fun i => (m.2.2 (1 + i)).imp fun r a =>
      ⟨a.1, a.2.1, (p2 _).1 (a.2.2.trans (by rw [aux_sym_328.aux_eq_lem_181, aux_eq_lem_13959, aux_sym_328.aux_eq_lem_114]; exact dvd_rfl))⟩⟩, bi.1 ?_⟩, k.symm ▸ d⟩
    rw [← eval_eq_of_alg_hom_lem, k, hφ, ← aux_eq_lem_1156, aux_decl_63 d e, map_zero]
  let S := {a : Associates (aux_sym_7951 Ω 2) // ∃ q, (auxDef_76 f b q ∧ eval x q = 0) ∧ Associates.mk q = a}
  haveI : Finite S := (aux_lem_12998 aux_sym_6713).subset (by rintro _ ⟨q, m, rfl⟩; exact Associates.mk_dvd_mk.2 (g q m.1 m.2))
  choose r r1 r2 using fun a : S => a.2
  have T : ∀ a : S, ∃ a' : S, r a ∣ up Ω f (aux_decl_78 φ (r a')) := fun a => (ex _ (r1 a).1 (r1 a).2).elim fun q' k =>
    ⟨⟨_, q', k.1, rfl⟩, k.2.trans (_root_.map_dvd _ (_root_.map_dvd _ (Associates.mk_eq_mk_iff_associated.1 (r2 ⟨_, q', k.1, rfl⟩).symm).dvd))⟩
  choose T hT using T
  have inj : Function.Injective T := fun a a' e => by
    have m := of_alg_hom_lem_199 bi (r1 (T a)).1
    obtain ⟨u, -, -, hu⟩ := mem_of_eval_lem_3 d2 (h.map' bi.1) m (by rw [eval_eq_of_alg_hom_lem, (r1 _).2, map_zero])
    exact Subtype.ext ((r2 a).symm.trans ((Associates.mk_eq_mk_iff_associated.2 (aux_sym_5438 (.aux_lem_22866 h) (r1 a).1.1 (r1 a').1.1
      (r1 a).2 (r1 a').2 m.1 m.2.1 hu (hT a) (e ▸ hT a'))).trans (r2 a')))
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm S, ∀ a, e a = T a := ⟨.ofBijective T (Finite.injective_iff_bijective.1 inj), fun _ => rfl⟩
  have it : ∀ n a, r a ∣ up Ω (f.pow n) (aux_decl_78 (φ ^ n) (r ((e ^ n) a))) := fun n a => by
    induction n with
    | zero => rw [aux_lem_32589, pow_zero, pow_zero]; exact (MvPolynomial.map_id _).symm.dvd
    | succ n ih =>
      rw [aux_sym_328.pow, aux_eq_lem_13959, pow_succ, ← eq_of_alg_hom_lem_210, ← eq_of_alg_hom_lem_134, pow_succ', Equiv.Perm.mul_apply, he]
      exact ih.trans (_root_.map_dvd _ (_root_.map_dvd _ (hT _)))
  refine ⟨orderOf e, orderOf_pos e, fun q m z => ?_⟩
  have a := Associates.mk_eq_mk_iff_associated.1 (r2 ⟨_, q, ⟨m, z⟩, rfl⟩)
  have := it (orderOf e) ⟨_, q, ⟨m, z⟩, rfl⟩
  rw [pow_orderOf_eq_one] at this
  exact a.symm.dvd.trans (this.trans (_root_.map_dvd _ (_root_.map_dvd _ a.dvd)))
omit [IsAlgClosed κ] [CharZero κ] [IsAlgClosed Ω] in
theorem alg_hom_bijective_lem_2 {φ : Ω →ₐ[κ] Ω} (bi : Function.Bijective φ) (l : ℕ) : Function.Bijective (φ ^ l : Ω →ₐ[κ] Ω) :=
  AlgHom.coe_pow φ l ▸ bi.iterate l

theorem pull (h : AlgebraicIndependent κ x) {φ : Ω →ₐ[κ] Ω} (hφ : φ ∘ x = f.aux_sym_387 x) (bi : Function.Bijective φ) (hq : Prime q)
    (aux_sym_8277 : AuxNs781 q) (e : eval x q = 0) (hu : aux_decl_138 q ⊆ aux_decl_224 κ {u}) (al : aux_decl_138 q ⊆ aux_decl_224 κ (Set.range x)) (d : q ∣ up Ω f (aux_decl_78 φ q))
    (hy : f.aux_sym_387 y = f.aux_sym_387 x) : ∃ σ : Ω ≃ₐ[κ] Ω, σ ∘ x = y ∧ ∀ c ∈ aux_decl_138 q, σ (φ c) = φ c := by
  obtain ⟨Φ, rfl⟩ : ∃ Φ : Ω ≃ₐ[κ] Ω, φ = Φ.toAlgHom := ⟨.ofBijective φ bi, rfl⟩
  obtain ⟨τ, hτ⟩ := aux_sym_10583.D.aux_decl_416 (k := κ) (y := x) (y' := y) (((RingHom.injective_iff_ker_eq_bot _).1 h).trans
    (eq_bot_iff.2 fun P hP => by_contra fun n => by
      obtain ⟨p, p1, p2⟩ := f.aux_lem_32796 P
      refine Ideal.comap_ne_bot_of_root_mem n hP p1.ne_zero p2 (eq_bot_iff.2 fun A a => ?_)
      exact (map_eq_zero_iff _ (h.map' bi.1)).1 (by rw [hφ, ← hy, ← f.aeval_eq_lem_87]; exact a)).symm)
  haveI := (aux_lem_7397 q).to_subtype
  obtain ⟨σ, hσ⟩ := aux_eq_lem_9608 (H := {σ : Ω ≃ₐ[κ] Ω // σ ∘ x = x}) (fun σ (c : aux_decl_138 q) => σ.1 c)
    ((Set.Finite.pi' fun c : aux_decl_138 q => Polynomial.rootSet_finite (minpoly (adjoin κ (Set.range x)) c.1) Ω).subset (by
      rintro _ ⟨σ, rfl⟩ c
      refine (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (aux_sym_6566.1 (al c.2)).isIntegral)).2 ?_
      exact (Polynomial.aeval_algHom_apply (⟨σ.1.toAlgHom.toRingHom, fun a => (adjoin_le_iff (T := fixedField (MulAction.stabilizer _ x))).2
        (by rintro _ ⟨i, rfl⟩ g; exact congrFun g.2 i) a.2 ⟨σ.1, σ.2⟩⟩ : Ω →ₐ[adjoin κ (Set.range x)] Ω) c.1 _).trans
        (by rw [minpoly.aeval, map_zero])))
    (fun σ => ⟨Φ⁻¹ * (τ * (σ.1 * Φ)), funext fun i => Φ.symm_apply_eq.2 (by
      have := aux_sym_2216 (τ * σ.1).toAlgHom f x
      rw [show (τ * σ.1).toAlgHom ∘ x = y from (congrArg (τ ∘ ·) σ.2).trans hτ, hy, ← hφ] at this
      exact congrFun this i)⟩) (fun a b k => funext fun ⟨_, α, β, rfl⟩ => by
      have aux_sym_5336 : ∀ c ∈ aux_decl_138 (aux_decl_78 Φ.toAlgHom q), (a.1⁻¹ * b.1).toAlgHom c = c := by
        rintro _ ⟨α, β, rfl⟩
        rw [aux_sym_10330]
        exact a.1.symm_apply_eq.2 (τ.injective (Φ⁻¹.injective (congrFun k ⟨_, α, β, rfl⟩))).symm
      have aux_sym_5555 : (a.1⁻¹ * b.1).toAlgHom ∘ x = x := funext fun i => a.1.symm_apply_eq.2 ((congrFun b.2 i).trans (congrFun a.2 i).symm)
      have p := prime_of_alg_hom_lem_2 bi hq
      have := aux_eq_lem_10600 (aux_sym_5438 (u := Φ u) (.aux_lem_22866 h) hq (prime_of_alg_hom_lem_2 (σ := (a.1⁻¹ * b.1).toAlgHom) (a.1⁻¹ * b.1).bijective hq) e
        (by have := eval_eq_of_alg_hom_lem (a.1⁻¹ * b.1).toAlgHom x q; rwa [aux_sym_5555, e, map_zero] at this) p (aux_lem_3786 _ aux_sym_8277).1
        (subset_of_alg_hom_lem_3 Φ.toAlgHom hu) d
        ((_root_.map_dvd _ d).trans (((aux_lem_10481 p.ne_zero subset_rfl).up f).aux_sym_148 _ aux_sym_5336).dvd)) α β
      rw [aux_sym_10330] at this
      exact (a.1.symm_apply_eq.1 this).symm) ⟨1, rfl⟩
  exact ⟨τ * σ.1, (congrArg (τ ∘ ·) σ.2).trans hτ, fun c hc => Φ.symm_apply_eq.1 (congrFun hσ ⟨c, hc⟩)⟩

omit [CharZero κ] in
theorem bijective_of_alg_hom_lem {φ : Ω →ₐ[κ] Ω} (h : AuxNs6173.Lift f.F x φ) : Function.Bijective φ := ⟨φ.injective, fun a => by
  haveI : IsAlgClosed φ.fieldRange := .of_ringEquiv Ω _ (AlgEquiv.ofInjectiveField φ).toRingEquiv
  have k : a ∈ aux_decl_224 κ φ.fieldRange := aux_lem_26977 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, p1, p2⟩ := f.aux_lem_32796 (X i)
    refine aux_sym_6566.2 (IsIntegral.isAlgebraic ⟨p.map (aeval fun j => (⟨φ (x j), subset_adjoin _ _ ⟨_, rfl⟩⟩ :
      adjoin κ (φ.fieldRange : Set Ω))).toRingHom, p1.map _, ?_⟩)
    have := congrArg (aeval x).toRingHom p2
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.eval₂_map, ← this]
    congr 1
    · refine ringHom_ext (fun c => ?_) fun j => ?_
      · exact (congrArg (algebraMap (adjoin κ (φ.fieldRange : Set Ω)) Ω) (aeval_C _ c)).trans (((aeval x).comp f.pull).commutes c).symm
      · exact (congrArg (algebraMap (adjoin κ (φ.fieldRange : Set Ω)) Ω) (aeval_X _ j)).trans ((h.app j).trans (congrArg (aeval x) (bind₁_X_right _ j)).symm)
    · exact (aeval_X _ _).symm) (aux_sym_6566.2 (h.alg a))
  rw [aux_sym_6566, adjoin_self] at k
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible k.isIntegral))
  exact c.2⟩

theorem aux_lem_14156 : auxDef_2288 := fun aux_sym_3549 _ _ _ _ _ _ _ _ _ _ d b _ h => ⟨fun _ m e => ⟨fun _ c => aux_sym_6566.1 (subset_of_eval_lem d (.aux_lem_22866 h) m e c),
  aux_lem_7875.2 ((mem_of_eval_lem_3 d h m e).imp fun _ k => ⟨subset_adjoin _ _ k.1, mt aux_lem_22276.2 k.2.1, k.2.2⟩)⟩,
  fun _ a bi => (eval_eq_zero_of_alg_hom_lem aux_sym_3549 d b h (funext a) bi).imp fun l k => ⟨k.1, fun q m e => ⟨k.2 q m e, fun _ ⟨α, β, c⟩ =>
    aux_decl_445 aux_sym_3549 m.1 (prime_of_alg_hom_lem_2 (alg_hom_bijective_lem_2 bi l) m.1) (k.2 q m e) ⟨α, β, c ▸ (aux_sym_10330 _ q α β).symm⟩⟩⟩⟩
theorem aux_lem_6974 : auxDef_1957 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h hq aux_sym_8277 e t d _ hy => (aux_lem_7875.1 t).elim fun _ k =>
  pull h.ind (funext h.app) (bijective_of_alg_hom_lem h) hq aux_sym_8277 e k.2.2 (fun c _ => aux_sym_6566.2 (h.alg c)) d hy

end
end aux_sym_10004.W
