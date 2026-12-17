import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEqZero4
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.W
open MvPolynomial IntermediateField AuxNs aux_sym_10004.AuxNs3998
open aux_sym_10583 (aux_sym_138 aux_sym_79 aux_sym_407)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x : Fin 3 → Ω} {f g : aux_sym_328 κ 2} {q : aux_sym_7951 Ω 2} {u : Ω} {φ : Ω →ₐ[κ] Ω}

structure aux_sym_1473 (g : aux_sym_328 κ 2) (x : Fin 3 → Ω) (φ : Ω →ₐ[κ] Ω) (q : aux_sym_7951 Ω 2) (u : Ω) : Prop where
  ind : AlgebraicIndependent κ x
  app : φ ∘ x = g.aux_sym_387 x
  bi : Function.Bijective φ
  prime : Prime q
  form : AuxNs781 q
  on : eval x q = 0
  one : aux_decl_138 q ⊆ aux_decl_224 κ {u}
  alg : aux_decl_138 q ⊆ aux_decl_224 κ (Set.range x)
  dvd : q ∣ up Ω g (aux_decl_78 φ q)
theorem aux_eq_lem_2494 (σ : Ω →ₐ[κ] Ω) (y : Fin 3 → κ) (q : aux_sym_7951 Ω 2) :
    eval (algebraMap κ Ω ∘ y) (aux_decl_78 σ q) = σ (eval (algebraMap κ Ω ∘ y) q) := by
  rw [← eval_eq_of_alg_hom_lem, show σ ∘ algebraMap κ Ω ∘ y = algebraMap κ Ω ∘ y from funext fun i => σ.commutes _]
theorem alg_hom_eq_lem_90 (g : aux_sym_328 κ 2) (y : Fin 3 → κ) : g.aux_sym_387 (algebraMap κ Ω ∘ y) = algebraMap κ Ω ∘ g.aux_sym_387 y :=
  funext fun i => aeval_algebraMap_apply Ω y (g.F i)
theorem aux_decl_209 {A B : aux_sym_7951 κ 2} (h : MvPolynomial.map (algebraMap κ Ω) A ∣ MvPolynomial.map (algebraMap κ Ω) B) : A ∣ B := by
  classical
  obtain ⟨r, hr⟩ := h
  obtain ⟨π, hπ⟩ := (Algebra.linearMap κ Ω).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap κ Ω).injective)
  refine ⟨∑ β ∈ r.support, monomial β (π (r.coeff β)), MvPolynomial.ext _ _ fun α => ?_⟩
  have e := congrArg (fun p => π (p.coeff α)) hr
  simp only [coeff_mul, coeff_map, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul] at e
  rw [coeff_mul]
  refine (LinearMap.congr_fun hπ _).symm.trans (e.trans (Finset.sum_congr rfl fun p _ => congrArg _ ?_))
  by_cases h : r.coeff p.2 = 0 <;> simp [coeff_sum, coeff_monomial, h]
variable [IsAlgClosed κ]
theorem lo (g : aux_sym_328 κ 2) {p p' : aux_sym_7951 κ 2} (h : ∀ a, p ∣ g.pull a → p' ∣ a) {y : Fin 3 → κ} (e : eval y p' = 0) :
    ∃ z, eval z p = 0 ∧ g.aux_sym_387 z = y := by
  have key : ∀ (A B : Type) [CommRing A] [CommRing B] (j : A →+* B), j.IsIntegral → ∀ (P : Ideal A) [P.IsMaximal] (I : Ideal B),
      I.comap j ≤ P → ∃ Q ≥ I, Q.IsMaximal ∧ Q.comap j = P := fun A B _ _ j hj P _ I h => by
    letI := j.toAlgebra
    haveI : Algebra.IsIntegral A B := ⟨hj⟩
    obtain ⟨Q, a, b, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P I h
    exact ⟨Q, a, Ideal.isMaximal_of_isIntegral_of_isMaximal_comap j hj Q (by rw [show Q.comap j = P from c]; infer_instance), c⟩
  obtain ⟨Q, a, b, c⟩ := key _ _ _ g.aux_lem_32796 (vanishingIdeal κ {y}) (Ideal.span {p}) fun A hA =>
    (mem_vanishingIdeal_singleton_iff _ _).2 (aux_decl_63 (h A (Ideal.mem_span_singleton.1 hA)) e)
  obtain ⟨z, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 b
  refine ⟨z, (mem_vanishingIdeal_singleton_iff _ _).1 (a (Ideal.mem_span_singleton_self p)), funext fun i => ?_⟩
  have := (mem_vanishingIdeal_singleton_iff _ _).1 (c.ge ((mem_vanishingIdeal_singleton_iff y (X i - C (y i))).2 (by simp)))
  simpa [sub_eq_zero] using (g.aeval_eq_lem_87 z _).symm.trans this
theorem aux_sym_860 (aux_sym_3549 : algHomPrimeDef_11) {E H : aux_sym_7951 κ 2} (hE : Prime E) (aux_sym_9634 : AuxNs781 E) (H0 : H ≠ 0) {S : Set ℕ} (hS : S.Infinite)
    (h : ∀ n ∈ S, E ∣ (f.pow n).pull H) : AuxNs3358 f E := by
  choose P p1 p2 aux_sym_838 using fun n => (aux_sym_3549.1 κ 2 (f.pow n)).1 E hE
  obtain ⟨a, -, b, -, lt, e⟩ := hS.exists_lt_map_eq_of_mapsTo (f := fun n => Associates.mk (P n))
    (fun n hn => Associates.mk_dvd_mk.2 ((aux_sym_838 n H).1 (h n hn))) (aux_lem_12998 H0)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt lt
  refine ⟨aux_sym_9634, fun E' h1 h2 => ⟨P a, a, ⟨p1 a, p2 a aux_sym_9634, c + 1, c.succ_pos, (aux_sym_838 a _).1 ?_⟩, h2.trans ((aux_sym_838 a _).2 dvd_rfl)⟩⟩
  rw [← aux_sym_328.aux_eq_lem_10283, ← aux_sym_328.aux_eq_lem_181]
  exact (aux_sym_838 _ _).2 (Associates.mk_eq_mk_iff_associated.1 e).symm.dvd
variable [CharZero κ]
theorem aux_sym_27 [AuxNs699 κ Ω] (v : aux_sym_9762 κ Ω) {p : aux_sym_7951 Ω 2} (h : AuxNs781 p) : ∃ (n : ℤ) (r : aux_sym_7951 κ 2), AuxNs781 r ∧ (∀ α, v.aux_sym_10637 (p.coeff α) n) ∧
    (∃ α ∈ p.support, v.aux_sym_61 (p.coeff α) = n) ∧ ∀ y, v.aux_sym_10637 (eval (algebraMap κ Ω ∘ y) p) n ∧
      (v.aux_sym_10637 (eval (algebraMap κ Ω ∘ y) p) (n + 1) ↔ eval y r = 0) := by
  classical
  obtain ⟨β, hβ, m⟩ := p.support.exists_min_image (fun α => v.aux_sym_61 (p.coeff α)) (support_nonempty.2 h.1)
  have aux_sym_3389 := mem_support_iff.1 hβ
  have ge : ∀ α, v.aux_sym_10637 (p.coeff α) (v.aux_sym_61 (p.coeff β)) := fun α => (v.aux_sym_6017).2 ((em _).imp_right fun c => m α (mem_support_iff.2 c))
  have sc : ∀ a n, v.aux_sym_10637 ((p.coeff β)⁻¹ * a) n ↔ v.aux_sym_10637 a (v.aux_sym_61 (p.coeff β) + n) := fun a n => by
    rw [aux_sym_9762.aux_iff_lem_531 (inv_ne_zero aux_sym_3389), aux_sym_9762.aux_eq_lem_15486, sub_neg_eq_add, add_comm]
  choose c hc using fun α => v.aux_lem_9818 ((sc _ 0).2 (by simpa using ge α))
  have c1 : c β = 1 := (sub_eq_zero.1 ((v.alg_hom_iff_lem_12).1 (by simpa [aux_sym_3389] using hc β))).symm
  refine ⟨_, ∑ α ∈ p.support, monomial α (c α), (AuxNs781.mvpoly_eq_lem_164 (.sum _ _ _ fun α a => isHomogeneous_monomial _
    (by_contra fun n => mem_support_iff.1 a (h.2.coeff_eq_zero n))) fun e => ?_).1, ge, ⟨β, hβ, rfl⟩, fun y => ?_⟩
  · simpa [coeff_sum, coeff_monomial, aux_sym_3389, c1] using congrArg (·.coeff β) e
  have k : v.aux_sym_10637 ((p.coeff β)⁻¹ * eval (algebraMap κ Ω ∘ y) p - algebraMap κ Ω (eval y (∑ α ∈ p.support, monomial α (c α)))) 1 := by
    convert aux_sym_9762.aux_sym_10637.aux_sym_39 fun α (_ : α ∈ p.support) => (hc α).smul (∏ i, y i ^ α i) using 1
    rw [eval_eq', map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by simp [eval_monomial, Algebra.smul_def]; ring
  generalize eval y (∑ α ∈ p.support, monomial α (c α)) = d at k ⊢
  rw [← sc, ← v.alg_hom_iff_lem_12]
  exact ⟨by simpa using (sc _ 0).1 (by simpa using (k.mono zero_le_one).add (v.aux_sym_1816 d)),
    fun a => by simpa using a.aux_sym_60 k, fun a => by simpa using k.add a⟩
variable [IsAlgClosed Ω]
theorem aux_sym_1473.aux_decl_16 (aux_sym_3549 : algHomPrimeDef_11) (w : aux_sym_1473 g x φ q u) (y : Fin 3 → κ) (h : eval (algebraMap κ Ω ∘ g.aux_sym_387 y) q = 0) :
    eval (algebraMap κ Ω ∘ y) q = 0 := by
  have p := prime_of_alg_hom_lem_2 w.bi w.prime
  obtain ⟨r, r1, r2, aux_sym_1252⟩ := aux_lem_9106 (algebraMap κ Ω ∘ y) (up Ω g (aux_decl_78 φ q)) ((aux_sym_10091 Ω g).mvpoly_eq_lem_14 (aux_lem_3786 _ w.form).1).1.1
    ((aux_eq_lem_1156 g _ _).trans (by rw [alg_hom_eq_lem_90, aux_eq_lem_2494, h, map_zero]))
  obtain ⟨s, s1, -, s2⟩ := (aux_sym_3549.1 Ω 2 (aux_sym_10091 Ω g)).1 r r1
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := lo (aux_sym_10091 Ω g) (fun a => (s2 a).1) (y := g.aux_sym_387 x) (aux_decl_63 (s1.associated_of_dvd p ((s2 _).1 r2)).symm.dvd (by
    rw [← w.app, eval_eq_of_alg_hom_lem, w.on, map_zero]))
  rw [aux_eq_lem_6475] at aux_sym_619
  obtain ⟨σ, rfl, k⟩ := pull w.ind w.app w.bi w.prime w.form w.on w.one w.alg w.dvd aux_sym_619
  have a := aux_sym_5438 (u := φ u) (.aux_lem_22866 (w.ind.map' (f := σ.toAlgHom) σ.injective)) r1 (prime_of_alg_hom_lem_2 (σ := σ.toAlgHom) σ.bijective w.prime) aux_sym_7014
    (by rw [eval_eq_of_alg_hom_lem, w.on, map_zero]) p (aux_lem_3786 _ w.form).1
    (subset_of_alg_hom_lem_3 φ w.one) r2 ((_root_.map_dvd _ w.dvd).trans
      (((aux_lem_10481 p.ne_zero subset_rfl).up g).aux_sym_148 _ (by rintro _ ⟨α, β, rfl⟩; rw [aux_sym_10330]; exact k _ ⟨α, β, rfl⟩)).dvd)
  exact (map_eq_zero σ.toAlgHom).1 ((aux_eq_lem_2494 _ y q).symm.trans (aux_decl_63 a.dvd aux_sym_1252))

theorem aux_sym_1473.aux_decl_413 (aux_sym_3549 : algHomPrimeDef_11) (den : AuxNs6173.auxDef_4243) (d2 : 2 ≤ f.d) {l : ℕ} (aux_sym_7933 : 0 < l) (w : aux_sym_1473 (f.pow l) x φ q u) : auxDef_4963 f := by
  classical
  have aux_sym_6833 := aux_lem_24133 (.aux_lem_22866 w.ind) w.form w.on
  obtain ⟨t, t1, t2⟩ := Set.not_subset.1 aux_sym_6833
  haveI := (aux_lem_7397 q).to_subtype
  haveI : AuxNs699 κ (adjoin κ (aux_decl_138 q)) := aux_lem_17649 (fun c : aux_decl_138 q => ⟨c, subset_adjoin _ _ c.2⟩)
    (map_injective (adjoin κ (aux_decl_138 q)).val (by
      rw [adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]; exact congrArg _ Subtype.range_coe))
    (aux_lem_7875.2 ⟨t, subset_adjoin _ _ t1, mt aux_lem_22276.2 t2, w.one.trans (aux_lem_26977 (Set.singleton_subset_iff.2 (by
      simpa using Matroid.mem_closure_insert t2 (by simpa using w.one t1))))⟩).le (t := ⟨t, subset_adjoin _ _ t1⟩)
    fun c => t2 (aux_lem_22276.2 (c.algebraMap (A := Ω)))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : adjoin κ (aux_decl_138 q) →ₐ[κ] adjoin κ (aux_decl_138 q), ∀ a, (ψ a : Ω) = φ a :=
    ⟨(φ.comp (adjoin κ (aux_decl_138 q)).val).codRestrict (adjoin κ (aux_decl_138 q)).toSubalgebra fun a =>
      (adjoin_le_iff (T := (adjoin κ (aux_decl_138 q)).comap φ)).2 (by
        rintro _ ⟨α, β, rfl⟩
        exact aux_decl_445 aux_sym_3549 w.prime (prime_of_alg_hom_lem_2 w.bi w.prime) w.dvd ⟨α, β, (aux_sym_10330 _ q α β).symm⟩) a.2, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 w.form.1
  obtain ⟨Q, hQ⟩ : C (q.coeff β)⁻¹ * q ∈ Set.range (MvPolynomial.map (algebraMap (adjoin κ (aux_decl_138 q)) Ω)) :=
    mem_range_map_iff_coeffs_subset.2 fun a ha => by
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
      exact ⟨⟨_, subset_adjoin _ _ ⟨α, β, rfl⟩⟩, by rw [coeff_C_mul, ← div_eq_inv_mul]; rfl⟩
  have aQ : Associated (MvPolynomial.map (algebraMap _ Ω) Q) q := hQ ▸ associated_unit_mul_left _ _ ((inv_ne_zero hβ).isUnit.map C)
  clear hQ
  generalize adjoin κ (aux_decl_138 q) = L at *
  have aux_sym_3294 : AuxNs781 Q := (AuxNs781.mvpoly_eq_lem_164 (.of_map (algebraMap L Ω).injective (w.form.aux_sym_339 aQ.dvd).2) fun z =>
    aQ.ne_zero_iff.2 w.form.1 (by rw [z, map_zero])).1
  have ev : ∀ y, eval (algebraMap κ L ∘ y) Q = 0 ↔ eval (algebraMap κ Ω ∘ y) q = 0 := fun y => by
    rw [← map_eq_zero (algebraMap L Ω), map_eval]
    exact ⟨aux_decl_63 aQ.dvd, aux_decl_63 aQ.symm.dvd⟩
  obtain ⟨R, hR⟩ : Q ∣ up L (f.pow l) (aux_decl_78 ψ Q) := aux_decl_209 (Ω := Ω) (aQ.dvd.trans (w.dvd.trans ((_root_.map_dvd _
    (_root_.map_dvd _ aQ.symm.dvd)).trans (dvd_of_eq (by
      simp only [up, map_bind₁, MvPolynomial.map_map]
      congr 3
      exact RingHom.ext fun a => (hψ a).symm)))))
  have aux_sym_10732 : AuxNs781 R := AuxNs781.aux_sym_339 (AuxNs781.mvpoly_eq_lem_164 ((aux_sym_10091 L (f.pow l)).aux_lem_10327 (aux_lem_3786 (ψ : L →+* L) aux_sym_3294).1.2)
    fun e => by
      obtain ⟨z, hz⟩ := not_forall.1 fun h : ∀ z, eval (algebraMap κ Ω ∘ z) q = 0 => w.form.1 (funext_set
        (fun _ => Set.range (algebraMap κ Ω)) (fun _ => Set.infinite_range_of_injective (algebraMap κ Ω).injective) fun z hz => by
          choose z' hz' using fun i => hz i trivial
          exact (funext hz' : algebraMap κ Ω ∘ z' = z) ▸ h z')
      refine hz (w.aux_decl_16 aux_sym_3549 z ((ev _).1 ((map_eq_zero ψ).1 ?_)))
      rw [← aux_eq_lem_2494, ← alg_hom_eq_lem_90, ← aux_eq_lem_1156]
      exact (congrArg _ e).trans (map_zero _)).1 (Dvd.intro_left Q hR.symm)
  choose n r r1 r2 aux_sym_1252 aux_sym_8663 using fun v : aux_sym_9762 κ L => aux_sym_27 v aux_sym_3294
  have step : ∀ v y, eval y (r v) = 0 → eval ((f.pow l).aux_sym_387 y) (r (aux_sym_81 ψ v)) = 0 := fun v y h => by
    obtain ⟨m, s, s1, -, -, s2⟩ := aux_sym_27 v aux_sym_10732
    have e : ∀ y, ψ (eval (algebraMap κ L ∘ (f.pow l).aux_sym_387 y) Q) = eval (algebraMap κ L ∘ y) Q * eval (algebraMap κ L ∘ y) R :=
      fun y => by rw [← aux_eq_lem_2494, ← alg_hom_eq_lem_90, ← aux_eq_lem_1156, hR, map_mul]
    obtain ⟨z, hz⟩ := not_forall.1 fun h : ∀ z, eval z (r v * s) = 0 => ((r1 v).mul s1).1 (MvPolynomial.funext h)
    rw [map_mul, mul_eq_zero, not_or, ← (aux_sym_8663 v z).2, ← (s2 z).2] at hz
    have le : aux_sym_204 ψ v * n (aux_sym_81 ψ v) ≤ n v + m := not_lt.1 fun c => hz.2 (aux_sym_9762.aux_sym_10637.aux_lem_43
      ((e z ▸ (iff_of_alg_hom_lem_15 ψ v _ _).2 (aux_sym_8663 _ _).1).mono (by omega)) hz.1)
    have := e y ▸ ((aux_sym_8663 v y).2.2 h).mul (s2 y).1
    rw [aux_sym_9762.aux_sym_6017, aux_eq_lem_12350, map_eq_zero] at this
    exact (aux_sym_8663 _ _).2.1 ((aux_sym_9762.aux_sym_6017 _).2 (this.imp_right fun c => lt_of_mul_lt_mul_left (by omega) (Int.natCast_nonneg (aux_sym_204 ψ v))))
  have zero : ∀ a : L, Transcendental κ a → ∃ v : aux_sym_9762 κ L, 0 < v.aux_sym_61 a := fun a ha => by_contra fun c =>
    (aux_lem_386 ha).ne' (Int.natCast_eq_zero.1 ((sum_eq_lem_78 a).symm.trans
      (finsum_eq_zero_of_forall_eq_zero fun v => max_eq_right (not_lt.1 fun h => c ⟨v, h⟩))))
  obtain ⟨v₀, -⟩ := zero _ (AuxNs699.out (k := κ) (Φ := L)).choose_spec.1
  intro G aux_sym_4746
  obtain ⟨y, a, b, lt, cyc, hy⟩ := den κ (Fin 3) _ (f.pow l).F ⟨(f.aux_eq_lem_5288 l).symm ▸ d2.trans (Nat.le_self_pow aux_sym_7933.ne' _),
    (f.pow l).hom, (f.pow l).aux_sym_8135⟩ _ (mul_ne_zero aux_sym_4746 (r1 v₀).1)
  change (f.pow l).aux_sym_387^[a] y = (f.pow l).aux_sym_387^[b] y at cyc
  rw [map_mul, mul_ne_zero_iff] at hy
  have nb : ∀ i, eval (algebraMap κ L ∘ (f.pow l).aux_sym_387^[i] y) Q ≠ 0 := fun i => by
    induction i with
    | zero => exact fun e => hy.2 ((aux_sym_8663 v₀ y).2.1 (e.symm ▸ v₀.aux_sym_9741 _))
    | succ i ih => rw [Function.iterate_succ_apply']; exact fun e => ih ((ev _).2 (w.aux_decl_16 aux_sym_3549 _ ((ev _).1 e)))
  have fin : (⋃ i < a, {v | eval ((f.pow l).aux_sym_387^[i] y) (r v) = 0}).Finite := (Set.finite_lt_nat a).biUnion fun i _ =>
    ((aux_ne_zero_lem_172 _).union (Q.support.finite_toSet.biUnion fun α _ => aux_ne_zero_lem_172 (Q.coeff α))).subset fun v aux_sym_6589 =>
      or_iff_not_imp_left.2 fun c => by
        obtain ⟨α, h1, h2⟩ := aux_sym_1252 v
        have := (v.aux_iff_lem_29 (nb i)).1 ((aux_sym_8663 v _).2.2 aux_sym_6589)
        rw [not_not.1 c] at this
        exact Set.mem_biUnion h1 (show v.aux_sym_61 _ ≠ 0 by omega)
  have aux_sym_6918 : eval (algebraMap κ L ∘ y) Q ≠ 0 := nb 0
  obtain ⟨α, hα⟩ : ∃ α, Transcendental κ (eval (algebraMap κ L ∘ y) Q / Q.coeff α) := not_forall.1 fun h => aux_sym_6833 (by
    rintro _ ⟨α, β, rfl⟩
    rw [aux_eq_lem_10600 aQ, coeff_map, coeff_map, ← map_div₀, ← div_div_div_cancel_left' _ _ aux_sym_6918, div_eq_mul_inv (_ / _)]
    exact aux_lem_22276.2 (((h β).mul (h α).inv).algebraMap))
  obtain ⟨v, aux_sym_6589⟩ := zero _ hα
  have a0 : Q.coeff α ≠ 0 := fun e => by simp [e] at aux_sym_6589
  rw [v.aux_eq_lem_10546 aux_sym_6918 a0] at aux_sym_6589
  obtain ⟨E, e1, e2, aux_sym_7858⟩ := aux_lem_9106 y (r v) (r1 v).1 ((aux_sym_8663 v y).2.1 ((v.aux_iff_lem_29 aux_sym_6918).2 (by
    have := (v.aux_iff_lem_29 a0).1 (r2 v α); omega)))
  have it : ∀ i z, eval z E = 0 → eval ((f.pow l).aux_sym_387^[i] z) (r ((aux_sym_81 ψ)^[i] v)) = 0 := fun i z h => by
    induction i with
    | zero => exact aux_decl_63 e2 h
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact step _ _ ih
  have low : ∀ i, ∃ j < a, (f.pow l).aux_sym_387^[i] y = (f.pow l).aux_sym_387^[j] y := fun i => by
    induction i with
    | zero => exact ⟨0, by omega, rfl⟩
    | succ i ih =>
      obtain ⟨j, h, e⟩ := ih
      rw [Function.iterate_succ_apply', e, ← Function.iterate_succ_apply' (f.pow l).aux_sym_387]
      exact (Nat.succ_le_of_lt h).eq_or_lt.elim (fun c => ⟨b, lt, c.symm ▸ cyc⟩) fun c => ⟨_, c, rfl⟩
  refine ⟨E, e1, aux_sym_860 aux_sym_3549 e1 ((r1 v).aux_sym_339 e2) (Finset.prod_ne_zero_iff.2 fun v (_ : v ∈ fin.toFinset) => (r1 v).1)
    (Set.infinite_range_of_injective (mul_right_injective₀ aux_sym_7933.ne')) ?_, fun d => hy.1 (aux_decl_63 d aux_sym_7858)⟩
  rintro _ ⟨i, rfl⟩
  haveI := (Ideal.span_singleton_prime e1.ne_zero).2 e1
  refine Ideal.mem_span_singleton.1 ((IsPrime.vanishingIdeal_zeroLocus (K := κ) _).le fun z hz => ?_)
  obtain ⟨j, h, e⟩ := low i
  rw [aux_sym_328.aeval_eq_lem_87, aux_sym_328.aux_eq_lem_9012, Function.iterate_mul, ← funext (f.aux_eq_lem_9012 (L := κ) l)]
  exact aux_decl_63 (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 (Set.mem_biUnion h (show eval _ _ = 0 from e ▸ it i y aux_sym_7858))))
    (it i z (hz E (Ideal.mem_span_singleton_self E)))

end
end aux_sym_10004.W
