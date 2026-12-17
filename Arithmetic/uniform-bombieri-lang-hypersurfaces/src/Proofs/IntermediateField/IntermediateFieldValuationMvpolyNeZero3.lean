import Proofs.IntermediateField.IntermediateFieldValuationMvpolyDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField Filter AuxNs Pointwise Classical
noncomputable section
variable {κ Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ]

variable [CharZero κ] [Algebra.EssFiniteType κ Φ] {l l' : List (Finset Φ)} {a b : Finset Φ} {t : ℕ}

theorem poly_coeff_ne_zero_of_finset_lem {R α : Type} [CommRing R] (s : Finset α) (p : α → Polynomial R)
    (h : ∃ j ∈ s, p j ≠ 0) : ∃ (e : ℕ) (q : α → Polynomial R), (∀ i ∈ s, p i = Polynomial.X ^ e * q i) ∧
      ∃ j ∈ s, (q j).coeff 0 ≠ 0 := by
  obtain ⟨j, hj, hpj, aux_sym_2099⟩ : ∃ j ∈ s, p j ≠ 0 ∧ ∀ i ∈ s, p i ≠ 0 →
      (p j).natTrailingDegree ≤ (p i).natTrailingDegree := by
    obtain ⟨j, hj, aux_sym_2099⟩ := Finset.exists_min_image (s.filter fun i => p i ≠ 0)
      (fun i => (p i).natTrailingDegree)
      (by obtain ⟨j, hj, h⟩ := h; exact ⟨j, Finset.mem_filter.2 ⟨hj, h⟩⟩)
    rw [Finset.mem_filter] at hj
    exact ⟨j, hj.1, hj.2, fun i hi hpi => aux_sym_2099 i (Finset.mem_filter.2 ⟨hi, hpi⟩)⟩
  have hdvd : ∀ i ∈ s, Polynomial.X ^ (p j).natTrailingDegree ∣ p i := by
    intro i hi
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    by_cases hpi : p i = 0
    · simp [hpi]
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd (aux_sym_2099 i hi hpi))
  have hq : ∀ i, ∃ q : Polynomial R, i ∈ s → p i = Polynomial.X ^ (p j).natTrailingDegree * q := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨q, hq⟩ := hdvd i hi
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose q hq using hq
  refine ⟨(p j).natTrailingDegree, q, fun i hi => hq i hi, j, hj, ?_⟩
  have h2 : (p j).coeff (p j).natTrailingDegree ≠ 0 :=
    (Polynomial.trailingCoeff_nonzero_iff_nonzero).2 hpj
  have h3 := Polynomial.coeff_X_pow_mul (q j) (p j).natTrailingDegree 0
  rw [zero_add, ← hq j hj] at h3
  rwa [h3] at h2

theorem poly_local_ring_of_mvpoly_lem (v : aux_sym_9762 κ Φ) {ι : Type} (x : ι → aux_sym_8634 v) (t : aux_sym_8634 v)
    (ht : IsLocalRing.residue (aux_sym_8634 v) t = 0) (q : Polynomial (MvPolynomial ι κ)) :
    IsLocalRing.residue (aux_sym_8634 v)
        (Polynomial.eval₂ (eval₂Hom ((algebraMap κ Φ).codRestrict (aux_sym_8634 v) (aux_sym_5914 v)) x) t q) =
      aeval (fun i => IsLocalRing.residue (aux_sym_8634 v) (x i)) (q.coeff 0) := by
  conv_lhs => rw [← Polynomial.divX_mul_X_add q]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, map_add, map_mul, ht,
    mul_zero, zero_add, ← RingHom.comp_apply, comp_eval₂Hom]
  rfl

theorem poly_alg_hom_of_mvpoly_lem_8 (v : aux_sym_9762 κ Φ) {ι : Type} (x : ι → aux_sym_8634 v) (t : aux_sym_8634 v)
    (P : MvPolynomial (Option ι) κ) :
    aeval (fun o => Option.elim o (t : Φ) fun i => (x i : Φ)) P =
      ((Polynomial.eval₂ (eval₂Hom ((algebraMap κ Φ).codRestrict (aux_sym_8634 v) (aux_sym_5914 v)) x) t
        (optionEquivLeft κ ι P) : aux_sym_8634 v) : Φ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp => cases n <;> simp [map_mul, hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem eq_zero_of_intermediate_field_mvpoly_lem (v : aux_sym_9762 κ Φ) {ι α : Type} (x : ι → aux_sym_8634 v) (t : aux_sym_8634 v)
    (ht : IsLocalRing.residue (aux_sym_8634 v) t = 0) (aux_sym_9449 : t ≠ 0)
    (hb : AlgebraicIndependent κ fun i => IsLocalRing.residue (aux_sym_8634 v) (x i)) (y : α → aux_sym_8634 v)
    (hy : LinearIndependent (IntermediateField.adjoin κ (Set.range fun i => IsLocalRing.residue (aux_sym_8634 v) (x i)))
      fun i => IsLocalRing.residue (aux_sym_8634 v) (y i))
    (s : Finset α) (p : α → Polynomial (MvPolynomial ι κ))
    (h : ∑ i ∈ s, Polynomial.eval₂ (eval₂Hom ((algebraMap κ Φ).codRestrict (aux_sym_8634 v) (aux_sym_5914 v)) x) t (p i) *
      y i = 0) :
    ∀ i ∈ s, p i = 0 := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  obtain ⟨e, q, hpq, j, hj, h_step_12684⟩ := poly_coeff_ne_zero_of_finset_lem s p aux_sym_8036
  have h1 : t ^ e * ∑ i ∈ s, Polynomial.eval₂ (eval₂Hom ((algebraMap κ Φ).codRestrict (aux_sym_8634 v) (aux_sym_5914 v)) x)
      t (q i) * y i = 0 := by
    rw [Finset.mul_sum, ← h]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hpq i hi, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]; ring
  have h2 := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ aux_sym_9449)
  have h3 := congrArg (IsLocalRing.residue (aux_sym_8634 v)) h2
  rw [map_sum, map_zero] at h3
  simp only [map_mul, poly_local_ring_of_mvpoly_lem v x t ht] at h3
  have hmem : ∀ r : MvPolynomial ι κ, aeval (fun i => IsLocalRing.residue (aux_sym_8634 v) (x i)) r ∈
      IntermediateField.adjoin κ (Set.range fun i => IsLocalRing.residue (aux_sym_8634 v) (x i)) := fun r =>
    IntermediateField.algebra_adjoin_le_adjoin κ _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨r, rfl⟩)
  have h4 := linearIndependent_iff'.1 hy s (fun i => ⟨_, hmem ((q i).coeff 0)⟩)
    (by simpa [Algebra.smul_def] using h3) j hj
  have h5 : aeval (fun i => IsLocalRing.residue (aux_sym_8634 v) (x i)) ((q j).coeff 0) = 0 := by
    simpa using congrArg Subtype.val h4
  exact h_step_12684 (hb (h5.trans (map_zero _).symm))

theorem ne_zero_of_intermediate_field_finset_lem {K E α : Type} [Field K] [Field E] [Algebra K E] (S : Set E) (u : Finset α)
    (g : α → IntermediateField.adjoin K S) :
    ∃ d ∈ Algebra.adjoin K S, d ≠ 0 ∧ ∀ i ∈ u, d * (g i : E) ∈ Algebra.adjoin K S := by
  induction u using Finset.induction_on with
  | empty => exact ⟨1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  | insert i u hi ih =>
    obtain ⟨d, hd, aux_sym_6653, hdu⟩ := ih
    obtain ⟨r, hr, c, hc, hrc⟩ := IntermediateField.mem_adjoin_iff_div.1 (g i).2
    by_cases hc0 : c = 0
    · refine ⟨d, hd, aux_sym_6653, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [hrc, hc0, div_zero, mul_zero]; exact Subalgebra.zero_mem _
      · exact hdu k hk
    · refine ⟨d * c, Subalgebra.mul_mem _ hd hc, mul_ne_zero aux_sym_6653 hc0, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [hrc, mul_assoc, mul_div_cancel₀ _ hc0]; exact Subalgebra.mul_mem _ hd hr
      · rw [mul_comm d c, mul_assoc]; exact Subalgebra.mul_mem _ hc (hdu k hk)

theorem local_ring_eq_zero_lem (v : aux_sym_9762 κ Φ) :
    ∃ t : aux_sym_8634 v, (t : Φ) = v.aux_sym_4795 ∧ IsLocalRing.residue (aux_sym_8634 v) t = 0 := by
  have hlt : v.val v.aux_sym_4795 < 1 := by
    rw [v.exp_eq_lem_36, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hmem : v.aux_sym_4795 ∈ aux_sym_8634 v := by
    rw [Valuation.mem_valuationSubring_iff]; exact hlt.le
  refine ⟨⟨v.aux_sym_4795, hmem⟩, rfl, ?_⟩
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have h1 : v.val v.aux_sym_4795 * v.val (w : Φ) = 1 := by
    have := congrArg (fun a : aux_sym_8634 v => v.val (a : Φ)) hw
    simpa [map_mul] using this
  have h2 : v.val (w : Φ) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 w.2
  have h3 : v.val v.aux_sym_4795 * v.val (w : Φ) ≤ v.val v.aux_sym_4795 := mul_le_of_le_one_right' h2
  rw [h1] at h3
  exact absurd (lt_of_le_of_lt h3 hlt) (lt_irrefl 1)

theorem of_intermediate_field_lem_39 {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.EssFiniteType K E]
    (F : IntermediateField K E) [Algebra.IsAlgebraic F E] : FiniteDimensional F E := by
  have : Algebra.EssFiniteType F E := Algebra.EssFiniteType.of_comp K F E
  obtain ⟨T, hT⟩ := (IntermediateField.fg_top_iff (F := F) (E := E)).mpr this
  have : FiniteDimensional F (IntermediateField.adjoin F (T : Set E)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  rw [hT] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem of_intermediate_field_finset_lem_3 {K E : Type} [Field K] [Field E] [Algebra K E] (S : Finset E)
    [FiniteDimensional (IntermediateField.adjoin K (Set.range ((↑) : S → E))) E] : Algebra.EssFiniteType K E := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := IntermediateField.adjoin K (Set.range ((↑) : S → E))) (M := E)
  apply IntermediateField.fg_top_iff.mp
  refine ⟨S ∪ Finset.univ.image f, ?_⟩
  rw [eq_top_iff]
  rintro a -
  have ha : a ∈ Submodule.span (IntermediateField.adjoin K (Set.range ((↑) : S → E))) (Set.range f) :=
    hf ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    exact IntermediateField.subset_adjoin _ _ (by simp)
  | zero => exact zero_mem _
  | add y w _ _ hy hw => exact add_mem hy hw
  | smul c y _ hy =>
    rw [Algebra.smul_def]
    refine mul_mem ?_ hy
    refine IntermediateField.adjoin.mono K _ _ ?_ c.2
    rintro _ ⟨i, rfl⟩
    simp

theorem aux_lem_31881 (v : aux_sym_9762 κ Φ) (h : Algebra.trdeg κ (AuxNs451 v) + 1 = Algebra.trdeg κ Φ) :
    Algebra.EssFiniteType κ (AuxNs451 v) := by
  have hfin : Algebra.trdeg κ (AuxNs451 v) < Cardinal.aleph0 :=
    lt_of_le_of_lt le_self_add (h ▸ trdeg_lt_aleph0 κ Φ)
  have : FinTrdeg κ (AuxNs451 v) := FinTrdeg.of_trdeg hfin
  obtain ⟨S, hS⟩ := exists_finset_isTranscendenceBasis κ (AuxNs451 v)
  let x : S → aux_sym_8634 v := fun i => Function.surjInv IsLocalRing.residue_surjective (i : AuxNs451 v)
  have hxb : (fun i => IsLocalRing.residue (aux_sym_8634 v) (x i)) = ((↑) : S → AuxNs451 v) :=
    funext fun i => Function.surjInv_eq _ _
  obtain ⟨t, aux_sym_799, ht⟩ := local_ring_eq_zero_lem v
  have aux_sym_9449 : t ≠ 0 := fun h0 => v.aux_ne_zero_lem_451 (by rw [← aux_sym_799, h0]; rfl)
  have hb : AlgebraicIndependent κ fun i => IsLocalRing.residue (aux_sym_8634 v) (x i) := hxb ▸ hS.1
  have hzi : AlgebraicIndependent κ (fun o : Option S => Option.elim o (t : Φ) fun i => (x i : Φ)) := by
    rw [AlgebraicIndependent, injective_iff_map_eq_zero]
    intro P hP
    rw [poly_alg_hom_of_mvpoly_lem_8 v x t] at hP
    have h0 := eq_zero_of_intermediate_field_mvpoly_lem v x t ht aux_sym_9449 hb (fun _ : Unit => (1 : aux_sym_8634 v))
      (linearIndependent_unique_iff.2 (by simp)) {()} (fun _ => optionEquivLeft κ S P)
      (by simp only [Finset.sum_singleton, mul_one]; exact Subtype.ext hP) () (by simp)
    exact (optionEquivLeft κ S).injective (h0.trans (map_zero _).symm)
  have hT : IsTranscendenceBasis κ (fun o : Option S => Option.elim o (t : Φ) fun i => (x i : Φ)) := by
    refine hzi.isTranscendenceBasis_of_trdeg_le_of_finite ?_
    rw [← h, Cardinal.mk_option]
    have := hS.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_id] at this
    rw [this]
  have := hT.isAlgebraic_field
  have : FiniteDimensional (IntermediateField.adjoin κ
      (Set.range fun o : Option S => Option.elim o (t : Φ) fun i => (x i : Φ))) Φ :=
    of_intermediate_field_lem_39 _
  have : FiniteDimensional (IntermediateField.adjoin κ (Set.range ((↑) : S → AuxNs451 v))) (AuxNs451 v) := by
    refine Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt (_root_.rank_le (n := Module.finrank
      (IntermediateField.adjoin κ (Set.range fun o : Option S => Option.elim o (t : Φ) fun i => (x i : Φ))) Φ)
      ?_) Cardinal.natCast_lt_aleph0)
    intro T h_step_16490
    let y : T → aux_sym_8634 v := fun i => Function.surjInv IsLocalRing.residue_surjective (i : AuxNs451 v)
    have hy : LinearIndependent (IntermediateField.adjoin κ (Set.range fun i => IsLocalRing.residue (aux_sym_8634 v) (x i)))
        fun i => IsLocalRing.residue (aux_sym_8634 v) (y i) := by
      rw [hxb]
      convert h_step_16490 using 1
      funext i
      exact Function.surjInv_eq _ _
    have hli : LinearIndependent (IntermediateField.adjoin κ
        (Set.range fun o : Option S => Option.elim o (t : Φ) fun i => (x i : Φ))) fun i => (y i : Φ) := by
      rw [linearIndependent_iff']
      intro u g hg i hi
      obtain ⟨d, hd, aux_sym_6653, hdu⟩ := ne_zero_of_intermediate_field_finset_lem _ u g
      have hP : ∀ k, ∃ P : MvPolynomial (Option S) κ, k ∈ u →
          aeval (fun o : Option S => Option.elim o (t : Φ) fun i => (x i : Φ)) P = d * (g k : Φ) := by
        intro k
        by_cases hk : k ∈ u
        · have := hdu k hk
          rw [Algebra.adjoin_range_eq_range_aeval] at this
          obtain ⟨P, hP⟩ := this
          exact ⟨P, fun _ => hP⟩
        · exact ⟨0, fun h => absurd h hk⟩
      choose P hP using hP
      have h0 := eq_zero_of_intermediate_field_mvpoly_lem v x t ht aux_sym_9449 hb y hy u (fun k => optionEquivLeft κ S (P k)) (by
        apply Subtype.ext
        rw [show ((0 : aux_sym_8634 v) : Φ) = 0 from rfl, ← mul_zero d, ← hg, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← poly_alg_hom_of_mvpoly_lem_8, hP k hk, Algebra.smul_def, IntermediateField.algebraMap_apply]
        ring) i hi
      have h1 : P i = 0 := (optionEquivLeft κ S).injective (h0.trans (map_zero _).symm)
      have h2 := hP i hi
      rw [h1, map_zero] at h2
      exact Subtype.ext ((mul_eq_zero.1 h2.symm).resolve_left aux_sym_6653)
    simpa using hli.fintype_card_le_finrank
  exact of_intermediate_field_finset_lem_3 S
theorem eq_of_list_lem_126 {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₂.get (e i) = l₁.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => rfl⟩
  | cons x _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(finSuccEquiv _).trans ((Equiv.optionCongr e).trans (finSuccEquiv _).symm), fun i => ?_⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · simpa using he k
  | swap x y l₀ =>
    refine ⟨(Equiv.swap (0 : Fin (l₀.length + 2)) 1 : _), fun i => ?_⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · refine Fin.cases ?_ (fun m => ?_) k
      · simp
      · have h1 : (Equiv.swap (0 : Fin (l₀.length + 2)) 1) m.succ.succ = m.succ.succ :=
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
            intro hm; have := congrArg Fin.val hm; simp at this)
        simp [h1]
  | trans _ _ ih1 ih2 =>
    obtain ⟨e1, h1⟩ := ih1
    obtain ⟨e2, h2⟩ := ih2
    exact ⟨e1.trans e2, fun i => by rw [Equiv.trans_apply, h2, h1]⟩

theorem of_ring_hom_lem_60 {σ σ' ι ι' L : Type} [Field L] [Fintype σ] [Fintype σ'] [Fintype ι]
    [Fintype ι'] (j : Φ →+* L) (π : σ → ι) (π' : σ' → ι') (x : σ → Φ) (x' : σ' → Φ) (lam : σ → L)
    (E : σ ≃ σ') (e : ι ≃ ι') (hπ : ∀ s, π' (E s) = e (π s)) (hx : ∀ s, x' (E s) = x s)
    (h : aux_sym_9970 j π x lam) : aux_sym_9970 j π' x' (lam ∘ E.symm) := by
  obtain ⟨hrel, hgen, aux_sym_6778⟩ := h
  refine ⟨fun i' => ?_, ?_, ?_⟩
  · rw [← hrel (e.symm i')]
    symm
    apply Finset.sum_equiv E
    · intro s
      simp [hπ, Equiv.eq_symm_apply]
    · intro s _
      simp [hx]
  · rw [EquivLike.range_comp]
    exact hgen
  · rw [← Fintype.card_congr e, ← Fintype.card_congr E]
    exact aux_sym_6778

theorem finrank_alg_hom_eq_lem_6 (h : l.Perm l') (N : ℕ)
    (hN : ∃ (L : Type) (_ : Field L) (_ : Algebra κ L) (j : Φ →ₐ[κ] L)
      (lam : (Σ i : Fin l.length, l.get i) → L), aux_sym_9970 j.toRingHom Sigma.fst (fun s => (s.2 : Φ)) lam ∧
        Module.finrank (adjoin κ (Set.range lam)) L = N) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra κ L) (j : Φ →ₐ[κ] L)
      (lam : (Σ i : Fin l'.length, l'.get i) → L), aux_sym_9970 j.toRingHom Sigma.fst (fun s => (s.2 : Φ)) lam ∧
        Module.finrank (adjoin κ (Set.range lam)) L = N := by
  obtain ⟨e, he⟩ := eq_of_list_lem_126 h
  obtain ⟨L, h_step_43354, iA, j, lam, hs, hr⟩ := hN
  let E : (Σ i : Fin l.length, l.get i) ≃ (Σ i : Fin l'.length, l'.get i) :=
    { toFun := fun s => ⟨e s.1, ⟨s.2.1, by rw [he]; exact s.2.2⟩⟩
      invFun := fun s => ⟨e.symm s.1, ⟨s.2.1, by rw [← he, e.apply_symm_apply]; exact s.2.2⟩⟩
      left_inv := fun s => Sigma.subtype_ext (by simp) rfl
      right_inv := fun s => Sigma.subtype_ext (by simp) rfl }
  refine ⟨L, h_step_43354, iA, j, lam ∘ E.symm,
    of_ring_hom_lem_60 _ _ _ _ _ _ E e (fun s => rfl) (fun s => rfl) hs, ?_⟩
  rw [EquivLike.range_comp]
  exact hr

theorem aux_eq_lem_3054 (h : l.Perm l') : finrankAlgHomFinsetDef κ l = finrankAlgHomFinsetDef κ l' := by
  unfold finrankAlgHomFinsetDef
  have hlen := h.length_eq
  have hmem : (∀ c ∈ l, AuxNs1109 c) ↔ (∀ c ∈ l', AuxNs1109 c) := by simp only [h.mem_iff]
  by_cases hc : Algebra.trdeg κ Φ = l.length ∧ ∀ c ∈ l, AuxNs1109 c
  · have hc' : Algebra.trdeg κ Φ = l'.length ∧ ∀ c ∈ l', AuxNs1109 c :=
      ⟨by rw [← hlen]; exact hc.1, hmem.1 hc.2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc')]
    congr 1
    ext N
    exact ⟨fun hN => finrank_alg_hom_eq_lem_6 h N hN, fun hN => finrank_alg_hom_eq_lem_6 h.symm N hN⟩
  · have hc' : ¬ (Algebra.trdeg κ Φ = l'.length ∧ ∀ c ∈ l', AuxNs1109 c) :=
      fun h' => hc ⟨by rw [hlen]; exact h'.1, hmem.2 h'.2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc')]
omit [CharZero κ] [Algebra.EssFiniteType κ Φ] in
theorem aux_eq_zero_lem_778 (h : Algebra.trdeg κ Φ ≠ l.length) : finrankAlgHomFinsetDef κ l = 0 := by
  unfold finrankAlgHomFinsetDef
  split_ifs with h1
  · exact absurd h1.1 h
  · rfl
theorem finrank_eq_of_alg_hom_finset_lem (L : Type) [Field L] [Algebra κ L] (j : Φ →ₐ[κ] L)
    (lam : (Σ i : Fin ([] : List (Finset Φ)).length, ([] : List (Finset Φ)).get i) → L)
    (h : aux_sym_9970 j.toRingHom Sigma.fst (fun s => (s.2 : Φ)) lam) :
    Module.finrank (adjoin κ (Set.range lam)) L = Module.finrank κ Φ := by
  have hr : Set.range lam = ∅ := by
    rw [Set.range_eq_empty_iff]
    exact ⟨fun s => Fin.elim0 s.1⟩
  have hgen := h.gen
  rw [hr, Set.union_empty] at hgen
  have hsurj : Function.Surjective j := by
    intro y
    have hy : y ∈ Subfield.closure (Set.range j.toRingHom) := by rw [hgen]; exact Subfield.mem_top y
    have hc : Subfield.closure (Set.range j.toRingHom) = j.toRingHom.fieldRange := by
      rw [← RingHom.coe_fieldRange]; exact Subfield.closure_eq _
    rw [hc] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, hx⟩
  have hbot : adjoin κ (Set.range lam) = ⊥ := by
    rw [hr]; exact IntermediateField.adjoin_empty κ L
  have key : ∀ E : IntermediateField κ L, E = ⊥ → Module.finrank E L = Module.finrank κ L := by
    rintro E rfl; exact IntermediateField.finrank_bot'
  rw [key _ hbot]
  exact (AlgEquiv.ofBijective j ⟨j.injective, hsurj⟩).toLinearEquiv.finrank_eq.symm
theorem finrank_finset_eq_lem_2 : finrankAlgHomFinsetDef κ ([] : List (Finset Φ)) = Module.finrank κ Φ := by
  unfold finrankAlgHomFinsetDef
  by_cases ht : Algebra.trdeg κ Φ = (([] : List (Finset Φ)).length : Cardinal)
  · have hc : Algebra.trdeg κ Φ = (([] : List (Finset Φ)).length : Cardinal) ∧
        ∀ c ∈ ([] : List (Finset Φ)), AuxNs1109 c := ⟨ht, fun c hc => by simp at hc⟩
    rw [if_pos hc]
    have h_step_10179 : {N | ∃ (L : Type) (_ : Field L) (_ : Algebra κ L) (j : Φ →ₐ[κ] L)
        (lam : (Σ i : Fin ([] : List (Finset Φ)).length, ([] : List (Finset Φ)).get i) → L),
        aux_sym_9970 j.toRingHom Sigma.fst (fun s => (s.2 : Φ)) lam ∧
          Module.finrank (adjoin κ (Set.range lam)) L = N} = {Module.finrank κ Φ} := by
      ext N
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨L, _, _, j, lam, hs, rfl⟩
        exact finrank_eq_of_alg_hom_finset_lem L j lam hs
      · rintro rfl
        let lam : (Σ i : Fin ([] : List (Finset Φ)).length, ([] : List (Finset Φ)).get i) → Φ :=
          fun s => Fin.elim0 s.1
        have hs : aux_sym_9970 (AlgHom.id κ Φ).toRingHom Sigma.fst (fun s => (s.2 : Φ)) lam := by
          refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
          · refine eq_top_iff.2 fun y _ => Subfield.subset_closure (Or.inl ⟨y, rfl⟩)
          · have h1 : Fintype.card (Σ i : Fin ([] : List (Finset Φ)).length, ([] : List (Finset Φ)).get i) = 0 :=
              Fintype.card_eq_zero_iff.2 ⟨fun s => Fin.elim0 s.1⟩
            have h2 : Fintype.card (Fin ([] : List (Finset Φ)).length) = 0 := by simp
            rw [h1, h2, Nat.cast_zero, add_zero]
            have : Algebra.IsAlgebraic (AlgHom.id κ Φ).toRingHom.fieldRange Φ := by
              refine ⟨fun x => ?_⟩
              have hx : x ∈ (AlgHom.id κ Φ).toRingHom.fieldRange := ⟨x, rfl⟩
              have : algebraMap ((AlgHom.id κ Φ).toRingHom.fieldRange) Φ ⟨x, hx⟩ = x := rfl
              rw [← this]
              exact isAlgebraic_algebraMap _
            exact _root_.trdeg_eq_zero
        exact ⟨Φ, inferInstance, inferInstance, AlgHom.id κ Φ, lam, hs, finrank_eq_of_alg_hom_finset_lem Φ _ lam hs⟩
    rw [h_step_10179, csSup_singleton]
  · rw [if_neg (fun h => ht h.1)]
    symm
    apply Module.finrank_of_not_finite
    intro hfin
    apply ht
    have : Algebra.IsAlgebraic κ Φ := Algebra.IsIntegral.isAlgebraic
    rw [_root_.trdeg_eq_zero]
    simp
theorem card_le_of_intermediate_field_finrank_lem {L σ : Type} [Field L] [Algebra κ L] [Fintype σ] (lam : σ → L) (s0 : σ)
    (h0 : lam s0 = 0) (hpos : 0 < Module.finrank (IntermediateField.adjoin κ (Set.range lam)) L) :
    Algebra.trdeg κ L ≤ ((Fintype.card σ - 1 : ℕ) : Cardinal) := by
  have : Module.Finite (IntermediateField.adjoin κ (Set.range lam)) L := Module.finite_of_finrank_pos hpos
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range lam)) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp inferInstance
  have he : Algebra.adjoin κ (Set.range lam) = Algebra.adjoin κ (Set.range lam \ {0}) := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      by_cases hx0 : x = 0
      · rw [hx0]; exact Subalgebra.zero_mem _
      · exact Algebra.subset_adjoin ⟨hx, hx0⟩
    · exact Algebra.adjoin_mono Set.sdiff_subset
  rw [he] at h1
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk κ (Set.range lam \ {0})).trans ?_
  have hsub : Set.range lam \ {0} ⊆ ((Finset.univ.erase s0).image lam : Finset L) := by
    rintro x ⟨⟨s, rfl⟩, hx⟩
    have hs : s ≠ s0 := by
      rintro rfl
      exact hx h0
    simp only [Finset.coe_image, Finset.coe_erase, Finset.coe_univ]
    exact ⟨s, ⟨Set.mem_univ _, hs⟩, rfl⟩
  refine (Cardinal.mk_le_mk_of_subset hsub).trans ?_
  rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset]
  exact_mod_cast (Finset.card_image_le).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl)

theorem le_of_alg_hom_lem_77 {L : Type} [Field L] [Algebra κ L] (j : Φ →ₐ[κ] L) :
    Algebra.trdeg κ Φ + Algebra.trdeg j.toRingHom.fieldRange L ≤ Algebra.trdeg κ L := by
  have e := AlgEquiv.ofInjectiveField j
  have h1 := _root_.trdeg_add_le (R := κ) (S := j.fieldRange) (A := L)
  have h2 : Algebra.trdeg κ Φ = Algebra.trdeg κ j.fieldRange := by
    rw [← AlgHom.fieldRange_toSubalgebra] at e
    exact e.trdeg_eq
  rw [h2]
  exact h1

theorem aux_eq_zero_lem_1179 (g : Φ) : finrankAlgHomFinsetDef κ ({g} :: l) = 0 := by
  unfold finrankAlgHomFinsetDef
  split_ifs with hc
  · apply Nat.eq_zero_of_le_zero
    apply csSup_le'
    rintro N ⟨L, _, _, j, lam, hs, rfl⟩
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    let s0 : (Σ i : Fin ({g} :: l).length, (({g} :: l).get i)) :=
      ⟨⟨0, Nat.succ_pos _⟩, ⟨g, Finset.mem_singleton_self g⟩⟩
    obtain ⟨x, hx, hx0⟩ := hc.2 {g} List.mem_cons_self
    have hg : g ≠ 0 := by
      rw [Finset.mem_singleton] at hx
      rw [← hx]
      exact hx0
    have h0 : lam s0 = 0 := by
      have hr := hs.rel ⟨0, Nat.succ_pos _⟩
      have aux_sym_2417 : ∀ (p : (Σ i : Fin ({g} :: l).length, (({g} :: l).get i)) → Prop) {_ : DecidablePred p} (s),
          s ∈ Finset.univ.filter p ↔ p s := by
        intro p _ s
        simp
      have hr' : lam s0 * j g = 0 := by
        rw [← hr]
        symm
        refine Finset.sum_eq_single_of_mem s0 ?_ ?_
        · exact (aux_sym_2417 _ _).2 rfl
        rintro ⟨i, y⟩ hb aux_sym_8036
        exfalso
        apply aux_sym_8036
        have hi : i = ⟨0, Nat.succ_pos _⟩ := (aux_sym_2417 _ _).1 hb
        subst hi
        obtain ⟨y, hy⟩ := y
        have hy' : y = g := Finset.mem_singleton.1 hy
        subst hy'
        rfl
      have hj : j g ≠ 0 := (map_ne_zero j).2 hg
      exact (mul_eq_zero.1 hr').resolve_right hj
    have hle := card_le_of_intermediate_field_finrank_lem lam s0 h0 aux_sym_8036
    have aux_sym_1561 := le_of_alg_hom_lem_77 j
    have ht := hs.trdeg
    rw [hc.1] at aux_sym_1561
    have key : ((Fintype.card (Σ i : Fin ({g} :: l).length, (({g} :: l).get i)) : ℕ) : Cardinal) ≤
        ((Fintype.card (Σ i : Fin ({g} :: l).length, (({g} :: l).get i)) - 1 : ℕ) : Cardinal) := by
      rw [← ht, Fintype.card_fin, add_comm]
      exact aux_sym_1561.trans hle
    have aux_sym_4918 := Nat.cast_le.1 key
    have hp : 0 < Fintype.card (Σ i : Fin ({g} :: l).length, (({g} :: l).get i)) := Fintype.card_pos_iff.2 ⟨s0⟩
    omega
  · rfl
theorem aux_eq_lem_13069 {k k' E F : Type} [Field k] [Field k'] [Field E] [Field F] [Algebra k E]
    [Algebra k' F] (j : E → F) (hj0 : j 0 = 0) (hj : ∀ x, x ≠ 0 → j x ≠ 0) (w : aux_sym_9762 k' F) (v : aux_sym_9762 k E)
    (h : ∀ x, w.aux_sym_61 (j x) = v.aux_sym_61 x) (x : E) : w.val (j x) = v.val x := by
  by_cases hx : x = 0
  · subst hx
    rw [hj0, map_zero, map_zero]
  · rw [w.aux_lem_611 (hj x hx), v.aux_lem_611 hx, h]

theorem eq_of_finset_lem_390 {k k' E F : Type} [Field k] [Field k'] [Field E] [Field F] [Algebra k E]
    [Algebra k' F] (j : E → F) (hj0 : j 0 = 0) (hj : ∀ x, x ≠ 0 → j x ≠ 0) (w : aux_sym_9762 k' F) (v : aux_sym_9762 k E)
    (h : ∀ x, w.aux_sym_61 (j x) = v.aux_sym_61 x) (a : Finset E) : aux_sym_308 w (a.image j) = aux_sym_308 v a := by
  unfold aux_sym_308
  rw [Finset.sup_image]
  congr 1
  exact Finset.sup_congr rfl fun x _ => aux_eq_lem_13069 j hj0 hj w v h x

theorem aux_eq_lem_9311 (v v' : aux_sym_9762 κ Φ) (h : ∀ x, v.aux_sym_61 x = v'.aux_sym_61 x) : v = v' :=
  aux_sym_9762.ext (Valuation.ext (aux_eq_lem_13069 (fun x : Φ => x) rfl (fun _ hx => hx) v v' h))

theorem sum_eq_lem_645 {α : Type} (f : α → ℤ) (s : Set α) (h : Function.support f ⊆ s) :
    ∑ᶠ i, f i = ∑ᶠ i : s, f i := by
  rw [finsum_set_coe_eq_finsum_mem, ← finsum_mem_inter_support f s, Set.inter_eq_right.2 h,
    finsum_mem_support]

theorem sum_ne_zero_lem_2 (hl : ∀ c ∈ l, AuxNs1109 c) (ha : AuxNs1109 a) (ht : Algebra.trdeg κ Φ = (l.length + 1 : ℕ)) :
    {v : aux_sym_9762 κ Φ | wt l v ≠ 0 ∧ aux_sym_308 v a ≠ 0}.Finite ∧
      (finrankAlgHomFinsetDef κ (a :: l) : ℤ) = ∑ᶠ v : aux_sym_9762 κ Φ, (wt l v : ℤ) * aux_sym_308 v a := by
  obtain ⟨L, _, _, j, lam, hs⟩ := alg_hom_exists_lem_13 (κ := κ) (Φ := Φ) (σ := Σ i : Fin l.length, (l.get i))
    (ι := Fin l.length) Sigma.fst (fun s => (s.2 : Φ)) (by
      intro i
      obtain ⟨y, hy, hy0⟩ := hl _ (List.get_mem l i)
      exact ⟨⟨i, ⟨y, hy⟩⟩, rfl, hy0⟩)
  have hL : auxDef_269 l (Sigma.fst : (Σ i : Fin l.length, (l.get i)) → Fin l.length) (fun s => (s.2 : Φ)) := by
    intro i
    ext y
    constructor
    · rintro ⟨⟨i', ⟨y', hy'⟩⟩, hi, rfl⟩
      simp only [Set.mem_ofPred_eq] at hi
      subst hi
      exact Finset.mem_coe.2 hy'
    · intro hy
      exact ⟨⟨i, ⟨y, hy⟩⟩, rfl, rfl⟩
  have happ := finset_eq_lem_20 (l' := [a]) hl (by simpa using ha) hL
    (by rw [ht, List.length_singleton, add_comm]) hs
  simp only [List.singleton_append, List.map_cons, List.map_nil] at happ
  obtain ⟨aux_sym_5764, -, hind⟩ := hs.aux_sym_1755
  have key : AlgebraicIndependent κ lam ↔ Algebra.trdeg (adjoin κ (Set.range lam)) L = 1 := by
    rw [hind, Fintype.card_fin, ht, Nat.cast_add, Nat.cast_one, add_comm ((l.length : ℕ) : Cardinal) 1,
      Cardinal.add_nat_inj]
  by_cases hi : AlgebraicIndependent κ lam
  swap
  · have hw0 : ∀ v : aux_sym_9762 κ Φ, wt l v = 0 := fun v => by
      by_contra aux_sym_6589
      exact hi (hs.aux_sym_3533 hl hL v aux_sym_6589).1
    refine ⟨by simp [hw0], ?_⟩
    have aux_sym_8036 : Algebra.trdeg (adjoin κ (Set.range lam)) L ≠ (([a.image j]).length : Cardinal) := by
      rw [List.length_singleton, Nat.cast_one]
      exact fun h1 => hi (key.2 h1)
    rw [happ, aux_eq_zero_lem_778 aux_sym_8036]
    simp [hw0]
  have hK1 : Algebra.trdeg (adjoin κ (Set.range lam)) L = 1 := key.1 hi
  have : CharZero (adjoin κ (Set.range lam)) :=
    charZero_of_injective_algebraMap (algebraMap κ (adjoin κ (Set.range lam))).injective
  have : Algebra.EssFiniteType (adjoin κ (Set.range lam)) L := aux_sym_5764
  have aux_sym_7163 : AuxNs1109 (a.image j) := by
    obtain ⟨y, hy, hy0⟩ := ha
    exact ⟨j y, Finset.mem_image_of_mem _ hy, (map_ne_zero j).2 hy0⟩
  obtain ⟨hfin, hsum⟩ := finrank_sum_ne_zero_of_finset_lem (κ := adjoin κ (Set.range lam)) (Φ := L) hK1 aux_sym_7163
  have hP : ∀ (w : aux_sym_9762 (adjoin κ (Set.range lam)) L) (v : aux_sym_9762 κ Φ), (∀ x, w.aux_sym_61 (j x) = v.aux_sym_61 x) →
      aux_sym_308 w (a.image j) = aux_sym_308 v a := fun w v h =>
    eq_of_finset_lem_390 (⇑j) (map_zero j) (fun x hx => (map_ne_zero j).2 hx) w v h a
  have hex : ∀ w : aux_sym_9762 (adjoin κ (Set.range lam)) L, aux_sym_308 w (a.image j) ≠ 0 → ∃ x, w.aux_sym_61 (j x) ≠ 0 := by
    intro w hw
    obtain ⟨y, hy, -, hyo⟩ := aux_lem_24872 w aux_sym_7163
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, by rw [hyo]; exact neg_ne_zero.2 hw⟩
  have aux_sym_7039 := fun (w : {w : aux_sym_9762 (adjoin κ (Set.range lam)) L | aux_sym_308 w (a.image j) ≠ 0}) =>
    hs.aux_sym_195 hl hL ht hi w.1 (hex w.1 w.2)
  let e : {w : aux_sym_9762 (adjoin κ (Set.range lam)) L | aux_sym_308 w (a.image j) ≠ 0} →
      {v : aux_sym_9762 κ Φ | wt l v ≠ 0 ∧ aux_sym_308 v a ≠ 0} := fun w =>
    ⟨(aux_sym_7039 w).choose, by
      obtain ⟨h1, h2, -⟩ := (aux_sym_7039 w).choose_spec
      exact ⟨h1, by rw [← hP w.1 _ h2]; exact w.2⟩⟩
  have hinj : Function.Injective e := by
    intro aux_sym_3055 aux_sym_2416 heq
    have h12 : (aux_sym_7039 aux_sym_3055).choose = (aux_sym_7039 aux_sym_2416).choose := congrArg Subtype.val heq
    obtain ⟨-, -, u1⟩ := (aux_sym_7039 aux_sym_3055).choose_spec
    obtain ⟨-, h_step_11716, -⟩ := (aux_sym_7039 aux_sym_2416).choose_spec
    apply Subtype.ext
    refine (u1 aux_sym_2416.1 fun x => ?_).symm
    rw [h12]
    exact h_step_11716 x
  have hsurj : Function.Surjective e := by
    intro v
    obtain ⟨-, w, hw, -⟩ := hs.aux_sym_3533 hl hL v.1 v.2.1
    have h_step_53232 : aux_sym_308 w (a.image j) ≠ 0 := by rw [hP w v.1 hw]; exact v.2.2
    refine ⟨⟨w, h_step_53232⟩, Subtype.ext ?_⟩
    obtain ⟨-, h2, -⟩ := (aux_sym_7039 ⟨w, h_step_53232⟩).choose_spec
    exact aux_eq_lem_9311 _ _ fun x => by rw [← h2 x, hw x]
  have : Finite {w : aux_sym_9762 (adjoin κ (Set.range lam)) L | aux_sym_308 w (a.image j) ≠ 0} := hfin.to_subtype
  refine ⟨Set.finite_coe_iff.1 (Finite.of_surjective e hsurj), ?_⟩
  rw [happ, hsum,
    sum_eq_lem_645 _ {w : aux_sym_9762 (adjoin κ (Set.range lam)) L | aux_sym_308 w (a.image j) ≠ 0}
      (fun w hw => right_ne_zero_of_mul hw),
    sum_eq_lem_645 _ {v : aux_sym_9762 κ Φ | wt l v ≠ 0 ∧ aux_sym_308 v a ≠ 0}
      (fun v aux_sym_6589 => ⟨Nat.cast_ne_zero.1 (left_ne_zero_of_mul aux_sym_6589), right_ne_zero_of_mul aux_sym_6589⟩)]
  refine finsum_eq_of_bijective e ⟨hinj, hsurj⟩ fun w => ?_
  obtain ⟨h1, h2, u⟩ := (aux_sym_7039 w).choose_spec
  obtain ⟨-, w', hw', hfr⟩ := hs.aux_sym_3533 hl hL (aux_sym_7039 w).choose h1
  have h_step_38349 := u w' hw'
  subst h_step_38349
  show (Module.finrank (adjoin κ (Set.range lam)) (AuxNs451 w.1) : ℤ) * aux_sym_308 w.1 (a.image j) =
    (wt l (aux_sym_7039 w).choose : ℤ) * aux_sym_308 (aux_sym_7039 w).choose a
  rw [hfr, hP w.1 _ h2]
theorem of_finset_lem_284 (a b : Finset Φ) (ha : AuxNs1109 a) (hb : AuxNs1109 b) : AuxNs1109 (a * b) := by
  obtain ⟨x, hx, hx0⟩ := ha
  obtain ⟨y, hy, hy0⟩ := hb
  exact ⟨x * y, Finset.mul_mem_mul hx hy, mul_ne_zero hx0 hy0⟩
theorem aux_eq_lem_16375 (hl : ∀ c ∈ l, AuxNs1109 c) (ha : AuxNs1109 a) (hb : AuxNs1109 b) :
    finrankAlgHomFinsetDef κ (a * b :: l) = finrankAlgHomFinsetDef κ (a :: l) + finrankAlgHomFinsetDef κ (b :: l) := by
  have hab : AuxNs1109 (a * b) := of_finset_lem_284 a b ha hb
  by_cases ht : Algebra.trdeg κ Φ = (l.length + 1 : ℕ)
  · obtain ⟨fab, h_step_20980⟩ := sum_ne_zero_lem_2 hl hab ht
    obtain ⟨fa, aux_sym_10896⟩ := sum_ne_zero_lem_2 hl ha ht
    obtain ⟨fb, aux_sym_8738⟩ := sum_ne_zero_lem_2 hl hb ht
    have aux_sym_6198 : (Function.support fun v : aux_sym_9762 κ Φ => (wt l v : ℤ) * aux_sym_308 v a).Finite := by
      refine fa.subset ?_
      intro v aux_sym_6589
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at aux_sym_6589
      exact ⟨by exact_mod_cast aux_sym_6589.1, aux_sym_6589.2⟩
    have aux_sym_6682 : (Function.support fun v : aux_sym_9762 κ Φ => (wt l v : ℤ) * aux_sym_308 v b).Finite := by
      refine fb.subset ?_
      intro v aux_sym_6589
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at aux_sym_6589
      exact ⟨by exact_mod_cast aux_sym_6589.1, aux_sym_6589.2⟩
    have key : (finrankAlgHomFinsetDef κ (a * b :: l) : ℤ) = finrankAlgHomFinsetDef κ (a :: l) + finrankAlgHomFinsetDef κ (b :: l) := by
      rw [h_step_20980, aux_sym_10896, aux_sym_8738, ← finsum_add_distrib aux_sym_6198 aux_sym_6682]
      refine finsum_congr fun v => ?_
      rw [(aux_lem_27781 v ha hb).2, mul_add]
    exact_mod_cast key
  · have h1 : ∀ c : Finset Φ, finrankAlgHomFinsetDef κ (c :: l) = 0 := fun c =>
      aux_eq_zero_lem_778 (by simpa [List.length_cons] using ht)
    rw [h1, h1, h1]
theorem finset_eq_lem_167 (v : aux_sym_9762 κ Φ) (g : Φ) : aux_sym_308 v ({g} : Finset Φ) = -v.aux_sym_61 g := by
  simp [aux_sym_308, aux_sym_9762.aux_sym_61]

theorem sum_ne_zero_lem_21 (hl : ∀ c ∈ l, AuxNs1109 c) (ht : Algebra.trdeg κ Φ = (l.length + 1 : ℕ)) (g : Φ) :
    {v : aux_sym_9762 κ Φ | wt l v ≠ 0 ∧ v.aux_sym_61 g ≠ 0}.Finite ∧ ∑ᶠ v : aux_sym_9762 κ Φ, (wt l v : ℤ) * v.aux_sym_61 g = 0 := by
  by_cases hg0 : g = 0
  · subst hg0; simp
  · have hT : AuxNs1109 ({g} : Finset Φ) := ⟨g, Finset.mem_singleton_self g, hg0⟩
    obtain ⟨hf, hs⟩ := sum_ne_zero_lem_2 hl hT ht
    rw [aux_eq_zero_lem_1179] at hs
    simp only [finset_eq_lem_167, ne_eq, neg_eq_zero, mul_neg, Nat.cast_zero] at hf hs
    refine ⟨hf, ?_⟩
    rw [finsum_neg_distrib] at hs
    linarith

theorem aux_le_lem_2685 (hl : ∀ c ∈ l, AuxNs1109 c) (ha : AuxNs1109 a) (hb : AuxNs1109 b) (p q : ℕ) (g : Φ)
    (h : ∀ v : aux_sym_9762 κ Φ, p * aux_sym_308 v a ≤ q * aux_sym_308 v b + v.aux_sym_61 g) : p * finrankAlgHomFinsetDef κ (a :: l) ≤ q * finrankAlgHomFinsetDef κ (b :: l) := by
  by_cases ht : Algebra.trdeg κ Φ = (l.length + 1 : ℕ)
  · obtain ⟨aux_sym_8343, hsa⟩ := sum_ne_zero_lem_2 hl ha ht
    obtain ⟨hfb, aux_sym_8090⟩ := sum_ne_zero_lem_2 hl hb ht
    obtain ⟨hfg, hsg⟩ := sum_ne_zero_lem_21 hl ht g
    let S := (aux_sym_8343.union (hfb.union hfg)).toFinset
    have h_step_5151 : ∀ v : aux_sym_9762 κ Φ, (wt l v ≠ 0 ∧ aux_sym_308 v a ≠ 0) ∨ (wt l v ≠ 0 ∧ aux_sym_308 v b ≠ 0) ∨
        (wt l v ≠ 0 ∧ v.aux_sym_61 g ≠ 0) → v ∈ S := fun v aux_sym_6589 => by
      rw [Set.Finite.mem_toFinset]; exact aux_sym_6589
    have sub : ∀ f : aux_sym_9762 κ Φ → ℤ, (∀ v, f v ≠ 0 → v ∈ S) → ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f hf =>
      finsum_eq_sum_of_support_subset f (fun v aux_sym_6589 => Finset.mem_coe.2 (hf v aux_sym_6589))
    have aux_sym_10896 : ∑ᶠ v : aux_sym_9762 κ Φ, (wt l v : ℤ) * aux_sym_308 v a = ∑ v ∈ S, (wt l v : ℤ) * aux_sym_308 v a :=
      sub _ fun v aux_sym_6589 => h_step_5151 v (Or.inl ⟨by exact_mod_cast left_ne_zero_of_mul aux_sym_6589, right_ne_zero_of_mul aux_sym_6589⟩)
    have aux_sym_8738 : ∑ᶠ v : aux_sym_9762 κ Φ, (wt l v : ℤ) * aux_sym_308 v b = ∑ v ∈ S, (wt l v : ℤ) * aux_sym_308 v b :=
      sub _ fun v aux_sym_6589 => h_step_5151 v (Or.inr (Or.inl ⟨by exact_mod_cast left_ne_zero_of_mul aux_sym_6589, right_ne_zero_of_mul aux_sym_6589⟩))
    have eg : ∑ᶠ v : aux_sym_9762 κ Φ, (wt l v : ℤ) * v.aux_sym_61 g = ∑ v ∈ S, (wt l v : ℤ) * v.aux_sym_61 g :=
      sub _ fun v aux_sym_6589 => h_step_5151 v (Or.inr (Or.inr ⟨by exact_mod_cast left_ne_zero_of_mul aux_sym_6589, right_ne_zero_of_mul aux_sym_6589⟩))
    have hg' : ∑ v ∈ S, (wt l v : ℤ) * v.aux_sym_61 g = 0 := by rw [← eg]; exact hsg
    have key : ((p * finrankAlgHomFinsetDef κ (a :: l) : ℕ) : ℤ) ≤ ((q * finrankAlgHomFinsetDef κ (b :: l) : ℕ) : ℤ) := by
      push_cast
      rw [hsa, aux_sym_8090, aux_sym_10896, aux_sym_8738, Finset.mul_sum, Finset.mul_sum]
      calc ∑ v ∈ S, (p : ℤ) * ((wt l v : ℤ) * aux_sym_308 v a)
          ≤ ∑ v ∈ S, ((q : ℤ) * ((wt l v : ℤ) * aux_sym_308 v b) + (wt l v : ℤ) * v.aux_sym_61 g) :=
            Finset.sum_le_sum fun v _ => by
              have hw : (0 : ℤ) ≤ wt l v := Nat.cast_nonneg _
              have := mul_le_mul_of_nonneg_left (h v) hw
              linarith
        _ = ∑ v ∈ S, (q : ℤ) * ((wt l v : ℤ) * aux_sym_308 v b) := by rw [Finset.sum_add_distrib, hg', add_zero]
    exact_mod_cast key
  · have h1 : finrankAlgHomFinsetDef κ (a :: l) = 0 := aux_eq_zero_lem_778 (by rw [List.length_cons]; exact ht)
    have h2 : finrankAlgHomFinsetDef κ (b :: l) = 0 := aux_eq_zero_lem_778 (by rw [List.length_cons]; exact ht)
    simp [h1, h2]
theorem finset_list_lt_lem_2 (n : ℕ) : ∀ (K F : Type) [Field K] [Field F] [Algebra K F] [CharZero K]
    [Algebra.EssFiniteType K F] (a : Finset F), AuxNs1109 a → Algebra.trdeg K F = n → aux_sym_79 K (finsetDef_343 a) = n →
    0 < finrankAlgHomFinsetDef K (List.replicate n a) := by
  induction n with
  | zero =>
    intro K F _ _ _ _ _ a ha ht h
    rw [List.replicate_zero, finrank_finset_eq_lem_2]
    have : Algebra.IsAlgebraic K F := trdeg_eq_zero_iff.mp (by simpa using ht)
    have := Algebra.finite_of_essFiniteType_of_isAlgebraic (F := K) (E := F)
    exact Module.finrank_pos
  | succ t ih =>
    intro K F _ _ _ _ _ a ha ht h
    letI : Unique (Fin [a].length) := inferInstanceAs (Unique (Fin 1))
    have hx : ∀ i, ∃ s, (fun _ : a => (0 : Fin [a].length)) s = i ∧ (fun s : a => (s : F)) s ≠ 0 := by
      intro i
      obtain ⟨x, hx, hx0⟩ := ha
      exact ⟨⟨x, hx⟩, Subsingleton.elim _ _, hx0⟩
    obtain ⟨L, _, _, j, lam, hs⟩ := alg_hom_exists_lem_13 (κ := K) (fun _ : a => (0 : Fin [a].length))
      (fun s : a => (s : F)) hx
    have aux_sym_5764 := hs.aux_sym_1755
    have hind : AlgebraicIndependent K lam := hs.aux_lem_150 (by
      change aux_sym_79 K (finsetDef_343 a) ≠ 0
      rw [h]; exact_mod_cast Nat.succ_ne_zero t)
    have h_step_14728 : Algebra.trdeg (adjoin K (Set.range lam)) L = t := by
      have e := aux_sym_5764.2.2.mp hind
      rw [ht] at e
      simp only [Fintype.card_unique, Nat.cast_one, Nat.cast_succ, Nat.cast_zero, zero_add] at e
      exact Cardinal.add_one_inj.mp e
    have hlist : auxDef_269 [a] (fun _ : a => (0 : Fin [a].length)) (fun s : a => (s : F)) := by
      intro i
      have hi : [a].get i = a := by rw [Subsingleton.elim i 0]; rfl
      rw [hi]
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe]
      constructor
      · rintro ⟨s, -, rfl⟩; exact s.2
      · intro hy; exact ⟨⟨y, hy⟩, Subsingleton.elim _ _, rfl⟩
    have happ := finset_eq_lem_20 (l' := List.replicate t a) (by simpa using ha)
      (by intro c hc; rw [List.eq_of_mem_replicate hc]; exact ha) hlist (by rw [ht]; simp) hs
    rw [List.replicate_succ', happ, List.map_replicate]
    have : CharZero (adjoin K (Set.range lam)) :=
      charZero_of_injective_algebraMap (algebraMap K (adjoin K (Set.range lam))).injective
    have := aux_sym_5764.1
    obtain ⟨x0, hx0, aux_sym_8036⟩ := ha
    refine ih (adjoin K (Set.range lam)) L (a.image j) ⟨j x0, Finset.mem_image_of_mem _ hx0, (map_ne_zero j).mpr aux_sym_8036⟩
      h_step_14728 ?_
    rw [hs.eq_of_finset_lem_105 hx (by rw [h, ht]), h_step_14728]

theorem list_lt_lem_11 (ha : AuxNs1109 a) (ht : Algebra.trdeg κ Φ = t) (h : aux_sym_79 κ (finsetDef_343 a) = t) :
    0 < finrankAlgHomFinsetDef κ (List.replicate t a) :=
  finset_list_lt_lem_2 t κ Φ a ha ht h
theorem iff_of_alg_hom_finset_lem {L : Type} [Field L] [Algebra κ L] (φ : Φ →ₐ[κ] L) (c : Finset Φ) :
    AuxNs1109 (c.image φ) ↔ AuxNs1109 c := by
  unfold AuxNs1109
  constructor
  · rintro ⟨_, hy, h⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, hx, fun h' => h (by rw [h', map_zero])⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨φ x, Finset.mem_image_of_mem _ hx, (map_ne_zero φ).2 h⟩

theorem eq_of_alg_hom_lem_208 {L : Type} [Field L] [Algebra κ L] (φ : Φ →ₐ[κ] L) (hφ : 0 < aux_sym_332 φ) :
    Algebra.trdeg κ L = Algebra.trdeg κ Φ := by
  have : FiniteDimensional φ.fieldRange L := Module.finite_of_finrank_pos hφ
  rw [← trdeg_add_eq κ φ.fieldRange (A := L), trdeg_eq_zero (R := φ.fieldRange) (A := L), add_zero]
  exact ((AlgEquiv.ofInjectiveField φ).trans (Subalgebra.equivOfEq _ _ (by ext; simp))).trdeg_eq.symm

theorem subfield_of_ring_hom_sum_lem_2 {L σ ι : Type} [Field L] [Fintype σ] [Fintype ι] (j : Φ →+* L) (π : σ → ι)
    (x : σ → Φ) (lam : σ → L) (b : ι → σ)
    (hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0) (hrel : ∀ i, ∑ s with π s = i, lam s * j (x s) = 0) :
    Subfield.closure (Set.range j ∪ Set.range lam) =
      Subfield.closure (Set.range j ∪ Set.range fun s : {s // s ∉ Set.range b} => lam s) := by
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro y (hy | ⟨s, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hy)
    · by_cases hs : s ∈ Set.range b
      · obtain ⟨i, rfl⟩ := hs
        have hsum := hrel i
        have hmem : b i ∈ Finset.univ.filter (fun s => π s = i) := by simp [(hb i).1]
        rw [← Finset.add_sum_erase _ _ hmem] at hsum
        have hx : j (x (b i)) ≠ 0 := (map_ne_zero j).mpr (hb i).2
        have heq : lam (b i) = -(∑ s ∈ (Finset.univ.filter fun s => π s = i).erase (b i),
            lam s * j (x s)) * (j (x (b i)))⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hx]
          linear_combination hsum
        rw [heq]
        refine Subfield.mul_mem _ (Subfield.neg_mem _ (Subfield.sum_mem _ fun s hs => ?_))
          (Subfield.inv_mem _ (Subfield.subset_closure (Or.inl ⟨_, rfl⟩)))
        refine Subfield.mul_mem _ ?_ (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))
        apply Subfield.subset_closure
        right
        refine ⟨⟨s, ?_⟩, rfl⟩
        rintro ⟨k, rfl⟩
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨aux_sym_8036, hpi⟩ := hs
        rw [(hb k).1] at hpi
        exact aux_sym_8036 (hpi ▸ rfl)
      · exact Subfield.subset_closure (Or.inr ⟨⟨s, hs⟩, rfl⟩)
  · apply Subfield.closure_mono
    apply Set.union_subset_union_right
    rintro _ ⟨s, rfl⟩
    exact ⟨s, rfl⟩

theorem subfield_eq_of_alg_hom_lem_2 {L L2 C : Type} [Field L] [Field L2] [Algebra κ L] [Algebra κ L2]
    (φ : Φ →ₐ[κ] L) (j' : L →ₐ[κ] L2) (μ : C → L2)
    (hind : AlgebraicIndependent j'.toRingHom.fieldRange μ)
    (hgen : Subfield.closure (Set.range j'.toRingHom ∪ Set.range μ) = ⊤) :
    Subfield.relfinrank (Subfield.closure (((j'.toRingHom.comp φ.toRingHom).fieldRange : Set L2) ∪ Set.range μ)) ⊤
      = aux_sym_332 φ := by
  have h1 := subfield_eq_lem_2 (j'.toRingHom.comp φ.toRingHom).fieldRange j'.toRingHom.fieldRange
    (by rintro _ ⟨a, rfl⟩; exact ⟨φ a, rfl⟩) μ hind
  rw [RingHom.coe_fieldRange j'.toRingHom, hgen] at h1
  rw [h1, ← RingHom.map_fieldRange, RingHom.fieldRange_eq_map j'.toRingHom, Subfield.relfinrank_map_map,
    Subfield.relfinrank_top_right]
  rfl

theorem finrank_of_intermediate_field_lem {L2 σ : Type} [Field L2] [Algebra κ L2] (M : IntermediateField κ L2) (h_step_52220 : σ → M) :
    relfinrank (adjoin κ (Set.range fun s => (h_step_52220 s : L2))) M =
      Module.finrank (adjoin κ (Set.range h_step_52220)) M := by
  rw [← relfinrank_top_right, ← relfinrank_map_map (adjoin κ (Set.range h_step_52220)) ⊤ M.val, adjoin_map]
  congr 1
  · congr 1
    rw [← Set.range_comp]
    rfl
  · rw [← AlgHom.fieldRange_eq_map, fieldRange_val]

theorem of_intermediate_field_subfield_lem {L2 C : Type} [Field L2] [Algebra κ L2] (M : IntermediateField κ L2) (E : Subfield M)
    (F : Subfield L2) (hEF : ∀ y ∈ E, (y : L2) ∈ F) (μ : C → M)
    (h : AlgebraicIndependent F (fun c => (μ c : L2))) : AlgebraicIndependent E μ := by
  rw [algebraicIndependent_iff]
  intro p hp
  let ψ : E →+* F := ((M.val.toRingHom).comp E.subtype).codRestrict _ (fun y => hEF y y.2)
  have hψ : (algebraMap F L2).comp ψ = M.val.toRingHom.comp (algebraMap E M) := by ext; rfl
  have h1 : MvPolynomial.aeval (fun c => (μ c : L2)) (MvPolynomial.map ψ p) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hψ]
    have h2 := MvPolynomial.hom_eval₂ p (algebraMap E M) M.val.toRingHom μ
    rw [← MvPolynomial.aeval_def, hp, map_zero] at h2
    exact h2.symm
  exact MvPolynomial.map_injective ψ ψ.injective (by rw [algebraicIndependent_iff.1 h _ h1, map_zero])

theorem subfield_eq_of_intermediate_field_lem {L2 : Type} [Field L2] [Algebra κ L2] (M : IntermediateField κ L2) (S : Set M)
    (hS : Subfield.closure (Subtype.val '' S) = M.toSubfield) : Subfield.closure S = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  have hy : (y : L2) ∈ Subfield.closure ((M.val.toRingHom) '' S) := by
    rw [show (⇑M.val.toRingHom '' S) = Subtype.val '' S from rfl, hS]
    exact y.2
  rw [← RingHom.map_field_closure] at hy
  obtain ⟨z, hz, hzy⟩ := Subfield.mem_map.1 hy
  have : z = y := Subtype.ext hzy
  rw [← this]
  exact hz

theorem intermediate_field_finrank_eq_of_subfield_lem {L L2 σ ι : Type} [Field L] [Field L2] [Algebra κ L] [Algebra κ L2] [Fintype σ]
    [Fintype ι] (φ : Φ →ₐ[κ] L) (j' : L →ₐ[κ] L2) (π : σ → ι) (x : σ → Φ) (h_step_53604 : σ → L2) (b : ι → σ)
    (hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0)
    (hrel : ∀ i, ∑ s with π s = i, h_step_53604 s * j' (φ (x s)) = 0)
    (hind : AlgebraicIndependent j'.toRingHom.fieldRange (fun s : {s // s ∉ Set.range b} => h_step_53604 s))
    (hgen : Subfield.closure (Set.range j'.toRingHom ∪ Set.range fun s : {s // s ∉ Set.range b} => h_step_53604 s) = ⊤) :
    ∃ (M : IntermediateField κ L2) (aux_sym_725 : Φ →ₐ[κ] M) (h_step_52220 : σ → M), aux_sym_9970 aux_sym_725.toRingHom π x h_step_52220 ∧
      Module.finrank (adjoin κ (Set.range h_step_53604)) L2 = aux_sym_332 φ * Module.finrank (adjoin κ (Set.range h_step_52220)) M := by
  set j : Φ →+* L2 := j'.toRingHom.comp φ.toRingHom with hj
  set μ : {s // s ∉ Set.range b} → L2 := fun s => h_step_53604 s with hμ
  set M0 : Subfield L2 := Subfield.closure ((j.fieldRange : Set L2) ∪ Set.range μ) with aux_sym_7333
  have h_step_27819 : ∀ a, j a ∈ M0 := fun a => Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
  have h_step_37914 : ∀ s, h_step_53604 s ∈ M0 := by
    intro s
    have hc := subfield_of_ring_hom_sum_lem_2 j π x h_step_53604 b hb hrel
    rw [aux_sym_7333, RingHom.coe_fieldRange, ← hc]
    exact Subfield.subset_closure (Or.inr ⟨s, rfl⟩)
  have hκ : ∀ c : κ, algebraMap κ L2 c ∈ M0 := by
    intro c
    have : algebraMap κ L2 c = j (algebraMap κ Φ c) := by simp [hj]
    rw [this]; exact h_step_27819 _
  set M : IntermediateField κ L2 := M0.toIntermediateField hκ with hM
  let aux_sym_725 : Φ →ₐ[κ] M := (j'.comp φ).codRestrict M.toSubalgebra (fun a => h_step_27819 a)
  let h_step_52220 : σ → M := fun s => ⟨h_step_53604 s, h_step_37914 s⟩
  have h_step_16832 : ∀ a, ((aux_sym_725 a : M) : L2) = j a := fun a => rfl
  refine ⟨M, aux_sym_725, h_step_52220, ?_, ?_⟩
  · refine (subfield_sum_iff_lem b hb).2 ⟨?_, ?_, ?_⟩
    · intro i
      apply Subtype.ext
      simpa [h_step_52220, h_step_16832, j] using hrel i
    · exact of_intermediate_field_subfield_lem M _ j'.toRingHom.fieldRange (by rintro _ ⟨a, rfl⟩; exact ⟨φ a, rfl⟩) _ hind
    · apply subfield_eq_of_intermediate_field_lem
      have e : Subtype.val '' (Set.range aux_sym_725.toRingHom ∪ Set.range fun s : {s // s ∉ Set.range b} => h_step_52220 s) =
          (j.fieldRange : Set L2) ∪ Set.range μ := by
        rw [Set.image_union, RingHom.coe_fieldRange]
        congr 1
        · ext y
          simp only [Set.mem_image, Set.mem_range]
          constructor
          · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
            exact ⟨a, rfl⟩
          · rintro ⟨a, rfl⟩
            exact ⟨_, ⟨a, rfl⟩, rfl⟩
        · ext y
          simp only [Set.mem_image, Set.mem_range]
          constructor
          · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
            exact ⟨a, rfl⟩
          · rintro ⟨a, rfl⟩
            exact ⟨_, ⟨a, rfl⟩, rfl⟩
      rw [e]
      rfl
  · have hKM : adjoin κ (Set.range h_step_53604) ≤ M := adjoin_le_iff.2 (by rintro _ ⟨s, rfl⟩; exact h_step_37914 s)
    rw [← relfinrank_mul_finrank_top hKM]
    have h2 : Module.finrank M L2 = aux_sym_332 φ := by
      rw [← relfinrank_top_right, IntermediateField.relfinrank, IntermediateField.top_toSubfield]
      exact subfield_eq_of_alg_hom_lem_2 φ j' μ hind hgen
    have h3 := finrank_of_intermediate_field_lem M h_step_52220
    rw [h2, mul_comm]
    congr 1

theorem finset_eq_of_alg_hom_lem {L : Type} [Field L] [Algebra κ L] (φ : Φ →ₐ[κ] L) (hφ : 0 < aux_sym_332 φ) :
    finrankAlgHomFinsetDef κ (l.map (Finset.image φ)) = aux_sym_332 φ * finrankAlgHomFinsetDef κ l := by
  have aux_sym_6778 := eq_of_alg_hom_lem_208 φ hφ
  have hlen : (l.map (Finset.image φ)).length = l.length := List.length_map _
  by_cases hc : Algebra.trdeg κ Φ = l.length ∧ ∀ c ∈ l, AuxNs1109 c
  swap
  · have h1 : finrankAlgHomFinsetDef κ l = 0 := by unfold finrankAlgHomFinsetDef; exact ite_eq_right_iff.2 fun h => absurd h hc
    have h2 : finrankAlgHomFinsetDef κ (l.map (Finset.image φ)) = 0 := by
      unfold finrankAlgHomFinsetDef
      refine ite_eq_right_iff.2 fun  hh => absurd hh ?_
      rintro ⟨h3, h4⟩
      apply hc
      refine ⟨by rw [← aux_sym_6778, h3, hlen], fun c hc' => (iff_of_alg_hom_finset_lem φ c).1 (h4 _ (List.mem_map_of_mem hc'))⟩
    rw [h1, h2, mul_zero]
  obtain ⟨ht, hl⟩ := hc
  have hl' : ∀ c ∈ l.map (Finset.image φ), AuxNs1109 c := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact (iff_of_alg_hom_finset_lem φ d).2 (hl d hd)
  let σ := Σ i : Fin l.length, l.get i
  let π : σ → Fin l.length := Sigma.fst
  let x : σ → Φ := fun s => (s.2 : Φ)
  let π' : σ → Fin (l.map (Finset.image φ)).length := fun s => Fin.cast hlen.symm s.1
  let x' : σ → L := fun s => φ (s.2 : Φ)
  have h_step_6366 : ∀ i : Fin l.length, ∃ s : σ, π s = i ∧ x s ≠ 0 := by
    intro i
    obtain ⟨y, hy, hy0⟩ := hl _ (List.get_mem l i)
    exact ⟨⟨i, ⟨y, hy⟩⟩, rfl, hy0⟩
  choose b hb using h_step_6366
  let b' : Fin (l.map (Finset.image φ)).length → σ := fun i => b (Fin.cast hlen i)
  have hb' : ∀ i, π' (b' i) = i ∧ x' (b' i) ≠ 0 := by
    intro i
    refine ⟨?_, (map_ne_zero φ).2 (hb _).2⟩
    show Fin.cast hlen.symm (π (b (Fin.cast hlen i))) = i
    rw [(hb _).1]
    simp
  have hrange : Set.range b' = Set.range b :=
    Function.Surjective.range_comp (fun i => ⟨Fin.cast hlen.symm i, by simp⟩) b
  obtain ⟨L2, _, _, j', h_step_53604, hS'⟩ := alg_hom_exists_lem_13 (κ := κ) π' x' (fun i => ⟨b' i, hb' i⟩)
  have h_step_34538 : auxDef_269 l π x := by
    intro i
    ext y
    constructor
    · rintro ⟨⟨k, z⟩, hs, rfl⟩
      change k = i at hs
      subst hs
      exact z.2
    · intro hy
      exact ⟨⟨i, ⟨y, hy⟩⟩, rfl, rfl⟩
  have h_step_21056 : auxDef_269 (l.map (Finset.image φ)) π' x' := by
    intro i
    ext y
    have hg : (l.map (Finset.image φ)).get i = (l.get (Fin.cast hlen i)).image φ := by simp
    rw [hg, Finset.coe_image]
    constructor
    · rintro ⟨⟨k, z⟩, hs, rfl⟩
      change Fin.cast hlen.symm k = i at hs
      subst hs
      exact ⟨z, by simpa using z.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨Fin.cast hlen i, ⟨a, ha⟩⟩, by simp [π'], rfl⟩
  rw [finrank_eq_lem_12 hl' (by rw [aux_sym_6778, ht, hlen]) h_step_21056 hS']
  obtain ⟨h_step_49645, h_step_5858, h_step_41060⟩ := (subfield_sum_iff_lem b' hb').1 hS'
  rw [hrange] at h_step_5858 h_step_41060
  have hrel : ∀ i, ∑ s with π s = i, h_step_53604 s * j' (φ (x s)) = 0 := by
    intro i
    have := h_step_49645 (Fin.cast hlen.symm i)
    convert this using 2
    ext s
    simp [π', π, Fin.ext_iff]
  obtain ⟨M, aux_sym_725, h_step_52220, aux_sym_6639, hfin⟩ := intermediate_field_finrank_eq_of_subfield_lem φ j' π x h_step_53604 b hb
    (by intro i; convert hrel i) h_step_5858 h_step_41060
  rw [hfin, finrank_eq_lem_12 hl ht h_step_34538 aux_sym_6639]
theorem of_intermediate_field_lem_45 {M σ : Type} [Field M] [Algebra κ M] (lam : σ → M) [Finite σ]
    (hM : FiniteDimensional (adjoin κ (Set.range lam)) M) (aux_sym_849 : IntermediateField κ M) :
    FiniteDimensional aux_sym_849 (algebraicClosure aux_sym_849 M) := by
  obtain ⟨s', hμ⟩ := exists_isTranscendenceBasis aux_sym_849 M
  set μ : s' → M := fun i => (i : M) with h_step_44800
  set aux_sym_918 : IntermediateField aux_sym_849 M := adjoin aux_sym_849 (Set.range μ) with hP1
  have halg : Algebra.IsAlgebraic aux_sym_918 M := hμ.isAlgebraic_field
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := adjoin κ (Set.range lam)) (M := M)
  set G : Set M := Set.range lam ∪ Set.range b with h_step_15761
  have h_step_31417 : G.Finite := (Set.finite_range lam).union (Set.finite_range b)
  have h_step_32929 : adjoin aux_sym_918 G = ⊤ := by
    refine eq_top_iff.2 fun m hm0 => ?_
    clear hm0
    have hA : ∀ c : adjoin κ (Set.range lam), (c : M) ∈ adjoin aux_sym_918 G := by
      intro c
      have hle : adjoin κ (Set.range lam) ≤ ((adjoin aux_sym_918 G).restrictScalars aux_sym_849).restrictScalars κ := by
        rw [adjoin_le_iff]
        intro z hz
        exact subset_adjoin aux_sym_918 G (Or.inl hz)
      exact hle c.2
    have hm : m ∈ Submodule.span (adjoin κ (Set.range lam)) (Set.range b) := by rw [hb]; trivial
    induction hm using Submodule.span_induction with
    | mem z hz => exact subset_adjoin aux_sym_918 G (Or.inr hz)
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c z _ hz =>
      rw [Algebra.smul_def]
      exact mul_mem (hA c) hz
  have : Finite G := h_step_31417.to_subtype
  have hfd : FiniteDimensional aux_sym_918 (adjoin aux_sym_918 G) :=
    finiteDimensional_adjoin fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  rw [h_step_32929] at hfd
  have hfin : FiniteDimensional aux_sym_918 M := IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have hi' : AlgebraicIndependent (algebraicClosure aux_sym_849 M) μ := hμ.1.algebraicClosure
  have key := subfield_eq_lem_2 (⊥ : IntermediateField aux_sym_849 M).toSubfield (algebraicClosure aux_sym_849 M).toSubfield
    (fun x hx => (bot_le : (⊥ : IntermediateField aux_sym_849 M) ≤ algebraicClosure aux_sym_849 M) hx) μ hi'
  have aux_sym_446 : Subfield.closure (((⊥ : IntermediateField aux_sym_849 M).toSubfield : Set M) ∪ Set.range μ) =
      aux_sym_918.toSubfield := by
    rw [hP1, IntermediateField.adjoin_toSubfield]; rfl
  have hle : aux_sym_918.toSubfield ≤
      Subfield.closure (((algebraicClosure aux_sym_849 M).toSubfield : Set M) ∪ Set.range μ) := by
    rw [← aux_sym_446]
    exact Subfield.closure_mono (Set.union_subset_union_left _
      (fun x hx => (bot_le : (⊥ : IntermediateField aux_sym_849 M) ≤ algebraicClosure aux_sym_849 M) hx))
  rw [aux_sym_446] at key
  have hdvd := Subfield.relfinrank_dvd_finrank_top_of_le hle
  rw [key] at hdvd
  have hbot : (⊥ : IntermediateField aux_sym_849 M).toSubfield.relfinrank (algebraicClosure aux_sym_849 M).toSubfield =
      Module.finrank aux_sym_849 (algebraicClosure aux_sym_849 M) := IntermediateField.relfinrank_bot_left _
  rw [hbot] at hdvd
  change Module.finrank aux_sym_849 (algebraicClosure aux_sym_849 M) ∣ Module.finrank aux_sym_918 M at hdvd
  have hpos : 0 < Module.finrank aux_sym_918 M := Module.finrank_pos
  have aux_sym_1930 : Module.finrank aux_sym_849 (algebraicClosure aux_sym_849 M) ≠ 0 := fun h0 => hpos.ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd))
  exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero aux_sym_1930)


theorem of_alg_hom_lem_124 {K M σ : Type} [Field K] [Field M] [Algebra κ K] [Algebra κ M] [Finite σ] (lam : σ → M)
    (hM : FiniteDimensional (adjoin κ (Set.range lam)) M) (f : K →ₐ[κ] M) : Algebra.EssFiniteType κ K := by
  set E : IntermediateField κ M := f.fieldRange with h_step_41183
  have hfin : FinTrdeg κ M := ⟨⟨adjoin κ (Set.range lam), fg_adjoin_of_finite (Set.finite_range lam),
    Algebra.IsAlgebraic.of_finite _ _⟩⟩
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ E
  set x' : s → M := fun i => ((i : E) : M) with h_step_35762
  have hx' : AlgebraicIndependent κ x' := hs.1.map' (f := E.val) Subtype.val_injective
  have : Finite s := finite_of_algebraicIndependent hx'
  set aux_sym_849 : IntermediateField κ M := adjoin κ (Set.range x') with hF0
  have h_step_54376 : aux_sym_849 ≤ E := by
    rw [hF0, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (i : E).2
  have hint : ∀ y ∈ E, IsIntegral aux_sym_849 y := by
    intro y hy
    have halg : IsAlgebraic (Algebra.adjoin κ (Set.range x')) y := by
      by_contra aux_sym_8036
      have h1 := (hx'.option_iff_transcendental y).2 aux_sym_8036
      have h2 : AlgebraicIndependent κ (fun o : Option s => o.elim (⟨y, hy⟩ : E) ((↑) : s → E)) := by
        refine AlgebraicIndependent.of_comp E.val ?_
        convert h1 using 1
        funext o
        cases o <;> rfl
      exact ((hs.1.option_iff_transcendental _).1 h2) (hs.isAlgebraic.isAlgebraic _)
    have h3 : IsAlgebraic aux_sym_849 y :=
      halg.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin κ _)
    exact h3.isIntegral
  have hC := of_intermediate_field_lem_45 lam hM aux_sym_849
  set E' : IntermediateField aux_sym_849 M := extendScalars h_step_54376 with h_step_42058
  have h_step_42142 : E' ≤ algebraicClosure aux_sym_849 M := by
    intro y hy
    exact mem_algebraicClosure_iff.2 (hint y hy).isAlgebraic
  have : FiniteDimensional aux_sym_849 E' :=
    Module.Finite.of_injective (IntermediateField.inclusion h_step_42142).toLinearMap
      (IntermediateField.inclusion h_step_42142).injective
  have h_step_26601 : E'.FG := essFiniteType_iff.mp inferInstance
  obtain ⟨u, hu⟩ := h_step_26601
  have h_step_44257 : E.FG := by
    refine ⟨(Set.finite_range x').toFinset ∪ u, ?_⟩
    have h1 : E = E'.restrictScalars κ := by rw [h_step_42058, extendScalars_restrictScalars]
    have h2 := adjoin_adjoin_left (F := κ) (S := Set.range x') (u : Set M)
    rw [Finset.coe_union, Set.Finite.coe_toFinset, ← h2]
    exact (congrArg (restrictScalars κ) hu).trans h1.symm
  have : Algebra.EssFiniteType κ E := essFiniteType_iff.mpr h_step_44257
  let e : K ≃ₐ[κ] f.fieldRange := AlgEquiv.ofInjectiveField f
  exact Algebra.EssFiniteType.of_surjective e.symm.toAlgHom e.symm.surjective

theorem of_alg_hom_finset_lem_9 {K K' : Type} [Field K] [Field K'] [Algebra κ K] [Algebra κ K'] (ψ : K →ₐ[κ] K')
    (l₀ : List (Finset K')) (h : finrankAlgHomFinsetDef κ l₀ ≠ 0) : Algebra.EssFiniteType κ K := by
  unfold finrankAlgHomFinsetDef at h
  split_ifs at h with hc
  · have hmem : ∀ S : Set ℕ, sSup S ≠ 0 → sSup S ∈ S := by
      intro S hS
      by_cases hb : BddAbove S
      · rcases S.eq_empty_or_nonempty with rfl | aux_sym_8036
        · simp at hS
        · exact Nat.sSup_mem aux_sym_8036 hb
      · exact absurd (Nat.sSup_of_not_bddAbove hb) hS
    obtain ⟨L, _, _, j, lam, -, hN⟩ := hmem _ h
    rw [← hN] at h
    have hK : FiniteDimensional (adjoin κ (Set.range lam)) L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
    exact of_alg_hom_lem_124 lam hK (j.comp ψ)
  · exact absurd rfl h

theorem aux_eq_lem_3815 {K : Type} [Field K] [Algebra κ K] (w : aux_sym_9762 κ K) {y z : K}
    (hy : w.val y ≤ 1) (hz : w.val z ≤ 1) : aux_sym_27 w (y * z) = aux_sym_27 w y * aux_sym_27 w z := by
  have hy' : y ∈ aux_sym_8634 w := (Valuation.mem_valuationSubring_iff _ _).2 hy
  have hz' : z ∈ aux_sym_8634 w := (Valuation.mem_valuationSubring_iff _ _).2 hz
  have hyz : y * z ∈ aux_sym_8634 w := mul_mem hy' hz'
  unfold aux_sym_27
  rw [dif_pos hy', dif_pos hz', dif_pos hyz, ← map_mul]
  rfl

theorem aux_eq_lem_16475 {K : Type} [Field K] [Algebra κ K] (w : aux_sym_9762 κ K) : aux_sym_27 w 1 = 1 := by
  have h1 : (1 : K) ∈ aux_sym_8634 w := one_mem _
  unfold aux_sym_27
  rw [dif_pos h1]
  exact map_one _

theorem eq_of_alg_hom_lem_247 {L : Type} [Field L] [Algebra κ L] (φ : Φ →ₐ[κ] L) {w : aux_sym_9762 κ L}
    {v : aux_sym_9762 κ Φ} {e : ℕ} (h : algHomDef_30 φ w v e) (x : Φ) : w.val (φ x) = v.val x ^ e := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, map_zero, zero_pow h.1.ne']
  · have h_step_46656 : φ x ≠ 0 := (map_ne_zero φ).2 hx
    rw [w.aux_lem_611 h_step_46656, v.aux_lem_611 hx, h.2 x, ← WithZero.exp_nsmul]
    congr 1
    rw [nsmul_eq_mul]
    ring

theorem eq_of_alg_hom_finset_lem_3 {L : Type} [Field L] [Algebra κ L] (φ : Φ →ₐ[κ] L) {w : aux_sym_9762 κ L}
    {v : aux_sym_9762 κ Φ} {e : ℕ} (h : algHomDef_30 φ w v e) (c : Finset Φ) : aux_sym_308 w (c.image φ) = e * aux_sym_308 v c := by
  have hs : (c.image φ).sup w.val = c.sup v.val ^ e := by
    rw [Finset.sup_image]
    have hf : (w.val ∘ φ) = fun x => v.val x ^ e := funext (eq_of_alg_hom_lem_247 φ h)
    rw [hf]
    rcases c.eq_empty_or_nonempty with rfl | aux_sym_8036
    · simp [zero_pow h.1.ne']
    · obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup c aux_sym_8036 v.val
      apply le_antisymm
      · apply Finset.sup_le
        intro y hy
        exact pow_le_pow_left' (Finset.le_sup (f := v.val) hy) e
      · rw [hxe]
        exact Finset.le_sup (f := fun x => v.val x ^ e) hx
  rw [aux_sym_308, aux_sym_308, hs, WithZero.log_pow, nsmul_eq_mul]

theorem ne_zero_of_alg_hom_finset_lem_2 {L : Type} [Field L] [Algebra κ L] (φ : Φ →ₐ[κ] L) {w : aux_sym_9762 κ L} {v : aux_sym_9762 κ Φ} {e : ℕ}
    (h : algHomDef_30 φ w v e) (ψ : AuxNs451 v →ₐ[κ] AuxNs451 w) (hψ : ∀ x, ψ (aux_sym_27 v x) = aux_sym_27 w (φ x)) (c : Finset Φ) :
    ∃ g : AuxNs451 w, g ≠ 0 ∧ finsetDef_266 w (c.image φ) = ((finsetDef_266 v c).image ψ).image (g * ·) := by
  have hu0 : φ v.aux_sym_4795 ≠ 0 := (map_ne_zero φ).2 v.aux_ne_zero_lem_451
  have hw0 : w.aux_sym_4795 ≠ 0 := w.aux_ne_zero_lem_451
  have h_step_51652 : w.aux_sym_4795 ^ ((e : ℤ) * aux_sym_308 v c) / φ v.aux_sym_4795 ^ aux_sym_308 v c ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hw0) (zpow_ne_zero _ hu0)
  have h_step_26621 : w.aux_sym_61 (w.aux_sym_4795 ^ ((e : ℤ) * aux_sym_308 v c) / φ v.aux_sym_4795 ^ aux_sym_308 v c) = 0 := by
    rw [w.aux_eq_lem_10546 (zpow_ne_zero _ hw0) (zpow_ne_zero _ hu0), aux_sym_9762.aux_eq_lem_11419, aux_sym_9762.aux_eq_lem_11419, aux_sym_9762.aux_eq_lem_12366, h.2,
      aux_sym_9762.aux_eq_lem_12366]
    ring
  have aux_sym_1515 : w.val (w.aux_sym_4795 ^ ((e : ℤ) * aux_sym_308 v c) / φ v.aux_sym_4795 ^ aux_sym_308 v c) = 1 := by
    rw [w.aux_lem_611 h_step_51652, h_step_26621]
    rfl
  have h_step_4312 : w.val (w.aux_sym_4795 ^ ((e : ℤ) * aux_sym_308 v c) / φ v.aux_sym_4795 ^ aux_sym_308 v c)⁻¹ = 1 := by
    rw [map_inv₀, aux_sym_1515, inv_one]
  refine ⟨aux_sym_27 w (w.aux_sym_4795 ^ ((e : ℤ) * aux_sym_308 v c) / φ v.aux_sym_4795 ^ aux_sym_308 v c), ?_, ?_⟩
  · intro h0
    have h1 := aux_eq_lem_3815 w aux_sym_1515.le h_step_4312.le
    rw [mul_inv_cancel₀ h_step_51652, aux_eq_lem_16475, h0, zero_mul] at h1
    exact one_ne_zero h1
  · rw [finsetDef_266, finsetDef_266, eq_of_alg_hom_finset_lem_3 φ h c, Finset.image_image, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro x hx
    simp only [Function.comp_apply]
    have aux_sym_1561 : v.aux_sym_10637 (x * v.aux_sym_4795 ^ aux_sym_308 v c) 0 := by
      have h1 : v.aux_sym_10637 x (-aux_sym_308 v c) := of_submodule_finset_lem_2 v (Submodule.subset_span (Finset.mem_coe.2 hx))
      have h2 : v.aux_sym_10637 (v.aux_sym_4795 ^ aux_sym_308 v c) (aux_sym_308 v c) :=
        (v.aux_iff_lem_29 (zpow_ne_zero _ v.aux_ne_zero_lem_451)).2 (by rw [aux_sym_9762.aux_eq_lem_11419, aux_sym_9762.aux_eq_lem_12366, mul_one])
      simpa using h1.mul h2
    have hxv : w.val (φ (x * v.aux_sym_4795 ^ aux_sym_308 v c)) ≤ 1 := by
      rw [eq_of_alg_hom_lem_247 φ h]
      exact pow_le_one' (v.aux_iff_lem_68.1 aux_sym_1561) e
    rw [hψ, mul_comm (aux_sym_27 w _), ← aux_eq_lem_3815 w hxv aux_sym_1515.le]
    congr 1
    rw [map_mul, map_zpow₀]
    field_simp

theorem sum_lem_50 {L : Type} [Field L] [Algebra κ L] (φ : Φ →ₐ[κ] L) (hφ : 0 < aux_sym_332 φ) (hl : ∀ c ∈ l, AuxNs1109 c) (v : aux_sym_9762 κ Φ)
    (s : Finset (aux_sym_9762 κ L)) (e : aux_sym_9762 κ L → ℕ) (hs : ∀ w e', algHomDef_30 φ w v e' ↔ w ∈ s ∧ e' = e w) :
    ∑ w ∈ s, e w * wt (l.map (Finset.image φ)) w = aux_sym_332 φ * wt l v := by
  have h_step_25285 : CharZero L := charZero_of_injective_algebraMap (algebraMap κ L).injective
  have : FiniteDimensional φ.fieldRange L := Module.finite_of_finrank_pos hφ
  have : Algebra.IsSeparable φ.fieldRange L := inferInstance
  obtain ⟨s', e', f, hs', hf, h_step_34814, hsum⟩ := alg_hom_finset_iff_lem_4 φ hφ v
  have hss : s' = s := by
    ext w
    constructor
    · intro hw
      exact ((hs w _).1 ((hs' w (e' w)).2 ⟨hw, rfl⟩)).1
    · intro hw
      exact ((hs' w (e w)).1 ((hs w (e w)).2 ⟨hw, rfl⟩)).1
  have hee : ∀ w ∈ s, e' w = e w := fun w hw => (((hs' w (e w)).1 ((hs w (e w)).2 ⟨hw, rfl⟩)).2).symm
  have key : ∀ w ∈ s, wt (l.map (Finset.image φ)) w = f w * wt l v := by
    intro w hw
    have hw' : w ∈ s' := hss ▸ hw
    have hL : algHomDef_30 φ w v (e w) := (hs w (e w)).2 ⟨hw, rfl⟩
    obtain ⟨ψ, hψ⟩ := alg_hom_eq_lem_329 φ hL
    have hrk : aux_sym_332 ψ = f w := hf w hw' ψ hψ
    have hpos : 0 < aux_sym_332 ψ := hrk ▸ h_step_34814 w hw'
    have h1 : wt (l.map (Finset.image φ)) w = finrankAlgHomFinsetDef κ ((l.map (finsetDef_266 v)).map (Finset.image ψ)) := by
      unfold wt
      symm
      apply eq_of_list_lem_95
      rw [List.map_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.2 fun c _ => ?_
      obtain ⟨g, hg, hc⟩ := ne_zero_of_alg_hom_finset_lem_2 φ hL ψ hψ c
      exact ⟨g, hg, by simpa [Function.comp] using hc⟩
    rw [h1, ← hrk]
    by_cases hE : Algebra.EssFiniteType κ (AuxNs451 v)
    · exact finset_eq_of_alg_hom_lem ψ hpos
    · have h2 : finrankAlgHomFinsetDef κ (l.map (finsetDef_266 v)) = 0 := by
        by_contra h
        exact hE (of_alg_hom_finset_lem_9 (AlgHom.id κ _) _ h)
      have h3 : finrankAlgHomFinsetDef κ ((l.map (finsetDef_266 v)).map (Finset.image ψ)) = 0 := by
        by_contra h
        exact hE (of_alg_hom_finset_lem_9 ψ _ h)
      rw [h3]
      simp [wt, h2]
  rw [Finset.sum_congr rfl fun w hw => by rw [key w hw], ← hss]
  rw [← hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [hee w (hss ▸ hw)]
  ring
theorem sum_prod_mem_of_submodule_lem_2 (K₁ L ι : Type) [Field K₁] [Field L] [Algebra K₁ L]
    (M : Submodule K₁ L) (s : Finset ι) (x : ι → L) (k : ι → ℕ) (hx : ∀ i ∈ s, x i ∈ M) :
    ∏ i ∈ s, x i ^ k i ∈ M ^ (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow M (hx i (Finset.mem_insert_self i s)) _)
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

theorem finrank_card_le_of_intermediate_field_lem {L : Type} [Field L] [Algebra κ L] (K₁ K : IntermediateField κ L)
    (hK : K₁ ≤ K) (u : Fin t → L) (hu : AlgebraicIndependent K₁ u) (h_step_27856 : ∀ i, u i ∈ K) (w : L) (hw : w ≠ 0)
    (B : Finset L) (hB : ∀ c : L → L, (∀ b ∈ B, c b ∈ K) → ∑ b ∈ B, c b * b = 0 → ∀ b ∈ B, c b = 0)
    (M N P : Submodule K₁ L) [FiniteDimensional K₁ P] (h_step_43837 : w ∈ M) (h_step_25400 : ∀ i, u i * w ∈ M)
    (hN : ∀ b ∈ B, b ∈ N) (q : ℕ) (hP : M ^ q * N ≤ P) :
    B.card * (q + t).choose t ≤ Module.finrank K₁ P := by
  classical
  set E : Finset (Option (Fin t) →₀ ℕ) := (Finset.univ : Finset (Option (Fin t))).finsuppAntidiag q with hE
  have h_step_47734 : ∀ e ∈ E, e none + ∑ i, e (some i) = q := by
    intro e he
    rw [hE, Finset.mem_finsuppAntidiag] at he
    rw [← he.1, Fintype.sum_option]
  let d : (Option (Fin t) →₀ ℕ) → (Fin t →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm (fun i => e (some i))
  have hd : ∀ e ∈ E, ∀ e' ∈ E, d e = d e' → e = e' := by
    intro e he e' aux_sym_7719 h
    have h1 : ∀ i, e (some i) = e' (some i) := fun i => by
      have := congrArg (fun f => f i) h
      simpa [d] using this
    have hs := h_step_47734 e he
    have hs' := h_step_47734 e' aux_sym_7719
    have h2 : ∑ i, e (some i) = ∑ i, e' (some i) := Finset.sum_congr rfl fun i _ => h1 i
    ext o
    cases o with
    | none => omega
    | some i => exact h1 i
  let U : (Option (Fin t) →₀ ℕ) → L := fun e => aeval u (monomial (d e) (1 : K₁))
  have h_step_27866 : ∀ e, U e = ∏ i, u i ^ e (some i) := by
    intro e
    simp [U, d, aeval_monomial, Finsupp.prod_fintype]
  have hUK : ∀ e, U e ∈ K := by
    intro e
    rw [h_step_27866]
    exact prod_mem fun i _ => pow_mem (h_step_27856 i) _
  have hU : LinearIndependent K₁ (fun e : ↥E => U e) := by
    have h0 : LinearIndependent K₁ (fun m : Fin t →₀ ℕ => aeval u (monomial m (1 : K₁))) := by
      have := (MvPolynomial.basisMonomials (Fin t) K₁).linearIndependent.map' (aeval u).toLinearMap
        (LinearMap.ker_eq_bot.mpr hu)
      rw [MvPolynomial.coe_basisMonomials] at this
      exact this
    exact h0.comp (fun e : ↥E => d e) (fun e e' h => Subtype.ext (hd e e.2 e' e'.2 h))
  let F : ↥E × ↥B → L := fun p => w ^ q * U p.1 * p.2
  have hF : ∀ p, F p ∈ P := by
    rintro ⟨e, b⟩
    apply hP
    have hq := h_step_47734 e e.2
    have heq : w ^ q * U e = w ^ (e.1 none) * ∏ i, (u i * w) ^ (e.1 (some i)) := by
      rw [h_step_27866, ← hq, pow_add]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    have hm : w ^ q * U e ∈ M ^ q := by
      rw [heq, ← hq, pow_add]
      exact Submodule.mul_mem_mul (Submodule.pow_mem_pow M h_step_43837 _)
        (sum_prod_mem_of_submodule_lem_2 K₁ L (Fin t) M Finset.univ (fun i => u i * w) (fun i => e.1 (some i))
          fun i _ => h_step_25400 i)
    exact Submodule.mul_mem_mul hm (hN b b.2)
  have hFi : LinearIndependent K₁ F := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    have key : ∀ b : ↥B, ∑ e : ↥E, g (e, b) • U e = 0 := by
      let c : L → L := fun y => if h : y ∈ B then ∑ e : ↥E, (g (e, ⟨y, h⟩) : L) * U e else 0
      have hc : ∀ b ∈ B, c b ∈ K := by
        intro b hb
        simp only [c, hb, ↓reduceDIte]
        exact sum_mem fun e _ => mul_mem (hK (g _).2) (hUK e)
      have hsum : ∑ b ∈ B, c b * b = 0 := by
        have : ∑ p, g p • F p = w ^ q * ∑ b ∈ B, c b * b := by
          rw [Fintype.sum_prod_type_right, ← Finset.sum_coe_sort B, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [c, b.2, ↓reduceDIte, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [F, Algebra.smul_def, IntermediateField.algebraMap_apply]
          ring
        rw [this] at hg
        exact (mul_eq_zero.mp hg).resolve_left (pow_ne_zero _ hw)
      intro b
      have := hB c hc hsum b b.2
      simp only [c, b.2, ↓reduceDIte] at this
      simpa [Algebra.smul_def, IntermediateField.algebraMap_apply] using this
    exact Fintype.linearIndependent_iff.mp hU (fun e => g (e, p.2)) (key p.2) p.1
  let F' : ↥E × ↥B → P := fun p => ⟨F p, hF p⟩
  have hF' : LinearIndependent K₁ F' := LinearIndependent.of_comp P.subtype (by exact hFi)
  have hcard := hF'.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hcard
  have h_step_31229 : E.card = (q + t).choose t := by
    rw [hE, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      show t + 1 + q - 1 = q + t by omega, Nat.choose_symm_add]
  rw [h_step_31229] at hcard
  rw [mul_comm]
  exact hcard

theorem finrank_submodule_le_of_intermediate_field_lem {L : Type} [Field L] [Algebra κ L] (j : Φ →ₐ[κ] L)
    (K₁ : IntermediateField κ L) (s : Finset Φ) :
    Module.finrank K₁ (Submodule.span K₁ (j '' (s : Set Φ))) ≤ Module.finrank κ (Submodule.span κ (s : Set Φ)) := by
  set V := Submodule.span κ (s : Set Φ) with h_step_49860
  let bs := Module.finBasis κ V
  let f : Fin (Module.finrank κ V) → L := fun i => j (bs i : Φ)
  have hsub : j '' (s : Set Φ) ⊆ Submodule.span K₁ (Set.range f) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxV : x ∈ V := Submodule.subset_span hx
    have h1 := bs.sum_repr ⟨x, hxV⟩
    have hx' : x = ∑ i, (bs.repr ⟨x, hxV⟩ i) • (bs i : Φ) := by
      have h2 := congrArg Subtype.val h1
      rw [Submodule.coe_sum] at h2
      simpa using h2.symm
    rw [hx', map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional K₁ (Submodule.span K₁ (Set.range f)) :=
    FiniteDimensional.span_of_finite K₁ (Set.finite_range f)
  calc Module.finrank K₁ (Submodule.span K₁ (j '' (s : Set Φ)))
      ≤ Module.finrank K₁ (Submodule.span K₁ (Set.range f)) :=
        Submodule.finrank_mono (Submodule.span_le.mpr hsub)
    _ ≤ Fintype.card (Fin (Module.finrank κ V)) := finrank_range_le_card f
    _ = Module.finrank κ V := Fintype.card_fin _

theorem submodule_finset_le_of_intermediate_field_lem {L : Type} [Field L] [Algebra κ L] (j : Φ →ₐ[κ] L)
    (K₁ : IntermediateField κ L) (a : Finset Φ) (q m : ℕ) :
    Submodule.span K₁ (j '' (a : Set Φ)) ^ q * Submodule.span K₁ (j '' ((a ^ m : Finset Φ) : Set Φ)) ≤
      Submodule.span K₁ (j '' ((a ^ (q + m) : Finset Φ) : Set Φ)) := by
  have h_step_5657 : ∀ n : ℕ, j '' ((a ^ n : Finset Φ) : Set Φ) = (j '' (a : Set Φ)) ^ n := by
    intro n
    rw [Finset.coe_pow]
    exact Set.image_pow j _ n
  rw [h_step_5657 m, h_step_5657 (q + m), Submodule.span_pow, Submodule.span_mul_span, pow_add]

theorem finrank_finset_eq_zero_of_intermediate_field_lem {L : Type} [Field L] [Algebra κ L] (j : Φ →ₐ[κ] L)
    (K : IntermediateField κ L) [FiniteDimensional K L] (a : Finset Φ) (x₀ : Φ) (hx₀ : x₀ ∈ a) (h_step_13169 : x₀ ≠ 0)
    (h : adjoin κ (finsetDef_343 a) = ⊤) (hgen : IntermediateField.adjoin K (Set.range j) = ⊤) :
    ∃ (m : ℕ) (B : Finset L), B.card = Module.finrank K L ∧ (∀ b ∈ B, b ∈ j '' ((a ^ m : Finset Φ) : Set Φ)) ∧
      ∀ c : L → L, (∀ b ∈ B, c b ∈ K) → ∑ b ∈ B, c b * b = 0 → ∀ b ∈ B, c b = 0 := by
  classical
  set w := j x₀ with hw
  have hw0 : w ≠ 0 := (map_ne_zero j).mpr h_step_13169
  let T : Submonoid L :=
    { carrier := {y | ∃ n, ∃ m ∈ a ^ n, y = j m / w ^ n}
      mul_mem' := by
        rintro _ _ ⟨n, m, hm, rfl⟩ ⟨n', m', hm', rfl⟩
        refine ⟨n + n', m * m', ?_, ?_⟩
        · rw [pow_add]; exact Finset.mul_mem_mul hm hm'
        · rw [map_mul, pow_add, mul_div_mul_comm]
      one_mem' := ⟨0, 1, by simp, by simp⟩ }
  set S : Set L := (fun x => j x / w) '' (a : Set Φ) with hS
  have hST : S ⊆ (T : Set L) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨1, x, by simpa using hx, by simp⟩
  have hle : adjoin κ (finsetDef_343 a) ≤ ((IntermediateField.adjoin K S).restrictScalars κ).comap j := by
    rw [adjoin_le_iff]
    rintro c ⟨x, x', rfl⟩
    change j ((x : Φ) / x') ∈ IntermediateField.adjoin K S
    have e : j ((x : Φ) / x') = (j x / w) / (j x' / w) := by
      rw [map_div₀, div_div_div_cancel_right₀ hw0]
    rw [e]
    exact div_mem (subset_adjoin _ _ ⟨x, x.2, rfl⟩) (subset_adjoin _ _ ⟨x', x'.2, rfl⟩)
  have hsub : Set.range j ⊆ IntermediateField.adjoin K S := by
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ adjoin κ (finsetDef_343 a) := by rw [h]; trivial
    exact hle hy
  have aux_sym_3246 : IntermediateField.adjoin K S = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact IntermediateField.adjoin_le_iff.mpr hsub
  have hA : Algebra.adjoin K S = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x), aux_sym_3246, IntermediateField.top_toSubalgebra]
  have h_step_26873 : Submodule.span K (T : Set L) = ⊤ := by
    rw [eq_top_iff]
    have h1 := Algebra.adjoin_eq_span (R := K) (s := S)
    rw [hA, Algebra.top_toSubmodule] at h1
    rw [h1]
    exact Submodule.span_mono (Submonoid.closure_le.mpr hST)
  obtain ⟨b, h_step_6004, h_step_47815, h_step_8315⟩ := exists_linearIndependent K (T : Set L)
  have h_step_11911 : b.Finite := h_step_8315.setFinite
  set F := h_step_11911.toFinset with hF
  have h_step_26699 : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → L)) := by
    rw [Subtype.range_coe, h_step_47815, h_step_26873]
  let aux_sym_1749 := Module.Basis.mk h_step_8315 h_step_26699
  have hcard : Module.finrank K L = F.card := by
    rw [Module.finrank_eq_nat_card_basis aux_sym_1749, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card b h_step_11911]
  have hT : ∀ y ∈ b, ∃ n, ∃ m ∈ a ^ n, y = j m / w ^ n := fun y hy => h_step_6004 hy
  choose! N aux_sym_10389 h_step_24035 hy using hT
  set m := F.sup N with hm
  have hinj : Function.Injective (fun y : L => y * w ^ m) := mul_left_injective₀ (pow_ne_zero m hw0)
  refine ⟨m, F.image (fun y => y * w ^ m), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, hcard]
  · intro b' hb'
    obtain ⟨y, aux_sym_8175, rfl⟩ := Finset.mem_image.mp hb'
    have hyb : y ∈ b := h_step_11911.mem_toFinset.mp aux_sym_8175
    have hle : N y ≤ m := Finset.le_sup aux_sym_8175
    refine ⟨aux_sym_10389 y * x₀ ^ (m - N y), ?_, ?_⟩
    · have : a ^ m = a ^ N y * a ^ (m - N y) := by rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [Finset.mem_coe, this]
      exact Finset.mul_mem_mul (h_step_24035 y hyb) (Finset.pow_mem_pow hx₀)
    · have e := hy y hyb
      calc j (aux_sym_10389 y * x₀ ^ (m - N y)) = j (aux_sym_10389 y) * w ^ (m - N y) := by rw [map_mul, map_pow]
        _ = j (aux_sym_10389 y) / w ^ N y * (w ^ N y * w ^ (m - N y)) := by field_simp
        _ = y * w ^ m := by rw [← e, ← pow_add, Nat.add_sub_cancel' hle]
  · intro c hc hsum b' hb'
    obtain ⟨y, aux_sym_8175, rfl⟩ := Finset.mem_image.mp hb'
    rw [Finset.sum_image (fun aux_sym_2778 _ y2 _ e => hinj e)] at hsum
    have hsum' : ∑ z ∈ F, c (z * w ^ m) * z = 0 := by
      have : (∑ z ∈ F, c (z * w ^ m) * z) * w ^ m = 0 := by
        rw [Finset.sum_mul, ← hsum]
        exact Finset.sum_congr rfl fun z _ => by ring
      exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero m hw0)
    have h_step_55273 : ∀ z ∈ F, c (z * w ^ m) ∈ K := fun z hz => hc _ (Finset.mem_image_of_mem _ hz)
    have : Fintype b := h_step_11911.fintype
    have hli := linearIndependent_iff'.mp h_step_8315 Finset.univ
      (fun z => if hz : (z : L) ∈ F then (⟨c (z * w ^ m), h_step_55273 z hz⟩ : K) else 0)
    have h0 := hli (by
      rw [← hsum']
      rw [Finset.sum_subtype F (p := fun z => z ∈ b) (fun z => h_step_11911.mem_toFinset)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz : (z : L) ∈ F := h_step_11911.mem_toFinset.mpr z.2
      rw [dif_pos hz]; rfl)
      ⟨y, h_step_11911.mem_toFinset.mp aux_sym_8175⟩ (Finset.mem_univ _)
    rw [dif_pos aux_sym_8175] at h0
    exact congrArg Subtype.val h0

theorem finrank_submodule_le_lem_7 (ha : AuxNs1109 a) (ht : Algebra.trdeg κ Φ = t) (h : adjoin κ (finsetDef_343 a) = ⊤) : ∃ q₀, ∀ q,
    finrankAlgHomFinsetDef κ (List.replicate t a) * (q + t).choose t ≤
      Module.finrank κ (Submodule.span κ ((a ^ (q + q₀) : Finset Φ) : Set Φ)) := by
  obtain ⟨x₀, hx₀, h_step_13169⟩ := ha
  have hlen : (List.replicate t a).length = t := List.length_replicate
  let π : Fin t × a → Fin (List.replicate t a).length := fun p => Fin.cast hlen.symm p.1
  let x : Fin t × a → Φ := fun p => (p.2 : Φ)
  have hx : ∀ i, ∃ s, π s = i ∧ x s ≠ 0 := fun i => ⟨(Fin.cast hlen i, ⟨x₀, hx₀⟩), by simp [π], h_step_13169⟩
  obtain ⟨L, _, _, j, lam, h_step_2799⟩ := alg_hom_exists_lem_13 (κ := κ) π x hx
  have h_step_34538 : auxDef_269 (List.replicate t a) π x := by
    intro i
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, π, x, List.get_eq_getElem, List.getElem_replicate]
    constructor
    · rintro ⟨p, -, rfl⟩
      exact p.2.2
    · intro hy
      exact ⟨(Fin.cast hlen i, ⟨y, hy⟩), by simp, rfl⟩
  have h_step_27500 : ∀ c ∈ List.replicate t a, AuxNs1109 c := by
    intro c hc
    rw [List.eq_of_mem_replicate hc]
    exact ⟨x₀, hx₀, h_step_13169⟩
  have hI := finrank_eq_lem_12 (κ := κ) h_step_27500 (by rw [ht, hlen]) h_step_34538 h_step_2799
  by_cases hI0 : finrankAlgHomFinsetDef κ (List.replicate t a) = 0
  · exact ⟨0, fun q => by simp [hI0]⟩
  set K := adjoin κ (Set.range lam) with h_step_23840
  have hfin : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have hind : AlgebraicIndependent κ lam := by
    rw [h_step_2799.aux_sym_1755.2.2, trdeg_eq_zero_iff.2 inferInstance, zero_add, ht, Fintype.card_fin, hlen]
  let S : Set (Fin t × a) := {p | (p.2 : Φ) ≠ x₀}
  let K₁ := adjoin κ (lam '' S)
  let u : Fin t → L := fun i => lam (i, ⟨x₀, hx₀⟩)
  have hu : AlgebraicIndependent K₁ u := by
    have h1 := ((AlgebraicIndependent.iff_adjoin_image (x := lam) S).1 hind).2
    have h2 : AlgebraicIndependent (Algebra.adjoin κ (lam '' S)) u :=
      h1.comp (fun i => ⟨(i, ⟨x₀, hx₀⟩), by simp [S]⟩) (by
        intro i i' hii'
        simpa using congrArg (fun p : (Sᶜ : Set (Fin t × a)) => (p : Fin t × a).1) hii')
    exact IntermediateField.algebraicIndependent_adjoin_iff.2 h2
  have hK : K₁ ≤ K := adjoin.mono _ _ _ (Set.image_subset_range _ _)
  have h_step_27856 : ∀ i, u i ∈ K := fun i => subset_adjoin _ _ ⟨_, rfl⟩
  have hw : j x₀ ≠ 0 := (map_ne_zero j).2 h_step_13169
  have hgen : IntermediateField.adjoin K (Set.range j) = ⊤ := by
    have hle : Subfield.closure (Set.range j.toRingHom ∪ Set.range lam) ≤
        (IntermediateField.adjoin K (Set.range j)).toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨y, rfl⟩ | ⟨s, rfl⟩)
      · exact subset_adjoin _ _ ⟨y, rfl⟩
      · have hs : lam s ∈ K := subset_adjoin _ _ ⟨s, rfl⟩
        exact (IntermediateField.adjoin K (Set.range j)).algebraMap_mem ⟨lam s, hs⟩
    rw [h_step_2799.gen] at hle
    exact eq_top_iff.2 fun y _ => hle (Subfield.mem_top y)
  obtain ⟨m, B, h_step_17621, h_step_13224, h_step_12421⟩ := finrank_finset_eq_zero_of_intermediate_field_lem j K a x₀ hx₀ h_step_13169 h hgen
  refine ⟨m, fun q => ?_⟩
  let M := Submodule.span K₁ (j '' (a : Set Φ))
  let N := Submodule.span K₁ (j '' ((a ^ m : Finset Φ) : Set Φ))
  let P := Submodule.span K₁ (j '' ((a ^ (q + m) : Finset Φ) : Set Φ))
  have : FiniteDimensional K₁ P :=
    FiniteDimensional.span_of_finite K₁ ((Finset.finite_toSet _).image _)
  have h_step_43837 : j x₀ ∈ M := Submodule.subset_span ⟨x₀, hx₀, rfl⟩
  have h_step_25400 : ∀ i, u i * j x₀ ∈ M := by
    intro i
    have hr := h_step_2799.rel (Fin.cast hlen.symm i)
    rw [← Finset.add_sum_erase _ _ (a := ((i, ⟨x₀, hx₀⟩) : Fin t × a)) (by simp [π])] at hr
    have he := eq_neg_of_add_eq_zero_left hr
    simp only [x, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at he
    change lam (i, ⟨x₀, hx₀⟩) * j x₀ ∈ M
    rw [he]
    refine M.neg_mem (M.sum_mem fun s hs => ?_)
    have hs1 : s.1 = i := by
      have h' := Finset.mem_of_mem_erase hs
      simp [π, Fin.ext_iff] at h'
      exact Fin.ext h'
    have aux_sym_4074 : s ∈ S := by
      intro hsx
      apply Finset.ne_of_mem_erase hs
      exact Prod.ext hs1 (Subtype.ext hsx)
    have hl : lam s ∈ K₁ := subset_adjoin _ _ ⟨s, aux_sym_4074, rfl⟩
    have : lam s * j (s.2 : Φ) = (⟨lam s, hl⟩ : K₁) • j (s.2 : Φ) := rfl
    rw [this]
    exact M.smul_mem _ (Submodule.subset_span ⟨s.2, s.2.2, rfl⟩)
  have hN : ∀ b ∈ B, b ∈ N := fun b hb => Submodule.subset_span (h_step_13224 b hb)
  have hP : M ^ q * N ≤ P := submodule_finset_le_of_intermediate_field_lem j K₁ a q m
  have h1 := finrank_card_le_of_intermediate_field_lem K₁ K hK u hu h_step_27856 (j x₀) hw B h_step_12421 M N P h_step_43837 h_step_25400 hN q hP
  have h2 := finrank_submodule_le_of_intermediate_field_lem j K₁ (a ^ (q + m))
  rw [hI, ← h_step_17621]
  exact h1.trans h2
theorem finrank_submodule_le_lem_4 (t : ℕ) : ∀ (κ' Φ' : Type) [Field κ'] [Field Φ'] [Algebra κ' Φ'] [CharZero κ']
    [Algebra.EssFiniteType κ' Φ'] (a' : Finset Φ'), AuxNs1109 a' → Algebra.trdeg κ' Φ' = t → aux_sym_79 κ' (finsetDef_343 a') = t →
    Module.finrank κ' (Submodule.span κ' (a' : Set Φ')) ≤ (t + 1) * finrankAlgHomFinsetDef κ' (List.replicate t a') := by
  induction t with
  | zero =>
    intro κ' Φ' _ _ _ _ _ a' ha ht h
    have hp := list_lt_lem_11 ha ht h
    simp only [List.replicate_zero, finrank_finset_eq_lem_2] at hp ⊢
    have : Module.Finite κ' Φ' := Module.finite_of_finrank_pos hp
    simpa using Submodule.finrank_le (Submodule.span κ' (a' : Set Φ'))
  | succ t ih =>
    intro κ' Φ' _ _ _ _ _ a' ha ht h
    obtain ⟨y, hy, hy0⟩ := ha
    let x : a' → Φ' := fun s => (s : Φ')
    let π : a' → Fin 1 := fun _ => 0
    have hx' : ∀ i, ∃ s, π s = i ∧ x s ≠ 0 := fun i => ⟨⟨y, hy⟩, Subsingleton.elim _ _, hy0⟩
    obtain ⟨L, _, _, j, lam, hs⟩ := alg_hom_exists_lem_13 (κ := κ') π x hx'
    have aux_sym_8683 : aux_sym_79 κ' (aux_sym_138 x) ≠ 0 := by
      change aux_sym_79 κ' (finsetDef_343 a') ≠ 0
      rw [h]
      exact_mod_cast Nat.succ_ne_zero t
    have hi : AlgebraicIndependent κ' lam := aux_sym_9970.aux_lem_150 hs aux_sym_8683
    obtain ⟨aux_sym_5764, -, hiff⟩ := aux_sym_9970.aux_sym_1755 hs
    have := aux_sym_5764
    have : CharZero (adjoin κ' (Set.range lam)) :=
      charZero_of_injective_algebraMap (algebraMap κ' (adjoin κ' (Set.range lam))).injective
    have aux_sym_9582 : Algebra.trdeg (adjoin κ' (Set.range lam)) L = t := by
      have h1 := hiff.mp hi
      rw [ht] at h1
      simp only [Fintype.card_unique, Nat.cast_one, Nat.cast_add] at h1
      exact (Cardinal.add_right_inj_of_lt_aleph0 Cardinal.one_lt_aleph0).mp h1
    have h_step_51941 : aux_sym_79 (adjoin κ' (Set.range lam)) (finsetDef_343 (a'.image j)) = t := by
      rw [aux_sym_9970.eq_of_finset_lem_105 hs hx' (by rw [h, ht])]
      exact aux_sym_9582
    have haK : AuxNs1109 (a'.image j) := ⟨j y, Finset.mem_image_of_mem _ hy, by simpa using hy0⟩
    have h_step_48032 := ih (adjoin κ' (Set.range lam)) L (a'.image j) haK aux_sym_9582 h_step_51941
    have aux_sym_7163 : AuxNs1109 a' := ⟨y, hy, hy0⟩
    have hI : finrankAlgHomFinsetDef κ' (List.replicate (t + 1) a') =
        finrankAlgHomFinsetDef (adjoin κ' (Set.range lam)) (List.replicate t (a'.image j)) := by
      have h_step_18414 : auxDef_269 [a'] π x := by
        intro i
        ext z
        have aux_sym_8999 : ∀ s : a', (0 : Fin 1) = i := fun _ => Fin.ext (by have := i.2; simp at this ⊢)
        simp [x, π]
        exact fun hz => aux_sym_8999 ⟨z, hz⟩
      rw [List.replicate_succ', finset_eq_lem_20 (l := [a']) (π := π) (by simpa using aux_sym_7163)
        (fun c hc => by rw [List.eq_of_mem_replicate hc]; exact aux_sym_7163) h_step_18414 (by simpa using ht) hs]
      simp [List.map_replicate]
    have hpos := list_lt_lem_11 aux_sym_7163 ht h
    obtain ⟨hfd, aux_sym_446⟩ := finrank_le_lem_64 (fun c hc => by rw [List.eq_of_mem_replicate hc]; exact aux_sym_7163) hpos.ne'
    have := hfd
    have hfin := aux_sym_9970.finrank_le_lem hs hi ⟨⟨y, hy⟩, hy0⟩
    have hr1 : Set.range x = (a' : Set Φ') := by
      ext z
      simp [x]
    have aux_sym_4352 : Set.range (j ∘ x) = ((a'.image j : Finset L) : Set L) := by
      ext z
      simp [x]
    rw [hr1, aux_sym_4352] at hfin
    rw [hI] at aux_sym_446 ⊢
    calc Module.finrank κ' (Submodule.span κ' (a' : Set Φ'))
        ≤ (t + 1) * finrankAlgHomFinsetDef (adjoin κ' (Set.range lam)) (List.replicate t (a'.image j)) +
          finrankAlgHomFinsetDef (adjoin κ' (Set.range lam)) (List.replicate t (a'.image j)) := by omega
      _ = (t + 1 + 1) * finrankAlgHomFinsetDef (adjoin κ' (Set.range lam)) (List.replicate t (a'.image j)) := by ring
theorem finrank_submodule_le_lem (ha : AuxNs1109 a) (ht : Algebra.trdeg κ Φ = t) (h : aux_sym_79 κ (finsetDef_343 a) = t) :
    Module.finrank κ (Submodule.span κ (a : Set Φ)) ≤ (t + 1) * finrankAlgHomFinsetDef κ (List.replicate t a) :=
  finrank_submodule_le_lem_4 t κ Φ a ha ht h
theorem aux_le_lem_3199 (Q r n : ℕ) : (Q + r) ^ (n + 1) ≤ Q ^ (n + 1) + (n + 1) * r * (Q + r) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (Q + r) ^ n * Q ≤ (Q + r) ^ (n + 1) := by
      rw [pow_succ]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    calc (Q + r) ^ (n + 1 + 1) = (Q + r) ^ (n + 1) * Q + r * (Q + r) ^ (n + 1) := by ring
      _ ≤ (Q ^ (n + 1) + (n + 1) * r * (Q + r) ^ n) * Q + r * (Q + r) ^ (n + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = Q ^ (n + 1 + 1) + (n + 1) * r * ((Q + r) ^ n * Q) + r * (Q + r) ^ (n + 1) := by ring
      _ ≤ Q ^ (n + 1 + 1) + (n + 1) * r * (Q + r) ^ (n + 1) + r * (Q + r) ^ (n + 1) :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _) _
      _ = Q ^ (n + 1 + 1) + (n + 1 + 1) * r * (Q + r) ^ (n + 1) := by ring

theorem aux_le_lem_7887 (Q r n t : ℕ) (h : (n + 1) * r * (t + 2) ≤ Q + r) :
    (t + 1) * (Q + r) ^ (n + 1) ≤ (t + 2) * Q ^ (n + 1) := by
  have h1 := aux_le_lem_3199 Q r n
  have h2 : (t + 2) * ((n + 1) * r * (Q + r) ^ n) ≤ (Q + r) ^ (n + 1) := by
    calc (t + 2) * ((n + 1) * r * (Q + r) ^ n) = ((n + 1) * r * (t + 2)) * (Q + r) ^ n := by ring
      _ ≤ (Q + r) * (Q + r) ^ n := Nat.mul_le_mul_right _ h
      _ = (Q + r) ^ (n + 1) := by ring
  have h3 : (t + 2) * (Q + r) ^ (n + 1) ≤ (t + 2) * Q ^ (n + 1) + (Q + r) ^ (n + 1) := by
    calc (t + 2) * (Q + r) ^ (n + 1) ≤ (t + 2) * (Q ^ (n + 1) + (n + 1) * r * (Q + r) ^ n) :=
          Nat.mul_le_mul_left _ h1
      _ = (t + 2) * Q ^ (n + 1) + (t + 2) * ((n + 1) * r * (Q + r) ^ n) := by ring
      _ ≤ (t + 2) * Q ^ (n + 1) + (Q + r) ^ (n + 1) := Nat.add_le_add_left h2 _
  have : (t + 2) * (Q + r) ^ (n + 1) = (t + 1) * (Q + r) ^ (n + 1) + (Q + r) ^ (n + 1) := by ring
  omega

theorem aux_le_lem_1153 (q k : ℕ) : (q + 1) ^ k ≤ k.factorial * (q + k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]; exact Nat.pow_succ_le_ascFactorial _ _

theorem aux_lt_lem_694 (t q₀ c N M : ℕ) (h : (t + 2).factorial * c * N < M) :
    ∃ q, 0 < q + q₀ ∧ c * (q + q₀) * ((t + 1) * ((q + q₀) ^ t * N)) < M * (q + (t + 1)).choose (t + 1) := by
  refine ⟨(t + 1) * (q₀ + 1) * (t + 2), ?_, ?_⟩
  · have : 0 < (t + 1) * (q₀ + 1) * (t + 2) := by positivity
    omega
  set q := (t + 1) * (q₀ + 1) * (t + 2) with hq
  have hr : (t + 1) * q₀ * (t + 2) ≤ (q + 1) + q₀ := by
    have : (t + 1) * q₀ * (t + 2) ≤ q := by
      rw [hq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    omega
  have h1 := aux_le_lem_7887 (q + 1) q₀ t t hr
  have h2 : (q + q₀) ^ (t + 1) ≤ (q + 1 + q₀) ^ (t + 1) := Nat.pow_le_pow_left (by omega) _
  have h3 := aux_le_lem_1153 q (t + 1)
  set D := (t + 2).factorial * c * N with hD
  set C := (q + (t + 1)).choose (t + 1)
  set F := (t + 1).factorial
  have hF : (t + 2).factorial = (t + 2) * F := Nat.factorial_succ _
  have hpos : 0 < (t + 2) * (q + 1) ^ (t + 1) := by positivity
  have e1 : (t + 2) * F * (c * (q + q₀) * ((t + 1) * ((q + q₀) ^ t * N))) = D * ((t + 1) * (q + q₀) ^ (t + 1)) := by
    rw [hD, hF]; ring
  have s1 : D * ((t + 1) * (q + q₀) ^ (t + 1)) ≤ D * ((t + 2) * (q + 1) ^ (t + 1)) :=
    Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ h2) h1)
  have s2 : D * ((t + 2) * (q + 1) ^ (t + 1)) < M * ((t + 2) * (q + 1) ^ (t + 1)) :=
    Nat.mul_lt_mul_of_pos_right h hpos
  have aux_sym_7098 : M * ((t + 2) * (q + 1) ^ (t + 1)) ≤ (t + 2) * F * (M * C) := by
    calc M * ((t + 2) * (q + 1) ^ (t + 1)) ≤ M * ((t + 2) * (F * C)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
      _ = (t + 2) * F * (M * C) := by ring
  have hF0 : 0 < (t + 2) * F := by positivity
  have key : (t + 2) * F * (c * (q + q₀) * ((t + 1) * ((q + q₀) ^ t * N))) < (t + 2) * F * (M * C) := by
    rw [e1]; exact lt_of_le_of_lt s1 (lt_of_lt_of_le s2 aux_sym_7098)
  exact Nat.lt_of_mul_lt_mul_left key

theorem aux_sym_10232 (a : Finset Φ) (ha : AuxNs1109 a) (n : ℕ) : AuxNs1109 (a ^ n) := by
  obtain ⟨x, hx, hx0⟩ := ha
  exact ⟨x ^ n, Finset.pow_mem_pow hx, pow_ne_zero _ hx0⟩

theorem eq_of_finset_list_lem_3 (l : List (Finset Φ)) (a : Finset Φ) (hl : ∀ c ∈ l, AuxNs1109 c) (ha : AuxNs1109 a) (q : ℕ) :
    finrankAlgHomFinsetDef κ (a ^ q :: l) = q * finrankAlgHomFinsetDef κ (a :: l) := by
  induction q with
  | zero => rw [pow_zero, Nat.zero_mul]; exact aux_eq_zero_lem_1179 (κ := κ) (l := l) (1 : Φ)
  | succ q ih =>
    rw [pow_succ, aux_eq_lem_16375 hl (aux_sym_10232 a ha q) ha, ih]; ring

theorem list_eq_of_finset_lem (a : Finset Φ) (ha : AuxNs1109 a) (q k : ℕ) (l : List (Finset Φ)) (hl : ∀ c ∈ l, AuxNs1109 c) :
    finrankAlgHomFinsetDef κ (List.replicate k (a ^ q) ++ l) = q ^ k * finrankAlgHomFinsetDef κ (List.replicate k a ++ l) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    have hl' : ∀ c ∈ a ^ q :: l, AuxNs1109 c := by
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact aux_sym_10232 a ha q
      · exact hl c hc
    have h_step_1859 : ∀ c ∈ List.replicate k a ++ l, AuxNs1109 c := by
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · rw [List.eq_of_mem_replicate hc]; exact ha
      · exact hl c hc
    have p1 : (List.replicate (k + 1) (a ^ q) ++ l).Perm (List.replicate k (a ^ q) ++ (a ^ q :: l)) := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    have p2 : (List.replicate k a ++ (a ^ q :: l)).Perm (a ^ q :: (List.replicate k a ++ l)) :=
      List.perm_middle
    have aux_sym_838 : (List.replicate (k + 1) a ++ l).Perm (a :: (List.replicate k a ++ l)) := by
      rw [List.replicate_succ]; rfl
    rw [aux_eq_lem_3054 p1, ih _ hl', aux_eq_lem_3054 p2, eq_of_finset_list_lem_3 _ a h_step_1859 ha, aux_eq_lem_3054 aux_sym_838]; ring

theorem le_of_submodule_finset_lem (O : ValuationSubring Φ) (hO : Over κ O) (s : Finset Φ) (x : Φ)
    (hx : x ∈ Submodule.span κ (s : Set Φ)) : O.valuation x ≤ s.sup O.valuation := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Finset.le_sup (f := O.valuation) hy
  | zero => simp
  | add y z _ _ hy hz => exact (Valuation.map_add _ _ _).trans (max_le hy hz)
  | smul c y _ hy =>
    rw [Algebra.smul_def, map_mul]
    calc O.valuation (algebraMap κ Φ c) * O.valuation y ≤ 1 * O.valuation y :=
          mul_le_mul_left ((O.valuation_le_one_iff _).2 (hO c)) _
      _ ≤ s.sup O.valuation := by rw [one_mul]; exact hy

theorem le_of_finset_lem_108 (O : ValuationSubring Φ) (a : Finset Φ) (n : ℕ) :
    (a ^ n).sup O.valuation ≤ a.sup O.valuation ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine Finset.sup_le fun x hx => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.1 hx
    rw [map_mul]
    exact mul_le_mul' ((Finset.le_sup (f := O.valuation) hy).trans ih) (Finset.le_sup (f := O.valuation) hz)

theorem coeff_of_mvpoly_lem_21 {σ : Type} (O : ValuationSubring Φ) (ℓ P : MvPolynomial σ Φ) (m : ℕ) :
    ((ℓ ^ m * P).support.sup fun α => O.valuation ((ℓ ^ m * P).coeff α)) =
      (ℓ.support.sup fun α => O.valuation (ℓ.coeff α)) ^ m *
        P.support.sup fun α => O.valuation (P.coeff α) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ']
    rw [mul_assoc, of_mvpoly_lem_331, ih, mul_assoc]

theorem mvpoly_coeff_eq_lem_48 {σ : Type} [Fintype σ] (x : σ → Φ) (s : σ) :
    (∑ s', MvPolynomial.X s' * MvPolynomial.C (x s')).coeff (Finsupp.single s 1) = x s := by
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single s]
  · rw [mul_comm, MvPolynomial.coeff_C_mul]; simp
  · intro s' _ hs'
    rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    have : Finsupp.single s' 1 ≠ Finsupp.single s 1 := fun h => hs' (Finsupp.single_left_injective one_ne_zero h)
    simp [this]
  · simp

theorem coeff_le_of_mvpoly_submodule_lem {σ : Type} [Fintype σ] (O : ValuationSubring Φ) (hO : Over κ O) (x : σ → Φ) (b V : Finset Φ)
    (hb : ∀ y ∈ b, ∃ s, x s = y) (m : ℕ) (P : MvPolynomial σ Φ)
    (hc : ∀ α, ((∑ s, MvPolynomial.X s * MvPolynomial.C (x s)) ^ m * P).coeff α ∈ Submodule.span κ (V : Set Φ))
    (α : σ →₀ ℕ) (hα : P.coeff α ≠ 0) :
    O.valuation (P.coeff α) * b.sup O.valuation ^ m ≤ V.sup O.valuation := by
  set ℓ : MvPolynomial σ Φ := ∑ s, MvPolynomial.X s * MvPolynomial.C (x s)
  have h1 : ((ℓ ^ m * P).support.sup fun α => O.valuation ((ℓ ^ m * P).coeff α)) ≤ V.sup O.valuation :=
    Finset.sup_le fun β _ => le_of_submodule_finset_lem O hO V _ (hc β)
  rw [coeff_of_mvpoly_lem_21] at h1
  have h2 : b.sup O.valuation ≤ ℓ.support.sup fun α => O.valuation (ℓ.coeff α) := by
    refine Finset.sup_le fun y hy => ?_
    obtain ⟨s, rfl⟩ := hb y hy
    by_cases h0 : x s = 0
    · rw [h0, map_zero]; exact zero_le
    · have aux_sym_8282 : ℓ.coeff (Finsupp.single s 1) = x s := mvpoly_coeff_eq_lem_48 x s
      have hmem : Finsupp.single s 1 ∈ ℓ.support := by
        rw [MvPolynomial.mem_support_iff, aux_sym_8282]; exact h0
      have := Finset.le_sup (f := fun α => O.valuation (ℓ.coeff α)) hmem
      rw [aux_sym_8282] at this; exact this
  have h3 : O.valuation (P.coeff α) ≤ P.support.sup fun α => O.valuation (P.coeff α) :=
    Finset.le_sup (f := fun α => O.valuation (P.coeff α)) (MvPolynomial.mem_support_iff.2 hα)
  calc O.valuation (P.coeff α) * b.sup O.valuation ^ m
      ≤ (P.support.sup fun α => O.valuation (P.coeff α)) * (ℓ.support.sup fun α => O.valuation (ℓ.coeff α)) ^ m :=
        mul_le_mul' h3 (pow_le_pow_left' h2 m)
    _ = _ := mul_comm _ _
    _ ≤ _ := h1

theorem aux_eq_lem_3582 (x : Cardinal) (t : ℕ) (h : x + (1 : ℕ) = ((t + 1 : ℕ) : Cardinal)) : x = t := by
  have : x < Cardinal.aleph0 := by
    have h2 : x ≤ x + (1:ℕ) := le_self_add
    rw [h] at h2; exact lt_of_le_of_lt h2 (Cardinal.natCast_lt_aleph0)
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 this
  norm_cast at h ⊢; omega

theorem eq_of_finset_lem_233 (a : Finset Φ) (h : adjoin κ (finsetDef_343 a) = ⊤) (n : ℕ) :
    aux_sym_79 κ (finsetDef_343 (a ^ (n + 1))) = Algebra.trdeg κ Φ := by
  have hle : finsetDef_343 a ⊆ (adjoin κ (finsetDef_343 (a ^ (n + 1))) : Set Φ) := by
    rintro w ⟨⟨y, hy⟩, ⟨z, hz⟩, rfl⟩
    by_cases h_step_18726 : z = 0
    · simp [h_step_18726]
    · have h1 : z ^ n * y ∈ a ^ (n + 1) := by
        rw [pow_succ]; exact Finset.mul_mem_mul (Finset.pow_mem_pow hz) hy
      have h2 : z ^ (n + 1) ∈ a ^ (n + 1) := Finset.pow_mem_pow hz
      have e : y / z = (z ^ n * y) / z ^ (n + 1) := by
        field_simp
        ring
      apply IntermediateField.subset_adjoin
      exact ⟨⟨_, h1⟩, ⟨_, h2⟩, e⟩
  have htop : adjoin κ (finsetDef_343 (a ^ (n + 1))) = ⊤ := by
    rw [eq_top_iff, ← h, IntermediateField.adjoin_le_iff]; exact hle
  rw [aux_sym_79, htop]
  exact (IntermediateField.topEquiv).trdeg_eq

theorem ne_zero_of_list_lem (ha : AuxNs1109 a) (hb : AuxNs1109 b) (ht : Algebra.trdeg κ Φ = (t + 1 : ℕ)) (h : adjoin κ (finsetDef_343 a) = ⊤)
    (hb' : aux_sym_79 κ (finsetDef_343 b) = (t + 1 : ℕ)) (c : ℕ)
    (hc : (t + 2).factorial * c * finrankAlgHomFinsetDef κ (b :: List.replicate t a) < finrankAlgHomFinsetDef κ (List.replicate (t + 1) a)) :
    ∃ (q : ℕ) (s : Φ), 0 < q ∧ s ≠ 0 ∧ ∀ O : ValuationSubring Φ, Over κ O →
      O.valuation s * b.sup O.valuation ^ (c * q) ≤ a.sup O.valuation ^ q := by
  classical
  obtain ⟨y₀, hy₀, h_step_27024⟩ := hb
  have hx1 : ∀ i : Fin 1, ∃ s : b, (fun _ : b => (0 : Fin 1)) s = i ∧ (s : Φ) ≠ 0 :=
    fun i => ⟨⟨y₀, hy₀⟩, Subsingleton.elim _ _, h_step_27024⟩
  obtain ⟨L, _, _, j, lam, hS⟩ := alg_hom_exists_lem_13 (κ := κ) (fun _ : b => (0 : Fin 1)) (fun y : b => (y : Φ)) hx1
  have hx : ∃ s : b, (s : Φ) ≠ 0 := ⟨⟨y₀, hy₀⟩, h_step_27024⟩
  have hi : AlgebraicIndependent κ lam := by
    refine aux_sym_9970.aux_lem_150 hS ?_
    change aux_sym_79 κ (finsetDef_343 b) ≠ 0
    rw [hb']; exact_mod_cast Nat.succ_ne_zero t
  obtain ⟨aux_sym_5764, -, hiff⟩ := aux_sym_9970.aux_sym_1755 hS
  have : Algebra.EssFiniteType (adjoin κ (Set.range lam)) L := aux_sym_5764
  have aux_sym_9582 : Algebra.trdeg (adjoin κ (Set.range lam)) L = t := by
    have e := hiff.1 hi
    rw [ht, Fintype.card_fin] at e
    exact aux_eq_lem_3582 _ t e
  have h_step_34538 : auxDef_269 [b] (fun _ : b => (0 : Fin 1)) (fun y : b => (y : Φ)) := by
    intro i
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    have aux_sym_8999 : (0 : Fin 1) = i := by
      apply Fin.ext
      have := i.isLt
      simp only [List.length_singleton] at this
      simp only [Fin.val_zero]
      omega
    have h_step_29053 : [b].get i = b := by
      have : i.val = 0 := by have := i.isLt; simp only [List.length_singleton] at this; omega
      simp [List.get_eq_getElem, this]
    rw [h_step_29053]
    exact ⟨fun ⟨hy, _⟩ => by exact_mod_cast hy, fun hy => ⟨hy, aux_sym_8999⟩⟩
  set N := finrankAlgHomFinsetDef κ (b :: List.replicate t a)
  set M := finrankAlgHomFinsetDef κ (List.replicate (t + 1) a)
  have upper : ∀ n : ℕ, Module.finrank (adjoin κ (Set.range lam))
      (Submodule.span (adjoin κ (Set.range lam)) (((a ^ (n + 1)).image j : Finset L) : Set L)) ≤
        (t + 1) * ((n + 1) ^ t * N) := by
    intro n
    have h_step_28922 : AuxNs1109 ((a ^ (n + 1)).image j) := by
      obtain ⟨z, hz, h_step_18726⟩ := aux_sym_10232 a ha (n + 1)
      exact ⟨j z, Finset.mem_image_of_mem _ hz, (map_ne_zero j).2 h_step_18726⟩
    have aux_sym_6778 : aux_sym_79 (adjoin κ (Set.range lam)) (finsetDef_343 ((a ^ (n + 1)).image j)) = t := by
      rw [aux_sym_9970.eq_of_finset_lem_105 hS hx1 (eq_of_finset_lem_233 a h n), aux_sym_9582]
    have h1 := finrank_submodule_le_lem (κ := adjoin κ (Set.range lam)) (Φ := L) h_step_28922 aux_sym_9582 aux_sym_6778
    have hl' : ∀ c ∈ List.replicate t (a ^ (n + 1)), AuxNs1109 c := by
      intro c hc; rw [List.eq_of_mem_replicate hc]; exact aux_sym_10232 a ha (n + 1)
    have hl : ∀ c ∈ [b], AuxNs1109 c := by
      intro c hc; rw [List.mem_singleton.1 hc]; exact ⟨y₀, hy₀, h_step_27024⟩
    have h2 := finset_eq_lem_20 (l := [b]) (l' := List.replicate t (a ^ (n + 1))) hl hl' h_step_34538
      (by rw [ht]; simp) hS
    rw [List.map_replicate] at h2
    rw [← h2, list_eq_of_finset_lem a ha (n + 1) t [b] hl, aux_eq_lem_3054 (List.perm_append_singleton b _)] at h1
    exact h1
  obtain ⟨q₀, hq₀⟩ := finrank_submodule_le_lem_7 (t := t + 1) ha ht h
  obtain ⟨q, h_step_27044, hlt⟩ := aux_lt_lem_694 t q₀ c N M hc
  obtain ⟨n, hn⟩ : ∃ n, q + q₀ = n + 1 := ⟨q + q₀ - 1, by omega⟩
  have hm : c * (n + 1) * Module.finrank (adjoin κ (Set.range lam))
      (Submodule.span (adjoin κ (Set.range lam)) (((a ^ (n + 1)).image j : Finset L) : Set L)) <
        Module.finrank κ (Submodule.span κ ((a ^ (n + 1) : Finset Φ) : Set Φ)) := by
    have h1 := Nat.mul_le_mul_left (c * (n + 1)) (upper n)
    have h2 := hq₀ q
    rw [hn] at hlt h2
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2)
  obtain ⟨P, hP0, hPc⟩ := aux_sym_9970.aux_lem_15105 hS hi hx (a ^ (n + 1)) (c * (n + 1)) hm
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 hP0
  refine ⟨n + 1, P.coeff α, Nat.succ_pos n, hα, fun O hO => ?_⟩
  have hbx : ∀ y ∈ b, ∃ s : b, (s : Φ) = y := fun y hy => ⟨⟨y, hy⟩, rfl⟩
  exact (coeff_le_of_mvpoly_submodule_lem O hO (fun y : b => (y : Φ)) b (a ^ (n + 1)) hbx (c * (n + 1)) P hPc α hα).trans
    (le_of_finset_lem_108 O a (n + 1))

end
end aux_sym_10583
