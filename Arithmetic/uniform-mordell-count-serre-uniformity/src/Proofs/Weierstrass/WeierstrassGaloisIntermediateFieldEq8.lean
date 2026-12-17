module
public import Proofs.Weierstrass.WeierstrassNumberFieldPowerSeries2

@[expose] public section

namespace AuxNs3019.AuxNs4930

open aux_sym_4157 IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

theorem aux_eq_lem_12797 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_7900 w (a * b) = aux_sym_7900 w a + aux_sym_7900 w b := by
  unfold aux_sym_7900
  rw [map_mul, WithZero.log_mul (by simpa using ha) (by simpa using hb)]
  ring

theorem aux_eq_lem_15283 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_7900 w (a / b) = aux_sym_7900 w a - aux_sym_7900 w b := by
  unfold aux_sym_7900
  rw [map_div₀, WithZero.log_div (by simpa using ha) (by simpa using hb)]
  ring

theorem aux_eq_lem_3675 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (a : L)
    (n : ℕ) : aux_sym_7900 w (a ^ n) = n * aux_sym_7900 w a := by
  unfold aux_sym_7900
  rw [map_pow, WithZero.log_pow]
  simp

theorem le_of_number_field_lem_12 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {a : L}
    (ha : w.valuation L a ≤ 1) : 0 ≤ aux_sym_7900 w a := by
  unfold aux_sym_7900
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have h0 : w.valuation L a ≠ 0 := by simpa using ha0
  have := (WithZero.log_le_log h0 one_ne_zero).2 ha
  simp at this
  omega

theorem aux_le_lem_10320 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {a : L} (ha : 0 ≤ aux_sym_7900 w a) : w.valuation L a ≤ 1 := by
  unfold aux_sym_7900 at ha
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have h0 : w.valuation L a ≠ 0 := by simpa using ha0
  rw [← WithZero.log_le_log h0 one_ne_zero]
  simp
  omega

theorem aux_sym_5099 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  have : (n : L) = algebraMap (𝓞 L) L (n : 𝓞 L) := by simp
  rw [this]
  exact w.valuation_le_one _

omit [NumberField F] in
theorem eq_of_weierstrass_lem_87 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    aux_sym_4971 W - 1728 = W.c₆ ^ 2 / W.Δ := by
  unfold aux_sym_4971
  have := W.c_relation
  field_simp
  linear_combination -this

theorem le_of_weierstrass_lem_12 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (h_step_8279 : W.c₄ ≠ 0)
    (h_step_46974 : W.c₆ ≠ 0) (e : ℕ) (he : e = 2 ∨ e = 3) (v : HeightOneSpectrum (𝓞 F))
    (hj : 0 ≤ aux_sym_7900 v (aux_sym_4971 W)) (hd : ¬ (e : ℤ) ∣ aux_sym_7900 v W.Δ) :
    1 ≤ aux_sym_7900 v (aux_sym_4971 W * (aux_sym_4971 W - 1728)) := by
  have hj0 : aux_sym_4971 W ≠ 0 := by unfold aux_sym_4971; exact div_ne_zero (pow_ne_zero _ h_step_8279) hΔ
  have hj1 : aux_sym_4971 W - 1728 ≠ 0 := by
    rw [eq_of_weierstrass_lem_87 W hΔ]; exact div_ne_zero (pow_ne_zero _ h_step_46974) hΔ
  have hj' : 0 ≤ aux_sym_7900 v (aux_sym_4971 W - 1728) := by
    apply le_of_number_field_lem_12
    refine le_trans (Valuation.map_sub _ _ _) (max_le (aux_le_lem_10320 v hj) ?_)
    exact_mod_cast aux_sym_5099 v 1728
  rw [aux_eq_lem_12797 v hj0 hj1]
  have e1 : aux_sym_7900 v (aux_sym_4971 W) = 3 * aux_sym_7900 v W.c₄ - aux_sym_7900 v W.Δ := by
    unfold aux_sym_4971; rw [aux_eq_lem_15283 v (pow_ne_zero _ h_step_8279) hΔ, aux_eq_lem_3675]; push_cast; ring
  have e2 : aux_sym_7900 v (aux_sym_4971 W - 1728) = 2 * aux_sym_7900 v W.c₆ - aux_sym_7900 v W.Δ := by
    rw [eq_of_weierstrass_lem_87 W hΔ, aux_eq_lem_15283 v (pow_ne_zero _ h_step_46974) hΔ, aux_eq_lem_3675]; push_cast; ring
  rcases he with rfl | rfl
  · have : aux_sym_7900 v (aux_sym_4971 W - 1728) ≠ 0 := by
      intro h0; apply hd; rw [e2] at h0; exact ⟨aux_sym_7900 v W.c₆, by push_cast; linarith⟩
    omega
  · have : aux_sym_7900 v (aux_sym_4971 W) ≠ 0 := by
      intro h0; apply hd; rw [e1] at h0; exact ⟨aux_sym_7900 v W.c₄, by push_cast; linarith⟩
    omega

omit [NumberField F] in
theorem aux_lem_9771 {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (f : K →ₐ[F] L) (P : (W.baseChange K).toAffine.Point) (i : Fin 2) :
    (Affine.Point.map (W' := W) f P).xRep i = f (P.xRep i) := by
  cases P <;> fin_cases i <;> simp [Affine.Point.map, Affine.Point.xRep]

theorem alg_hom_of_weierstrass_intermediate_field_lem (W : WeierstrassCurve F) (K : IntermediateField F (AlgebraicClosure F))
    [DecidableEq K] (σ : K ≃ₐ[F] K) (n : ℕ) (P : (W.baseChange K).toAffine.Point) :
    aux_sym_5431 W (σ.liftNormal (AlgebraicClosure F) ^ n) (Affine.Point.map (W' := W) K.val P) =
      Affine.Point.map (W' := W) K.val
        (Affine.Point.map (W' := W) ((σ ^ n : K ≃ₐ[F] K) : K →ₐ[F] K) P) := by
  have key : ((σ.liftNormal (AlgebraicClosure F) ^ n :
      AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp K.val =
        K.val.comp ((σ ^ n : K ≃ₐ[F] K) : K →ₐ[F] K) := by
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      ext x
      have h1 : (σ.liftNormal (AlgebraicClosure F)) (K.val x) = K.val (σ x) :=
        AlgEquiv.liftNormal_commutes σ (AlgebraicClosure F) x
      have h2 := DFunLike.congr_fun ih (σ x)
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h2 ⊢
      rw [pow_succ, AlgEquiv.mul_apply, h1, h2, pow_succ, AlgEquiv.mul_apply]
  unfold aux_sym_5431
  rw [Affine.Point.map_map, Affine.Point.map_map, key]

noncomputable def aux_sym_5229 {K : Type} [Field K] [Algebra F K] (W : WeierstrassCurve F) :
    (W.baseChange K).toAffine.Point → Finset K
  | .zero => ∅
  | .some (x := x) (y := y) _ => {x, y}

theorem aux_eq_zero_lem_2061 (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (he : weierstrassZmodDef_3 W p e) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ IsGalois F K ∧
      (∃ ξ : K, IsPrimitiveRoot ξ 12) ∧
      ∀ [DecidableEq K] (R : auxDef_4766 W), p • R = 0 →
        ∃ R' : (W.baseChange K).toAffine.Point, Affine.Point.map (W' := W) K.val R' = R := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) 12
  let S : Set (AlgebraicClosure F) :=
    ↑(insert ζ (Finset.univ.biUnion fun v => aux_sym_5229 W (e v)))
  let K₀ := IntermediateField.adjoin F S
  have hK₀ : FiniteDimensional F K₀ :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let K := IntermediateField.normalClosure F K₀ (AlgebraicClosure F)
  have hle : K₀ ≤ K := IntermediateField.le_normalClosure K₀
  have hS : ∀ x ∈ S, x ∈ K := fun x hx => hle (IntermediateField.subset_adjoin F S hx)
  have h_step_21185 : ζ ∈ K := hS ζ (by simp [S])
  refine ⟨K, inferInstance, inferInstance, ⟨⟨ζ, h_step_21185⟩, ?_⟩, ?_⟩
  · exact (IsPrimitiveRoot.map_iff_of_injective (f := K.val) K.val.injective).mp hζ
  · intro _ R hR
    obtain ⟨v, rfl⟩ := he.2 R hR
    have hmem : ∀ z ∈ aux_sym_5229 W (e v), z ∈ K := fun z hz =>
      hS z (by
        simp only [S, Finset.coe_insert, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
          Set.iUnion_true, Set.mem_insert_iff, Set.mem_iUnion, Finset.mem_coe]
        exact Or.inr ⟨v, hz⟩)
    revert hmem
    rcases e v with _ | ⟨x, y, hxy⟩
    · intro _
      exact ⟨0, rfl⟩
    · intro hmem
      have hx : x ∈ K := hmem x (by simp [aux_sym_5229])
      have hy : y ∈ K := hmem y (by simp [aux_sym_5229])
      have hns : (W.baseChange K).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
        (W.toAffine.baseChange_nonsingular (f := K.val) K.val.injective
          ⟨x, hx⟩ ⟨y, hy⟩).mp hxy
      exact ⟨Affine.Point.some _ _ hns, rfl⟩

theorem finset_ne_of_number_field_lem {L : Type} [Field L] [NumberField L] {a : L}
    (ha : a ≠ 0) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 L)), ∀ w, w.valuation L a ≠ 1 → w ∈ S := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) a
  have hn : n ≠ 0 := by rintro rfl; simp at ha
  have aux_sym_6653 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hfin := Ideal.finite_factors (R := 𝓞 L) (I := Ideal.span {n * d})
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hn aux_sym_6653)
  refine ⟨hfin.toFinset, fun w hw => hfin.mem_toFinset.2 ?_⟩
  rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  by_contra hnot
  apply hw
  have h1 : n ∉ w.asIdeal := fun h => hnot (w.asIdeal.mul_mem_right d h)
  have h2 : d ∉ w.asIdeal := fun h => hnot (w.asIdeal.mul_mem_left n h)
  have e1 : w.intValuation n = 1 := le_antisymm (w.intValuation_le_one n)
    (not_lt.1 fun h => h1 ((w.intValuation_lt_one_iff_mem n).1 h))
  have e2 : w.intValuation d = 1 := le_antisymm (w.intValuation_le_one d)
    (not_lt.1 fun h => h2 ((w.intValuation_lt_one_iff_mem d).1 h))
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, e1, e2, div_one]

theorem alg_hom_lt_of_number_field_lem {L : Type} [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : F, w.valuation L (algebraMap F L x) = v.valuation F x ^ n :=
  have := hw
  ⟨v.asIdeal.ramificationIdx' w.asIdeal,
    Nat.pos_of_ne_zero
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot),
    fun x => (HeightOneSpectrum.valuation_liesOver L v w x).symm⟩

theorem finrank_ideal_le_of_number_field_lem_8 {L : Type} [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) (hx : 1 ≤ aux_sym_7900 v x)
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ w, w.asIdeal.LiesOver v.asIdeal → w ∈ S) :
    (finrank F L : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ ∑ w ∈ S,
      (if w.asIdeal.LiesOver v.asIdeal then (aux_sym_7900 w (algebraMap F L x) : ℝ) *
        log (Ideal.absNorm w.asIdeal) else 0) := by
  have h_step_9234 : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
  have h_step_12338 : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) *
        log (Ideal.absNorm v.asIdeal) ≤
      (aux_sym_7900 w (algebraMap F L x) : ℝ) * log (Ideal.absNorm w.asIdeal) := by
    intro w hw
    have h_step_26621 : aux_sym_7900 w (algebraMap F L x) =
        (w.asIdeal.ramificationIdx (𝓞 F) : ℤ) * aux_sym_7900 v x := by
      unfold aux_sym_7900
      rw [← HeightOneSpectrum.valuation_liesOver L v w x, WithZero.log_pow,
        Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, nsmul_eq_mul]
      ring
    have hnorm : (Ideal.absNorm w.asIdeal : ℝ) =
        (Ideal.absNorm v.asIdeal : ℝ) ^ w.asIdeal.inertiaDeg (𝓞 F) := by
      rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal]
      push_cast
      rfl
    rw [h_step_26621, hnorm, Real.log_pow]
    push_cast
    have h1 : (1 : ℝ) ≤ aux_sym_7900 v x := by exact_mod_cast hx
    have he : (0 : ℝ) ≤ w.asIdeal.ramificationIdx (𝓞 F) := by positivity
    have hf : (0 : ℝ) ≤ w.asIdeal.inertiaDeg (𝓞 F) := by positivity
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg he hf) h_step_9234) (sub_nonneg.2 h1)]
  have hsum : ∑ w ∈ S.filter (fun w => w.asIdeal.LiesOver v.asIdeal),
      w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = finrank F L := by
    rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L,
      ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)]
    refine Finset.sum_bij (fun w hw => (⟨w.asIdeal, w.isPrime, (Finset.mem_filter.mp hw).2⟩ :
      v.asIdeal.primesOver (𝓞 L))) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ h
      exact HeightOneSpectrum.ext (congrArg Subtype.val h)
    · intro q _
      have hq : q.1.LiesOver v.asIdeal := q.2.2
      have aux_sym_2439 : q.1 ≠ ⊥ := by
        intro h0
        apply v.ne_bot
        rw [hq.over, h0]
        exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
      let w : HeightOneSpectrum (𝓞 L) := ⟨q.1, q.2.1, aux_sym_2439⟩
      exact ⟨w, Finset.mem_filter.mpr ⟨hS w hq, hq⟩, rfl⟩
  calc (finrank F L : ℝ) * log (Ideal.absNorm v.asIdeal)
      = ∑ w ∈ S, (if w.asIdeal.LiesOver v.asIdeal then
          ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) *
            log (Ideal.absNorm v.asIdeal) else 0) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul, ← hsum]
        push_cast
        rfl
    _ ≤ _ := by
        refine Finset.sum_le_sum fun w _ => ?_
        split_ifs with hw
        · exact h_step_12338 w hw
        · exact le_rfl

def auxDef_6797 (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem aux_le_lem_7884 (k : ℕ) (hk : 2 ≤ k) : 5 ≤ auxDef_6797 k :=
  calc 5 ≤ 2 ^ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)

theorem aux_eq_lem_14425 : auxDef_5059 = auxDef_6797 160 := rfl

theorem aux_le_lem_4359 : 5 ≤ auxDef_5059 :=
  (aux_le_lem_7884 160 (by norm_num)).trans aux_eq_lem_14425.ge

theorem aux_sym_4910 (h_step_39657 : weierstrassNumberFieldZmodDef) (h_step_35866 : weierstrassNumberFieldFinrankDef_77)
    (hIn : weierstrassGaloisNumberFieldDef_2) (W : WeierstrassCurve F) (p e : ℕ) (s : Finset (auxDef_4766 W))
    (hΔ : W.Δ ≠ 0) (h_step_8279 : W.c₄ ≠ 0) (h_step_46974 : W.c₆ ≠ 0) (hp : p.Prime)
    (hpT : auxDef_5059 ≤ p)
    (he : e = 2 ∨ e = 3) (hs : ∀ T ∈ s, addOrderOf T = p)
    (h_step_39849 : ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (∀ R : auxDef_4766 W, p • R = 0 → (aux_sym_5431 W (τ ^ e) R).xRep = R.xRep) →
      (∃ R : auxDef_4766 W, p • R = 0 ∧ (aux_sym_5431 W τ R).xRep ≠ R.xRep) →
        ∃ T ∈ s, aux_sym_5431 W τ T ∈ AddSubgroup.zmultiples T) :
    ht (aux_sym_4971 W) ≤ log p ^ 3 ∨
      weierstrassNumberFieldFinrankDef_26 W p e ≤ s.card * (ht (aux_sym_4971 W) / 5000 + log p ^ 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have aux_sym_8215 : 5 ≤ p := le_trans aux_le_lem_4359 hpT
  by_cases h_step_41736 : ht (aux_sym_4971 W) ≤ log p ^ 3
  · exact Or.inl h_step_41736
  right
  obtain ⟨e0, he0, -⟩ := h_step_39657 F W p hΔ (by omega)
  obtain ⟨K, h_step_30404, h_step_41372, ⟨ξ, hξ⟩, h_step_33601⟩ := aux_eq_zero_lem_2061 W p e0 he0
  let _ : DecidableEq K := fun a b => Classical.propDecidable (a = b)
  have hdesc : ∀ R : auxDef_4766 W, p • R = 0 → ∃ R' : (W.baseChange K).toAffine.Point,
      Affine.Point.map (W' := W) K.val R' = R := fun R hR => h_step_33601 R hR
  let _ : NumberField K :=
    { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F K }
  have hinj : Function.Injective (Affine.Point.map (W' := W) K.val) :=
    Affine.Point.map_injective K.val
  obtain ⟨S0, hS0⟩ : ∃ S0 : (W.baseChange K).toAffine.Point, addOrderOf S0 = p := by
    have aux_sym_6589 : (Pi.single 0 1 : Fin 2 → ZMod p) ≠ 0 := by
      intro h; have := congr_fun h 0; simp at this
    have hT : p • e0 (Pi.single 0 1) = 0 := by
      rw [← map_nsmul]
      have : p • (Pi.single 0 1 : Fin 2 → ZMod p) = 0 := by ext i; simp
      rw [this, map_zero]
    obtain ⟨S0, hS0⟩ := hdesc _ hT
    refine ⟨S0, ?_⟩
    rw [← addOrderOf_injective _ hinj S0, hS0]
    exact addOrderOf_eq_prime hT fun h => aux_sym_6589 (he0.1 (h.trans (map_zero e0).symm))
  have hd' : ∀ T : auxDef_4766 W, ∃ T' : (W.baseChange K).toAffine.Point,
      p • T = 0 → Affine.Point.map (W' := W) K.val T' = T := fun T => by
    by_cases h : p • T = 0
    · obtain ⟨T', hT'⟩ := hdesc T h; exact ⟨T', fun _ => hT'⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose desc h_step_18479 using hd'
  have aux_sym_2720 : ∀ T ∈ s, p • T = 0 := fun T hT => by
    rw [← hs T hT]; exact addOrderOf_nsmul_eq_zero T
  set x : F := aux_sym_4971 W * (aux_sym_4971 W - 1728) with hx
  set a : HeightOneSpectrum (𝓞 K) → ℝ := fun w =>
    (aux_sym_7900 w (algebraMap F K x) : ℝ) * log (Ideal.absNorm w.asIdeal) with ha
  obtain ⟨h_step_51506, h_step_47003⟩ := finset_ne_of_number_field_lem (L := K)
    (a := algebraMap F K W.Δ) (by simpa using hΔ)
  set S : auxDef_4766 W → Finset (HeightOneSpectrum (𝓞 K)) :=
    fun T => h_step_51506.filter (weierstrassNumberFieldAlgHomDef_5 W p (desc T)) with hS
  have hbound : ∀ T ∈ s,
      (∑ w ∈ S T, a w) / finrank ℚ K ≤ ht (aux_sym_4971 W) / 5000 + log p ^ 3 := by
    intro T hT
    have h1 : addOrderOf (desc T) = p := by
      rw [← addOrderOf_injective _ hinj, h_step_18479 T (aux_sym_2720 T hT), hs T hT]
    rcases h_step_35866 F K W p (desc T) (S T) ξ hΔ hp hpT hξ h1
      (fun w hw => (Finset.mem_filter.1 hw).2) with h | h
    · exact absurd h h_step_41736
    · exact h
  have h_step_47223 : ∀ {L : Type} [Field L] [NumberField L] [Algebra F L]
      (w : HeightOneSpectrum (𝓞 L)),
      w.valuation L (algebraMap F L (aux_sym_4971 W)) ≤ 1 → 0 ≤ aux_sym_7900 w (algebraMap F L x) := by
    intro L _ _ _ w hw
    apply le_of_number_field_lem_12
    rw [hx, map_mul, map_mul]
    refine mul_le_one' hw ?_
    rw [map_sub, map_ofNat]
    refine le_trans (Valuation.map_sub _ _ _) (max_le hw ?_)
    exact_mod_cast aux_sym_5099 w 1728
  have ha0 : ∀ T, ∀ w ∈ S T, 0 ≤ a w := by
    intro T w hw
    have h_step_38998 := (Finset.mem_filter.1 hw).2
    exact mul_nonneg (by exact_mod_cast h_step_47223 w h_step_38998.2.1) (Real.log_natCast_nonneg _)
  set V : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F (6 * p : F) = 1 ∧
    0 ≤ aux_sym_7900 v (aux_sym_4971 W) ∧ ¬ (e : ℤ) ∣ aux_sym_7900 v W.Δ} with hV
  obtain ⟨aux_sym_4576, h_step_4081⟩ := finset_ne_of_number_field_lem (a := W.Δ) hΔ
  have h_step_20280 : V.Finite := by
    refine (aux_sym_4576.finite_toSet).subset fun v aux_sym_6589 => h_step_4081 v fun h1 => aux_sym_6589.2.2 ?_
    unfold aux_sym_7900; rw [h1]; simp
  have h_step_47011 : ∀ v ∈ V, ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal.LiesOver v.asIdeal →
      ∃ T ∈ s, weierstrassNumberFieldAlgHomDef_5 W p (desc T) w := by
    intro v aux_sym_6589 w hw
    obtain ⟨n, hn, aux_sym_1515⟩ := alg_hom_lt_of_number_field_lem v w hw
    obtain ⟨σ, h_step_5365, aux_sym_4717, aux_sym_5406⟩ :=
      hIn F K W p e S0 v w hΔ hp aux_sym_8215 he hS0 hw aux_sym_6589.1 aux_sym_6589.2.1 aux_sym_6589.2.2
    set τ := σ.liftNormal (AlgebraicClosure F)
    have hA : ∀ R : auxDef_4766 W, p • R = 0 → (aux_sym_5431 W (τ ^ e) R).xRep = R.xRep := by
      intro R hR
      obtain ⟨R', hR'⟩ := hdesc R hR
      have h_step_661 : p • R' = 0 := hinj (by rw [map_nsmul, hR', hR, map_zero])
      rw [← hR', alg_hom_of_weierstrass_intermediate_field_lem W K σ e R']
      funext i
      rw [aux_lem_9771 (f := K.val)
          (P := Affine.Point.map (W' := W) ((σ ^ e : K ≃ₐ[F] K) : K →ₐ[F] K) R'),
        aux_lem_9771 (f := K.val) (P := R'), aux_sym_5406 R' h_step_661]
    have hB' : ∃ R : auxDef_4766 W, p • R = 0 ∧ (aux_sym_5431 W τ R).xRep ≠ R.xRep := by
      refine ⟨Affine.Point.map (W' := W) K.val S0, ?_, ?_⟩
      · rw [← map_nsmul, ← hS0, addOrderOf_nsmul_eq_zero, map_zero]
      · have h1 := alg_hom_of_weierstrass_intermediate_field_lem W K σ 1 S0
        rw [pow_one, pow_one] at h1
        rw [h1]
        intro hcontra
        apply aux_sym_4717
        funext i
        have := congr_fun hcontra i
        rw [aux_lem_9771 (f := K.val) (P := Affine.Point.map (W' := W) (σ : K →ₐ[F] K) S0),
          aux_lem_9771 (f := K.val) (P := S0)] at this
        exact K.val.injective this
    obtain ⟨T, hT, h_step_53543⟩ := h_step_39849 τ hA hB'
    refine ⟨T, hT, ?_, ?_, σ, h_step_5365, ?_, S0, ?_, aux_sym_4717⟩
    · have := aux_sym_1515 (6 * p : F)
      rw [aux_sym_6589.1, one_pow, map_mul, map_ofNat, map_natCast] at this
      exact this
    · have := aux_sym_1515 (W.c₄ ^ 3 / W.Δ)
      rw [this]
      exact pow_le_one' (aux_le_lem_10320 v aux_sym_6589.2.1) n
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h_step_53543
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, hinj ?_⟩
      have h1 := alg_hom_of_weierstrass_intermediate_field_lem W K σ 1 (desc T)
      rw [pow_one, pow_one, h_step_18479 T (aux_sym_2720 T hT)] at h1
      rw [map_zsmul, h_step_18479 T (aux_sym_2720 T hT), hk, h1]
    · rw [← hS0]; exact addOrderOf_nsmul_eq_zero S0
  set aux_sym_1603 := h_step_20280.toFinset with hVs
  have aux_sym_5024 : ∀ v ∈ aux_sym_1603, (finrank F K : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      ∑ w ∈ h_step_51506, (if w.asIdeal.LiesOver v.asIdeal then
        ∑ T ∈ s, (if weierstrassNumberFieldAlgHomDef_5 W p (desc T) w then a w else 0) else 0) := by
    intro v hvs
    have aux_sym_6589 : v ∈ V := h_step_20280.mem_toFinset.1 hvs
    have hW : ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal.LiesOver v.asIdeal → w ∈ h_step_51506 := by
      intro w hw
      apply h_step_47003
      obtain ⟨n, hn, aux_sym_1515⟩ := alg_hom_lt_of_number_field_lem v w hw
      rw [aux_sym_1515]
      intro h1
      have aux_sym_8036 : v.valuation F W.Δ ≠ 1 := by
        intro h; apply aux_sym_6589.2.2; unfold aux_sym_7900; rw [h]; simp
      have h_step_10306 : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
      apply aux_sym_8036
      have := congrArg WithZero.log h1
      rw [WithZero.log_pow, WithZero.log_one, nsmul_eq_mul] at this
      have h2 : WithZero.log (v.valuation F W.Δ) = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (by exact_mod_cast h) hn.ne'
        · exact h
      rw [← WithZero.exp_log h_step_10306, h2, WithZero.exp_zero]
    refine le_trans (finrank_ideal_le_of_number_field_lem_8 v x
      (le_of_weierstrass_lem_12 W hΔ h_step_8279 h_step_46974 e he v aux_sym_6589.2.1 aux_sym_6589.2.2) h_step_51506 hW) ?_
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hw
    · obtain ⟨T, hT, h_step_31216⟩ := h_step_47011 v aux_sym_6589 w hw
      have h_step_41654 : w ∈ S T := Finset.mem_filter.2 ⟨hW w hw, h_step_31216⟩
      have hle : (if weierstrassNumberFieldAlgHomDef_5 W p (desc T) w then a w else 0) ≤
          ∑ T' ∈ s, (if weierstrassNumberFieldAlgHomDef_5 W p (desc T') w then a w else 0) :=
        Finset.single_le_sum (f := fun T' => if weierstrassNumberFieldAlgHomDef_5 W p (desc T') w then a w else 0)
          (fun T' _ => by
            split_ifs with h'
            · exact ha0 T' w (Finset.mem_filter.2 ⟨hW w hw, h'⟩)
            · exact le_rfl) hT
      simpa [h_step_31216] using hle
    · exact le_rfl
  set B : HeightOneSpectrum (𝓞 K) → ℝ :=
    fun w => ∑ T ∈ s, (if weierstrassNumberFieldAlgHomDef_5 W p (desc T) w then a w else 0) with hB
  have hB0 : ∀ w, 0 ≤ B w := fun w => Finset.sum_nonneg fun T _ => by
    split_ifs with h'
    · exact mul_nonneg (by exact_mod_cast h_step_47223 w h'.2.1) (Real.log_natCast_nonneg _)
    · exact le_rfl
  have hsum : (finrank F K : ℝ) * ∑ v ∈ aux_sym_1603, log (Ideal.absNorm v.asIdeal) ≤
      ∑ T ∈ s, ∑ w ∈ S T, a w := by
    rw [Finset.mul_sum]
    calc ∑ v ∈ aux_sym_1603, (finrank F K : ℝ) * log (Ideal.absNorm v.asIdeal)
        ≤ ∑ v ∈ aux_sym_1603, ∑ w ∈ h_step_51506, (if w.asIdeal.LiesOver v.asIdeal then B w else 0) :=
          Finset.sum_le_sum aux_sym_5024
      _ = ∑ w ∈ h_step_51506, ∑ v ∈ aux_sym_1603, (if w.asIdeal.LiesOver v.asIdeal then B w else 0) :=
          Finset.sum_comm
      _ ≤ ∑ w ∈ h_step_51506, B w := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard : (aux_sym_1603.filter fun v => w.asIdeal.LiesOver v.asIdeal).card ≤ 1 := by
            refine Finset.card_le_one.2 fun v1 h1 v2 h2 => ?_
            have e1 := (Finset.mem_filter.1 h1).2.over
            have e2 := (Finset.mem_filter.1 h2).2.over
            exact HeightOneSpectrum.ext (e1.trans e2.symm)
          calc ((aux_sym_1603.filter fun v => w.asIdeal.LiesOver v.asIdeal).card : ℝ) * B w ≤ 1 * B w :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hB0 w)
            _ = B w := one_mul _
      _ = ∑ T ∈ s, ∑ w ∈ h_step_51506, (if weierstrassNumberFieldAlgHomDef_5 W p (desc T) w then a w else 0) :=
          Finset.sum_comm
      _ = ∑ T ∈ s, ∑ w ∈ S T, a w := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [hS, Finset.sum_filter]
  have aux_sym_8921 : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_19436 : (0 : ℝ) < finrank F K := by exact_mod_cast Module.finrank_pos
  have hell : weierstrassNumberFieldFinrankDef_26 W p e =
      (∑ v ∈ aux_sym_1603, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
    unfold weierstrassNumberFieldFinrankDef_26
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum _ h_step_20280
  rw [hell]
  calc (∑ v ∈ aux_sym_1603, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
      = ((finrank F K : ℝ) * ∑ v ∈ aux_sym_1603, log (Ideal.absNorm v.asIdeal)) / finrank ℚ K := by
        rw [aux_sym_8921]; field_simp
    _ ≤ (∑ T ∈ s, ∑ w ∈ S T, a w) / finrank ℚ K :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = ∑ T ∈ s, (∑ w ∈ S T, a w) / finrank ℚ K := by rw [Finset.sum_div]
    _ ≤ ∑ T ∈ s, (ht (aux_sym_4971 W) / 5000 + log p ^ 3) := Finset.sum_le_sum hbound
    _ = s.card * (ht (aux_sym_4971 W) / 5000 + log p ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]

end AuxNs3019.AuxNs4930
