import Proofs.IntermediateField.IntermediateFieldPolyFinrank3

namespace AuxNs
open IntermediateField
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [AuxNs699 k Φ]
  [Field E] [Algebra k E] [AuxNs699 k E] [Field L] [Algebra k L] [AuxNs699 k L]

namespace IntermediateFieldDerivationNs41

omit [IsAlgClosed k] in
theorem aux_lem_11435 : ∃ D : Derivation k Φ Φ, D ≠ 0 := by
  obtain ⟨y, hy, -⟩ := AuxNs699.out (k := k) (Φ := Φ)
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset (R := k) (s := Set.range fun _ : Unit => y)
    (algebraicIndependent_unique_type_iff.2 hy).to_subtype_range
  let f : MvPolynomial t k →ₐ[k] Φ := MvPolynomial.aeval Subtype.val
  let g : MvPolynomial t k →ₐ[k] TrivSqZeroExt Φ Φ := MvPolynomial.aeval fun s => .inl s.1 + .inr 1
  have hfg : (TrivSqZeroExt.fstHom k Φ Φ).comp g = f := MvPolynomial.algHom_ext fun s => by simp [f, g]
  let _ : Algebra (MvPolynomial t k) Φ := f.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial t k) (TrivSqZeroExt Φ Φ) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial t k) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial t k) Φ :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hb.1.aevalEquiv (RingEquiv.refl Φ)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hb.isAlgebraic
  let _ := FractionRing.liftAlgebra (MvPolynomial t k) Φ
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial t k)) Φ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial t k)).1 inferInstance
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial t k)) Φ
  have := Algebra.FormallySmooth.comp (MvPolynomial t k) (FractionRing (MvPolynomial t k)) Φ
  obtain ⟨φ, h1⟩ : ∃ φ : Φ →ₐ[MvPolynomial t k] TrivSqZeroExt Φ Φ, ∀ x, (φ x).fst = x :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ Φ)
      ⟨(TrivSqZeroExt.fstHom k Φ Φ).toRingHom, AlgHom.congr_fun hfg⟩ (fun x => ⟨.inl x, rfl⟩)
      ⟨2, TrivSqZeroExt.kerIdeal_sq Φ Φ⟩⟩
  have h2 : ∀ p, φ (f p) = g p := φ.commutes
  refine ⟨Derivation.mk' ⟨⟨fun x => (φ x).snd, fun a b => by simp⟩, fun c x => ?_⟩ fun a b => by simp [h1, mul_comm],
    fun h => ?_⟩
  · have := h2 (algebraMap k _ c)
    rw [f.commutes, g.commutes] at this
    simp [Algebra.smul_def, this, TrivSqZeroExt.algebraMap_eq_inl']
  · have h3 : (φ y).snd = 0 := DFunLike.congr_fun h y
    simpa [f, g, h3] using congrArg TrivSqZeroExt.snd (h2 (.X ⟨y, ht ⟨(), rfl⟩⟩))

theorem eq_zero_of_derivation_lem_104 {M : Type} [AddCommGroup M] [Module k M] [Module Φ M] [IsScalarTower k Φ M] (D : Derivation k Φ M)
    {t : Φ} (ht : Transcendental k t) (h : D t = 0) (x : Φ) : D x = 0 := by
  have hE : ∀ a ∈ k⟮t⟯, D a = 0 := fun a ha => by
    induction ha using IntermediateField.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.1 hx]
    | algebraMap c => exact D.map_algebraMap c
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have hp : ∀ p : Polynomial k⟮t⟯, D (Polynomial.aeval x p) = Polynomial.aeval x p.derivative • D x := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, add_smul]
    | monomial n a =>
      have ha : D (algebraMap k⟮t⟯ Φ a) = 0 := hE a a.2
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, Derivation.leibniz, ha,
        smul_zero, add_zero, Derivation.leibniz_pow, map_mul, map_natCast, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul]
  have := aux_lem_3407 ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have h1 := hp (minpoly k⟮t⟯ x)
  rw [minpoly.aeval, map_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left
    (Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable k⟮t⟯ x) (minpoly.aeval _ x))

theorem aux_ne_zero_lem_1135 {D : Derivation k Φ Φ} (hD : D ≠ 0) {t : Φ} (ht : Transcendental k t) : D t ≠ 0 :=
  fun h => hD (Derivation.ext (eq_zero_of_derivation_lem_104 D ht h))

omit [CharZero k] [AuxNs699 k Φ] in
theorem aux_lem_25088 (v : aux_sym_9762 k Φ) : Transcendental k v.aux_sym_4795 := aux_iff_lem_63.2 fun c h => by
  have := v.aux_eq_lem_12366
  rw [h, v.alg_hom_eq_zero_lem_20] at this
  exact zero_ne_one this

open scoped algebraAdjoinAdjoin in
theorem aux_sym_385 {t : Φ} (ht : Transcendental k t) : ∃ W : Finset Φ, ∀ (D : Derivation k Φ Φ) (v : aux_sym_9762 k Φ)
    (n : ℤ), v.aux_sym_10637 t 0 → v.aux_sym_10637 (D t) n → (∀ ω ∈ W, v.aux_sym_10637 (D ω) n) → ∀ u, v.aux_sym_10637 u 0 → v.aux_sym_10637 (D u) n := by
  classical
  have := aux_lem_3407 ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact .of_surjective _ (Polynomial.aeval t).rangeRestrict_surjective
  obtain ⟨s, hs⟩ := (IsIntegralClosure.finite (Algebra.adjoin k {t}) k⟮t⟯ Φ
    (integralClosure (Algebra.adjoin k {t}) Φ)).fg_top
  refine ⟨s.image Subtype.val, fun D v n aux_sym_6589 h_step_21322 hW u hu => ?_⟩
  have hint : ∀ b, IsIntegral (Algebra.adjoin k {t}) b → v.aux_sym_10637 b 0 := fun b hb => (aux_iff_lem_1041 ht b).1 hb v aux_sym_6589
  have hmul : ∀ a b, v.aux_sym_10637 a 0 → v.aux_sym_10637 b 0 → v.aux_sym_10637 (D a) n → v.aux_sym_10637 (D b) n → v.aux_sym_10637 (D (a * b)) n := fun a b h1 h2 h3 h4 => by
    simpa using (h1.mul h4).add (h2.mul h3)
  have h_step_37854 : ∀ a ∈ Algebra.adjoin k {t}, v.aux_sym_10637 a 0 := fun a ha =>
    hint a (isIntegral_algebraMap (x := (⟨a, ha⟩ : Algebra.adjoin k {t})))
  have hA : ∀ a ∈ Algebra.adjoin k {t}, v.aux_sym_10637 (D a) n := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.1 hx]
    | algebraMap c => rw [D.map_algebraMap]; exact v.aux_sym_9741 n
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y h1 h2 hx hy => exact hmul x y (h_step_37854 x h1) (h_step_37854 y h2) hx hy
  have hB : ∀ b : integralClosure (Algebra.adjoin k {t}) Φ, v.aux_sym_10637 (D b) n := fun b => by
    have hb : b ∈ Submodule.span (Algebra.adjoin k {t}) (s : Set _) := hs ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx => exact hW _ (Finset.mem_image_of_mem _ hx)
    | zero => rw [Subalgebra.coe_zero, map_zero]; exact v.aux_sym_9741 n
    | add x y _ _ hx hy => rw [Subalgebra.coe_add, map_add]; exact hx.add hy
    | smul a x _ hx => exact hmul a x (h_step_37854 _ a.2) (hint _ x.2) (hA _ a.2) hx
  obtain ⟨b, r, hb, hr, hr1, e⟩ := v.aux_lem_11850 ht aux_sym_6589 hu
  have h1 : r * D u = D b - u * D r := by rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  refine aux_sym_9762.aux_sym_10637.aux_lem_43 (u := r) (m := 0) ?_ fun h => ?_
  · rw [h1]
    exact (by simpa using hB ⟨b, hb⟩ : v.aux_sym_10637 (D b) (0 + n)).aux_sym_60 (hu.mul (hB ⟨r, hr⟩))
  · have h2 := aux_sym_9762.aux_sym_10637.aux_sym_60 h hr1
    rw [sub_sub_cancel, v.aux_iff_lem_29 one_ne_zero, v.aux_lem_603] at h2
    omega

omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem aux_lem_32590 (v : aux_sym_9762 k Φ) (n : ℤ) : v.aux_sym_10637 (v.aux_sym_4795 ^ n) n := by simpa using v.aux_lem_9524 (v.aux_sym_4795 ^ n)

omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem split (v : aux_sym_9762 k Φ) (D : Derivation k Φ Φ) (u : Φ) (n : ℤ) : D u =
    algebraMap k Φ n * (u * v.aux_sym_4795 ^ (-1 : ℤ) * D v.aux_sym_4795) + v.aux_sym_4795 ^ n * D (u * v.aux_sym_4795 ^ (-n)) := by
  have h0 := v.aux_ne_zero_lem_451
  have h1 := zpow_ne_zero n h0
  rw [Derivation.leibniz, Derivation.leibniz_zpow, zpow_sub_one₀ h0, zpow_neg, zpow_neg, zpow_one, map_intCast]
  simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_neg]
  field_simp
  ring

theorem aux_lem_33268 {t : Φ} (ht : Transcendental k t) : ∃ D : Derivation k Φ Φ, D ≠ 0 ∧ D t = 1 := by
  obtain ⟨D, hD⟩ := aux_lem_11435 (k := k) (Φ := Φ)
  have h : ((D t)⁻¹ • D) t = 1 := inv_mul_cancel₀ (aux_ne_zero_lem_1135 hD ht)
  exact ⟨(D t)⁻¹ • D, fun e => zero_ne_one ((DFunLike.congr_fun e t).symm.trans h), h⟩

omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem aux_lem_22815 (t : Φ) (c : k) : aux_sym_377 k (t - algebraMap k Φ c) = aux_sym_377 k t :=
  congrArg (fun E : IntermediateField k Φ => Module.finrank E Φ) (le_antisymm
    (adjoin_simple_le_iff.2 (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)))
    (adjoin_simple_le_iff.2 (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k Φ c)) (IntermediateField.algebraMap_mem _ c))))

omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem eq_of_alg_hom_lem_124 {v : aux_sym_9762 k Φ} {t : Φ} {c c' : k} (h : v.aux_sym_10637 (t - algebraMap k Φ c) 1)
    (h' : v.aux_sym_10637 (t - algebraMap k Φ c') 1) : c = c' := by
  have := h'.aux_sym_60 h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.alg_hom_iff_lem_12, sub_eq_zero] at this

omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem of_alg_hom_lem_112 {v : aux_sym_9762 k Φ} {t : Φ} {c : k} (h : v.aux_sym_10637 (t - algebraMap k Φ c) 1) : v.aux_sym_10637 t 0 := by
  simpa using (h.mono zero_le_one).add (v.aux_sym_1816 c)

end IntermediateFieldDerivationNs41
open IntermediateFieldDerivationNs41

theorem aux_ne_zero_lem_700 : aux_sym_1508 k Φ ≠ 0 := by
  rw [aux_sym_1508, dif_pos aux_lem_11435]
  exact aux_lem_11435.choose_spec

theorem alg_hom_iff_of_derivation_lem_2 {D : Derivation k Φ Φ} (hD : D ≠ 0) (u : Φ) : D u = 0 ↔ ∃ c : k, u = algebraMap k Φ c :=
  ⟨fun h => by_contra fun hc => aux_ne_zero_lem_1135 hD (aux_iff_lem_63.2 (not_exists.1 hc)) h,
    fun ⟨c, h⟩ => h ▸ D.map_algebraMap c⟩

theorem aux_sym_9762.aux_lem_13935 (v : aux_sym_9762 k Φ) (D : Derivation k Φ Φ) {u : Φ} (hu : v.aux_sym_10637 u 0) : v.aux_sym_10637 (D u) (v.derivation_aux D) := by
  obtain ⟨W, hW⟩ := aux_sym_385 (aux_lem_25088 v)
  have h1 : v.aux_sym_10637 v.aux_sym_4795 1 := by simpa using aux_lem_32590 v 1
  have hτ : v.aux_sym_10637 (D v.aux_sym_4795) (v.derivation_aux D) := v.aux_lem_9524 _
  obtain ⟨j, hj⟩ := Finite.exists_le fun ω : W => (v.derivation_aux D - v.aux_sym_61 (D ω)).toNat
  have h2 := hW D v (v.derivation_aux D - j) (h1.mono zero_le_one) (hτ.mono (by omega)) fun ω hω =>
    (v.aux_lem_9524 _).mono (by have : (v.derivation_aux D - v.aux_sym_61 (D ω)).toNat ≤ j := hj ⟨ω, hω⟩; omega)
  clear hj
  induction j with
  | zero => simpa using h2 u hu
  | succ j ih =>
    refine ih fun a ha => ?_
    obtain ⟨c, hc⟩ := v.aux_lem_9818 ha
    have h3 := hc.mul (aux_lem_32590 v (-1))
    have h4 := split v D (a - algebraMap k Φ c) 1
    rw [map_sub, D.map_algebraMap, sub_zero] at h4
    rw [h4]
    exact (((v.aux_sym_1816 _).mul (h3.mul hτ)).mono (by omega)).add (((aux_lem_32590 v 1).mul (h2 _ h3)).mono (by omega))

theorem aux_sym_9762.of_derivation_lem_59 (v : aux_sym_9762 k Φ) (D : Derivation k Φ Φ) {u : Φ} {n : ℤ} (hu : v.aux_sym_10637 u n) :
    v.aux_sym_10637 (D u) (n - 1 + v.derivation_aux D) := by
  rw [split v D u n]
  have hτ : v.aux_sym_10637 (D v.aux_sym_4795) (v.derivation_aux D) := v.aux_lem_9524 _
  exact (((v.aux_sym_1816 _).mul ((hu.mul (aux_lem_32590 v (-1))).mul hτ)).mono (by omega)).add
    (((aux_lem_32590 v n).mul (v.aux_lem_13935 D ((hu.mul (aux_lem_32590 v (-n))).mono (by omega)))).mono (by omega))

theorem aux_sym_9762.aux_lem_29044 (v : aux_sym_9762 k Φ) {D : Derivation k Φ Φ} (hD : D ≠ 0) {u : Φ} (hu : v.aux_sym_61 u ≠ 0) :
    D u ≠ 0 ∧ v.aux_sym_61 (D u) = v.aux_sym_61 u - 1 + v.derivation_aux D := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ v.aux_sym_210)
  have hτ := aux_ne_zero_lem_1135 hD (aux_lem_25088 v)
  have h1 := zpow_ne_zero (-1 : ℤ) v.aux_ne_zero_lem_451
  have hn : algebraMap k Φ (v.aux_sym_61 u) ≠ 0 := (map_ne_zero _).2 (Int.cast_ne_zero.2 hu)
  have h2 : ¬ v.aux_sym_10637 (D u) (v.aux_sym_61 u + v.derivation_aux D) := fun h => by
    have h3 := h.aux_sym_60 ((aux_lem_32590 v (v.aux_sym_61 u)).mul
      (v.aux_lem_13935 D (((v.aux_lem_9524 u).mul (aux_lem_32590 v (-v.aux_sym_61 u))).mono (by omega))))
    rw [← sub_eq_iff_eq_add.2 (split v D u (v.aux_sym_61 u)) |>.symm, v.aux_iff_lem_29 (mul_ne_zero hn (mul_ne_zero (mul_ne_zero hu0 h1) hτ)),
      v.aux_lem_136 hn (mul_ne_zero (mul_ne_zero hu0 h1) hτ), v.aux_lem_136 (mul_ne_zero hu0 h1) hτ, v.aux_lem_136 hu0 h1, v.alg_hom_eq_zero_lem_20,
      v.aux_eq_lem_11419, v.aux_eq_lem_12366, aux_sym_9762.derivation_aux] at h3
    omega
  have h0 : D u ≠ 0 := fun h => h2 (h ▸ v.aux_sym_9741 _)
  have h4 := (v.aux_iff_lem_29 h0).1 (v.of_derivation_lem_59 D (v.aux_lem_9524 u))
  rw [v.aux_iff_lem_29 h0] at h2
  exact ⟨h0, by omega⟩

theorem ne_zero_of_derivation_lem_8 (D : Derivation k Φ Φ) : {v : aux_sym_9762 k Φ | v.derivation_aux D ≠ 0}.Finite := by
  by_cases hD : D = 0
  · simp [hD, aux_sym_9762.derivation_aux]
  obtain ⟨t, ht, -⟩ := AuxNs699.out (k := k) (Φ := Φ)
  obtain ⟨W, hW⟩ := aux_sym_385 ht
  refine (((aux_ne_zero_lem_172 (k := k) t).union (aux_ne_zero_lem_172 (D t))).union
    (W.finite_toSet.biUnion fun ω _ => aux_ne_zero_lem_172 (D ω))).subset fun v aux_sym_6589 => by_contra fun h => aux_sym_6589 ?_
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not, Finset.mem_coe] at h
  have h0 : v.aux_sym_10637 t 0 := h.1.1 ▸ v.aux_lem_9524 t
  have h1 := hW D v 0 h0 (h.1.2 ▸ v.aux_lem_9524 _) (fun ω hω => h.2 ω hω ▸ v.aux_lem_9524 _) v.aux_sym_4795
    ((by simpa using aux_lem_32590 v 1 : v.aux_sym_10637 v.aux_sym_4795 1).mono zero_le_one)
  have h2 := (v.aux_iff_lem_29 (aux_ne_zero_lem_1135 hD ht)).1 (v.aux_lem_13935 D h0)
  exact le_antisymm (h2.trans h.1.2.le) ((v.aux_iff_lem_29 (aux_ne_zero_lem_1135 hD (aux_lem_25088 v))).1 h1)

theorem aux_sym_3310 {D : Derivation k Φ Φ} (hD : D ≠ 0) : aux_sym_4076 k Φ = ∑ᶠ v : aux_sym_9762 k Φ, v.derivation_aux D := by
  obtain ⟨t, ht, -⟩ := AuxNs699.out (k := k) (Φ := Φ)
  have h0 := aux_ne_zero_lem_1135 (aux_ne_zero_lem_700 (k := k) (Φ := Φ)) ht
  have hg := div_ne_zero (aux_ne_zero_lem_1135 hD ht) h0
  have h1 : ∀ v : aux_sym_9762 k Φ, v.derivation_aux D = v.aux_sym_61 (D t / aux_sym_1508 k Φ t) + v.derivation_aux (aux_sym_1508 k Φ) := fun v => by
    have h2 : D v.aux_sym_4795 = D t / aux_sym_1508 k Φ t * aux_sym_1508 k Φ v.aux_sym_4795 := sub_eq_zero.1
      (eq_zero_of_derivation_lem_104 (D - (D t / aux_sym_1508 k Φ t) • aux_sym_1508 k Φ) ht (sub_eq_zero.2 (div_mul_cancel₀ _ h0).symm) v.aux_sym_4795)
    rw [aux_sym_9762.derivation_aux, h2, v.aux_lem_136 hg (aux_ne_zero_lem_1135 aux_ne_zero_lem_700 (aux_lem_25088 v)), aux_sym_9762.derivation_aux]
  rw [finsum_congr h1, finsum_add_distrib (aux_ne_zero_lem_172 _) (ne_zero_of_derivation_lem_8 _), sum_eq_zero_lem_40, zero_add, aux_sym_4076]

theorem aux_sym_1956 (φ : E →ₐ[k] L) (S : Finset (aux_sym_9762 k L)) :
    ∑ w ∈ S, ((aux_sym_204 φ w : ℤ) - 1) ≤ aux_sym_332 φ * aux_sym_4076 k E - aux_sym_4076 k L := by
  classical
  obtain ⟨t, ht, -⟩ := AuxNs699.out (k := k) (Φ := E)
  obtain ⟨D, hD, h_step_21322⟩ := aux_lem_33268 ht
  obtain ⟨D', hD', h_step_47960⟩ := aux_lem_33268 (k := k) (t := φ t) (aux_iff_lem_63.2 fun c h =>
    aux_iff_lem_63.1 ht c (φ.injective (h.trans (φ.commutes c).symm)))
  have hcomm : ∀ u, D' (φ u) = φ (D u) := fun u => by
    let _ : Algebra E L := φ.toRingHom.toAlgebra
    have : IsScalarTower k E L := .of_algebraMap_eq fun c => (φ.commutes c).symm
    refine sub_eq_zero.1 (eq_zero_of_derivation_lem_104 (D'.compAlgebraMap E - (Algebra.linearMap E L).compDer D) ht ?_ u)
    change D' (φ t) - φ (D t) = 0
    rw [h_step_21322, h_step_47960, map_one, sub_self]
  have key : ∀ w, (aux_sym_204 φ w : ℤ) - 1 = aux_sym_204 φ w * (aux_sym_81 φ w).derivation_aux D - w.derivation_aux D' := fun w => by
    have h1 := aux_eq_lem_12350 φ w (aux_sym_81 φ w).aux_sym_4795
    have h2 := lt_of_alg_hom_lem_26 φ w
    rw [aux_sym_9762.aux_eq_lem_12366, mul_one] at h1
    have h3 := (w.aux_lem_29044 hD' (u := φ (aux_sym_81 φ w).aux_sym_4795) (by omega)).2
    rw [hcomm, aux_eq_lem_12350, h1] at h3
    rw [aux_sym_9762.derivation_aux, h3]
    ring
  obtain ⟨T, aux_sym_9572, aux_sym_10464⟩ : ∃ T : Finset (aux_sym_9762 k E), (∀ v : aux_sym_9762 k E, v.derivation_aux D ≠ 0 → v ∈ T) ∧
      ∀ w, w ∈ S ∨ w.derivation_aux D' ≠ 0 → aux_sym_81 φ w ∈ T :=
    ⟨(ne_zero_of_derivation_lem_8 D).toFinset ∪ (S ∪ (ne_zero_of_derivation_lem_8 D').toFinset).image (aux_sym_81 φ),
      fun v aux_sym_6589 => Finset.mem_union_left _ ((ne_zero_of_derivation_lem_8 D).mem_toFinset.2 aux_sym_6589), fun w hw => Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_union.2 (hw.imp_right (ne_zero_of_derivation_lem_8 D').mem_toFinset.2)))⟩
  have hmem : ∀ w, aux_sym_81 φ w ∈ T → w ∈ T.biUnion (aux_sym_124 φ) := fun w h => Finset.mem_biUnion.2 ⟨_, h, aux_iff_lem_755.2 rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := T.biUnion (aux_sym_124 φ)) (fun w hw => hmem w (aux_sym_10464 w (.inl hw)))
    fun w _ _ => by have := lt_of_alg_hom_lem_26 φ w; omega).trans (le_of_eq ?_)
  rw [aux_sym_3310 hD, aux_sym_3310 hD', finsum_eq_sum_of_support_subset _ (s := T) aux_sym_9572,
    finsum_eq_sum_of_support_subset _ (s := T.biUnion (aux_sym_124 φ)) fun w hw => hmem w (aux_sym_10464 w (.inr hw)),
    Finset.sum_congr rfl fun w _ => key w, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_biUnion fun v _ v' _ h => Finset.disjoint_left.2 fun w h1 h2 =>
      h ((aux_iff_lem_755.1 h1).symm.trans (aux_iff_lem_755.1 h2))]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← sum_lem_28 φ v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => by rw [aux_iff_lem_755.1 hw]

theorem alg_hom_finset_eq_lem_4 : ∃ (t : Φ) (C : Finset k) (S : Finset (aux_sym_9762 k Φ)), Transcendental k t ∧
    (∀ v : aux_sym_9762 k Φ, ∀ c ∈ C, v.aux_sym_10637 (t - algebraMap k Φ c) 1 → v ∈ S) ∧
      aux_sym_4076 k Φ = S.card - ((C.card : ℤ) - 2) * aux_sym_377 k t := by
  classical
  have hres : ∀ t : Φ, ∃ r : aux_sym_9762 k Φ → k, ∀ v : aux_sym_9762 k Φ, v.aux_sym_10637 t 0 → v.aux_sym_10637 (t - algebraMap k Φ (r v)) 1 := fun t => by
    choose! r hr using fun (v : aux_sym_9762 k Φ) (aux_sym_6589 : v.aux_sym_10637 t 0) => v.aux_lem_9818 aux_sym_6589
    exact ⟨r, hr⟩
  have h_step_26621 : ∀ {t : Φ} {D : Derivation k Φ Φ}, D ≠ 0 → D t = 1 → ∀ (v : aux_sym_9762 k Φ) (c : k),
      v.aux_sym_61 (t - algebraMap k Φ c) ≠ 0 → v.derivation_aux D = 1 - v.aux_sym_61 (t - algebraMap k Φ c) := fun {t D} hD h v c h0 => by
    have := (v.aux_lem_29044 hD h0).2
    rw [map_sub, h, D.map_algebraMap, sub_zero, v.aux_lem_603] at this
    omega
  obtain ⟨t, ht, h_step_52772⟩ : ∃ t : Φ, Transcendental k t ∧ ∀ v : aux_sym_9762 k Φ, -1 ≤ v.aux_sym_61 t := by
    obtain ⟨t, ht, -⟩ := AuxNs699.out (k := k) (Φ := Φ)
    obtain ⟨D, hD, h_step_21322⟩ := aux_lem_33268 ht
    obtain ⟨r, hr⟩ := hres t
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((ne_zero_of_derivation_lem_8 D).toFinset.image r)
    refine ⟨(t - algebraMap k Φ c)⁻¹, aux_iff_lem_63.2 fun a h => aux_iff_lem_63.1 ht (a⁻¹ + c) ?_, fun v => ?_⟩
    · rw [map_add, map_inv₀, ← h, inv_inv, sub_add_cancel]
    · rw [v.aux_eq_lem_15486]
      by_contra h
      have h1 : v.aux_sym_10637 (t - algebraMap k Φ c) 1 := (v.aux_lem_9524 _).mono (by omega)
      have h2 := h_step_26621 hD h_step_21322 v c (by omega)
      exact hc (Finset.mem_image.2 ⟨v, (ne_zero_of_derivation_lem_8 D).mem_toFinset.2 (show v.derivation_aux D ≠ 0 by omega),
        eq_of_alg_hom_lem_124 (hr v (of_alg_hom_lem_112 h1)) h1⟩)
  obtain ⟨D, hD, h_step_21322⟩ := aux_lem_33268 ht
  obtain ⟨r, hr⟩ := hres t
  have aux_sym_8036 : ∀ c, t - algebraMap k Φ c ≠ 0 := fun c => sub_ne_zero.2 (aux_iff_lem_63.1 ht c)
  obtain ⟨C, hC⟩ : ∃ C : Finset k, ∀ v : aux_sym_9762 k Φ, v.derivation_aux D ≠ 0 → r v ∈ C :=
    ⟨(ne_zero_of_derivation_lem_8 D).toFinset.image r, fun v aux_sym_6589 => Finset.mem_image_of_mem _ ((ne_zero_of_derivation_lem_8 D).mem_toFinset.2 aux_sym_6589)⟩
  have hfin : {v : aux_sym_9762 k Φ | ∃ c ∈ C, v.aux_sym_10637 (t - algebraMap k Φ c) 1}.Finite :=
    (C.finite_toSet.biUnion fun c _ => aux_ne_zero_lem_172 (k := k) (t - algebraMap k Φ c)).subset fun v ⟨c, hc, h⟩ =>
      Set.mem_biUnion hc (ne_of_gt (zero_lt_one.trans_le ((v.aux_iff_lem_29 (aux_sym_8036 c)).1 h)))
  obtain ⟨S, hS⟩ : ∃ S : Finset (aux_sym_9762 k Φ), ∀ v : aux_sym_9762 k Φ, v ∈ S ↔ ∃ c ∈ C, v.aux_sym_10637 (t - algebraMap k Φ c) 1 :=
    ⟨hfin.toFinset, fun _ => hfin.mem_toFinset⟩
  refine ⟨t, C, S, ht, fun v c hc h => (hS v).2 ⟨c, hc, h⟩, ?_⟩
  have hmax : ∀ (v : aux_sym_9762 k Φ) c, ¬ v.aux_sym_10637 (t - algebraMap k Φ c) 1 → max (v.aux_sym_61 (t - algebraMap k Φ c)) 0 = 0 :=
    fun v c h => by
    rw [v.aux_iff_lem_29 (aux_sym_8036 c)] at h
    omega
  have aux_sym_9449 : t ≠ 0 := by simpa using aux_sym_8036 0
  have key : ∀ v : aux_sym_9762 k Φ, v.derivation_aux D = 2 * max (-v.aux_sym_61 t) 0 + (if v ∈ S then 1 else 0) -
      ∑ c ∈ C, max (v.aux_sym_61 (t - algebraMap k Φ c)) 0 := fun v => by
    by_cases aux_sym_6589 : v ∈ S
    · obtain ⟨c, hc, h⟩ := (hS v).1 aux_sym_6589
      have h1 := (v.aux_iff_lem_29 (aux_sym_8036 c)).1 h
      have h2 := (v.aux_iff_lem_29 aux_sym_9449).1 (of_alg_hom_lem_112 h)
      rw [if_pos aux_sym_6589, Finset.sum_eq_single_of_mem c hc fun c' _ e => hmax v c' fun h' => e (eq_of_alg_hom_lem_124 h' h),
        h_step_26621 hD h_step_21322 v c (by omega)]
      omega
    · rw [if_neg aux_sym_6589, Finset.sum_eq_zero fun c hc => hmax v c fun h => aux_sym_6589 ((hS v).2 ⟨c, hc, h⟩)]
      by_cases h0 : v.aux_sym_10637 t 0
      · have h1 := (v.aux_iff_lem_29 aux_sym_9449).1 h0
        have h2 : v.derivation_aux D = 0 := by_contra fun h => aux_sym_6589 ((hS v).2 ⟨_, hC v h, hr v h0⟩)
        omega
      · have h1 := h_step_26621 hD h_step_21322 v 0
        have h2 := h_step_52772 v
        rw [v.aux_iff_lem_29 aux_sym_9449] at h0
        rw [map_zero, sub_zero] at h1
        omega
  obtain ⟨T, aux_sym_9572, aux_sym_10464, aux_sym_9278⟩ : ∃ T : Finset (aux_sym_9762 k Φ), S ⊆ T ∧ (∀ v : aux_sym_9762 k Φ, v.derivation_aux D ≠ 0 → v ∈ T) ∧
      ∀ v : aux_sym_9762 k Φ, v.aux_sym_61 t ≠ 0 → v ∈ T :=
    ⟨S ∪ ((ne_zero_of_derivation_lem_8 D).toFinset ∪ (aux_ne_zero_lem_172 t).toFinset), Finset.subset_union_left,
      fun v h => Finset.mem_union_right _ (Finset.mem_union_left _ ((ne_zero_of_derivation_lem_8 D).mem_toFinset.2 h)),
      fun v h => Finset.mem_union_right _ (Finset.mem_union_right _ ((aux_ne_zero_lem_172 t).mem_toFinset.2 h))⟩
  have e1 := sum_eq_lem_668 (k := k) t
  rw [finsum_eq_sum_of_support_subset _ (s := T) fun v aux_sym_6589 => aux_sym_9278 v fun h => aux_sym_6589 (by simp [h])] at e1
  have e2 : ∀ c ∈ C, ∑ v ∈ T, max (v.aux_sym_61 (t - algebraMap k Φ c)) 0 = aux_sym_377 k t := fun c hc => by
    rw [← aux_lem_22815 t c, ← sum_eq_lem_78, finsum_eq_sum_of_support_subset _ (s := T) fun v aux_sym_6589 =>
      aux_sym_9572 ((hS v).2 ⟨c, hc, by_contra fun h => aux_sym_6589 (hmax v c h)⟩)]
  rw [aux_sym_3310 hD, finsum_eq_sum_of_support_subset _ (s := T) aux_sym_10464, Finset.sum_congr rfl fun v _ => key v,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e1, Finset.sum_comm, Finset.sum_congr rfl e2,
    Finset.sum_ite_mem, Finset.inter_eq_right.2 aux_sym_9572]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

end AuxNs
