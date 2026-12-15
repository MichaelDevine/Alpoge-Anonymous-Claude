import Proofs.ArtinGalois.PolynomialRingsNsConvexMeasureEq

namespace PolynomialRingsNs
open IntermediateField
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [MatrixLinearNs232 k Φ]
  [Field E] [Algebra k E] [MatrixLinearNs232 k E] [Field L] [Algebra k L] [MatrixLinearNs232 k L]

namespace PolynomialRingsNs1680

omit [IsAlgClosed k] in
theorem polynomial_rings_eq_lem_2502 : ∃ D : Derivation k Φ Φ, D ≠ 0 := by
  obtain ⟨y, hy, -⟩ := MatrixLinearNs232.out (k := k) (Φ := Φ)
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

theorem polynomial_rings_eq_zero_lem_450 {M : Type} [AddCommGroup M] [Module k M] [Module Φ M] [IsScalarTower k Φ M] (D : Derivation k Φ M)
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
  have := matrix_linear_eq_lem_1434 ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have h1 := hp (minpoly k⟮t⟯ x)
  rw [minpoly.aeval, map_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left
    (Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable k⟮t⟯ x) (minpoly.aeval _ x))

theorem polynomial_rings_ne_zero_lem_494 {D : Derivation k Φ Φ} (hD : D ≠ 0) {t : Φ} (ht : Transcendental k t) : D t ≠ 0 :=
  fun h => hD (Derivation.ext (polynomial_rings_eq_zero_lem_450 D ht h))

omit [CharZero k] [MatrixLinearNs232 k Φ] in
theorem polynomial_rings_eq_lem_5596 (v : Place k Φ) : Transcendental k v.deriv_norm_eventually_lem := matrix_linear_ne_lem_2.2 fun c h => by
  have := v.artin_galois_eq_zero_lem_734
  rw [h, v.artin_galois_ne_zero_lem_566] at this
  exact zero_ne_one this

open scoped algebraAdjoinAdjoin in
theorem witt_subspace_exists_lem_6 {t : Φ} (ht : Transcendental k t) : ∃ W : Finset Φ, ∀ (D : Derivation k Φ Φ) (v : Place k Φ)
    (n : ℤ), v.ArtinGaloisNs3068 t 0 → v.ArtinGaloisNs3068 (D t) n → (∀ ω ∈ W, v.ArtinGaloisNs3068 (D ω) n) → ∀ u, v.ArtinGaloisNs3068 u 0 → v.ArtinGaloisNs3068 (D u) n := by
  classical
  have := matrix_linear_eq_lem_1434 ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact .of_surjective _ (Polynomial.aeval t).rangeRestrict_surjective
  obtain ⟨s, hs⟩ := (IsIntegralClosure.finite (Algebra.adjoin k {t}) k⟮t⟯ Φ
    (integralClosure (Algebra.adjoin k {t}) Φ)).fg_top
  refine ⟨s.image Subtype.val, fun D v n core_arithmetic_eq_lem_15176 h_step_hyp_24056 hW u hu => ?_⟩
  have hint : ∀ b, IsIntegral (Algebra.adjoin k {t}) b → v.ArtinGaloisNs3068 b 0 := fun b hb => (artin_galois_mem_lem_652 ht b).1 hb v core_arithmetic_eq_lem_15176
  have hmul : ∀ a b, v.ArtinGaloisNs3068 a 0 → v.ArtinGaloisNs3068 b 0 → v.ArtinGaloisNs3068 (D a) n → v.ArtinGaloisNs3068 (D b) n → v.ArtinGaloisNs3068 (D (a * b)) n := fun a b h1 h2 h3 h4 => by
    simpa using (h1.mul h4).add (h2.mul h3)
  have h_ne_zero_hyp_1368 : ∀ a ∈ Algebra.adjoin k {t}, v.ArtinGaloisNs3068 a 0 := fun a ha =>
    hint a (isIntegral_algebraMap (x := (⟨a, ha⟩ : Algebra.adjoin k {t})))
  have hA : ∀ a ∈ Algebra.adjoin k {t}, v.ArtinGaloisNs3068 (D a) n := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.1 hx]
    | algebraMap c => rw [D.map_algebraMap]; exact v.matrix_linear_eq_lem_12404 n
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y h1 h2 hx hy => exact hmul x y (h_ne_zero_hyp_1368 x h1) (h_ne_zero_hyp_1368 y h2) hx hy
  have hB : ∀ b : integralClosure (Algebra.adjoin k {t}) Φ, v.ArtinGaloisNs3068 (D b) n := fun b => by
    have hb : b ∈ Submodule.span (Algebra.adjoin k {t}) (s : Set _) := hs ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx => exact hW _ (Finset.mem_image_of_mem _ hx)
    | zero => rw [Subalgebra.coe_zero, map_zero]; exact v.matrix_linear_eq_lem_12404 n
    | add x y _ _ hx hy => rw [Subalgebra.coe_add, map_add]; exact hx.add hy
    | smul a x _ hx => exact hmul a x (h_ne_zero_hyp_1368 _ a.2) (hint _ x.2) (hA _ a.2) hx
  obtain ⟨b, r, hb, hr, hr1, e⟩ := v.matrix_linear_eq_lem_4940 ht core_arithmetic_eq_lem_15176 hu
  have h1 : r * D u = D b - u * D r := by rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  refine Place.ArtinGaloisNs3068.polynomial_rings_eq_lem_18 (u := r) (m := 0) ?_ fun h => ?_
  · rw [h1]
    exact (by simpa using hB ⟨b, hb⟩ : v.ArtinGaloisNs3068 (D b) (0 + n)).core_arithmetic_prop_lem_12 (hu.mul (hB ⟨r, hr⟩))
  · have h2 := Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_12 h hr1
    rw [sub_sub_cancel, v.artin_galois_iff_lem_16 one_ne_zero, v.artin_galois_eq_zero_lem_10] at h2
    omega

omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem polynomial_rings_eq_lem_7276 (v : Place k Φ) (n : ℤ) : v.ArtinGaloisNs3068 (v.deriv_norm_eventually_lem ^ n) n := by simpa using v.artin_galois_iff_lem_220 (v.deriv_norm_eventually_lem ^ n)

omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem split (v : Place k Φ) (D : Derivation k Φ Φ) (u : Φ) (n : ℤ) : D u =
    algebraMap k Φ n * (u * v.deriv_norm_eventually_lem ^ (-1 : ℤ) * D v.deriv_norm_eventually_lem) + v.deriv_norm_eventually_lem ^ n * D (u * v.deriv_norm_eventually_lem ^ (-n)) := by
  have h0 := v.artin_galois_ne_zero_lem_320
  have h1 := zpow_ne_zero n h0
  rw [Derivation.leibniz, Derivation.leibniz_zpow, zpow_sub_one₀ h0, zpow_neg, zpow_neg, zpow_one, map_intCast]
  simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_neg]
  field_simp
  ring

theorem polynomial_rings_ne_zero_lem_522 {t : Φ} (ht : Transcendental k t) : ∃ D : Derivation k Φ Φ, D ≠ 0 ∧ D t = 1 := by
  obtain ⟨D, hD⟩ := polynomial_rings_eq_lem_2502 (k := k) (Φ := Φ)
  have h : ((D t)⁻¹ • D) t = 1 := inv_mul_cancel₀ (polynomial_rings_ne_zero_lem_494 hD ht)
  exact ⟨(D t)⁻¹ • D, fun e => zero_ne_one ((DFunLike.congr_fun e t).symm.trans h), h⟩

omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem tot_deg_le_of_mvpoly_poly_lem_258 (t : Φ) (c : k) : deg_ne_lem k (t - algebraMap k Φ c) = deg_ne_lem k t :=
  congrArg (fun E : IntermediateField k Φ => Module.finrank E Φ) (le_antisymm
    (adjoin_simple_le_iff.2 (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)))
    (adjoin_simple_le_iff.2 (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k Φ c)) (IntermediateField.algebraMap_mem _ c))))

omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem polynomial_rings_eq_lem_2984 {v : Place k Φ} {t : Φ} {c c' : k} (h : v.ArtinGaloisNs3068 (t - algebraMap k Φ c) 1)
    (h' : v.ArtinGaloisNs3068 (t - algebraMap k Φ c') 1) : c = c' := by
  have := h'.core_arithmetic_prop_lem_12 h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.artin_galois_iff_lem_154, sub_eq_zero] at this

omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem polynomial_rings_ne_zero_lem_236 {v : Place k Φ} {t : Φ} {c : k} (h : v.ArtinGaloisNs3068 (t - algebraMap k Φ c) 1) : v.ArtinGaloisNs3068 t 0 := by
  simpa using (h.mono zero_le_one).add (v.artin_galois_eq_lem_1500 c)

end PolynomialRingsNs1680
open PolynomialRingsNs1680

theorem polynomial_rings_iff_lem_322 : deriv_sum_eq_of_coeff_lem k Φ ≠ 0 := by
  rw [deriv_sum_eq_of_coeff_lem, dif_pos polynomial_rings_eq_lem_2502]
  exact polynomial_rings_eq_lem_2502.choose_spec

theorem polynomial_rings_eq_lem_2034 {D : Derivation k Φ Φ} (hD : D ≠ 0) (u : Φ) : D u = 0 ↔ ∃ c : k, u = algebraMap k Φ c :=
  ⟨fun h => by_contra fun hc => polynomial_rings_ne_zero_lem_494 hD (matrix_linear_ne_lem_2.2 (not_exists.1 hc)) h,
    fun ⟨c, h⟩ => h ▸ D.map_algebraMap c⟩

theorem Place.polynomial_rings_eq_lem_3096 (v : Place k Φ) (D : Derivation k Φ Φ) {u : Φ} (hu : v.ArtinGaloisNs3068 u 0) : v.ArtinGaloisNs3068 (D u) (v.artin_galois_ne_zero_lem_402 D) := by
  obtain ⟨W, hW⟩ := witt_subspace_exists_lem_6 (polynomial_rings_eq_lem_5596 v)
  have h1 : v.ArtinGaloisNs3068 v.deriv_norm_eventually_lem 1 := by simpa using polynomial_rings_eq_lem_7276 v 1
  have hτ : v.ArtinGaloisNs3068 (D v.deriv_norm_eventually_lem) (v.artin_galois_ne_zero_lem_402 D) := v.artin_galois_iff_lem_220 _
  obtain ⟨j, hj⟩ := Finite.exists_le fun ω : W => (v.artin_galois_ne_zero_lem_402 D - v.nat_deg_exists_lem (D ω)).toNat
  have h2 := hW D v (v.artin_galois_ne_zero_lem_402 D - j) (h1.mono zero_le_one) (hτ.mono (by omega)) fun ω hω =>
    (v.artin_galois_iff_lem_220 _).mono (by have : (v.artin_galois_ne_zero_lem_402 D - v.nat_deg_exists_lem (D ω)).toNat ≤ j := hj ⟨ω, hω⟩; omega)
  clear hj
  induction j with
  | zero => simpa using h2 u hu
  | succ j ih =>
    refine ih fun a ha => ?_
    obtain ⟨c, hc⟩ := v.abelian_heights_prop_of_mvpoly_poly_lem_34 ha
    have h3 := hc.mul (polynomial_rings_eq_lem_7276 v (-1))
    have h4 := split v D (a - algebraMap k Φ c) 1
    rw [map_sub, D.map_algebraMap, sub_zero] at h4
    rw [h4]
    exact (((v.artin_galois_eq_lem_1500 _).mul (h3.mul hτ)).mono (by omega)).add (((polynomial_rings_eq_lem_7276 v 1).mul (h2 _ h3)).mono (by omega))

theorem Place.polynomial_rings_prop_lem_436 (v : Place k Φ) (D : Derivation k Φ Φ) {u : Φ} {n : ℤ} (hu : v.ArtinGaloisNs3068 u n) :
    v.ArtinGaloisNs3068 (D u) (n - 1 + v.artin_galois_ne_zero_lem_402 D) := by
  rw [split v D u n]
  have hτ : v.ArtinGaloisNs3068 (D v.deriv_norm_eventually_lem) (v.artin_galois_ne_zero_lem_402 D) := v.artin_galois_iff_lem_220 _
  exact (((v.artin_galois_eq_lem_1500 _).mul ((hu.mul (polynomial_rings_eq_lem_7276 v (-1))).mul hτ)).mono (by omega)).add
    (((polynomial_rings_eq_lem_7276 v n).mul (v.polynomial_rings_eq_lem_3096 D ((hu.mul (polynomial_rings_eq_lem_7276 v (-n))).mono (by omega)))).mono (by omega))

theorem Place.polynomial_rings_ne_zero_lem_440 (v : Place k Φ) {D : Derivation k Φ Φ} (hD : D ≠ 0) {u : Φ} (hu : v.nat_deg_exists_lem u ≠ 0) :
    D u ≠ 0 ∧ v.nat_deg_exists_lem (D u) = v.nat_deg_exists_lem u - 1 + v.artin_galois_ne_zero_lem_402 D := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ v.artin_galois_eq_zero_lem_4)
  have hτ := polynomial_rings_ne_zero_lem_494 hD (polynomial_rings_eq_lem_5596 v)
  have h1 := zpow_ne_zero (-1 : ℤ) v.artin_galois_ne_zero_lem_320
  have hn : algebraMap k Φ (v.nat_deg_exists_lem u) ≠ 0 := (map_ne_zero _).2 (Int.cast_ne_zero.2 hu)
  have h2 : ¬ v.ArtinGaloisNs3068 (D u) (v.nat_deg_exists_lem u + v.artin_galois_ne_zero_lem_402 D) := fun h => by
    have h3 := h.core_arithmetic_prop_lem_12 ((polynomial_rings_eq_lem_7276 v (v.nat_deg_exists_lem u)).mul
      (v.polynomial_rings_eq_lem_3096 D (((v.artin_galois_iff_lem_220 u).mul (polynomial_rings_eq_lem_7276 v (-v.nat_deg_exists_lem u))).mono (by omega))))
    rw [← sub_eq_iff_eq_add.2 (split v D u (v.nat_deg_exists_lem u)) |>.symm, v.artin_galois_iff_lem_16 (mul_ne_zero hn (mul_ne_zero (mul_ne_zero hu0 h1) hτ)),
      v.artin_galois_ne_zero_lem_4 hn (mul_ne_zero (mul_ne_zero hu0 h1) hτ), v.artin_galois_ne_zero_lem_4 (mul_ne_zero hu0 h1) hτ, v.artin_galois_ne_zero_lem_4 hu0 h1, v.artin_galois_ne_zero_lem_566,
      v.artin_galois_eq_zero_lem_668, v.artin_galois_eq_zero_lem_734, Place.artin_galois_ne_zero_lem_402] at h3
    omega
  have h0 : D u ≠ 0 := fun h => h2 (h ▸ v.matrix_linear_eq_lem_12404 _)
  have h4 := (v.artin_galois_iff_lem_16 h0).1 (v.polynomial_rings_prop_lem_436 D (v.artin_galois_iff_lem_220 u))
  rw [v.artin_galois_iff_lem_16 h0] at h2
  exact ⟨h0, by omega⟩

theorem abs_ne_zero_lem_58 (D : Derivation k Φ Φ) : {v : Place k Φ | v.artin_galois_ne_zero_lem_402 D ≠ 0}.Finite := by
  by_cases hD : D = 0
  · simp [hD, Place.artin_galois_ne_zero_lem_402]
  obtain ⟨t, ht, -⟩ := MatrixLinearNs232.out (k := k) (Φ := Φ)
  obtain ⟨W, hW⟩ := witt_subspace_exists_lem_6 ht
  refine (((abs_ne_zero_lem_46 (k := k) t).union (abs_ne_zero_lem_46 (D t))).union
    (W.finite_toSet.biUnion fun ω _ => abs_ne_zero_lem_46 (D ω))).subset fun v core_arithmetic_eq_lem_15176 => by_contra fun h => core_arithmetic_eq_lem_15176 ?_
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not, Finset.mem_coe] at h
  have h0 : v.ArtinGaloisNs3068 t 0 := h.1.1 ▸ v.artin_galois_iff_lem_220 t
  have h1 := hW D v 0 h0 (h.1.2 ▸ v.artin_galois_iff_lem_220 _) (fun ω hω => h.2 ω hω ▸ v.artin_galois_iff_lem_220 _) v.deriv_norm_eventually_lem
    ((by simpa using polynomial_rings_eq_lem_7276 v 1 : v.ArtinGaloisNs3068 v.deriv_norm_eventually_lem 1).mono zero_le_one)
  have h2 := (v.artin_galois_iff_lem_16 (polynomial_rings_ne_zero_lem_494 hD ht)).1 (v.polynomial_rings_eq_lem_3096 D h0)
  exact le_antisymm (h2.trans h.1.2.le) ((v.artin_galois_iff_lem_16 (polynomial_rings_ne_zero_lem_494 hD (polynomial_rings_eq_lem_5596 v))).1 h1)

theorem polynomial_rings_eq_of_sum_lem_6 {D : Derivation k Φ Φ} (hD : D ≠ 0) : polynomial_rings_prop_of_mvpoly_poly_lem_412 k Φ = ∑ᶠ v : Place k Φ, v.artin_galois_ne_zero_lem_402 D := by
  obtain ⟨t, ht, -⟩ := MatrixLinearNs232.out (k := k) (Φ := Φ)
  have h0 := polynomial_rings_ne_zero_lem_494 (polynomial_rings_iff_lem_322 (k := k) (Φ := Φ)) ht
  have hg := div_ne_zero (polynomial_rings_ne_zero_lem_494 hD ht) h0
  have h1 : ∀ v : Place k Φ, v.artin_galois_ne_zero_lem_402 D = v.nat_deg_exists_lem (D t / deriv_sum_eq_of_coeff_lem k Φ t) + v.artin_galois_ne_zero_lem_402 (deriv_sum_eq_of_coeff_lem k Φ) := fun v => by
    have h2 : D v.deriv_norm_eventually_lem = D t / deriv_sum_eq_of_coeff_lem k Φ t * deriv_sum_eq_of_coeff_lem k Φ v.deriv_norm_eventually_lem := sub_eq_zero.1
      (polynomial_rings_eq_zero_lem_450 (D - (D t / deriv_sum_eq_of_coeff_lem k Φ t) • deriv_sum_eq_of_coeff_lem k Φ) ht (sub_eq_zero.2 (div_mul_cancel₀ _ h0).symm) v.deriv_norm_eventually_lem)
    rw [Place.artin_galois_ne_zero_lem_402, h2, v.artin_galois_ne_zero_lem_4 hg (polynomial_rings_ne_zero_lem_494 polynomial_rings_iff_lem_322 (polynomial_rings_eq_lem_5596 v)), Place.artin_galois_ne_zero_lem_402]
  rw [finsum_congr h1, finsum_add_distrib (abs_ne_zero_lem_46 _) (abs_ne_zero_lem_58 _), artin_galois_eq_zero_of_sum_lem_28, zero_add, polynomial_rings_prop_of_mvpoly_poly_lem_412]

theorem sum_le_lem_252 (φ : E →ₐ[k] L) (S : Finset (Place k L)) :
    ∑ w ∈ S, ((IsArtinGaloisLtPred2 φ w : ℤ) - 1) ≤ artinGaloisDef_56 φ * polynomial_rings_prop_of_mvpoly_poly_lem_412 k E - polynomial_rings_prop_of_mvpoly_poly_lem_412 k L := by
  classical
  obtain ⟨t, ht, -⟩ := MatrixLinearNs232.out (k := k) (Φ := E)
  obtain ⟨D, hD, h_step_hyp_24056⟩ := polynomial_rings_ne_zero_lem_522 ht
  obtain ⟨D', hD', h_step_hyp_54178⟩ := polynomial_rings_ne_zero_lem_522 (k := k) (t := φ t) (matrix_linear_ne_lem_2.2 fun c h =>
    matrix_linear_ne_lem_2.1 ht c (φ.injective (h.trans (φ.commutes c).symm)))
  have hcomm : ∀ u, D' (φ u) = φ (D u) := fun u => by
    let _ : Algebra E L := φ.toRingHom.toAlgebra
    have : IsScalarTower k E L := .of_algebraMap_eq fun c => (φ.commutes c).symm
    refine sub_eq_zero.1 (polynomial_rings_eq_zero_lem_450 (D'.compAlgebraMap E - (Algebra.linearMap E L).compDer D) ht ?_ u)
    change D' (φ t) - φ (D t) = 0
    rw [h_step_hyp_24056, h_step_hyp_54178, map_one, sub_self]
  have key : ∀ w, (IsArtinGaloisLtPred2 φ w : ℤ) - 1 = IsArtinGaloisLtPred2 φ w * (tensor_liouville_le_lem_2 φ w).artin_galois_ne_zero_lem_402 D - w.artin_galois_ne_zero_lem_402 D' := fun w => by
    have h1 := artin_galois_iff_lem_626 φ w (tensor_liouville_le_lem_2 φ w).deriv_norm_eventually_lem
    have h2 := artin_galois_lt_lem_686 φ w
    rw [Place.artin_galois_eq_zero_lem_734, mul_one] at h1
    have h3 := (w.polynomial_rings_ne_zero_lem_440 hD' (u := φ (tensor_liouville_le_lem_2 φ w).deriv_norm_eventually_lem) (by omega)).2
    rw [hcomm, artin_galois_iff_lem_626, h1] at h3
    rw [Place.artin_galois_ne_zero_lem_402, h3]
    ring
  obtain ⟨T, val_fld_5822, val_fld_6406⟩ : ∃ T : Finset (Place k E), (∀ v : Place k E, v.artin_galois_ne_zero_lem_402 D ≠ 0 → v ∈ T) ∧
      ∀ w, w ∈ S ∨ w.artin_galois_ne_zero_lem_402 D' ≠ 0 → tensor_liouville_le_lem_2 φ w ∈ T :=
    ⟨(abs_ne_zero_lem_58 D).toFinset ∪ (S ∪ (abs_ne_zero_lem_58 D').toFinset).image (tensor_liouville_le_lem_2 φ),
      fun v core_arithmetic_eq_lem_15176 => Finset.mem_union_left _ ((abs_ne_zero_lem_58 D).mem_toFinset.2 core_arithmetic_eq_lem_15176), fun w hw => Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_union.2 (hw.imp_right (abs_ne_zero_lem_58 D').mem_toFinset.2)))⟩
  have hmem : ∀ w, tensor_liouville_le_lem_2 φ w ∈ T → w ∈ T.biUnion (abs_le_lem_6 φ) := fun w h => Finset.mem_biUnion.2 ⟨_, h, sum_iff_lem_32.2 rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := T.biUnion (abs_le_lem_6 φ)) (fun w hw => hmem w (val_fld_6406 w (.inl hw)))
    fun w _ _ => by have := artin_galois_lt_lem_686 φ w; omega).trans (le_of_eq ?_)
  rw [polynomial_rings_eq_of_sum_lem_6 hD, polynomial_rings_eq_of_sum_lem_6 hD', finsum_eq_sum_of_support_subset _ (s := T) val_fld_5822,
    finsum_eq_sum_of_support_subset _ (s := T.biUnion (abs_le_lem_6 φ)) fun w hw => hmem w (val_fld_6406 w (.inr hw)),
    Finset.sum_congr rfl fun w _ => key w, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_biUnion fun v _ v' _ h => Finset.disjoint_left.2 fun w h1 h2 =>
      h ((sum_iff_lem_32.1 h1).symm.trans (sum_iff_lem_32.1 h2))]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← sum_mem_lem_272 φ v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => by rw [sum_iff_lem_32.1 hw]

theorem card_exists_lem_98 : ∃ (t : Φ) (C : Finset k) (S : Finset (Place k Φ)), Transcendental k t ∧
    (∀ v : Place k Φ, ∀ c ∈ C, v.ArtinGaloisNs3068 (t - algebraMap k Φ c) 1 → v ∈ S) ∧
      polynomial_rings_prop_of_mvpoly_poly_lem_412 k Φ = S.card - ((C.card : ℤ) - 2) * deg_ne_lem k t := by
  classical
  have hres : ∀ t : Φ, ∃ r : Place k Φ → k, ∀ v : Place k Φ, v.ArtinGaloisNs3068 t 0 → v.ArtinGaloisNs3068 (t - algebraMap k Φ (r v)) 1 := fun t => by
    choose! r hr using fun (v : Place k Φ) (core_arithmetic_eq_lem_15176 : v.ArtinGaloisNs3068 t 0) => v.abelian_heights_prop_of_mvpoly_poly_lem_34 core_arithmetic_eq_lem_15176
    exact ⟨r, hr⟩
  have h_step_hyp_30152 : ∀ {t : Φ} {D : Derivation k Φ Φ}, D ≠ 0 → D t = 1 → ∀ (v : Place k Φ) (c : k),
      v.nat_deg_exists_lem (t - algebraMap k Φ c) ≠ 0 → v.artin_galois_ne_zero_lem_402 D = 1 - v.nat_deg_exists_lem (t - algebraMap k Φ c) := fun {t D} hD h v c h0 => by
    have := (v.polynomial_rings_ne_zero_lem_440 hD h0).2
    rw [map_sub, h, D.map_algebraMap, sub_zero, v.artin_galois_eq_zero_lem_10] at this
    omega
  obtain ⟨t, ht, h_step_hyp_59630⟩ : ∃ t : Φ, Transcendental k t ∧ ∀ v : Place k Φ, -1 ≤ v.nat_deg_exists_lem t := by
    obtain ⟨t, ht, -⟩ := MatrixLinearNs232.out (k := k) (Φ := Φ)
    obtain ⟨D, hD, h_step_hyp_24056⟩ := polynomial_rings_ne_zero_lem_522 ht
    obtain ⟨r, hr⟩ := hres t
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((abs_ne_zero_lem_58 D).toFinset.image r)
    refine ⟨(t - algebraMap k Φ c)⁻¹, matrix_linear_ne_lem_2.2 fun a h => matrix_linear_ne_lem_2.1 ht (a⁻¹ + c) ?_, fun v => ?_⟩
    · rw [map_add, map_inv₀, ← h, inv_inv, sub_add_cancel]
    · rw [v.artin_galois_eq_lem_9850]
      by_contra h
      have h1 : v.ArtinGaloisNs3068 (t - algebraMap k Φ c) 1 := (v.artin_galois_iff_lem_220 _).mono (by omega)
      have h2 := h_step_hyp_30152 hD h_step_hyp_24056 v c (by omega)
      exact hc (Finset.mem_image.2 ⟨v, (abs_ne_zero_lem_58 D).mem_toFinset.2 (show v.artin_galois_ne_zero_lem_402 D ≠ 0 by omega),
        polynomial_rings_eq_lem_2984 (hr v (polynomial_rings_ne_zero_lem_236 h1)) h1⟩)
  obtain ⟨D, hD, h_step_hyp_24056⟩ := polynomial_rings_ne_zero_lem_522 ht
  obtain ⟨r, hr⟩ := hres t
  have coeff_ne_zero_of_val_lem : ∀ c, t - algebraMap k Φ c ≠ 0 := fun c => sub_ne_zero.2 (matrix_linear_ne_lem_2.1 ht c)
  obtain ⟨C, hC⟩ : ∃ C : Finset k, ∀ v : Place k Φ, v.artin_galois_ne_zero_lem_402 D ≠ 0 → r v ∈ C :=
    ⟨(abs_ne_zero_lem_58 D).toFinset.image r, fun v core_arithmetic_eq_lem_15176 => Finset.mem_image_of_mem _ ((abs_ne_zero_lem_58 D).mem_toFinset.2 core_arithmetic_eq_lem_15176)⟩
  have hfin : {v : Place k Φ | ∃ c ∈ C, v.ArtinGaloisNs3068 (t - algebraMap k Φ c) 1}.Finite :=
    (C.finite_toSet.biUnion fun c _ => abs_ne_zero_lem_46 (k := k) (t - algebraMap k Φ c)).subset fun v ⟨c, hc, h⟩ =>
      Set.mem_biUnion hc (ne_of_gt (zero_lt_one.trans_le ((v.artin_galois_iff_lem_16 (coeff_ne_zero_of_val_lem c)).1 h)))
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place k Φ), ∀ v : Place k Φ, v ∈ S ↔ ∃ c ∈ C, v.ArtinGaloisNs3068 (t - algebraMap k Φ c) 1 :=
    ⟨hfin.toFinset, fun _ => hfin.mem_toFinset⟩
  refine ⟨t, C, S, ht, fun v c hc h => (hS v).2 ⟨c, hc, h⟩, ?_⟩
  have hmax : ∀ (v : Place k Φ) c, ¬ v.ArtinGaloisNs3068 (t - algebraMap k Φ c) 1 → max (v.nat_deg_exists_lem (t - algebraMap k Φ c)) 0 = 0 :=
    fun v c h => by
    rw [v.artin_galois_iff_lem_16 (coeff_ne_zero_of_val_lem c)] at h
    omega
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by simpa using coeff_ne_zero_of_val_lem 0
  have key : ∀ v : Place k Φ, v.artin_galois_ne_zero_lem_402 D = 2 * max (-v.nat_deg_exists_lem t) 0 + (if v ∈ S then 1 else 0) -
      ∑ c ∈ C, max (v.nat_deg_exists_lem (t - algebraMap k Φ c)) 0 := fun v => by
    by_cases core_arithmetic_eq_lem_15176 : v ∈ S
    · obtain ⟨c, hc, h⟩ := (hS v).1 core_arithmetic_eq_lem_15176
      have h1 := (v.artin_galois_iff_lem_16 (coeff_ne_zero_of_val_lem c)).1 h
      have h2 := (v.artin_galois_iff_lem_16 matrix_linear_exists_lem_1318).1 (polynomial_rings_ne_zero_lem_236 h)
      rw [if_pos core_arithmetic_eq_lem_15176, Finset.sum_eq_single_of_mem c hc fun c' _ e => hmax v c' fun h' => e (polynomial_rings_eq_lem_2984 h' h),
        h_step_hyp_30152 hD h_step_hyp_24056 v c (by omega)]
      omega
    · rw [if_neg core_arithmetic_eq_lem_15176, Finset.sum_eq_zero fun c hc => hmax v c fun h => core_arithmetic_eq_lem_15176 ((hS v).2 ⟨c, hc, h⟩)]
      by_cases h0 : v.ArtinGaloisNs3068 t 0
      · have h1 := (v.artin_galois_iff_lem_16 matrix_linear_exists_lem_1318).1 h0
        have h2 : v.artin_galois_ne_zero_lem_402 D = 0 := by_contra fun h => core_arithmetic_eq_lem_15176 ((hS v).2 ⟨_, hC v h, hr v h0⟩)
        omega
      · have h1 := h_step_hyp_30152 hD h_step_hyp_24056 v 0
        have h2 := h_step_hyp_59630 v
        rw [v.artin_galois_iff_lem_16 matrix_linear_exists_lem_1318] at h0
        rw [map_zero, sub_zero] at h1
        omega
  obtain ⟨T, val_fld_5822, val_fld_6406, val_fld_5644⟩ : ∃ T : Finset (Place k Φ), S ⊆ T ∧ (∀ v : Place k Φ, v.artin_galois_ne_zero_lem_402 D ≠ 0 → v ∈ T) ∧
      ∀ v : Place k Φ, v.nat_deg_exists_lem t ≠ 0 → v ∈ T :=
    ⟨S ∪ ((abs_ne_zero_lem_58 D).toFinset ∪ (abs_ne_zero_lem_46 t).toFinset), Finset.subset_union_left,
      fun v h => Finset.mem_union_right _ (Finset.mem_union_left _ ((abs_ne_zero_lem_58 D).mem_toFinset.2 h)),
      fun v h => Finset.mem_union_right _ (Finset.mem_union_right _ ((abs_ne_zero_lem_46 t).mem_toFinset.2 h))⟩
  have e1 := artin_galois_le_of_sum_lem_14 (k := k) t
  rw [finsum_eq_sum_of_support_subset _ (s := T) fun v core_arithmetic_eq_lem_15176 => val_fld_5644 v fun h => core_arithmetic_eq_lem_15176 (by simp [h])] at e1
  have e2 : ∀ c ∈ C, ∑ v ∈ T, max (v.nat_deg_exists_lem (t - algebraMap k Φ c)) 0 = deg_ne_lem k t := fun c hc => by
    rw [← tot_deg_le_of_mvpoly_poly_lem_258 t c, ← artin_galois_eq_of_sum_lem_4, finsum_eq_sum_of_support_subset _ (s := T) fun v core_arithmetic_eq_lem_15176 =>
      val_fld_5822 ((hS v).2 ⟨c, hc, by_contra fun h => core_arithmetic_eq_lem_15176 (hmax v c h)⟩)]
  rw [polynomial_rings_eq_of_sum_lem_6 hD, finsum_eq_sum_of_support_subset _ (s := T) val_fld_6406, Finset.sum_congr rfl fun v _ => key v,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e1, Finset.sum_comm, Finset.sum_congr rfl e2,
    Finset.sum_ite_mem, Finset.inter_eq_right.2 val_fld_5822]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

end PolynomialRingsNs
