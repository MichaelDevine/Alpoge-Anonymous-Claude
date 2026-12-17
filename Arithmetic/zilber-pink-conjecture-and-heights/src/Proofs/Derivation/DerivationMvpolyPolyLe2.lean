module
public import Proofs.MvPolynomial.MvpolyMatrixIdeal15
public import Proofs.MvPolynomial.MvpolyPolyIdealMem
public import Proofs.MvPolynomial.MvpolyIdealAlgHom6
public import Proofs.Matrix.MatrixDetComplexEq23
public import Proofs.MvPolynomial.MvpolySubmoduleIdealEq9
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

section Dimension

private theorem aux_le_lem_1708 (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] : ringKrullDim A ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono (fun P : PrimeSpectrum A => (⟨P.asIdeal.under R, inferInstance⟩ : PrimeSpectrum R))
    fun _ _ hPQ => Ideal.IsIntegral.under_lt_under (R := R) hPQ

private theorem le_of_alg_hom_lem_38 (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsIntegral R A] (h : Function.Injective (algebraMap R A)) :
    ringKrullDim R ≤ ringKrullDim A := by
  refine iSup_le fun l => ?_
  obtain ⟨Q, -, hQ, hQl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := A) l.head.asIdeal ⊥
    (Ideal.comap_bot_le_of_injective _ h)
  have : Q.LiesOver l.head.asIdeal := ⟨hQl.symm⟩
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  rw [← hlen]
  exact Order.LTSeries.length_le_krullDim L

private theorem aux_le_lem_333 (k A : Type) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : Algebra.trdeg k A ≤ m) : ringKrullDim A ≤ m := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have hs : s ≤ m := by
    have hx := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
    have := hx.cardinalMk_le_trdeg.trans h
    simpa using this
  calc ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin s) k) := aux_le_lem_1708 _ _
    _ = s := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ m := by exact_mod_cast hs

private theorem aux_le_lem_7150 (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : (m : Cardinal) ≤ Algebra.trdeg k A) :
    (m : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin s) k) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have aux_sym_6778 := trdeg_add_eq (R := k) (S := MvPolynomial (Fin s) k) (A := A)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := A), add_zero, MvPolynomial.trdeg_of_isDomain] at aux_sym_6778
  have hs : m ≤ s := by
    have := h.trans aux_sym_6778.ge
    simpa using this
  calc (m : WithBot ℕ∞) ≤ s := by exact_mod_cast hs
    _ = ringKrullDim (MvPolynomial (Fin s) k) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ ringKrullDim A := le_of_alg_hom_lem_38  _ _ hinj

end Dimension

section Jacobian

variable {k L H ι : Type*} [Field k] [CommRing L] [CommRing H] [Algebra k L] [Algebra L H]
  [Algebra k H] [IsScalarTower k L H]

private theorem aeval_eq_of_derivation_lem_3 [Fintype ι] (D : Derivation L H H) (x : ι → H) (p : MvPolynomial ι k) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) * D (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply k L H, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X]
    simp only [Derivation.leibniz, map_mul, map_add, pderiv_X, aeval_X, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.mul_sum]
    simp only [apply_ite (aeval x), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring_nf

private theorem of_derivation_matrix_lem_8 [CharZero k] [IsDomain H] [Fintype ι] [DecidableEq ι]
    (x : ι → H) (d : ι → Derivation L H H) (aux_sym_6395 : (Matrix.of fun s t => d t (x s)).det ≠ 0) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff_injective_aeval]
  refine (RingHom.injective_iff_ker_eq_bot (aeval (R := k) x).toRingHom).mpr ?_
  by_contra aux_sym_8036
  have hstab : ∀ i, ∀ p ∈ RingHom.ker (aeval (R := k) x).toRingHom,
      pderiv i p ∈ RingHom.ker (aeval (R := k) x).toRingHom := by
    intro i p hp
    rw [RingHom.mem_ker] at hp ⊢
    change aeval x p = 0 at hp
    change aeval x (pderiv i p) = 0
    set J : Matrix ι ι H := Matrix.of fun s t => d t (x s) with aux_sym_5952
    set v : ι → H := fun s => aeval x (pderiv s p) with aux_sym_6589
    have h_step_4865 : Matrix.vecMul v J = 0 := by
      funext t
      have h := aeval_eq_of_derivation_lem_3 (d t) x p
      rw [hp, map_zero] at h
      simp only [Matrix.vecMul, dotProduct, aux_sym_5952, Matrix.of_apply, Pi.zero_apply, aux_sym_6589]
      exact h.symm
    have h2 : J.det • v = 0 := by
      have h3 := congrArg (fun w => Matrix.vecMul w J.adjugate) h_step_4865
      simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul] at h3
      rwa [Matrix.vecMul_smul, Matrix.vecMul_one] at h3
    have h4 := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h4
    exact h4.resolve_left aux_sym_6395
  have h1 := (Ideal.eq_top_iff_one _).mp (AuxNs5190.eq_of_mvpoly_ideal_lem_11 _ hstab aux_sym_8036)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

end Jacobian

section AuxNs5246

variable {g : ℕ}

private theorem aux_lem_24971 (d : ℕ) : AuxNs6355 d (0 : aux_sym_765 g) :=
  ⟨0, fun x => by simp⟩

private theorem aux_lem_22920 : AuxNs6355 0 (1 : aux_sym_765 g) := by
  simpa using alg_hom_complex_lem_23 (g := g) 1

private theorem aux_lem_20883 {d : ℕ} {F : aux_sym_765 g} (hF : AuxNs6355 d F) (n : ℕ) :
    AuxNs6355 (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using aux_lem_22920 (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem finsupp_aeval_lem {σ : Type*} {w : σ → ℕ} {v : σ → aux_sym_765 g}
    (aux_sym_6589 : ∀ s, AuxNs6355 (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    AuxNs6355 (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : AuxNs6355 (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using aux_lem_22920 (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (aux_lem_20883 (aux_sym_6589 a) (u a)).mul ih
  have hc : AuxNs6355 0 (algebraMap ℚ (aux_sym_765 g) c) := by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (aux_sym_765 g)]
    exact alg_hom_complex_lem_23 _
  simpa using hc.mul h

private theorem aeval_of_mvpoly_lem_64 {σ : Type*} {w : σ → ℕ} {v : σ → aux_sym_765 g}
    (aux_sym_6589 : ∀ s, AuxNs6355 (w s) (v s)) {p : MvPolynomial σ ℚ} {m : ℕ}
    (hp : p.IsWeightedHomogeneous w m) : AuxNs6355 m (aeval v p) := by
  classical
  rw [p.as_sum, map_sum]
  refine Finset.sum_induction _ (AuxNs6355 m) (fun _ _ h₁ h₂ => h₁.add h₂)
    (aux_lem_24971 m) ?_
  intro u hu
  rw [← hp (mem_support_iff.mp hu)]
  exact finsupp_aeval_lem aux_sym_6589 u _

private theorem finsupp_sum_eq_of_mvpoly_lem_2 {σ : Type*} (w : σ → ℕ) (p : MvPolynomial σ ℚ) :
    ∑ m ∈ p.support.image (Finsupp.weight w), weightedHomogeneousComponent w m p = p := by
  classical
  have hsub : (Function.support fun m => weightedHomogeneousComponent w m p) ⊆
      ((p.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro m hm
    by_contra hmt
    exact hm (weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hmt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdm⟩)))
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem aeval_eq_zero_of_mvpoly_lem_21 {σ : Type*} {w : σ → ℕ}
    {v : σ → aux_sym_765 g} (aux_sym_6589 : ∀ s, AuxNs6355 (w s) (v s)) {p : MvPolynomial σ ℚ}
    (hp : aeval v p = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m p) = 0 := by
  classical
  set s := p.support.image (Finsupp.weight w)
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k p) = 0 := by
      rw [← map_sum, finsupp_sum_eq_of_mvpoly_lem_2, hp]
    exact AuxNs6355.aux_eq_zero_lem_11
      (fun k _ => aeval_of_mvpoly_lem_64 aux_sym_6589 (weightedHomogeneousComponent_isWeightedHomogeneous k p))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end AuxNs5246

section Degenerate

variable {g' M : ℕ}

private theorem of_option_lem_2 (s : auxDef_4282 (g' + 1) M) (j : Fin (g' + 1))
    (o : Option (aux_sym_10374 (g' + 1) M)) :
    AuxNs6355 (optionDef_9 (g' + 1) M o) (algHomComplexAevalDef_2 M j (algHomAevalDef_9 s (X o))) := by
  cases o with
  | none =>
    simpa [algHomAevalDef_9, algHomComplexAevalDef_2, optionDef_9] using alg_hom_complex_lem_23 (g := g') (auxDef_11426 M)
  | some a =>
    have h1 : AuxNs6355 0 (algebraMap ℂ (aux_sym_765 g') (auxDef_11426 M) ^ (s.2 a : ℕ)) := by
      rw [← map_pow]
      exact alg_hom_complex_lem_23 _
    have h2 : AuxNs6355 1 (if ((s.1 a).1 j : ℕ) = 0 then aux_sym_3115 M ((s.1 a).erase j) else 0) := by
      split_ifs
      · exact aux_lem_8698 M _
      · exact aux_lem_24971 1
    simpa [algHomAevalDef_9, algHomComplexAevalDef_2, optionDef_9] using h1.mul h2

private theorem aux_eq_zero_lem_2107 (s : auxDef_4282 (g' + 1) M) (j : Fin (g' + 1))
    {r : auxDef_11693 (g' + 1) M} (hr : algHomComplexAevalDef_2 M j (algHomAevalDef_9 s r) = 0) (m : ℕ) :
    algHomComplexAevalDef_2 M j (algHomAevalDef_9 s (weightedHomogeneousComponent (optionDef_9 (g' + 1) M) m r)) = 0 := by
  have hφ := MvPolynomial.aeval_unique ((algHomComplexAevalDef_2 M j).comp (algHomAevalDef_9 s))
  have hr' : ((algHomComplexAevalDef_2 M j).comp (algHomAevalDef_9 s)) r = 0 := hr
  rw [hφ] at hr'
  have := aeval_eq_zero_of_mvpoly_lem_21
    (fun o => of_option_lem_2 s j o) hr' m
  change ((algHomComplexAevalDef_2 M j).comp (algHomAevalDef_9 s)) _ = 0
  rw [hφ]
  exact this

private theorem option_aeval_eq_zero_lem (j : Fin (g' + 1)) :
    algHomComplexAevalDef_2 M j = (algHomComplexAevalDef_3 g' M).comp (aeval fun o : Option (aux_sym_10374 (g' + 1) M) =>
      o.elim (X none) fun a => if (a.1 j : ℕ) = 0 then X (some (a.erase j)) else 0) := by
  refine MvPolynomial.algHom_ext fun o => ?_
  cases o with
  | none => simp [algHomComplexAevalDef_2, algHomComplexAevalDef_3]
  | some a =>
    by_cases h : (a.1 j : ℕ) = 0 <;> simp [algHomComplexAevalDef_2, algHomComplexAevalDef_3, h]

private theorem aux_mem_lem_535 (j : Fin (g' + 1)) (r : auxDef_11693 (g' + 1) M) :
    algHomComplexAevalDef_2 M j r ∈ aux_sym_7552 g' M := by
  rw [option_aeval_eq_zero_lem]
  exact aux_mem_lem_257 M _

end Degenerate

private theorem card_eq_lem_89 (g : ℕ) : Fintype.card (auxDef_8359 g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem card_eq_lem_83 (g' : ℕ) :
    Fintype.card (optionDef_95 (g' + 1)) = Fintype.card (optionDef_95 g') + (g' + 1) := by
  simp only [Fintype.card_option, card_eq_lem_89]
  have h : (g' + 1) * (g' + 1 + 1) = g' * (g' + 1) + (g' + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ two_pos]
  ring

private theorem aux_ne_zero_lem_176 {g M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) :
    ∃ f : Frame g M, auxDef_10476 M f ≠ 0 := by
  obtain ⟨K, -, aux_sym_5952⟩ := matrix_complex_le_lem_22 g hL.aux_lem_7816
  obtain ⟨C, hC, h_step_23322⟩ := aux_sym_5952 M hL.aux_sym_233 hL.aux_lem_2385
  obtain ⟨t, ht⟩ := complex_nonempty_lem (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.aux_lem_20195 le_rfl (matrixComplexSumDef_14 t) ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (h_step_23322 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, auxDef_8630 M (Γ.act (matrixComplexSumDef_14 t)) f ≠ 0 := by
    by_contra! h0
    have h_step_51736 : auxDef_8630 M (Γ.act (matrixComplexSumDef_14 t)) = 0 := funext h0
    rw [h_step_51736, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := eq_of_matrix_complex_lem_290 hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h := aux_eq_lem_10688 M f x
  rw [h0, hx, hx1, one_pow, one_mul] at h
  exact h.symm

private theorem aux_lem_31154 {g M : ℕ} (f : Frame g M) (hf : auxDef_10476 M f ≠ 0) :
    AlgebraicIndependent ℚ fun t => aux_sym_3115 M (f t) := by
  classical
  refine of_derivation_matrix_lem_8 (L := ℂ) _
    (fun t => AuxStruct51.AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1)) fun h0 => hf ?_
  have h1 : AuxStruct51.AuxNs6910.aux_sym_343 (fun t => aux_sym_3115 M (f t)) = 0 := by
    rw [AuxStruct51.AuxNs6910.aux_sym_343]
    convert h0
  simp [auxDef_10476, cardDef_99, h1]

private theorem le_of_ideal_alg_hom_lem_3 (hB : AuxNs109.idealAlgHomDef_7) {g' M : ℕ} (hg' : 1 ≤ g')
    (h_step_3470 : ∀ r : auxDef_4282 (g' + 1) M → Fin (g' + 1) → auxDef_11693 (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (optionDef_9 (g' + 1) M) d) →
        (∀ s j, algHomComplexAevalDef_2 M j (algHomAevalDef_9 s (r s j)) = 0) →
        (⟨algHomComplexAevalDef_3 (g' + 1) M (∏ s, ∏ j, r s j), aux_mem_lem_257 M _⟩ : aux_sym_7552 (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : aux_sym_10374 (g' + 1) 2 → aux_sym_10374 (g' + 1) M //
            auxDef_13019 σ} => prodDef_72 M σ.1)).radical)
    (aux_sym_6778 : cardDef_86 (g' + 1) M) (h_step_2570 : cardDef_86 g' M)
    (f : Frame (g' + 1) M) (hf : auxDef_10476 M f ≠ 0) (P : AuxNs3551 (g' + 1) M)
    (Q : Ideal P.ring) (hQ : Q.IsPrime)
    (h_step_270 : ∀ σ, auxDef_13019 σ → ∀ x : P.ring,
      (x : aux_sym_10545 (g' + 1)) = algebraMap (aux_sym_765 (g' + 1)) (aux_sym_10545 (g' + 1)) (prodDef_72 M σ).1 →
        x ∈ Q) :
    2 ≤ Q.height := by
  classical
  set ι := IsScalarTower.toAlgHom ℚ (aux_sym_765 (g' + 1)) (aux_sym_10545 (g' + 1)) with hι
  have aux_sym_3024 : ∀ F ∈ aux_sym_7552 (g' + 1) M, ι F ∈ P.ring := fun F hF =>
    P.fld_1130 (Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩)
  let Θ : auxDef_11693 (g' + 1) M →ₐ[ℚ] P.ring :=
    (ι.comp (algHomComplexAevalDef_3 (g' + 1) M)).codRestrict P.ring fun r => aux_sym_3024 _ (aux_mem_lem_257 M r)
  let S : Subalgebra ℚ P.ring := Θ.range
  let aux_sym_8659 : auxDef_11693 (g' + 1) M →ₐ[ℚ] S := Θ.rangeRestrict
  have h_step_49391 : Function.Surjective aux_sym_8659 := Θ.rangeRestrict_surjective
  have h_step_14226 : ∀ a : aux_sym_10374 (g' + 1) M, algHomDef_40 M a ∈ P.ring := fun a =>
    Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
  let θ' : aux_sym_10374 (g' + 1) M → P.ring := fun a => ⟨algHomDef_40 M a, h_step_14226 a⟩
  have h_step_33878 : ∀ a, θ' a ∈ S := fun a =>
    ⟨X (some a), Subtype.ext (by simp [Θ, θ', algHomComplexAevalDef_3, algHomDef_40, ι])⟩
  have : Algebra.FiniteType ℚ P.ring := Algebra.FiniteType.adjoin_of_finite (Set.finite_range P.auxDef_10981)
  have : Algebra.FiniteType ℚ S := Algebra.FiniteType.of_surjective aux_sym_8659 h_step_49391
  have h_step_52421 : ∀ p : MvPolynomial (aux_sym_10374 (g' + 1) M) ℤ,
      eval₂Hom (Int.castRingHom P.ring) θ' p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p a hp => simpa using mul_mem hp (h_step_33878 a)
  let φ : MvPolynomial (aux_sym_10374 (g' + 1) M) ℤ →+* S :=
    (eval₂Hom (Int.castRingHom P.ring) θ').codRestrict S h_step_52421
  have hφ : P.ring.val.toRingHom.comp ((algebraMap S P.ring).comp φ) =
      eval₂Hom (Int.castRingHom (aux_sym_10545 (g' + 1))) (algHomDef_40 M) :=
    MvPolynomial.ringHom_ext (fun n => by simp [φ]) (fun a => by simp [φ, θ'])
  have : Algebra.IsIntegral S P.ring := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y, hy⟩ := x
    change y ∈ Algebra.adjoin ℚ (Set.range P.auxDef_10981) at hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      cases i with
      | inl a => exact isIntegral_algebraMap (x := (⟨θ' a, h_step_33878 a⟩ : S))
      | inr e =>
        obtain ⟨q, hq, aux_sym_2439⟩ := P.integral e
        refine ⟨q.map φ, hq.map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        apply Subtype.val_injective
        have h := Polynomial.hom_eval₂ q ((algebraMap S P.ring).comp φ) P.ring.val.toRingHom
          ⟨P.auxDef_10981 (Sum.inr e), Algebra.subset_adjoin ⟨Sum.inr e, rfl⟩⟩
        rw [hφ] at h
        exact h.trans aux_sym_2439
    | algebraMap q => exact isIntegral_algebraMap (x := algebraMap ℚ S q)
    | add a b ha hb iha ihb => exact iha.add ihb
    | mul a b ha hb iha ihb => exact iha.mul ihb
  have hind : AlgebraicIndependent ℚ fun t => aux_sym_8659 (X (some (f t))) := by
    have h := (aux_lem_31154 f hf).map' (f := ι) (IsFractionRing.injective _ _)
    refine AlgebraicIndependent.of_comp (P.ring.val.comp S.val) ?_
    convert h using 1
    funext t
    change ι (algHomComplexAevalDef_3 (g' + 1) M (X (some (f t)))) = ι (aux_sym_3115 M (f t))
    simp [algHomComplexAevalDef_3]
  have aux_sym_8976 : (Fintype.card (optionDef_95 (g' + 1)) : WithBot ℕ∞) ≤ ringKrullDim S := by
    refine aux_le_lem_7150 ℚ S ?_
    simpa using hind.cardinalMk_le_trdeg
  have aux_sym_10764 : ringKrullDim S ≤ Fintype.card (optionDef_95 (g' + 1)) :=
    aux_le_lem_333 ℚ S
      ((trdeg_le_of_injective S.val Subtype.val_injective).trans (P.card_le_lem_12 aux_sym_6778))
  have := hQ
  have key : ∃ (s : auxDef_4282 (g' + 1) M) (j : Fin (g' + 1)),
      ∀ r, algHomComplexAevalDef_2 M j (algHomAevalDef_9 s r) = 0 → Θ r ∈ Q := by
    by_contra hcon
    push Not at hcon
    have hhom : ∀ s j, ∃ r : auxDef_11693 (g' + 1) M, (∃ d, r.IsWeightedHomogeneous (optionDef_9 (g' + 1) M) d) ∧
        algHomComplexAevalDef_2 M j (algHomAevalDef_9 s r) = 0 ∧ Θ r ∉ Q := by
      intro s j
      obtain ⟨r, hr0, h_step_36931⟩ := hcon s j
      by_contra! aux_sym_3246
      apply h_step_36931
      rw [← finsupp_sum_eq_of_mvpoly_lem_2 (optionDef_9 (g' + 1) M) r, map_sum]
      exact Ideal.sum_mem _ fun m _ =>
        aux_sym_3246 _ ⟨m, weightedHomogeneousComponent_isWeightedHomogeneous m r⟩
          (aux_eq_zero_lem_2107 s j hr0 m)
    choose r h_step_3492 hr0 h_step_36931 using hhom
    obtain ⟨n, hn⟩ := h_step_3470 r h_step_3492 hr0
    let ψ : aux_sym_7552 (g' + 1) M →ₐ[ℚ] P.ring :=
      (ι.comp (aux_sym_7552 (g' + 1) M).val).codRestrict P.ring fun F => aux_sym_3024 _ F.2
    have h_step_26873 : Ideal.span (Set.range fun σ : {σ : aux_sym_10374 (g' + 1) 2 → aux_sym_10374 (g' + 1) M //
        auxDef_13019 σ} => prodDef_72 M σ.1) ≤ Q.comap ψ := by
      rw [Ideal.span_le]
      rintro _ ⟨σ, rfl⟩
      exact h_step_270 σ.1 σ.2 _ rfl
    have aux_sym_5406 := h_step_26873 hn
    rw [Ideal.mem_comap, map_pow] at aux_sym_5406
    have aux_sym_8200 := hQ.mem_of_pow_mem n aux_sym_5406
    have heq : ψ ⟨algHomComplexAevalDef_3 (g' + 1) M (∏ s, ∏ j, r s j), aux_mem_lem_257 M _⟩ =
        ∏ s, ∏ j, Θ (r s j) := by
      change Θ (∏ s, ∏ j, r s j) = _
      simp only [map_prod]
    rw [heq] at aux_sym_8200
    obtain ⟨s, -, hs⟩ := Ideal.IsPrime.prod_mem_iff.mp aux_sym_8200
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hs
    exact h_step_36931 s j hj
  obtain ⟨s, j, hsj⟩ := key
  let Ψ := (algHomComplexAevalDef_2 M j).comp (algHomAevalDef_9 s)
  let I : Ideal S := (RingHom.ker Ψ).map aux_sym_8659
  have hIQ : I.map (algebraMap S P.ring) ≤ Q := by
    change ((RingHom.ker Ψ).map aux_sym_8659).map (algebraMap S P.ring) ≤ Q
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro r hr
    exact hsj r hr
  have hquot : ringKrullDim (S ⧸ I) ≤ ringKrullDim (auxDef_11693 (g' + 1) M ⧸ RingHom.ker Ψ) :=
    ringKrullDim_le_of_surjective
      (Ideal.Quotient.lift (RingHom.ker Ψ) ((Ideal.Quotient.mk I).comp aux_sym_8659.toRingHom)
        fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr))
      (Ideal.Quotient.lift_surjective_of_surjective (I := RingHom.ker Ψ) _
        (Ideal.Quotient.mk_surjective.comp h_step_49391))
  have h_step_19269 : ∀ q : auxDef_11693 (g' + 1) M ⧸ RingHom.ker Ψ, Ideal.kerLiftAlg Ψ q ∈ aux_sym_7552 g' M := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact aux_mem_lem_535 j _
  let h_step_17131 := (Ideal.kerLiftAlg Ψ).codRestrict (aux_sym_7552 g' M) h_step_19269
  have h_step_44832 : Function.Injective h_step_17131 := fun a b h =>
    Ideal.kerLiftAlg_injective Ψ (congrArg Subtype.val h)
  have : Nontrivial (auxDef_11693 (g' + 1) M ⧸ RingHom.ker Ψ) := RingHom.domain_nontrivial h_step_17131.toRingHom
  have h_step_55130 : ringKrullDim (auxDef_11693 (g' + 1) M ⧸ RingHom.ker Ψ) ≤ Fintype.card (optionDef_95 g') :=
    aux_le_lem_333 ℚ _ ((trdeg_le_of_injective h_step_17131 h_step_44832).trans h_step_2570)
  have hcard := card_eq_lem_83 g'
  have hdim : ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S := by
    calc ringKrullDim (S ⧸ I) + 2 ≤ (Fintype.card (optionDef_95 g') : WithBot ℕ∞) + 2 := by
          gcongr
          exact hquot.trans h_step_55130
      _ ≤ Fintype.card (optionDef_95 (g' + 1)) := by
          rw [hcard]
          norm_cast
          omega
      _ ≤ ringKrullDim S := aux_sym_8976
  have hI : I ≠ ⊥ := by
    intro hI0
    have h1 : ringKrullDim (S ⧸ I) = ringKrullDim S := by
      rw [hI0]
      exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S)
    have h2 : ringKrullDim S = Fintype.card (optionDef_95 (g' + 1)) := le_antisymm aux_sym_10764 aux_sym_8976
    rw [h1, h2] at hdim
    norm_cast at hdim
    omega
  exact hB ℚ S P.ring I Subtype.val_injective hI hdim Q hQ hIQ

theorem AuxNs3551.ideal_alg_hom_le_lem_2 (hB : AuxNs109.idealAlgHomDef_7) {g M : ℕ} {c : ℝ}
    (hg : 2 ≤ g) (hL : AuxNs805 g c M) (hF : ∀ g' ≤ g, auxDef_1692 g' M) :
    ∀ (P : AuxNs3551 g M) (Q : Ideal P.ring), Q.IsPrime →
      (∀ σ, auxDef_13019 σ → ∀ x : P.ring,
        (x : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ).1 → x ∈ Q) →
      2 ≤ Q.height := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  intro P Q hQ h_step_270
  obtain ⟨f, aux_sym_706⟩ := aux_ne_zero_lem_176 hL
  exact le_of_ideal_alg_hom_lem_3 hB (by omega) (ideal_prod_eq_zero_lem (by omega) hL hF)
    (hF (g' + 1) le_rfl).2.1 (hF g' (by omega)).2.1 f aux_sym_706 P Q hQ h_step_270

theorem AuxNs3551.aux_le_lem_7945 (hB : AuxNs109.idealAlgHomDef_7) (hr : auxDef_358) (hf : auxDef_8410)
    {g : ℕ} (hg : 2 ≤ g) : ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∀ (P : AuxNs3551 g M)
      (Q : Ideal P.ring), Q.IsPrime →
        (∀ σ, auxDef_13019 σ → ∀ x : P.ring,
          (x : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ).1 → x ∈ Q) →
        2 ≤ Q.height := by
  obtain ⟨c, M₁, hM₁⟩ := aux_le_lem_2818 hr g
  choose N hN using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup N), fun M hM h_step_7816 h4 => ?_⟩
  refine AuxNs3551.ideal_alg_hom_le_lem_2 hB hg (hM₁ M (le_of_max_le_left h_step_7816) hM h4)
    fun g' hg' => hN g' M hM ?_ h4
  exact (Finset.le_sup (Finset.mem_range.mpr (by omega))).trans (le_of_max_le_right h_step_7816)

end aux_sym_5167.aux_sym_6953
