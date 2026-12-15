module
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceEqPart8
public import Proofs.PolynomialRings.AbelianHeightsWittSubspaceMem
public import Proofs.PolynomialRings.PolynomialRingsNs28InjStruct34
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart6
public import Proofs.MatrixLinear.CoreArithmeticNs3048MatrixLinearEqPart3
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

section Dimension

private theorem witt_subspace_le_lem_194 (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] : ringKrullDim A ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono (fun P : PrimeSpectrum A => (⟨P.asIdeal.under R, inferInstance⟩ : PrimeSpectrum R))
    fun _ _ hPQ => Ideal.IsIntegral.under_lt_under (R := R) hPQ

private theorem witt_subspace_le_of_inj_lem_2 (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsIntegral R A] (h : Function.Injective (algebraMap R A)) :
    ringKrullDim R ≤ ringKrullDim A := by
  refine iSup_le fun l => ?_
  obtain ⟨Q, -, hQ, hQl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := A) l.head.asIdeal ⊥
    (Ideal.comap_bot_le_of_injective _ h)
  have : Q.LiesOver l.head.asIdeal := ⟨hQl.symm⟩
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  rw [← hlen]
  exact Order.LTSeries.length_le_krullDim L

private theorem witt_subspace_le_lem_24 (k A : Type) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : Algebra.trdeg k A ≤ m) : ringKrullDim A ≤ m := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have hs : s ≤ m := by
    have hx := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
    have := hx.cardinalMk_le_trdeg.trans h
    simpa using this
  calc ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin s) k) := witt_subspace_le_lem_194 _ _
    _ = s := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ m := by exact_mod_cast hs

private theorem witt_subspace_le_lem_916 (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {m : ℕ} (h : (m : Cardinal) ≤ Algebra.trdeg k A) :
    (m : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨s, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := φ.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin s) k) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have matrix_linear_mem_lem_1702 := trdeg_add_eq (R := k) (S := MvPolynomial (Fin s) k) (A := A)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := A), add_zero, MvPolynomial.trdeg_of_isDomain] at matrix_linear_mem_lem_1702
  have hs : m ≤ s := by
    have := h.trans matrix_linear_mem_lem_1702.ge
    simpa using this
  calc (m : WithBot ℕ∞) ≤ s := by exact_mod_cast hs
    _ = ringKrullDim (MvPolynomial (Fin s) k) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    _ ≤ ringKrullDim A := witt_subspace_le_of_inj_lem_2  _ _ hinj

end Dimension

section Jacobian

variable {k L H ι : Type*} [Field k] [CommRing L] [CommRing H] [Algebra k L] [Algebra L H]
  [Algebra k H] [IsScalarTower k L H]

private theorem deriv_eq_of_mvpoly_poly_lem_214 [Fintype ι] (D : Derivation L H H) (x : ι → H) (p : MvPolynomial ι k) :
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

private theorem witt_subspace_prop_of_matrix_det_lem_20 [CharZero k] [IsDomain H] [Fintype ι] [DecidableEq ι]
    (x : ι → H) (d : ι → Derivation L H H) (diff_det_eq_of_matrix_lem_6 : (Matrix.of fun s t => d t (x s)).det ≠ 0) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff_injective_aeval]
  refine (RingHom.injective_iff_ker_eq_bot (aeval (R := k) x).toRingHom).mpr ?_
  by_contra coeff_ne_zero_of_val_lem
  have hstab : ∀ i, ∀ p ∈ RingHom.ker (aeval (R := k) x).toRingHom,
      pderiv i p ∈ RingHom.ker (aeval (R := k) x).toRingHom := by
    intro i p hp
    rw [RingHom.mem_ker] at hp ⊢
    change aeval x p = 0 at hp
    change aeval x (pderiv i p) = 0
    set J : Matrix ι ι H := Matrix.of fun s t => d t (x s) with matrix_eq_zero_lem_168
    set v : ι → H := fun s => aeval x (pderiv s p) with core_arithmetic_eq_lem_15176
    have h_step_hyp_5540 : Matrix.vecMul v J = 0 := by
      funext t
      have h := deriv_eq_of_mvpoly_poly_lem_214 (d t) x p
      rw [hp, map_zero] at h
      simp only [Matrix.vecMul, dotProduct, matrix_eq_zero_lem_168, Matrix.of_apply, Pi.zero_apply, core_arithmetic_eq_lem_15176]
      exact h.symm
    have h2 : J.det • v = 0 := by
      have h3 := congrArg (fun w => Matrix.vecMul w J.adjugate) h_step_hyp_5540
      simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul] at h3
      rwa [Matrix.vecMul_smul, Matrix.vecMul_one] at h3
    have h4 := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h4
    exact h4.resolve_left diff_det_eq_of_matrix_lem_6
  have h1 := (Ideal.eq_top_iff_one _).mp (CoreArithmeticNs3048.matrix_linear_eq_of_mvpoly_poly_lem_398 _ hstab coeff_ne_zero_of_val_lem)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

end Jacobian

section WittSubspaceWeightsNs4

variable {g : ℕ}

private theorem witt_subspace_eq_lem_2676 (d : ℕ) : WittSubspaceNs1122 d (0 : combinatoricsGraphDef_64 g) :=
  ⟨0, fun x => by simp⟩

private theorem witt_subspace_eq_lem_2460 : WittSubspaceNs1122 0 (1 : combinatoricsGraphDef_64 g) := by
  simpa using matrix_linear_eq_lem_11614 (g := g) 1

private theorem witt_subspace_prop_lem_634 {d : ℕ} {F : combinatoricsGraphDef_64 g} (hF : WittSubspaceNs1122 d F) (n : ℕ) :
    WittSubspaceNs1122 (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using witt_subspace_eq_lem_2460 (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem witt_subspace_prop_lem_298 {σ : Type*} {w : σ → ℕ} {v : σ → combinatoricsGraphDef_64 g}
    (core_arithmetic_eq_lem_15176 : ∀ s, WittSubspaceNs1122 (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    WittSubspaceNs1122 (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : WittSubspaceNs1122 (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using witt_subspace_eq_lem_2460 (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (witt_subspace_prop_lem_634 (core_arithmetic_eq_lem_15176 a) (u a)).mul ih
  have hc : WittSubspaceNs1122 0 (algebraMap ℚ (combinatoricsGraphDef_64 g) c) := by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (combinatoricsGraphDef_64 g)]
    exact matrix_linear_eq_lem_11614 _
  simpa using hc.mul h

private theorem witt_subspace_prop_of_mvpoly_poly_lem_226 {σ : Type*} {w : σ → ℕ} {v : σ → combinatoricsGraphDef_64 g}
    (core_arithmetic_eq_lem_15176 : ∀ s, WittSubspaceNs1122 (w s) (v s)) {p : MvPolynomial σ ℚ} {m : ℕ}
    (hp : p.IsWeightedHomogeneous w m) : WittSubspaceNs1122 m (aeval v p) := by
  classical
  rw [p.as_sum, map_sum]
  refine Finset.sum_induction _ (WittSubspaceNs1122 m) (fun _ _ h₁ h₂ => h₁.add h₂)
    (witt_subspace_eq_lem_2676 m) ?_
  intro u hu
  rw [← hp (mem_support_iff.mp hu)]
  exact witt_subspace_prop_lem_298 core_arithmetic_eq_lem_15176 u _

private theorem supp_sum_mem_of_mvpoly_poly_lem_4 {σ : Type*} (w : σ → ℕ) (p : MvPolynomial σ ℚ) :
    ∑ m ∈ p.support.image (Finsupp.weight w), weightedHomogeneousComponent w m p = p := by
  classical
  have hsub : (Function.support fun m => weightedHomogeneousComponent w m p) ⊆
      ((p.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro m hm
    by_contra hmt
    exact hm (weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hmt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdm⟩)))
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_26 {σ : Type*} {w : σ → ℕ}
    {v : σ → combinatoricsGraphDef_64 g} (core_arithmetic_eq_lem_15176 : ∀ s, WittSubspaceNs1122 (w s) (v s)) {p : MvPolynomial σ ℚ}
    (hp : aeval v p = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m p) = 0 := by
  classical
  set s := p.support.image (Finsupp.weight w)
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k p) = 0 := by
      rw [← map_sum, supp_sum_mem_of_mvpoly_poly_lem_4, hp]
    exact WittSubspaceNs1122.witt_subspace_eq_zero_of_sum_lem
      (fun k _ => witt_subspace_prop_of_mvpoly_poly_lem_226 core_arithmetic_eq_lem_15176 (weightedHomogeneousComponent_isWeightedHomogeneous k p))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m p fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end WittSubspaceWeightsNs4

section Degenerate

variable {g' M : ℕ}

private theorem witt_subspace_prop_lem_68 (s : CombinatoricsGraphStruct14 (g' + 1) M) (j : Fin (g' + 1))
    (o : Option (CoreArithmeticNs3768 (g' + 1) M)) :
    WittSubspaceNs1122 (combinatoricsGraphDef_74 (g' + 1) M o) (combinatoricsGraphDef_476 M j (combinatoricsGraphDef_632 s (X o))) := by
  cases o with
  | none =>
    simpa [combinatoricsGraphDef_632, combinatoricsGraphDef_476, combinatoricsGraphDef_74] using matrix_linear_eq_lem_11614 (g := g') (matrixLinearDef_1310 M)
  | some a =>
    have h1 : WittSubspaceNs1122 0 (algebraMap ℂ (combinatoricsGraphDef_64 g') (matrixLinearDef_1310 M) ^ (s.2 a : ℕ)) := by
      rw [← map_pow]
      exact matrix_linear_eq_lem_11614 _
    have h2 : WittSubspaceNs1122 1 (if ((s.1 a).1 j : ℕ) = 0 then matrixSumMatrixDef_10 M ((s.1 a).erase j) else 0) := by
      split_ifs
      · exact matrix_linear_eq_lem_3666 M _
      · exact witt_subspace_eq_lem_2676 1
    simpa [combinatoricsGraphDef_632, combinatoricsGraphDef_476, combinatoricsGraphDef_74] using h1.mul h2

private theorem witt_subspace_eq_zero_lem_264 (s : CombinatoricsGraphStruct14 (g' + 1) M) (j : Fin (g' + 1))
    {r : MvpolyPolyStruct350 (g' + 1) M} (hr : combinatoricsGraphDef_476 M j (combinatoricsGraphDef_632 s r) = 0) (m : ℕ) :
    combinatoricsGraphDef_476 M j (combinatoricsGraphDef_632 s (weightedHomogeneousComponent (combinatoricsGraphDef_74 (g' + 1) M) m r)) = 0 := by
  have hφ := MvPolynomial.aeval_unique ((combinatoricsGraphDef_476 M j).comp (combinatoricsGraphDef_632 s))
  have hr' : ((combinatoricsGraphDef_476 M j).comp (combinatoricsGraphDef_632 s)) r = 0 := hr
  rw [hφ] at hr'
  have := witt_subspace_eq_zero_of_mvpoly_poly_lem_26
    (fun o => witt_subspace_prop_lem_68 s j o) hr' m
  change ((combinatoricsGraphDef_476 M j).comp (combinatoricsGraphDef_632 s)) _ = 0
  rw [hφ]
  exact this

private theorem witt_subspace_eq_zero_lem_170 (j : Fin (g' + 1)) :
    combinatoricsGraphDef_476 M j = (combinatoricsGraphDef_506 g' M).comp (aeval fun o : Option (CoreArithmeticNs3768 (g' + 1) M) =>
      o.elim (X none) fun a => if (a.1 j : ℕ) = 0 then X (some (a.erase j)) else 0) := by
  refine MvPolynomial.algHom_ext fun o => ?_
  cases o with
  | none => simp [combinatoricsGraphDef_476, combinatoricsGraphDef_506]
  | some a =>
    by_cases h : (a.1 j : ℕ) = 0 <;> simp [combinatoricsGraphDef_476, combinatoricsGraphDef_506, h]

private theorem witt_subspace_mem_lem_94 (j : Fin (g' + 1)) (r : MvpolyPolyStruct350 (g' + 1) M) :
    combinatoricsGraphDef_476 M j r ∈ IsAbsMemPred30 g' M := by
  rw [witt_subspace_eq_zero_lem_170]
  exact mvpoly_poly_abs_mem_lem_4 M _

end Degenerate

private theorem card_eq_lem_304 (g : ℕ) : Fintype.card (matrixDef_580 g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem card_eq_lem_294 (g' : ℕ) :
    Fintype.card (matrixDef_596 (g' + 1)) = Fintype.card (matrixDef_596 g') + (g' + 1) := by
  simp only [Fintype.card_option, card_eq_lem_304]
  have h : (g' + 1) * (g' + 1 + 1) = g' * (g' + 1) + (g' + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ two_pos]
  ring

private theorem matrix_linear_ne_zero_lem_142 {g M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M) :
    ∃ f : Frame g M, combinatoricsGraphDef_520 M f ≠ 0 := by
  obtain ⟨K, -, matrix_eq_zero_lem_168⟩ := matrix_exp_norm_le_lem_8 g hL.core_arithmetic_lt_lem_192
  obtain ⟨C, hC, h_abs_le_hyp_124⟩ := matrix_eq_zero_lem_168 M hL.nat_deg_exists_lem_2 hL.core_arithmetic_eq_lem_1726
  obtain ⟨t, ht⟩ := abs_eq_lem_376 (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.core_arithmetic_prop_lem_2412 le_rfl (IsMatrixSumLePred2 t) ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (h_abs_le_hyp_124 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, matrixDetMatrixDef_8 M (Γ.act (IsMatrixSumLePred2 t)) f ≠ 0 := by
    by_contra! h0
    have h_deriv_hyp_28 : matrixDetMatrixDef_8 M (Γ.act (IsMatrixSumLePred2 t)) = 0 := funext h0
    rw [h_deriv_hyp_28, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := combinatorics_graph_eq_of_matrix_lem_146 hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h := combinatorics_graph_eq_lem_4014 M f x
  rw [h0, hx, hx1, one_pow, one_mul] at h
  exact h.symm

private theorem witt_subspace_eq_lem_3348 {g M : ℕ} (f : Frame g M) (hf : combinatoricsGraphDef_520 M f ≠ 0) :
    AlgebraicIndependent ℚ fun t => matrixSumMatrixDef_10 M (f t) := by
  classical
  refine witt_subspace_prop_of_matrix_det_lem_20 (L := ℂ) _
    (fun t => PolynomialRingsNs260.MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1)) fun h0 => hf ?_
  have h1 : PolynomialRingsNs260.MatrixLinearNs2920.matrixDetDerivDef (fun t => matrixSumMatrixDef_10 M (f t)) = 0 := by
    rw [PolynomialRingsNs260.MatrixLinearNs2920.matrixDetDerivDef]
    convert h0
  simp [combinatoricsGraphDef_520, cardDef_72, h1]

private theorem witt_subspace_prop_of_weighted_homog_ideal_lem (hB : PolynomialRingsNs28.IsIdealPrimeInjNePred) {g' M : ℕ} (hg' : 1 ≤ g')
    (h_integral_hyp_2 : ∀ r : CombinatoricsGraphStruct14 (g' + 1) M → Fin (g' + 1) → MvpolyPolyStruct350 (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (combinatoricsGraphDef_74 (g' + 1) M) d) →
        (∀ s j, combinatoricsGraphDef_476 M j (combinatoricsGraphDef_632 s (r s j)) = 0) →
        (⟨combinatoricsGraphDef_506 (g' + 1) M (∏ s, ∏ j, r s j), mvpoly_poly_abs_mem_lem_4 M _⟩ : IsAbsMemPred30 (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : CoreArithmeticNs3768 (g' + 1) 2 → CoreArithmeticNs3768 (g' + 1) M //
            IsCombinatoricsGraphEqPred32 σ} => IsProdIffPred4 M σ.1)).radical)
    (matrix_linear_mem_lem_1702 : IsCardLePred74 (g' + 1) M) (h_step_hyp_2966 : IsCardLePred74 g' M)
    (f : Frame (g' + 1) M) (hf : combinatoricsGraphDef_520 M f ≠ 0) (P : PolynomialRingsNs1208 (g' + 1) M)
    (Q : Ideal P.ring) (hQ : Q.IsPrime)
    (h_step_hyp_342 : ∀ σ, IsCombinatoricsGraphEqPred32 σ → ∀ x : P.ring,
      (x : WittSubspaceStruct322 (g' + 1)) = algebraMap (combinatoricsGraphDef_64 (g' + 1)) (WittSubspaceStruct322 (g' + 1)) (IsProdIffPred4 M σ).1 →
        x ∈ Q) :
    2 ≤ Q.height := by
  classical
  set ι := IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 (g' + 1)) (WittSubspaceStruct322 (g' + 1)) with hι
  have absDef_164 : ∀ F ∈ IsAbsMemPred30 (g' + 1) M, ι F ∈ P.ring := fun F hF =>
    P.prop_fld_858 (Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩)
  let Θ : MvpolyPolyStruct350 (g' + 1) M →ₐ[ℚ] P.ring :=
    (ι.comp (combinatoricsGraphDef_506 (g' + 1) M)).codRestrict P.ring fun r => absDef_164 _ (mvpoly_poly_abs_mem_lem_4 M r)
  let S : Subalgebra ℚ P.ring := Θ.range
  let ArtinGaloisStruct514 : MvpolyPolyStruct350 (g' + 1) M →ₐ[ℚ] S := Θ.rangeRestrict
  have h_step_hyp_55768 : Function.Surjective ArtinGaloisStruct514 := Θ.rangeRestrict_surjective
  have h_step_hyp_16134 : ∀ a : CoreArithmeticNs3768 (g' + 1) M, wittSubspaceDef_198 M a ∈ P.ring := fun a =>
    Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
  let θ' : CoreArithmeticNs3768 (g' + 1) M → P.ring := fun a => ⟨wittSubspaceDef_198 M a, h_step_hyp_16134 a⟩
  have h_mem_hyp_2630 : ∀ a, θ' a ∈ S := fun a =>
    ⟨X (some a), Subtype.ext (by simp [Θ, θ', combinatoricsGraphDef_506, wittSubspaceDef_198, ι])⟩
  have : Algebra.FiniteType ℚ P.ring := Algebra.FiniteType.adjoin_of_finite (Set.finite_range P.wittSubspaceDef_824)
  have : Algebra.FiniteType ℚ S := Algebra.FiniteType.of_surjective ArtinGaloisStruct514 h_step_hyp_55768
  have h_step_hyp_59240 : ∀ p : MvPolynomial (CoreArithmeticNs3768 (g' + 1) M) ℤ,
      eval₂Hom (Int.castRingHom P.ring) θ' p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p a hp => simpa using mul_mem hp (h_mem_hyp_2630 a)
  let φ : MvPolynomial (CoreArithmeticNs3768 (g' + 1) M) ℤ →+* S :=
    (eval₂Hom (Int.castRingHom P.ring) θ').codRestrict S h_step_hyp_59240
  have hφ : P.ring.val.toRingHom.comp ((algebraMap S P.ring).comp φ) =
      eval₂Hom (Int.castRingHom (WittSubspaceStruct322 (g' + 1))) (wittSubspaceDef_198 M) :=
    MvPolynomial.ringHom_ext (fun n => by simp [φ]) (fun a => by simp [φ, θ'])
  have : Algebra.IsIntegral S P.ring := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y, hy⟩ := x
    change y ∈ Algebra.adjoin ℚ (Set.range P.wittSubspaceDef_824) at hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      cases i with
      | inl a => exact isIntegral_algebraMap (x := (⟨θ' a, h_mem_hyp_2630 a⟩ : S))
      | inr e =>
        obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ := P.integral e
        refine ⟨q.map φ, hq.map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        apply Subtype.val_injective
        have h := Polynomial.hom_eval₂ q ((algebraMap S P.ring).comp φ) P.ring.val.toRingHom
          ⟨P.wittSubspaceDef_824 (Sum.inr e), Algebra.subset_adjoin ⟨Sum.inr e, rfl⟩⟩
        rw [hφ] at h
        exact h.trans polynomial_rings_eq_lem_1442
    | algebraMap q => exact isIntegral_algebraMap (x := algebraMap ℚ S q)
    | add a b ha hb iha ihb => exact iha.add ihb
    | mul a b ha hb iha ihb => exact iha.mul ihb
  have hind : AlgebraicIndependent ℚ fun t => ArtinGaloisStruct514 (X (some (f t))) := by
    have h := (witt_subspace_eq_lem_3348 f hf).map' (f := ι) (IsFractionRing.injective _ _)
    refine AlgebraicIndependent.of_comp (P.ring.val.comp S.val) ?_
    convert h using 1
    funext t
    change ι (combinatoricsGraphDef_506 (g' + 1) M (X (some (f t)))) = ι (matrixSumMatrixDef_10 M (f t))
    simp [combinatoricsGraphDef_506]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (Fintype.card (matrixDef_596 (g' + 1)) : WithBot ℕ∞) ≤ ringKrullDim S := by
    refine witt_subspace_le_lem_916 ℚ S ?_
    simpa using hind.cardinalMk_le_trdeg
  have mvpoly_poly_ideal_exists_lem_42 : ringKrullDim S ≤ Fintype.card (matrixDef_596 (g' + 1)) :=
    witt_subspace_le_lem_24 ℚ S
      ((trdeg_le_of_injective S.val Subtype.val_injective).trans (P.card_le_lem_30 matrix_linear_mem_lem_1702))
  have := hQ
  have key : ∃ (s : CombinatoricsGraphStruct14 (g' + 1) M) (j : Fin (g' + 1)),
      ∀ r, combinatoricsGraphDef_476 M j (combinatoricsGraphDef_632 s r) = 0 → Θ r ∈ Q := by
    by_contra hcon
    push Not at hcon
    have hhom : ∀ s j, ∃ r : MvpolyPolyStruct350 (g' + 1) M, (∃ d, r.IsWeightedHomogeneous (combinatoricsGraphDef_74 (g' + 1) M) d) ∧
        combinatoricsGraphDef_476 M j (combinatoricsGraphDef_632 s r) = 0 ∧ Θ r ∉ Q := by
      intro s j
      obtain ⟨r, hr0, h_ne_zero_hyp_1326⟩ := hcon s j
      by_contra! core_arithmetic_eq_lem_7230
      apply h_ne_zero_hyp_1326
      rw [← supp_sum_mem_of_mvpoly_poly_lem_4 (combinatoricsGraphDef_74 (g' + 1) M) r, map_sum]
      exact Ideal.sum_mem _ fun m _ =>
        core_arithmetic_eq_lem_7230 _ ⟨m, weightedHomogeneousComponent_isWeightedHomogeneous m r⟩
          (witt_subspace_eq_zero_lem_264 s j hr0 m)
    choose r h_mvpoly_poly_hyp_12 hr0 h_ne_zero_hyp_1326 using hhom
    obtain ⟨n, hn⟩ := h_integral_hyp_2 r h_mvpoly_poly_hyp_12 hr0
    let ψ : IsAbsMemPred30 (g' + 1) M →ₐ[ℚ] P.ring :=
      (ι.comp (IsAbsMemPred30 (g' + 1) M).val).codRestrict P.ring fun F => absDef_164 _ F.2
    have h_mem_hyp_2074 : Ideal.span (Set.range fun σ : {σ : CoreArithmeticNs3768 (g' + 1) 2 → CoreArithmeticNs3768 (g' + 1) M //
        IsCombinatoricsGraphEqPred32 σ} => IsProdIffPred4 M σ.1) ≤ Q.comap ψ := by
      rw [Ideal.span_le]
      rintro _ ⟨σ, rfl⟩
      exact h_step_hyp_342 σ.1 σ.2 _ rfl
    have deriv_coeff_nat_deg_le_lem_6 := h_mem_hyp_2074 hn
    rw [Ideal.mem_comap, map_pow] at deriv_coeff_nat_deg_le_lem_6
    have mvpoly_poly_tot_deg_le_lem_206 := hQ.mem_of_pow_mem n deriv_coeff_nat_deg_le_lem_6
    have heq : ψ ⟨combinatoricsGraphDef_506 (g' + 1) M (∏ s, ∏ j, r s j), mvpoly_poly_abs_mem_lem_4 M _⟩ =
        ∏ s, ∏ j, Θ (r s j) := by
      change Θ (∏ s, ∏ j, r s j) = _
      simp only [map_prod]
    rw [heq] at mvpoly_poly_tot_deg_le_lem_206
    obtain ⟨s, -, hs⟩ := Ideal.IsPrime.prod_mem_iff.mp mvpoly_poly_tot_deg_le_lem_206
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hs
    exact h_ne_zero_hyp_1326 s j hj
  obtain ⟨s, j, hsj⟩ := key
  let Ψ := (combinatoricsGraphDef_476 M j).comp (combinatoricsGraphDef_632 s)
  let I : Ideal S := (RingHom.ker Ψ).map ArtinGaloisStruct514
  have hIQ : I.map (algebraMap S P.ring) ≤ Q := by
    change ((RingHom.ker Ψ).map ArtinGaloisStruct514).map (algebraMap S P.ring) ≤ Q
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro r hr
    exact hsj r hr
  have hquot : ringKrullDim (S ⧸ I) ≤ ringKrullDim (MvpolyPolyStruct350 (g' + 1) M ⧸ RingHom.ker Ψ) :=
    ringKrullDim_le_of_surjective
      (Ideal.Quotient.lift (RingHom.ker Ψ) ((Ideal.Quotient.mk I).comp ArtinGaloisStruct514.toRingHom)
        fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr))
      (Ideal.Quotient.lift_surjective_of_surjective (I := RingHom.ker Ψ) _
        (Ideal.Quotient.mk_surjective.comp h_step_hyp_55768))
  have h_step_hyp_21780 : ∀ q : MvpolyPolyStruct350 (g' + 1) M ⧸ RingHom.ker Ψ, Ideal.kerLiftAlg Ψ q ∈ IsAbsMemPred30 g' M := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact witt_subspace_mem_lem_94 j _
  let h_step_hyp_19362 := (Ideal.kerLiftAlg Ψ).codRestrict (IsAbsMemPred30 g' M) h_step_hyp_21780
  have h_le_hyp_12496 : Function.Injective h_step_hyp_19362 := fun a b h =>
    Ideal.kerLiftAlg_injective Ψ (congrArg Subtype.val h)
  have : Nontrivial (MvpolyPolyStruct350 (g' + 1) M ⧸ RingHom.ker Ψ) := RingHom.domain_nontrivial h_step_hyp_19362.toRingHom
  have h_step_hyp_62272 : ringKrullDim (MvpolyPolyStruct350 (g' + 1) M ⧸ RingHom.ker Ψ) ≤ Fintype.card (matrixDef_596 g') :=
    witt_subspace_le_lem_24 ℚ _ ((trdeg_le_of_injective h_step_hyp_19362 h_le_hyp_12496).trans h_step_hyp_2966)
  have hcard := card_eq_lem_294 g'
  have hdim : ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S := by
    calc ringKrullDim (S ⧸ I) + 2 ≤ (Fintype.card (matrixDef_596 g') : WithBot ℕ∞) + 2 := by
          gcongr
          exact hquot.trans h_step_hyp_62272
      _ ≤ Fintype.card (matrixDef_596 (g' + 1)) := by
          rw [hcard]
          norm_cast
          omega
      _ ≤ ringKrullDim S := polynomial_rings_le_of_mvpoly_poly_lem_152
  have hI : I ≠ ⊥ := by
    intro hI0
    have h1 : ringKrullDim (S ⧸ I) = ringKrullDim S := by
      rw [hI0]
      exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S)
    have h2 : ringKrullDim S = Fintype.card (matrixDef_596 (g' + 1)) := le_antisymm mvpoly_poly_ideal_exists_lem_42 polynomial_rings_le_of_mvpoly_poly_lem_152
    rw [h1, h2] at hdim
    norm_cast at hdim
    omega
  exact hB ℚ S P.ring I Subtype.val_injective hI hdim Q hQ hIQ

theorem PolynomialRingsNs1208.ideal_prime_le_lem_2 (hB : PolynomialRingsNs28.IsIdealPrimeInjNePred) {g M : ℕ} {c : ℝ}
    (hg : 2 ≤ g) (hL : CoreArithmeticNs422 g c M) (hF : ∀ g' ≤ g, IsMatrixLinearEqPred200 g' M) :
    ∀ (P : PolynomialRingsNs1208 g M) (Q : Ideal P.ring), Q.IsPrime →
      (∀ σ, IsCombinatoricsGraphEqPred32 σ → ∀ x : P.ring,
        (x : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ).1 → x ∈ Q) →
      2 ≤ Q.height := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  intro P Q hQ h_step_hyp_342
  obtain ⟨f, core_arithmetic_eq_zero_lem_46⟩ := matrix_linear_ne_zero_lem_142 hL
  exact witt_subspace_prop_of_weighted_homog_ideal_lem hB (by omega) (weighted_homog_ideal_prod_exists_lem (by omega) hL hF)
    (hF (g' + 1) le_rfl).2.1 (hF g' (by omega)).2.1 f core_arithmetic_eq_zero_lem_46 P Q hQ h_step_hyp_342

theorem PolynomialRingsNs1208.ideal_prime_le_lem_16 (hB : PolynomialRingsNs28.IsIdealPrimeInjNePred) (hr : IsMatrixLinearExistsPred10) (hf : IsMatrixLinearExistsPred362)
    {g : ℕ} (hg : 2 ≤ g) : ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → ∀ (P : PolynomialRingsNs1208 g M)
      (Q : Ideal P.ring), Q.IsPrime →
        (∀ σ, IsCombinatoricsGraphEqPred32 σ → ∀ x : P.ring,
          (x : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ).1 → x ∈ Q) →
        2 ≤ Q.height := by
  obtain ⟨c, M₁, hM₁⟩ := core_arithmetic_le_lem_1884 hr g
  choose N hN using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup N), fun M hM h_step_hyp_8892 h4 => ?_⟩
  refine PolynomialRingsNs1208.ideal_prime_le_lem_2 hB hg (hM₁ M (le_of_max_le_left h_step_hyp_8892) hM h4)
    fun g' hg' => hN g' M hM ?_ h4
  exact (Finset.le_sup (Finset.mem_range.mpr (by omega))).trans (le_of_max_le_right h_step_hyp_8892)

end Arithmetic2.AbelianHeights
