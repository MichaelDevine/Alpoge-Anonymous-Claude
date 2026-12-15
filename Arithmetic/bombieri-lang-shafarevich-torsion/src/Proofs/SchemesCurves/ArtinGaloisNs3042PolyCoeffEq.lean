import Proofs.ArtinGalois.ArtinGaloisNs3042ArtinGaloisNs1476
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs ENNReal
noncomputable section
variable {S : WittSubspaceNs1120 ArtinGaloisStruct462} {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω]

theorem poly_coeff_eq_of_mvpoly_lem_6 {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω)
    (P : MvPolynomial ι k) (n : ℕ) :
    (aeval (fun i => Polynomial.C (w i) * Polynomial.X) P).coeff n = aeval w (homogeneousComponent n P) := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [homogeneousComponent_apply, map_sum, map_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [aeval_monomial, aeval_monomial]
  have hp : (d.prod fun i e => (Polynomial.C (w i) * Polynomial.X) ^ e) =
      Polynomial.C (d.prod fun i e => w i ^ e) * Polynomial.X ^ d.degree := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← Polynomial.C_pow, map_prod,
      Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hp, Polynomial.algebraMap_apply, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  by_cases h : d.degree = n
  · subst h; simp
  · simp [h, Ne.symm h]

theorem schemes_curves_eq_lem_86 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : Ω)
    (hx : Transcendental K x) : Algebra.trdeg K K⟮x⟯ = 1 := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have h1 := trdeg_add_eq K (Algebra.adjoin K {x}) (A := K⟮x⟯)
  rw [(trdeg_eq_zero_iff (R := Algebra.adjoin K {x}) (A := K⟮x⟯)).mpr inferInstance, add_zero] at h1
  rw [← h1]
  have e : Polynomial K ≃ₐ[K] Algebra.adjoin K {x} :=
    (AlgEquiv.ofInjective (Polynomial.aeval x) (transcendental_iff_injective.mp hx)).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval K x).symm)
  rw [← e.trdeg_eq, Polynomial.trdeg_of_isDomain]


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem schemes_curves_prop_lem_1260 {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω) (hw : Hom (polyIdealPrimeDef k w))
    (j : ι) (hj : w j ≠ 0) : Transcendental (IntermediateField.adjoin k (linear_recurrence_le_lem w)) (w j) := by
  classical
  rw [IntermediateField.transcendental_adjoin_iff]
  have h_iff_hyp_24 : ∀ P : MvPolynomial ι k, aeval w P ∈ Algebra.adjoin k (Set.range w) := by
    intro P; rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  let f : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (Set.range w) := (aeval w).codRestrict _ h_iff_hyp_24
  have matrix_eq_lem_1888 : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨P, rfl⟩ := hx
    exact ⟨P, rfl⟩
  let ψ : MvPolynomial ι k →ₐ[k] Polynomial Ω := aeval (fun i => Polynomial.C (w i) * Polynomial.X)
  have hψ : ∀ P, ψ P = aeval (fun i => Polynomial.C (w i) * Polynomial.X) P := fun _ => rfl
  have det_exists_lem_30 : RingHom.ker f.toRingHom ≤ RingHom.ker ψ.toRingHom := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have h0 : aeval w P = 0 := congrArg Subtype.val hP
    show ψ P = 0
    ext n
    rw [hψ, poly_coeff_eq_of_mvpoly_lem_6, Polynomial.coeff_zero]
    exact RingHom.mem_ker.mp (hw P (RingHom.mem_ker.mpr h0) n)
  let g : Algebra.adjoin k (Set.range w) →+* Polynomial Ω := (f.toRingHom.liftOfSurjective matrix_eq_lem_1888) ⟨ψ.toRingHom, det_exists_lem_30⟩
  have hg : ∀ P, g (f P) = ψ P := fun P => f.toRingHom.liftOfSurjective_comp_apply matrix_eq_lem_1888 ⟨ψ.toRingHom, det_exists_lem_30⟩ P
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : MvPolynomial ι k, Polynomial.eval 1 (ψ P) = aeval w P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [ψ, Polynomial.algebraMap_apply]
    | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
    | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp, map_mul]; simp [ψ]
  have hginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨P, rfl⟩ := matrix_eq_lem_1888 x
    rw [hg] at hx
    apply Subtype.ext
    show aeval w P = 0
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, hx, Polynomial.eval_zero]
  let G : Algebra.adjoin k (Set.range w) →+* FractionRing (Polynomial Ω) :=
    (algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω))).comp g
  have h_inj_hyp_232 : Function.Injective G := (IsFractionRing.injective (Polynomial Ω) _).comp hginj
  let σ : IntermediateField.adjoin k (Set.range w) →+* FractionRing (Polynomial Ω) :=
    IsFractionRing.lift (A := Algebra.adjoin k (Set.range w)) h_inj_hyp_232
  have hσ : ∀ a, σ (algebraMap (Algebra.adjoin k (Set.range w)) (IntermediateField.adjoin k (Set.range w)) a) = G a :=
    fun a => IsFractionRing.lift_algebraMap h_inj_hyp_232 a
  let h_step_hyp_31834 : Ω →+* FractionRing (Polynomial Ω) := (algebraMap (Polynomial Ω) _).comp Polynomial.C
  have h_step_hyp_59584 : ∀ P (h : aeval w P ∈ IntermediateField.adjoin k (Set.range w)),
      σ ⟨aeval w P, h⟩ = algebraMap (Polynomial Ω) _ (ψ P) := by
    intro P h
    have : (⟨aeval w P, h⟩ : IntermediateField.adjoin k (Set.range w)) =
        algebraMap (Algebra.adjoin k (Set.range w)) (IntermediateField.adjoin k (Set.range w)) (f P) := rfl
    rw [this, hσ]
    show algebraMap _ _ (g (f P)) = _
    rw [hg]
  have hL : ∀ x ∈ Algebra.adjoin k (linear_recurrence_le_lem w), x ∈ IntermediateField.adjoin k (Set.range w) := by
    intro x hx
    refine (Algebra.adjoin_le (S := (IntermediateField.adjoin k (Set.range w)).toSubalgebra) ?_) hx
    rintro _ ⟨a, b, rfl⟩
    show _ ∈ IntermediateField.adjoin k (Set.range w)
    exact div_mem (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin k _ ⟨b, rfl⟩)
  have h_step_hyp_43952 : ∀ i (h : w i ∈ IntermediateField.adjoin k (Set.range w)),
      σ ⟨w i, h⟩ = algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω)) (Polynomial.C (w i) * Polynomial.X) := by
    intro i h
    have h' : aeval w (MvPolynomial.X i : MvPolynomial ι k) ∈ IntermediateField.adjoin k (Set.range w) := by rw [aeval_X]; exact h
    have := h_step_hyp_59584 (MvPolynomial.X i : MvPolynomial ι k) h'
    simp only [aeval_X, hψ] at this
    exact this
  have hX : algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω)) Polynomial.X ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω)))]
    exact fun h => Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial Ω) _ h)
  have h_eq_hyp_322 : ∀ r (hr : r ∈ Algebra.adjoin k (linear_recurrence_le_lem w)), σ ⟨r, hL r hr⟩ = h_step_hyp_31834 r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      have ha : w a ∈ IntermediateField.adjoin k (Set.range w) := IntermediateField.subset_adjoin k _ ⟨a, rfl⟩
      have hb : w b ∈ IntermediateField.adjoin k (Set.range w) := IntermediateField.subset_adjoin k _ ⟨b, rfl⟩
      have : (⟨w a / w b, hL _ (Algebra.subset_adjoin ⟨a, b, rfl⟩)⟩ : IntermediateField.adjoin k (Set.range w)) =
          ⟨w a, ha⟩ / ⟨w b, hb⟩ := rfl
      rw [this, map_div₀, h_step_hyp_43952, h_step_hyp_43952]
      by_cases h0 : w b = 0
      · simp [h0, h_step_hyp_31834]
      · rw [map_mul, map_mul, mul_div_mul_right _ _ hX, map_div₀]
        rfl
    | algebraMap c =>
      have h' : aeval w (MvPolynomial.C c) ∈ IntermediateField.adjoin k (Set.range w) := by
        rw [aeval_C]; exact hL _ (Subalgebra.algebraMap_mem _ c)
      have := h_step_hyp_59584 (MvPolynomial.C c) h'
      simp only [aeval_C, hψ, Polynomial.algebraMap_apply] at this
      exact this
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hL _ (add_mem hx hy)⟩ : IntermediateField.adjoin k (Set.range w)) = ⟨x, hL x hx⟩ + ⟨y, hL y hy⟩ := rfl
      rw [this, map_add, ihx, ihy, map_add]
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, hL _ (mul_mem hx hy)⟩ : IntermediateField.adjoin k (Set.range w)) = ⟨x, hL x hx⟩ * ⟨y, hL y hy⟩ := rfl
      rw [this, map_mul, ihx, ihy, map_mul]
  rintro ⟨p, hp0, hp⟩
  let h_step_hyp_53702 : Algebra.adjoin k (linear_recurrence_le_lem w) →+* IntermediateField.adjoin k (Set.range w) :=
    { toFun := fun r => ⟨r.1, hL r.1 r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have h_mem_hyp_3298 : w j ∈ IntermediateField.adjoin k (Set.range w) := IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
  have h1 : p.eval₂ h_step_hyp_53702 ⟨w j, h_mem_hyp_3298⟩ = 0 := by
    apply Subtype.ext
    have e1 := Polynomial.hom_eval₂ p h_step_hyp_53702 (algebraMap (IntermediateField.adjoin k (Set.range w)) Ω) ⟨w j, h_mem_hyp_3298⟩
    rw [Polynomial.aeval_def] at hp
    exact e1.trans hp
  have h2 : p.eval₂ (σ.comp h_step_hyp_53702) (σ ⟨w j, h_mem_hyp_3298⟩) = 0 := by rw [← Polynomial.hom_eval₂, h1, map_zero]
  have h3 : σ.comp h_step_hyp_53702 = h_step_hyp_31834.comp (algebraMap (Algebra.adjoin k (linear_recurrence_le_lem w)) Ω) := RingHom.ext (fun r => h_eq_hyp_322 r.1 r.2)
  rw [h3, h_step_hyp_43952 j h_mem_hyp_3298] at h2
  have h4 : algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω))
      (p.eval₂ (Polynomial.C.comp (algebraMap (Algebra.adjoin k (linear_recurrence_le_lem w)) Ω)) (Polynomial.C (w j) * Polynomial.X)) = 0 := by
    rw [Polynomial.hom_eval₂]; exact h2
  have h5 : (p.map (algebraMap (Algebra.adjoin k (linear_recurrence_le_lem w)) Ω)).comp (Polynomial.C (w j) * Polynomial.X) = 0 := by
    have := IsFractionRing.injective (Polynomial Ω) (FractionRing (Polynomial Ω)) (h4.trans (map_zero _).symm)
    rw [Polynomial.comp, Polynomial.eval₂_map]; exact this
  have core_arithmetic_eq_lem_23628 : p.map (algebraMap (Algebra.adjoin k (linear_recurrence_le_lem w)) Ω) = 0 := by
    have := congrArg (fun q => q.comp (Polynomial.C (w j)⁻¹ * Polynomial.X)) h5
    simp only [Polynomial.comp_assoc, Polynomial.zero_comp] at this
    have IsConvexMeasureExistsPred82 : (Polynomial.C (w j) * Polynomial.X).comp (Polynomial.C (w j)⁻¹ * Polynomial.X) = Polynomial.X := by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul,
        mul_inv_cancel₀ hj, Polynomial.C_1, one_mul]
    rwa [IsConvexMeasureExistsPred82, Polynomial.comp_X] at this
  exact hp0 (Polynomial.map_injective _ Subtype.val_injective (core_arithmetic_eq_lem_23628.trans (Polynomial.map_zero _).symm))

theorem schemes_curves_eq_lem_1086 {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω) (hw : Hom (polyIdealPrimeDef k w))
    (j : ι) (hj : w j ≠ 0) : Algebra.trdeg k (IntermediateField.adjoin k (Set.range w)) =
      Algebra.trdeg k (IntermediateField.adjoin k (linear_recurrence_le_lem w)) + 1 := by
  classical
  set K := IntermediateField.adjoin k (linear_recurrence_le_lem w) with hK
  set L := IntermediateField.adjoin k (Set.range w) with hL
  have hKL : K ≤ L := by
    rw [hK, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, b, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin k _ ⟨b, rfl⟩)
  let L' : IntermediateField K Ω := IntermediateField.adjoin K {w j}
  have h1 : ∀ y, y ∈ L' → y ∈ L := by
    have : L' ≤ IntermediateField.extendScalars hKL := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, IntermediateField.mem_extendScalars]
      exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
    intro y hy
    exact (IntermediateField.mem_extendScalars hKL).mp (this hy)
  have h2 : ∀ y, y ∈ L → y ∈ L' := by
    have : L ≤ L'.restrictScalars k := by
      rw [hL, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, ← div_mul_cancel₀ (w i) hj]
      have hr : w i / w j ∈ K := IntermediateField.subset_adjoin k _ ⟨i, j, rfl⟩
      exact mul_mem (IntermediateField.algebraMap_mem L' (⟨w i / w j, hr⟩ : K))
        (IntermediateField.mem_adjoin_simple_self K (w j))
    intro y hy
    exact (IntermediateField.mem_restrictScalars k).mp (this hy)
  let e : L' ≃ₐ[k] L :=
    { toFun := fun y => ⟨y.1, h1 _ y.2⟩
      invFun := fun y => ⟨y.1, h2 _ y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have : FaithfulSMul K L' := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have : FaithfulSMul k K := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  rw [← e.trdeg_eq, ← trdeg_add_eq k K (A := L'), schemes_curves_eq_lem_86 (w j) (schemes_curves_prop_lem_1260 w hw j hj)]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem schemes_curves_prop_lem_1000 {k Ω ι β : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω) (s : β → Ω)
    (hw : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range w)) Ω)
    (hc : ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (w i)) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range s)) Ω ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range s)) Ω := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range w)) Ω :=
    Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin k (Set.range w)) _
  have h2 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range s)) Ω := by
    refine ⟨fun x => IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range w) ?_ (h1.isAlgebraic x)⟩
    rintro y ⟨⟨i, rfl⟩, -⟩
    exact (hc i).isAlgebraic
  exact ⟨h2, Algebra.IsAlgebraic.extendScalars (R := Algebra.adjoin k (Set.range s))
    (FaithfulSMul.algebraMap_injective _ _)⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem schemes_curves_eq_lem_830 {k Ω β : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [DecidableEq β]
    (s : β → Ω) (hs : AlgebraicIndependent k s)
    [Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range s)) Ω] :
    ∃ D : β → Derivation k Ω Ω, ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range s)) Ω :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have h1 : Algebra.FormallyEtale (Algebra.adjoin k (Set.range s)) (IntermediateField.adjoin k (Set.range s)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  have h2 : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range s)) Ω :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have h3 : Algebra.FormallyEtale (Algebra.adjoin k (Set.range s)) Ω :=
    Algebra.FormallyEtale.comp _ (IntermediateField.adjoin k (Set.range s)) _
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Algebra.adjoin k (Set.range s)) Ω
  let d : β → Derivation k (Algebra.adjoin k (Set.range s)) Ω := fun a =>
    { toFun := fun x => aeval s (pderiv a (hs.repr x))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by
        change aeval s (pderiv a (hs.repr (x * y))) =
          x • aeval s (pderiv a (hs.repr y)) + y • aeval s (pderiv a (hs.repr x))
        rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          hs.aeval_repr, hs.aeval_repr, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul] }
  refine ⟨fun a => ((d a).liftKaehlerDifferential.liftBaseChange Ω ∘ₗ e.symm.toLinearMap).compDer
    (KaehlerDifferential.D k Ω), fun a b => ?_⟩
  have hm : s b ∈ Algebra.adjoin k (Set.range s) := Algebra.subset_adjoin (Set.mem_range_self b)
  have hb : s b = algebraMap (Algebra.adjoin k (Set.range s)) Ω ⟨s b, hm⟩ := rfl
  have hr : hs.repr ⟨s b, hm⟩ = X b := by
    apply hs.aevalEquiv.symm_apply_eq.mpr
    apply Subtype.ext
    change s b = algebraMap (Algebra.adjoin k (Set.range s)) Ω (hs.aevalEquiv (X b))
    rw [hs.algebraMap_aevalEquiv, aeval_X]
  change ((d a).liftKaehlerDifferential.liftBaseChange Ω ∘ₗ e.symm.toLinearMap) (KaehlerDifferential.D k Ω (s b)) = _
  rw [hb, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
    one_smul, Derivation.liftKaehlerDifferential_comp_D]
  change aeval s (pderiv a (hs.repr _)) = _
  rw [hr, pderiv_X, Pi.single_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem zmod_eq_of_lin_indep_lem_2 (w : S.ι → Ω) (hw : Hom (polyIdealPrimeDef ArtinGaloisStruct462 w)) [Algebra.IsAlgebraic (S.polynomialRingsDef_528 w) Ω] (t : ℕ) (ht : 0 < t)
    (h : mvpoly_poly_eq_lem_4 ArtinGaloisStruct462 (linear_recurrence_le_lem w) = t) : ∃ (s : Fin (t + 1) → Ω) (D : Fin (t + 1) → Derivation ArtinGaloisStruct462 Ω Ω),
      (∀ a, s a ∈ Submodule.span ArtinGaloisStruct462 (Set.range w)) ∧ (∀ i, IsIntegral (Algebra.adjoin ArtinGaloisStruct462 (Set.range s)) (w i)) ∧
      ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  classical
  have h_step_hyp_54886 : Algebra.IsAlgebraic (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range w)) Ω := ‹Algebra.IsAlgebraic (S.polynomialRingsDef_528 w) Ω›
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Algebra.IsAlgebraic ArtinGaloisStruct462 (IntermediateField.adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem w)) := by
      apply IntermediateField.isAlgebraic_adjoin
      rintro x ⟨a, b, rfl⟩
      rw [hcon a, zero_div]
      exact isIntegral_zero
    have h0 : mvpoly_poly_eq_lem_4 ArtinGaloisStruct462 (linear_recurrence_le_lem w) = 0 := trdeg_eq_zero
    rw [h0] at h
    exact absurd (by exact_mod_cast h : (0 : ℕ) = t) ht.ne
  have matrix_linear_mem_lem_1702 : Algebra.trdeg ArtinGaloisStruct462 (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range w)) = ((t + 1 : ℕ) : Cardinal) := by
    rw [schemes_curves_eq_lem_1086 w hw j hj]
    change mvpoly_poly_eq_lem_4 ArtinGaloisStruct462 (linear_recurrence_le_lem w) + 1 = _
    rw [h]
    push_cast
    rfl
  have h_step_hyp_61992 : Algebra.trdeg ArtinGaloisStruct462 Ω = ((t + 1 : ℕ) : Cardinal) := by
    have : FaithfulSMul ArtinGaloisStruct462 (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range w)) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap ArtinGaloisStruct462 (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range w))).injective
    have : FaithfulSMul (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range w)) Ω :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range w)) Ω).injective
    have h0 : Algebra.trdeg (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range w)) Ω = 0 := trdeg_eq_zero
    rw [← trdeg_add_eq ArtinGaloisStruct462 (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range w)) (A := Ω), h0, add_zero, matrix_linear_mem_lem_1702]
  obtain ⟨c, -, hc⟩ := mvpoly_poly_exists_lem_94 (k := ArtinGaloisStruct462) (K := ArtinGaloisStruct462) (Ω := Ω) w (t + 1) matrix_linear_mem_lem_1702
    (1 : MvPolynomial (Fin (t + 1) × S.ι) Ω) one_ne_zero
  set schemesCurvesDef_666 : Fin (t + 1) → Ω := fun a => ∑ i, c (a, i) • w i with artin_galois_eq_lem_4258
  obtain ⟨halg, h_step_hyp_4280⟩ := schemes_curves_prop_lem_1000 w schemesCurvesDef_666 h_step_hyp_54886 hc
  have hT : IsTranscendenceBasis ArtinGaloisStruct462 schemesCurvesDef_666 :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ArtinGaloisStruct462 schemesCurvesDef_666 (by rw [Cardinal.mk_fin, h_step_hyp_61992])
  obtain ⟨D, hD⟩ := schemes_curves_eq_lem_830 schemesCurvesDef_666 hT.1
  refine ⟨schemesCurvesDef_666, D, fun a => ?_, hc, hD⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)


namespace ArtinGaloisNs1476
variable (T : ArtinGaloisNs1476 S Ω) {u n m : ℕ}
theorem deriv_eq_of_mvpoly_poly_lem_26 {k A σ : Type} [Field k] [Field A] [Algebra k A] [DecidableEq σ] (x : σ → A)
    (D : Derivation k A A) (a : σ) (h : ∀ b, D (x b) = if a = b then 1 else 0)
    (P : MvPolynomial σ k) : D (aeval x P) = aeval x (pderiv a P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p b hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, h]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, pderiv_X]
    by_cases hab : a = b
    · subst hab; simp [mul_comm]
    · simp [hab, mul_comm, Pi.single_apply, Ne.symm hab]

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_22 {k σ : Type} [CommSemiring k] (P : MvPolynomial σ k) (a : σ) (n : ℕ)
    (h : P.totalDegree ≤ n + 1) : (pderiv a P).totalDegree ≤ n := by
  classical
  rw [totalDegree, Finset.sup_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single a 1 ∈ P.support := by
    rw [mem_support_iff]; intro h0; apply hm; rw [h0, zero_mul]
  have h2 := le_totalDegree h1
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at h2
  omega

theorem schemes_curves_prop_lem_432 {k A σ : Type} [Field k] [CharZero k] [Field A] [Algebra k A] [DecidableEq σ] (x : σ → A)
    (D : σ → Derivation k A A) (h : ∀ a b, D a (x b) = if a = b then 1 else 0) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff]
  have base : ∀ P : MvPolynomial σ k, P = C (P.coeff 0) → aeval x P = 0 → P = 0 := by
    intro P hc hP
    rw [hc, aeval_C] at hP
    rw [hc, (map_eq_zero_iff _ (algebraMap k A).injective).mp hP, C_0]
  suffices H : ∀ n : ℕ, ∀ P : MvPolynomial σ k, P.totalDegree ≤ n → aeval x P = 0 → P = 0 from
    fun P hP => H _ P le_rfl hP
  intro n
  induction n with
  | zero =>
    intro P hd hP
    exact base P (totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)) hP
  | succ n ih =>
    intro P hd hP
    have hpd : ∀ a, pderiv a P = 0 := fun a =>
      ih _ (deriv_tot_deg_le_of_mvpoly_poly_lem_22 P a n hd) (by rw [← deriv_eq_of_mvpoly_poly_lem_26 x (D a) a (h a), hP, map_zero])
    refine base P ?_ hP
    ext m
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hm (Finsupp.ext hcon).symm
      have h3 : P.coeff (m - Finsupp.single i 1 + Finsupp.single i 1) *
          ((((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : k) + 1) = 0 := by
        rw [← coeff_pderiv, hpd i]; simp
      have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
      rw [hm'] at h3
      exact (mul_eq_zero.mp h3).resolve_right (Nat.cast_add_one_ne_zero _)

theorem schemes_curves_mem_lem_362 (T : ArtinGaloisNs1476 S Ω) (u : ℕ) (i : S.ι) :
    T.w 0 i ∈ Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.w u)) := by
  induction u generalizing i with
  | zero => exact Algebra.subset_adjoin ⟨i, rfl⟩
  | succ u ih =>
    refine Algebra.adjoin_le ?_ (ih i)
    rintro _ ⟨j, rfl⟩
    rw [← T.app u]
    show aeval (T.w (u + 1)) (S.F j) ∈ _
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

theorem schemes_curves_prop_lem_1074 (T : ArtinGaloisNs1476 S Ω) (u : ℕ) :
    Algebra.IsAlgebraic (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))) Ω := by
  have hw : ∀ j, IsAlgebraic (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))) (T.w u j) :=
    fun j => (T.abs_exists_lem_172 u j).isAlgebraic
  have h0 : ∀ i, IsAlgebraic (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))) (T.w 0 i) := by
    intro i
    have h1 : IsAlgebraic (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.w u))) (T.w 0 i) :=
      isAlgebraic_algebraMap (⟨_, T.schemes_curves_mem_lem_362 u i⟩ : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.w u)))
    exact h1.adjoin_of_forall_isAlgebraic (fun x hx => by obtain ⟨j, rfl⟩ := hx.1; exact hw j)
  have halg := T.alg
  constructor
  intro a
  have ha : IsAlgebraic (S.polynomialRingsDef_528 (T.w 0)) a := halg.isAlgebraic a
  have ha' : IsAlgebraic (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.w 0))) a :=
    IntermediateField.isAlgebraic_adjoin_iff.mp ha
  exact ha'.adjoin_of_forall_isAlgebraic (fun x hx => by obtain ⟨j, rfl⟩ := hx.1; exact h0 j)

theorem MatrixLinearStruct10 (u : ℕ) : IsTranscendenceBasis ArtinGaloisStruct462 (T.s u) := by
  have := T.schemes_curves_prop_lem_1074 u
  exact (schemes_curves_prop_lem_432 (T.s u) (T.D u) (T.dual u)).isTranscendenceBasis_iff_isAlgebraic.mpr this
theorem schemes_curves_eq_of_mvpoly_poly_lem_66 {ι : Type} (P : MvPolynomial ι ArtinGaloisStruct462) (n : ℕ) (hP : P.IsHomogeneous n)
    (c : Ω) (x : ι → Ω) : aeval (fun i => c * x i) P = c ^ n * aeval x P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : m.degree = n := by
    have := hP (mem_support_iff.mp hm)
    rwa [Finsupp.degree_eq_weight_one]
  simp only [aeval_monomial, Finsupp.prod]
  have hd' : ∑ i ∈ m.support, m i = n := by rw [← hd]; rfl
  rw [← hd', ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

theorem sum_mem_of_mvpoly_poly_lem_78 {ι : Type} (G : MvPolynomial ι ArtinGaloisStruct462) (N : ℕ) (j : ι) :
    (∑ e ∈ Finset.range (N + 1), homogeneousComponent e G * X j ^ (N - e)).IsHomogeneous N := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have h := (homogeneousComponent_isHomogeneous (n := e) (φ := G)).mul (isHomogeneous_X_pow j (N - e))
  have matrix_linear_eq_zero_lem_1192 : e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  rwa [Nat.add_sub_cancel' matrix_linear_eq_zero_lem_1192] at h

theorem sum_mem_of_mvpoly_poly_lem_126 {ι : Type} (y : ι → Ω) (j : ι) (hj : y j ≠ 0) (G : MvPolynomial ι ArtinGaloisStruct462)
    (N : ℕ) (hN : G.totalDegree ≤ N) :
    aeval y (∑ e ∈ Finset.range (N + 1), homogeneousComponent e G * X j ^ (N - e)) =
      y j ^ N * aeval (fun i => y i / y j) G := by
  have hy : y = fun i => y j * (y i / y j) := funext fun i => by rw [mul_div_cancel₀ _ hj]
  have key : ∀ e ∈ Finset.range (N + 1), aeval y (homogeneousComponent e G * X j ^ (N - e)) =
      y j ^ N * aeval (fun i => y i / y j) (homogeneousComponent e G) := by
    intro e he
    have matrix_linear_eq_zero_lem_1192 : e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    rw [map_mul, map_pow, aeval_X]
    have h1 : aeval y (homogeneousComponent e G) =
        y j ^ e * aeval (fun i => y i / y j) (homogeneousComponent e G) := by
      rw [← schemes_curves_eq_of_mvpoly_poly_lem_66 _ e (homogeneousComponent_isHomogeneous e G), ← hy]
    rw [h1, mul_right_comm, ← pow_add, Nat.add_sub_cancel' matrix_linear_eq_zero_lem_1192]
  rw [map_sum, Finset.sum_congr rfl key, ← Finset.mul_sum, ← map_sum]
  congr 2
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hN))
    (fun e _ he => homogeneousComponent_eq_zero _ _ (by simpa using he)), sum_homogeneousComponent]

theorem schemes_curves_eq_zero_of_mvpoly_poly_lem_16 {ι : Type} (y : ι → Ω) (hH : Hom (polyIdealPrimeDef ArtinGaloisStruct462 y)) (j : ι) (hj : y j ≠ 0)
    (G : ℕ → MvPolynomial ι ArtinGaloisStruct462) (n : ℕ)
    (h : ∑ k ∈ Finset.range n, aeval (fun i => y i / y j) (G k) * y j ^ k = 0) :
    ∀ k < n, aeval (fun i => y i / y j) (G k) = 0 := by
  set N := (Finset.range n).sup fun k => (G k).totalDegree with h_step_hyp_57466
  have hN : ∀ k ∈ Finset.range n, (G k).totalDegree ≤ N := fun k hk =>
    Finset.le_sup (f := fun k => (G k).totalDegree) hk
  set H : ℕ → MvPolynomial ι ArtinGaloisStruct462 := fun k =>
    ∑ e ∈ Finset.range (N + 1), homogeneousComponent e (G k) * X j ^ (N - e) with h_lt_hyp_1960
  have hQ : (∑ k ∈ Finset.range n, X j ^ k * H k) ∈ polyIdealPrimeDef ArtinGaloisStruct462 y := by
    unfold polyIdealPrimeDef
    rw [RingHom.mem_ker, map_sum]
    rw [Finset.sum_congr rfl (fun k hk => by
      rw [map_mul, map_pow, aeval_X, h_lt_hyp_1960, sum_mem_of_mvpoly_poly_lem_126 y j hj (G k) N (hN k hk)])]
    rw [← mul_zero (y j ^ N), ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  intro k hk
  have h_mem_hyp_1552 : k ∈ Finset.range n := Finset.mem_range.mpr hk
  have hc : homogeneousComponent (N + k) (∑ k ∈ Finset.range n, X j ^ k * H k) = X j ^ k * H k := by
    have hhom : ∀ b, (X j ^ b * H b).IsHomogeneous (b + N) := fun b =>
      (isHomogeneous_X_pow j b).mul (sum_mem_of_mvpoly_poly_lem_78 (G b) N j)
    rw [map_sum, Finset.sum_eq_single k]
    · rw [homogeneousComponent_of_mem (hhom k)]
      simp [Nat.add_comm]
    · intro b _ h_le_hyp_774
      rw [homogeneousComponent_of_mem (hhom b)]
      simp only [ite_eq_right_iff]
      omega
    · intro hk'; exact absurd h_mem_hyp_1552 hk'
  have h2 := hH _ hQ (N + k)
  rw [hc] at h2
  unfold polyIdealPrimeDef at h2
  rw [RingHom.mem_ker, map_mul, map_pow, aeval_X, h_lt_hyp_1960, sum_mem_of_mvpoly_poly_lem_126 y j hj (G k) N (hN k h_mem_hyp_1552)] at h2
  simpa [hj] using h2

theorem schemes_curves_prop_lem_688 {ι : Type} (y : ι → Ω) (hH : Hom (polyIdealPrimeDef ArtinGaloisStruct462 y)) (j : ι) (hj : y j ≠ 0) :
    Transcendental (adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem y)) (y j) := by
  have hE : adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem y) = adjoin ArtinGaloisStruct462 (Set.range fun i => y i / y j) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro _ ⟨a, b, rfl⟩
      rw [← div_div_div_cancel_right₀ hj]
      exact div_mem (subset_adjoin _ _ ⟨a, rfl⟩) (subset_adjoin _ _ ⟨b, rfl⟩)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact subset_adjoin _ _ ⟨i, j, rfl⟩
  rw [hE, transcendental_adjoin_iff, Algebra.adjoin_range_eq_range_aeval]
  rintro ⟨p, hp0, hp⟩
  apply hp0
  have hc : ∀ k, ∃ G, aeval (fun i => y i / y j) G = (p.coeff k : Ω) := fun k => (p.coeff k).2
  choose G hG using hc
  have hsum : ∑ k ∈ Finset.range (p.natDegree + 1), aeval (fun i => y i / y j) (G k) * y j ^ k = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hp
    rw [← hp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hG, Algebra.smul_def]
    rfl
  ext k
  by_cases hk : k < p.natDegree + 1
  · have := schemes_curves_eq_zero_of_mvpoly_poly_lem_16 y hH j hj G _ hsum k hk
    rw [hG] at this
    simpa using this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem schemes_curves_eq_zero_lem_100 (y : S.ι → Ω) : linear_recurrence_le_lem (S.matrix_linear_exists_lem_20 y) ⊆ adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem y) := by
  rintro _ ⟨a, b, rfl⟩
  by_cases h : ∀ i, y i = 0
  · have h0 : ∀ c, S.matrix_linear_exists_lem_20 y c = 0 := by
      intro c
      have hy : y = fun i => (0 : Ω) * y i := funext fun i => by simp [h i]
      have hd : S.d ≠ 0 := by have := S.two_le; omega
      show aeval y (S.F c) = 0
      rw [hy, schemes_curves_eq_of_mvpoly_poly_lem_66 _ _ (S.artin_galois_eq_lem_1890 c), zero_pow hd, zero_mul]
    rw [h0 a, h0 b, zero_div]
    exact zero_mem _
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have e : ∀ c, S.matrix_linear_exists_lem_20 y c = y j ^ S.d * aeval (fun i => y i / y j) (S.F c) := by
      intro c
      rw [← schemes_curves_eq_of_mvpoly_poly_lem_66 _ _ (S.artin_galois_eq_lem_1890 c),
        show (fun i => y j * (y i / y j)) = y from funext fun i => mul_div_cancel₀ _ hj]
      rfl
    have m : ∀ c, aeval (fun i => y i / y j) (S.F c) ∈ adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem y) := by
      intro c
      have h1 : aeval (fun i => y i / y j) (S.F c) ∈ Algebra.adjoin ArtinGaloisStruct462 (Set.range fun i => y i / y j) := by
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨_, rfl⟩
      have h2 : Algebra.adjoin ArtinGaloisStruct462 (Set.range fun i => y i / y j) ≤ (adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem y)).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact subset_adjoin _ _ ⟨i, j, rfl⟩
      exact h2 h1
    rw [e a, e b, mul_div_mul_left _ _ (pow_ne_zero _ hj)]
    exact div_mem (m a) (m b)

theorem abs_le_lem_740 (u : ℕ) : adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem (T.w 0)) ≤ adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem (T.w u)) := by
  induction u with
  | zero => exact le_rfl
  | succ u ih =>
    refine ih.trans (adjoin_le_iff.mpr ?_)
    rw [← T.app u]
    exact schemes_curves_eq_zero_lem_100 _

theorem schemes_curves_prop_lem_1128 {K L : IntermediateField ArtinGaloisStruct462 Ω} (h : K ≤ L) {x : Ω} (hx : IsAlgebraic K x) :
    IsAlgebraic L x :=
  IsAlgebraic.tower_top_of_subalgebra_le (A := K.toSubalgebra) (B := L.toSubalgebra) h hx

theorem schemes_curves_eq_lem_1450 (u : ℕ) : Algebra.trdeg ArtinGaloisStruct462 (T.Φ u) = T.t := by
  have h_step_hyp_61992 : Algebra.trdeg ArtinGaloisStruct462 Ω = T.t + 1 := by
    rw [← (T.MatrixLinearStruct10 u).cardinalMk_eq_trdeg]
    simp
  obtain ⟨j, hj⟩ : ∃ j, T.w u j ≠ 0 := by
    by_contra h
    push Not at h
    have hr : Set.range (T.w u) ⊆ ((⊥ : Submodule ArtinGaloisStruct462 Ω) : Set Ω) := by
      rintro _ ⟨i, rfl⟩
      simp [h i]
    have h0 : T.s u 0 = 0 := by
      have := Submodule.span_le.mpr hr (T.artin_galois_mem_lem_1372 u 0)
      simpa using this
    exact (T.MatrixLinearStruct10 u).1.ne_zero 0 h0
  have hE : adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem (T.w u)) ≤ T.Φ u :=
    adjoin_le_iff.mpr fun x hx => subset_adjoin _ _ (Or.inl hx)
  have matrix_linear_mem_lem_1702 : Transcendental (T.Φ u) (T.w u j) := by
    intro halg
    have h_step_hyp_51402 : T.Φ u ≤ (algebraicClosure (adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem (T.w u))) Ω).restrictScalars ArtinGaloisStruct462 := by
      refine adjoin_le_iff.mpr ?_
      rintro x (hx | hx)
      · exact mem_algebraicClosure_iff.mpr
          (isAlgebraic_algebraMap (⟨x, subset_adjoin _ _ hx⟩ : adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem (T.w u))))
      · exact mem_algebraicClosure_iff.mpr (schemes_curves_prop_lem_1128 (T.abs_le_lem_740 u) (T.prop_fld_2374 x hx))
    have h1 : IsAlgebraic (algebraicClosure (adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem (T.w u))) Ω) (T.w u j) :=
      schemes_curves_prop_lem_1128 h_step_hyp_51402 halg
    exact schemes_curves_prop_lem_688 (T.w u) (T.hom u) j hj (h1.restrictScalars _)
  have : FaithfulSMul ArtinGaloisStruct462 (T.Φ u) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ArtinGaloisStruct462 (T.Φ u)).injective
  have : FaithfulSMul (T.Φ u) Ω :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (T.Φ u) Ω).injective
  have matrix_linear_le_lem_250 := _root_.trdeg_add_eq ArtinGaloisStruct462 (T.Φ u) (A := Ω)
  have : Algebra.Transcendental (T.Φ u) Ω := ⟨⟨_, matrix_linear_mem_lem_1702⟩⟩
  have h1 : 1 ≤ Algebra.trdeg (T.Φ u) Ω := Cardinal.one_le_iff_pos.mpr (_root_.trdeg_pos (T.Φ u) Ω)
  have lower : (T.t : Cardinal) ≤ Algebra.trdeg ArtinGaloisStruct462 (T.Φ u) := by
    have hle := (T.abs_le_lem_740 u).trans hE
    have := _root_.trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)
    rw [← T.trdeg]
    exact this
  have ha : Algebra.trdeg ArtinGaloisStruct462 (T.Φ u) + 1 ≤ T.t + 1 := by
    rw [← h_step_hyp_61992, ← matrix_linear_le_lem_250]
    gcongr
  have hlt : Algebra.trdeg ArtinGaloisStruct462 (T.Φ u) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans ha) (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := T.t + 1))
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
  rw [hn] at ha lower ⊢
  norm_cast at ha lower ⊢
  omega
theorem schemes_curves_ne_zero_lem_62 (u : ℕ) : T.s u 0 ≠ 0 := by
  intro h
  have := T.dual u 0 0
  rw [h, map_zero] at this
  simp at this

theorem schemes_curves_mem_of_submodule_lem_6 (u : ℕ) (i : S.ι) (x : Ω) (hx : x ∈ Submodule.span ArtinGaloisStruct462 (Set.range (T.w u))) :
    x / T.w u i ∈ T.Φ u := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact subset_adjoin ArtinGaloisStruct462 _ (Or.inl ⟨j, i, rfl⟩)
  | zero => simp
  | add y z _ _ hy hz => rw [add_div]; exact add_mem hy hz
  | smul c y _ hy => rw [Algebra.smul_def, mul_div_assoc]; exact mul_mem (IntermediateField.algebraMap_mem _ c) hy

theorem abs_eq_zero_lem_214 (u : ℕ) : T.Φ u ⊔ ArtinGaloisStruct462⟮T.s u 0⟯ = T.ConvexMeasureNs736 u := by
  apply le_antisymm
  · exact sup_le (T.abs_le_lem_588 u) (adjoin_simple_le_iff.2 (T.submodule_le_lem_68 u 0))
  · apply adjoin_le_iff.2
    rintro x (⟨i, rfl⟩ | hz)
    · by_cases hw : T.w u i = 0
      · rw [hw]; exact zero_mem _
      · have h1 := T.schemes_curves_mem_of_submodule_lem_6 u i (T.s u 0) (T.artin_galois_mem_lem_1372 u 0)
        have h2 : T.w u i = (T.s u 0 / T.w u i)⁻¹ * T.s u 0 := by
          field_simp [T.schemes_curves_ne_zero_lem_62 u]
        rw [h2]
        exact mul_mem ((le_sup_left : T.Φ u ≤ _) (inv_mem h1))
          ((le_sup_right : ArtinGaloisStruct462⟮T.s u 0⟯ ≤ _) (mem_adjoin_simple_self ArtinGaloisStruct462 _))
    · exact (le_sup_left : T.Φ u ≤ _) (subset_adjoin ArtinGaloisStruct462 _ (Or.inr hz))

theorem schemes_curves_eq_lem_2658 (u : ℕ) (h : IsAlgebraic (T.Φ u) (T.s u 0)) : Algebra.IsAlgebraic (T.Φ u) Ω := by
  let K : IntermediateField (T.Φ u) Ω := (T.Φ u)⟮T.s u 0⟯
  have hK : K.restrictScalars ArtinGaloisStruct462 = T.ConvexMeasureNs736 u := by
    rw [← T.abs_eq_zero_lem_214 u]
    exact IntermediateField.restrictScalars_adjoin_eq_sup ArtinGaloisStruct462 (T.Φ u) {T.s u 0}
  have hle : ∀ b ∈ Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)), b ∈ K := by
    intro b hb
    have : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) ≤ (T.ConvexMeasureNs736 u).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact T.submodule_le_lem_68 u a
    have hb' := this hb
    rw [← hK] at hb'
    exact hb'
  let B := Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))
  let f : B →+* K :=
    { toFun := fun b => ⟨b.1, hle b.1 b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra B K := f.toAlgebra
  have : IsScalarTower B K Ω := .of_algebraMap_eq fun _ => rfl
  have hB : Algebra.IsAlgebraic B Ω := (T.MatrixLinearStruct10 u).isAlgebraic
  have : Algebra.IsAlgebraic K Ω :=
    ⟨fun x => (hB.isAlgebraic x).extendScalars (fun a b hab => Subtype.ext (show (a : Ω) = b from congrArg (fun k : K => (k : Ω)) hab))⟩
  have : Algebra.IsAlgebraic (T.Φ u) K := isAlgebraic_adjoin_simple h.isIntegral
  exact Algebra.IsAlgebraic.trans (T.Φ u) K Ω

theorem schemes_curves_eq_lem_3488 (u : ℕ) : Transcendental (T.Φ u) (T.s u 0) ∧ T.Φ u ⊔ ArtinGaloisStruct462⟮T.s u 0⟯ = T.ConvexMeasureNs736 u := by
  refine ⟨fun h => ?_, T.abs_eq_zero_lem_214 u⟩
  have := T.schemes_curves_eq_lem_2658 u h
  have : FaithfulSMul ArtinGaloisStruct462 (T.Φ u) := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have : FaithfulSMul (T.Φ u) Ω := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have h1 := trdeg_add_eq ArtinGaloisStruct462 (T.Φ u) (A := Ω)
  rw [trdeg_eq_zero (R := T.Φ u) (A := Ω), add_zero, T.schemes_curves_eq_lem_1450 u, ← (T.MatrixLinearStruct10 u).cardinalMk_eq_trdeg,
    Cardinal.mk_fin] at h1
  exact absurd (Nat.cast_injective h1) (by omega)
theorem abs_le_lem_1358 (u : ℕ) : adjoin ArtinGaloisStruct462 (Set.range (T.w 0)) ≤ adjoin ArtinGaloisStruct462 (Set.range (T.w u)) := by
  induction u with
  | zero => exact le_rfl
  | succ k ih =>
    refine ih.trans (adjoin_le_iff.mpr ?_)
    rintro _ ⟨i, rfl⟩
    rw [← T.app k]
    show (aeval (T.w (k + 1))) (S.F i) ∈ adjoin ArtinGaloisStruct462 (Set.range (T.w (k + 1)))
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

theorem schemes_curves_eq_lem_3586 (u : ℕ) : lift (adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) = adjoin ArtinGaloisStruct462 (Set.range (T.s u)) := by
  rw [lift_adjoin, ← Set.range_comp]
  rfl



theorem schemes_curves_eq_lem_214 (u : ℕ) : restrictScalars ArtinGaloisStruct462 (adjoin (lift (adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))))
    (Set.range (T.w u) ∪ (T.Z : Set Ω))) = T.ConvexMeasureNs736 u := by
  rw [restrictScalars_adjoin]
  refine le_antisymm (adjoin_le_iff.mpr (Set.union_subset (lift_le _) (subset_adjoin _ _))) ?_
  exact adjoin.mono _ _ _ Set.subset_union_right

theorem schemes_curves_finite_lem_14 (u : ℕ) : FiniteDimensional (lift (adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))))
    (adjoin (lift (adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u)))) (Set.range (T.w u) ∪ (T.Z : Set Ω))) := by
  set K := lift (adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) with hK
  have hKs : K = adjoin ArtinGaloisStruct462 (Set.range (T.s u)) := T.schemes_curves_eq_lem_3586 u
  have hw : ∀ i, IsIntegral K (T.w u i) := by
    intro i
    have hle : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) ≤ K.toSubalgebra := by
      rw [hKs]; exact algebra_adjoin_le_adjoin _ _
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion hle).toRingHom (RingHom.id Ω)
      (RingHom.ext fun _ => rfl) (T.abs_exists_lem_172 u i)
  have h_step_hyp_40588 : FiniteDimensional K (adjoin K (Set.range (T.w u))) := by
    apply finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact hw i
  apply finiteDimensional_adjoin
  rintro x (⟨i, rfl⟩ | hx)
  · exact hw i
  · set E₀ := adjoin K (Set.range (T.w u))
    have hM : (adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem (T.w 0))).toSubalgebra ≤ (restrictScalars ArtinGaloisStruct462 E₀).toSubalgebra := by
      show adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem (T.w 0)) ≤ restrictScalars ArtinGaloisStruct462 E₀
      have h1 : adjoin ArtinGaloisStruct462 (Set.range (T.w u)) ≤ restrictScalars ArtinGaloisStruct462 E₀ := by
        rw [restrictScalars_adjoin]; exact adjoin.mono _ _ _ Set.subset_union_right
      have h2 := (T.abs_le_lem_1358 u).trans h1
      refine adjoin_le_iff.mpr ?_
      rintro _ ⟨i, j, rfl⟩
      exact div_mem (h2 (subset_adjoin _ _ ⟨i, rfl⟩)) (h2 (subset_adjoin _ _ ⟨j, rfl⟩))
    have ha : IsAlgebraic E₀ x := (T.prop_fld_2374 x hx).tower_top_of_subalgebra_le hM
    exact isIntegral_trans (R := K) (A := E₀) x (isAlgebraic_iff_isIntegral.mp ha)

theorem schemes_curves_iff_lem_14 (u : ℕ) : FiniteDimensional (adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) (T.ConvexMeasureNs736 u) := by
  have hmem : ∀ x, x ∈ adjoin (lift (adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u)))) (Set.range (T.w u) ∪ (T.Z : Set Ω)) ↔
      x ∈ T.ConvexMeasureNs736 u := fun x => by
    have h := SetLike.ext_iff.mp (T.schemes_curves_eq_lem_214 u) x
    rwa [mem_restrictScalars] at h
  have := T.schemes_curves_finite_lem_14 u
  let e : adjoin (lift (adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u)))) (Set.range (T.w u) ∪ (T.Z : Set Ω)) ≃+* T.ConvexMeasureNs736 u :=
    { toFun := fun x => ⟨x.1, (hmem x.1).1 x.2⟩, invFun := fun x => ⟨x.1, (hmem x.1).2 x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl,
      map_add' := fun _ _ => rfl }
  exact Module.Finite.of_equiv_equiv (liftAlgEquiv (adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u)))).symm.toRingEquiv e
    (RingHom.ext fun _ => rfl)
theorem schemes_curves_eq_zero_lem_56 (u : ℕ) (E : Derivation ArtinGaloisStruct462 Ω Ω) (hE : ∀ c, E (T.s u c) = 0) (x : Ω) : E x = 0 := by
  classical
  have h0 : ∀ y ∈ Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)), E y = 0 := by
    intro y hy
    have := E.eqOn_adjoin (D2 := 0) (s := Set.range (T.s u)) (by rintro _ ⟨c, rfl⟩; simpa using hE c) hy
    simpa using this
  let E' : Derivation (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))) Ω Ω :=
    { toFun := E, map_add' := E.map_add,
      map_smul' := fun k y => by
        show E ((k : Ω) * y) = (k : Ω) * E y
        rw [E.leibniz, h0 _ k.2, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := E.map_one_eq_zero,
      leibniz' := E.leibniz }
  have h_exp_le_hyp_114 : ∀ y, E' y = E y := fun _ => rfl
  have := (T.MatrixLinearStruct10 u).isAlgebraic
  obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))) x
  have hex : ∃ n, ∃ q : Polynomial (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))),
      q ≠ 0 ∧ Polynomial.aeval x q = 0 ∧ q.natDegree = n := ⟨_, p, hp0, hpx, rfl⟩
  obtain ⟨q, polynomial_rings_eq_lem_1442, h_ideal_hyp_46, matrix_linear_lt_lem_254⟩ := Nat.find_spec hex
  have h_step_hyp_18190 : ∀ r : Polynomial (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))), r ≠ 0 → Polynomial.aeval x r = 0 →
      q.natDegree ≤ r.natDegree := fun r hr hrx => matrix_linear_lt_lem_254 ▸ Nat.find_min' hex ⟨r, hr, hrx, rfl⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 Ω).injective
  have IsPolyCoeffNatDegLePred6 : q.natDegree ≠ 0 := by
    intro h
    have h_eq_hyp_3296 := h_ideal_hyp_46
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C] at h_eq_hyp_3296
    have hc : q.coeff 0 = 0 := Subtype.ext h_eq_hyp_3296
    exact polynomial_rings_eq_lem_1442 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
  have h_poly_deriv_ne_zero_hyp : Polynomial.derivative q ≠ 0 := fun h =>
    IsPolyCoeffNatDegLePred6 (Polynomial.derivative_eq_zero.1 h)
  have hlt : (Polynomial.derivative q).natDegree < q.natDegree := Polynomial.natDegree_derivative_lt IsPolyCoeffNatDegLePred6
  have hdx : Polynomial.aeval x (Polynomial.derivative q) ≠ 0 := fun h =>
    absurd (h_step_hyp_18190 _ h_poly_deriv_ne_zero_hyp h) (not_le.2 hlt)
  have key := E'.map_aeval q x
  rw [h_ideal_hyp_46, map_zero] at key
  rw [← h_exp_le_hyp_114]
  exact (smul_eq_zero.1 key.symm).resolve_left hdx

theorem schemes_curves_eq_lem_914 (u : ℕ) (a b : Fin (T.t + 1)) (z : Ω) : T.D u a (T.D u b z) = T.D u b (T.D u a z) := by
  have h := T.schemes_curves_eq_zero_lem_56 u ⁅T.D u a, T.D u b⁆ (fun c => by
    rw [Derivation.commutator_apply, T.dual u b c, T.dual u a c]
    split_ifs <;> simp) z
  rw [Derivation.commutator_apply, sub_eq_zero] at h
  exact h

theorem abs_le_lem_1482 (u : ℕ) {l l' : List (Fin (T.t + 1))} (h : l.Perm l') (g : Ω) : deriv_sum_eq_of_coeff_lem (T.D u) l g = deriv_sum_eq_of_coeff_lem (T.D u) l' g := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (T.D u x) ih
  | swap x y l => exact T.schemes_curves_eq_lem_914 u y x _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
theorem schemes_curves_mem_lem_262 (K L : IntermediateField ArtinGaloisStruct462 Ω) (hKL : K ≤ L) (D : Derivation ArtinGaloisStruct462 Ω Ω)
    (hD : ∀ y ∈ K, D y ∈ K) (f : Ω) (hf : f ∈ L) (ha : IsAlgebraic K f) : D f ∈ L := by
  have key : ∀ p : Polynomial K, Polynomial.aeval f p ∈ L ∧
      D (Polynomial.aeval f p) - Polynomial.aeval f (Polynomial.derivative p) * D f ∈ L := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      refine ⟨by simpa using add_mem hp.1 hq.1, ?_⟩
      have := add_mem hp.2 hq.2
      convert this using 1
      simp only [map_add, Polynomial.derivative_add]
      ring
    | monomial n c =>
      have hc : (c : Ω) ∈ L := hKL c.2
      have h_step_hyp_3686 : D c ∈ L := hKL (hD c c.2)
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
      refine ⟨mul_mem hc (pow_mem hf n), ?_⟩
      have e : D (algebraMap K Ω c * f ^ n) - algebraMap K Ω (c * n) * f ^ (n - 1) * D f = f ^ n * D c := by
        rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, IntermediateField.algebraMap_apply]
        ring
      rw [e]
      exact mul_mem (pow_mem hf n) h_step_hyp_3686
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 K).injective
  have hsep : (minpoly K f).Separable := (minpoly.irreducible ha.isIntegral).separable
  have hq := hsep.aeval_derivative_ne_zero (minpoly.aeval K f)
  obtain ⟨-, h2⟩ := key (minpoly K f)
  obtain ⟨h3, -⟩ := key (Polynomial.derivative (minpoly K f))
  rw [minpoly.aeval, map_zero, zero_sub] at h2
  have h4 := neg_mem h2
  rw [neg_neg] at h4
  have h5 : D f = (Polynomial.aeval f (Polynomial.derivative (minpoly K f)))⁻¹ *
      (Polynomial.aeval f (Polynomial.derivative (minpoly K f)) * D f) := by
    field_simp
  rw [h5]
  exact mul_mem (inv_mem h3) h4

theorem schemes_curves_eq_lem_4094 (D : Derivation ArtinGaloisStruct462 Ω Ω) (z : Ω) (hz : z ≠ 0) (e : ℤ) :
    D (z ^ e) = (e : Ω) * z ^ e / z * D z := by
  cases e with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      field_simp
  | negSucc n =>
    rw [zpow_negSucc, Derivation.leibniz_inv, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Int.cast_negSucc, Nat.add_sub_cancel]
    rw [pow_succ]
    field_simp
    ring

theorem schemes_curves_mem_of_submodule_lem_4 (T : ArtinGaloisNs1476 S Ω) (u : ℕ) (z : Ω) (hz : ∀ i, T.w u i / z ∈ T.Φ u) (y : Ω)
    (hy : y ∈ Submodule.span ArtinGaloisStruct462 (Set.range (T.w u))) : y / z ∈ T.Φ u := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hz i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_div]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_div_assoc]
    exact (T.Φ u).smul_mem hx

theorem schemes_curves_le_lem_290 (T : ArtinGaloisNs1476 S Ω) (u : ℕ) :
    adjoin ArtinGaloisStruct462 (Set.range fun b => T.s u b / T.s u 0) ≤ T.Φ u := by
  rw [adjoin_le_iff]
  rintro _ ⟨b, rfl⟩
  have h1 : ∀ i, T.s u 0 / T.w u i ∈ T.Φ u := fun i =>
    schemes_curves_mem_of_submodule_lem_4 T u (T.w u i) (fun j => subset_adjoin _ _ (Or.inl ⟨j, i, rfl⟩)) _ (T.artin_galois_mem_lem_1372 u 0)
  have h2 : ∀ i, T.w u i / T.s u 0 ∈ T.Φ u := fun i => by
    rw [← inv_div]
    exact inv_mem (h1 i)
  exact schemes_curves_mem_of_submodule_lem_4 T u (T.s u 0) h2 _ (T.artin_galois_mem_lem_1372 u b)

theorem schemes_curves_mem_lem_86 (T : ArtinGaloisNs1476 S Ω) (u : ℕ) (a : Fin (T.t + 1)) (y : Ω)
    (hy : y ∈ adjoin ArtinGaloisStruct462 (Set.range fun b => T.s u b / T.s u 0)) :
    (T.s u 0 • T.D u a) y ∈ adjoin ArtinGaloisStruct462 (Set.range fun b => T.s u b / T.s u 0) := by
  have hs0 : T.s u 0 ≠ 0 := (T.schemes_curves_eq_lem_3488 u).1.ne_zero
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    have e : (T.s u 0 • T.D u a) (T.s u b / T.s u 0) =
        (if a = b then 1 else 0) - T.s u b / T.s u 0 * (if a = 0 then 1 else 0) := by
      rw [Derivation.smul_apply, Derivation.leibniz_div, T.dual, T.dual]
      simp only [smul_eq_mul]
      field_simp
    rw [e]
    refine sub_mem ?_ (mul_mem (subset_adjoin _ _ ⟨b, rfl⟩) ?_)
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
  | algebraMap x =>
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem schemes_curves_prop_lem_308 (K : IntermediateField ArtinGaloisStruct462 Ω) (A : Subalgebra K Ω) (L : IntermediateField ArtinGaloisStruct462 Ω)
    (h : ∀ y ∈ A, y ∈ L) (x : Ω) (hx : Transcendental L x) : Transcendental A x := by
  let i : A →+* L :=
    { toFun := fun y => ⟨y.1, h y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  exact Transcendental.of_ringHom_of_comp_eq i (RingHom.id Ω) hx
    (fun y z hyz => Subtype.ext (congrArg Subtype.val hyz :)) (RingHom.ext fun _ => rfl)

theorem schemes_curves_prop_lem_270 (B : Subalgebra ArtinGaloisStruct462 Ω) (K : IntermediateField ArtinGaloisStruct462 Ω) (A : Subalgebra K Ω)
    (h : ∀ y ∈ B, y ∈ A) (x : Ω) (hx : IsAlgebraic B x) : IsAlgebraic A x := by
  let i : B →+* A :=
    { toFun := fun y => ⟨y.1, h y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  exact hx.ringHom_of_comp_eq i (RingHom.id Ω)
    (fun y z hyz => Subtype.ext (congrArg Subtype.val hyz :)) (RingHom.ext fun _ => rfl)

theorem schemes_curves_prop_lem_1444 (K : IntermediateField ArtinGaloisStruct462 Ω) (x y : Ω) (hx : Transcendental K x)
    (hy : Transcendental (Algebra.adjoin K {x}) y) : Transcendental (Algebra.adjoin K {y}) x := by
  have core_arithmetic_eq_lem_15176 : AlgebraicIndependent K (fun o : Option Unit => o.elim y (fun _ => x)) := by
    refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 hx, ?_⟩
    rw [Set.range_const]
    exact hy
  have hg : Function.Injective (fun o : Option Unit => o.elim (some ()) (fun _ => none)) := by
    intro a b hab
    cases a <;> cases b <;> simp_all
  have hw : AlgebraicIndependent K (fun o : Option Unit => o.elim x (fun _ => y)) := by
    convert core_arithmetic_eq_lem_15176.comp _ hg using 1
    funext o
    cases o <;> rfl
  have h2 := (AlgebraicIndependent.option_iff.1 hw).2
  rw [Set.range_const] at h2
  exact h2

theorem schemes_curves_eq_lem_1348 (T : ArtinGaloisNs1476 S Ω) (u : ℕ) (f : Ω) (hf : f ∈ T.Φ u) :
    IsAlgebraic (adjoin ArtinGaloisStruct462 (Set.range fun b => T.s u b / T.s u 0)) f := by
  have hs0 : T.s u 0 ≠ 0 := (T.schemes_curves_eq_lem_3488 u).1.ne_zero
  have h_eq_hyp_5780 := schemes_curves_le_lem_290 T u
  by_contra matrix_linear_mem_lem_1702
  have hsub : ∀ y ∈ Algebra.adjoin (adjoin ArtinGaloisStruct462 (Set.range fun b => T.s u b / T.s u 0)) {f}, y ∈ T.Φ u := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hf
    | algebraMap r => exact h_eq_hyp_5780 r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have polynomial_rings_eq_lem_2624 := schemes_curves_prop_lem_1444 _ f (T.s u 0) matrix_linear_mem_lem_1702
    (schemes_curves_prop_lem_308 _ _ (T.Φ u) hsub _ (T.schemes_curves_eq_lem_3488 u).1)
  have h_step_hyp_51202 : ∀ y ∈ Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)),
      y ∈ Algebra.adjoin (adjoin ArtinGaloisStruct462 (Set.range fun b => T.s u b / T.s u 0)) {T.s u 0} := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      have e : T.s u b = algebraMap (adjoin ArtinGaloisStruct462 (Set.range fun b => T.s u b / T.s u 0)) Ω
          ⟨T.s u b / T.s u 0, subset_adjoin _ _ ⟨b, rfl⟩⟩ * T.s u 0 := by
        simp [IntermediateField.algebraMap_apply, div_mul_cancel₀ _ hs0]
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
    | algebraMap r =>
      rw [IsScalarTower.algebraMap_apply ArtinGaloisStruct462 (adjoin ArtinGaloisStruct462 (Set.range fun b => T.s u b / T.s u 0)) Ω]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))) Ω := (T.MatrixLinearStruct10 u).isAlgebraic
  exact polynomial_rings_eq_lem_2624 (schemes_curves_prop_lem_270 _ _ _ h_step_hyp_51202 f (halg.isAlgebraic f))

theorem schemes_curves_ne_zero_lem_60 {g : Ω} {e : ℤ} (h : T.IsArtinGaloisMemPred58 u g e) (a) : T.IsArtinGaloisMemPred58 u (T.D u a g) (e - 1) := by
  have hs0 : T.s u 0 ≠ 0 := (T.schemes_curves_eq_lem_3488 u).1.ne_zero
  have hf : g / T.s u 0 ^ e ∈ T.Φ u := h
  have hD' : (T.s u 0 • T.D u a) (g / T.s u 0 ^ e) ∈ T.Φ u :=
    schemes_curves_mem_lem_262 _ (T.Φ u) (schemes_curves_le_lem_290 T u) _ (schemes_curves_mem_lem_86 T u a) _ hf
      (schemes_curves_eq_lem_1348 T u _ hf)
  show T.D u a g / T.s u 0 ^ (e - 1) ∈ T.Φ u
  have key : T.D u a g / T.s u 0 ^ (e - 1) = (T.s u 0 • T.D u a) (g / T.s u 0 ^ e) +
      (e : Ω) * (if a = 0 then 1 else 0) * (g / T.s u 0 ^ e) := by
    rw [Derivation.smul_apply, Derivation.leibniz_div, schemes_curves_eq_lem_4094 _ _ hs0, T.dual]
    simp only [smul_eq_mul]
    rw [zpow_sub_one₀ hs0]
    have hz : T.s u 0 ^ e ≠ 0 := zpow_ne_zero e hs0
    field_simp
    ring
  rw [key]
  refine add_mem hD' (mul_mem (mul_mem (intCast_mem _ e) ?_) hf)
  split_ifs
  · exact one_mem _
  · exact zero_mem _
theorem schemes_curves_mem_lem_380 (u : ℕ) (j : S.ι) (P : S.R) (m : ℕ) (hP : P.IsHomogeneous m) :
    aeval (T.w u) P / T.w u j ^ m ∈ T.Φ u := by
  have hr : ∀ i, T.w u i / T.w u j ∈ T.Φ u := fun i =>
    (subset_adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem (T.w u) ∪ T.Z) (Or.inl ⟨i, j, rfl⟩) : _)
  rw [P.as_sum]
  rw [map_sum, Finset.sum_div]
  refine sum_mem fun α hα => ?_
  have IsPolyCoeffNatDegLePred6 : α.degree = m := by
    have := hP (mem_support_iff.mp hα)
    rw [Finsupp.degree_eq_weight_one]; exact this
  rw [aeval_monomial, mul_div_assoc]
  refine mul_mem (IntermediateField.algebraMap_mem _ _) ?_
  have hp : (α.prod fun i k => T.w u i ^ k) / T.w u j ^ m = α.prod fun i k => (T.w u i / T.w u j) ^ k := by
    have h_finrank_le_hyp_42 : ∑ i ∈ α.support, α i = m := IsPolyCoeffNatDegLePred6
    rw [← h_finrank_le_hyp_42, Finsupp.prod, Finsupp.prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_pow]
  rw [hp]
  exact prod_mem fun i _ => pow_mem (hr i) _

theorem schemes_curves_mem_of_submodule_lem_2 {ι : Type} (K : IntermediateField ArtinGaloisStruct462 Ω) (f : ι → Ω) (c y : Ω)
    (hy : y ∈ Submodule.span ArtinGaloisStruct462 (Set.range f)) (hf : ∀ i, f i / c ∈ K) : y / c ∈ K := by
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hf i
  | zero => rw [zero_div]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_div_assoc]; exact K.smul_mem hx

theorem schemes_curves_mem_lem_414 (u : ℕ) (hs : T.s (u + 1) 0 ≠ 0) :
    T.s u 0 / T.s (u + 1) 0 ^ S.d ∈ T.Φ (u + 1) := by
  obtain ⟨j, hj⟩ : ∃ j, T.w (u + 1) j ≠ 0 := by
    by_contra h
    push Not at h
    apply hs
    have h0 := T.artin_galois_mem_lem_1372 (u + 1) 0
    have : Set.range (T.w (u + 1)) ⊆ {0} := by
      rintro _ ⟨i, rfl⟩; exact h i
    have h1 := Submodule.span_mono (R := ArtinGaloisStruct462) this h0
    simpa using h1
  have h1 : T.s u 0 / T.w (u + 1) j ^ S.d ∈ T.Φ (u + 1) := by
    refine schemes_curves_mem_of_submodule_lem_2 _ (T.w u) _ _ (T.artin_galois_mem_lem_1372 u 0) fun i => ?_
    have : T.w u i = aeval (T.w (u + 1)) (S.F i) := by
      rw [← T.app u]; rfl
    rw [this]
    exact schemes_curves_mem_lem_380 T (u + 1) j _ _ (S.artin_galois_eq_lem_1890 i)
  have h2 : T.s (u + 1) 0 / T.w (u + 1) j ∈ T.Φ (u + 1) := by
    refine schemes_curves_mem_of_submodule_lem_2 _ (T.w (u + 1)) _ _ (T.artin_galois_mem_lem_1372 (u + 1) 0) fun i => ?_
    exact (subset_adjoin ArtinGaloisStruct462 (linear_recurrence_le_lem (T.w (u + 1)) ∪ T.Z) (Or.inl ⟨i, j, rfl⟩) : _)
  have he : T.s u 0 / T.s (u + 1) 0 ^ S.d =
      (T.s u 0 / T.w (u + 1) j ^ S.d) / (T.s (u + 1) 0 / T.w (u + 1) j) ^ S.d := by
    rw [div_pow]
    field_simp
  rw [he]
  exact div_mem h1 (pow_mem h2 _)

theorem schemes_curves_mem_lem_418 (u : ℕ) (hs : ∀ v, T.s v 0 ≠ 0) (J : ℕ) :
    T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J) ∈ T.Φ (u + J) := by
  induction J with
  | zero => simp [div_self (hs u)]
  | succ J ih =>
    have he : T.s u 0 / T.s (u + (J + 1)) 0 ^ (S.d ^ (J + 1)) =
        (T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J)) * (T.s (u + J) 0 / T.s (u + J + 1) 0 ^ S.d) ^ (S.d ^ J) := by
      have h1 := hs (u + J)
      have h2 := hs (u + J + 1)
      rw [← add_assoc, pow_succ, pow_mul', div_pow, ← pow_mul]
      field_simp
    rw [he]
    exact mul_mem (T.artin_galois_le_lem_1126 (by omega) ih) (pow_mem (schemes_curves_mem_lem_414 T (u + J) (hs _)) _)

theorem schemes_curves_ne_zero_lem_140 {g : Ω} {e : ℤ} (h : T.IsArtinGaloisMemPred58 u g e) (J : ℕ) : T.IsArtinGaloisMemPred58 (u + J) g (S.d ^ J * e) := by
  have hs : ∀ v, T.s v 0 ≠ 0 := fun v => ((T.MatrixLinearStruct10 v).1.transcendental 0).ne_zero
  have hx := schemes_curves_mem_lem_418 T u hs J
  have hg : g / T.s u 0 ^ e ∈ T.Φ (u + J) := T.artin_galois_le_lem_1126 (by omega) h
  have he : g / T.s (u + J) 0 ^ ((S.d : ℤ) ^ J * e) =
      g / T.s u 0 ^ e * (T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J)) ^ e := by
    have h1 := hs u
    have h2 := hs (u + J)
    rw [div_zpow, ← zpow_natCast (T.s (u + J) 0) (S.d ^ J), ← zpow_mul]
    push_cast
    field_simp
  show g / T.s (u + J) 0 ^ ((S.d : ℤ) ^ J * e) ∈ T.Φ (u + J)
  rw [he]
  exact mul_mem hg (zpow_mem hx e)
theorem schemes_curves_mem_of_submodule_lem_12 (w : S.ι → Ω) (K : IntermediateField ArtinGaloisStruct462 Ω) (hK : linear_recurrence_le_lem w ⊆ K) (j : S.ι)
    (s : Ω) (hs : s ∈ Submodule.span ArtinGaloisStruct462 (Set.range w)) : s / w j ∈ K := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hK ⟨i, j, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, mul_div_assoc]
    exact mul_mem (IntermediateField.algebraMap_mem K c) hx

theorem schemes_curves_exists_of_submodule_lem (w : S.ι → Ω) (s : Ω) (hs : s ∈ Submodule.span ArtinGaloisStruct462 (Set.range w))
    (h : s ≠ 0) : ∃ j, w j ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  clear h
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hc i
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul c x _ hx => rw [hx, smul_zero]

theorem schemes_curves_mem_of_submodule_lem_10 (w : S.ι → Ω) (K : IntermediateField ArtinGaloisStruct462 Ω) (hK : linear_recurrence_le_lem w ⊆ K) (s : Ω)
    (hs : s ∈ Submodule.span ArtinGaloisStruct462 (Set.range w)) (m : ℕ) (P : S.R) (hP : P.IsHomogeneous m) :
    aeval w P / s ^ m ∈ K := by
  rw [aeval_def, eval₂_eq', Finset.sum_div]
  refine sum_mem fun d hd => ?_
  have hdm : ∑ i, d i = m := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.mp hd)
  by_cases hs0 : s = 0
  · subst hs0
    by_cases hm : m = 0
    · subst hm
      have core_arithmetic_exists_lem_828 : ∀ i, d i = 0 := fun i => by
        have := Finset.sum_eq_zero_iff.mp hdm i (Finset.mem_univ i)
        exact this
      have : ∏ i, w i ^ d i = 1 := Finset.prod_eq_one fun i _ => by rw [core_arithmetic_exists_lem_828 i, pow_zero]
      rw [this, pow_zero, mul_one, div_one]
      exact IntermediateField.algebraMap_mem K _
    · rw [zero_pow hm, _root_.div_zero]
      exact zero_mem K
  · obtain ⟨j, hj⟩ := schemes_curves_exists_of_submodule_lem w s hs hs0
    have hsj := schemes_curves_mem_of_submodule_lem_12 w K hK j s hs
    have h1 : ∏ i, (w i / w j) ^ d i = (∏ i, w i ^ d i) / w j ^ m := by
      simp_rw [div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum Finset.univ d (w j), hdm]
    have key : (algebraMap ArtinGaloisStruct462 Ω (P.coeff d) * ∏ i, w i ^ d i) / s ^ m =
        algebraMap ArtinGaloisStruct462 Ω (P.coeff d) * (∏ i, (w i / w j) ^ d i) / (s / w j) ^ m := by
      rw [h1, div_pow]
      field_simp
    rw [key]
    exact div_mem (mul_mem (IntermediateField.algebraMap_mem K _) (prod_mem fun i _ => pow_mem (hK ⟨i, j, rfl⟩) _))
      (pow_mem hsj _)

theorem schemes_curves_prop_lem_1150 (A : Subalgebra ArtinGaloisStruct462 Ω) (w : S.ι → Ω) (hw : ∀ i, IsIntegral A (w i)) (P : S.R) :
    IsIntegral A (aeval w P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply ArtinGaloisStruct462 A Ω a]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hw i)

theorem schemes_curves_eq_lem_174 {P : S.R} (h : P.IsHomogeneous m) : T.IsArtinGaloisMemPred58 u (aeval (T.w u) P) m ∧ T.Int u (aeval (T.w u) P) := by
  refine ⟨?_, schemes_curves_prop_lem_1150 _ (T.w u) (T.abs_exists_lem_172 u) P⟩
  unfold IsArtinGaloisMemPred58 Φ
  rw [zpow_natCast]
  exact schemes_curves_mem_of_submodule_lem_10 (T.w u) _ (fun x hx => subset_adjoin _ _ (Or.inl hx)) (T.s u 0) (T.artin_galois_mem_lem_1372 u 0) m P h
theorem schemes_curves_prop_lem_598 (A B : Type) [CommRing A] [CommRing B] [Algebra A Ω] [Algebra B Ω] (f : A →+* B)
    (hf : ∀ a, algebraMap B Ω (f a) = algebraMap A Ω a) {g : Ω} (hg : IsIntegral A g) : IsIntegral B g := by
  have := IsIntegral.map_of_comp_eq f (RingHom.id Ω) (RingHom.ext fun a => by simp [hf]) hg
  simpa using this

theorem schemes_curves_mem_lem_164 (V : ValuationSubring Ω) {g : Ω} (hg : IsIntegral V g) : g ∈ V := by
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff).mp hg
  exact y.2

theorem schemes_curves_mem_lem_350 (X : Set Ω) (V : ValuationSubring Ω) (hV : Over ArtinGaloisStruct462 V) (hX : X ⊆ V) :
    ∀ x ∈ Algebra.adjoin ArtinGaloisStruct462 X, x ∈ V := by
  intro x hx
  let W : Subalgebra ArtinGaloisStruct462 Ω := { V.toSubring with algebraMap_mem' := hV }
  exact Algebra.adjoin_le (S := W) hX hx

theorem schemes_curves_mem_lem_36 (X : Set Ω) (g : Ω) : IsIntegral (Algebra.adjoin ArtinGaloisStruct462 X) g ↔
    ∀ V : ValuationSubring Ω, Over ArtinGaloisStruct462 V → X ⊆ V → g ∈ V := by
  constructor
  · intro hg V hV hX
    apply schemes_curves_mem_lem_164 V
    let f : Algebra.adjoin ArtinGaloisStruct462 X →+* V :=
      { toFun := fun a => ⟨a.1, schemes_curves_mem_lem_350 X V hV hX a.1 a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact schemes_curves_prop_lem_598 _ _ f (fun _ => rfl) hg
  · intro h
    have hmem : g ∈ (integralClosure (Subring.closure (Set.range (algebraMap ArtinGaloisStruct462 Ω) ∪ X)) Ω).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      intro V
      exact h V.1 (fun c => V.2 (Or.inl ⟨c, rfl⟩)) (fun x hx => V.2 (Or.inr hx))
    have hI : IsIntegral (Subring.closure (Set.range (algebraMap ArtinGaloisStruct462 Ω) ∪ X)) g := hmem
    have hsub : ∀ x ∈ Subring.closure (Set.range (algebraMap ArtinGaloisStruct462 Ω) ∪ X), x ∈ Algebra.adjoin ArtinGaloisStruct462 X := by
      intro x hx
      rw [← Algebra.adjoin_eq_ring_closure] at hx
      exact hx
    let f : Subring.closure (Set.range (algebraMap ArtinGaloisStruct462 Ω) ∪ X) →+* Algebra.adjoin ArtinGaloisStruct462 X :=
      { toFun := fun a => ⟨a.1, hsub a.1 a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact schemes_curves_prop_lem_598 _ _ f (fun _ => rfl) hI

theorem schemes_curves_iff_lem_30 (u : ℕ) (V : ValuationSubring Ω) (hV : Over ArtinGaloisStruct462 V) :
    Set.range (T.s u) ⊆ V ↔ Set.range (T.w u) ⊆ V := by
  constructor
  · rintro h _ ⟨i, rfl⟩
    exact (schemes_curves_mem_lem_36 _ _).mp (T.abs_exists_lem_172 u i) V hV h
  · rintro h _ ⟨a, rfl⟩
    exact schemes_curves_mem_lem_350 _ V hV h _ (Algebra.span_le_adjoin ArtinGaloisStruct462 _ (T.artin_galois_mem_lem_1372 u a))

theorem schemes_curves_iff_lem_190 (u : ℕ) (V : ValuationSubring Ω) (hV : Over ArtinGaloisStruct462 V) :
    Set.range (T.w u) ⊆ V ↔ Set.range (T.w (u + 1)) ⊆ V := by
  constructor
  · intro h
    have happ : ∀ i, aeval (T.w (u + 1)) (S.F i) = T.w u i := fun i => congrFun (T.app u) i
    have core_arithmetic_prop_lem_2620 : ∀ i, T.w (u + 1) (.inl i) ∈ V := by
      have hp := S.pole Ω (T.w (u + 1)) V hV (T.on (u + 1))
      have h1 : valDef_34 V (fun i => aeval (T.w (u + 1)) (S.F (.inl i))) ≤ 1 :=
        Finset.sup_le fun i _ => (V.valuation_le_one_iff _).mpr (by
          show aeval (T.w (u + 1)) (S.F (.inl i)) ∈ V
          rw [happ]; exact h ⟨_, rfl⟩)
      rw [max_eq_left h1] at hp
      have h2 : max 1 (valDef_34 V fun i => T.w (u + 1) (.inl i)) ≤ 1 :=
        calc _ ≤ (max 1 (valDef_34 V fun i => T.w (u + 1) (.inl i))) ^ S.d :=
              le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
          _ = 1 := hp.symm
      intro i
      exact (V.valuation_le_one_iff _).mp ((Finset.le_sup (f := fun i => V.valuation (T.w (u + 1) (.inl i)))
        (Finset.mem_univ i)).trans ((le_max_right _ _).trans h2))
    rintro _ ⟨j, rfl⟩
    rcases j with i | j
    · exact core_arithmetic_prop_lem_2620 i
    · obtain ⟨χ, hχ, hI⟩ := S.integral j
      have h0 := T.on (u + 1) hI
      rw [polyIdealPrimeDef, RingHom.mem_ker] at h0
      let φ : MvPolynomial (Fin S.n) ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] Algebra.adjoin ArtinGaloisStruct462 (Set.range fun i => T.w (u + 1) (.inl i)) :=
        aeval fun i => ⟨T.w (u + 1) (.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
      have hc : ((Algebra.adjoin ArtinGaloisStruct462 (Set.range fun i => T.w (u + 1) (.inl i))).val.comp φ) =
          (aeval (T.w (u + 1))).comp (rename Sum.inl) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [φ]
      have hint : IsIntegral (Algebra.adjoin ArtinGaloisStruct462 (Set.range fun i => T.w (u + 1) (.inl i))) (T.w (u + 1) (.inr j)) := by
        refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hc' : (algebraMap (Algebra.adjoin ArtinGaloisStruct462 (Set.range fun i => T.w (u + 1) (.inl i))) Ω).comp φ.toRingHom =
            (aeval (T.w (u + 1))).toRingHom.comp (rename Sum.inl : MvPolynomial (Fin S.n) ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] _).toRingHom := by
          have := congrArg AlgHom.toRingHom hc
          exact this
        rw [hc']
        have e := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] _).toRingHom
          (aeval (T.w (u + 1))).toRingHom (X (.inr j))
        convert e.symm.trans h0 using 2
        all_goals simp
      exact (schemes_curves_mem_lem_36 _ _).mp hint V hV (by rintro _ ⟨i, rfl⟩; exact core_arithmetic_prop_lem_2620 i)
  · rintro h _ ⟨i, rfl⟩
    rw [← T.app u]
    apply schemes_curves_mem_lem_350 _ V hV h
    show aeval (T.w (u + 1)) (S.F i) ∈ _
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

theorem schemes_curves_iff_lem_142 (u : ℕ) (g : Ω) : T.Int u g ↔ T.Int (u + 1) g := by
  simp only [ArtinGaloisNs1476.Int]
  rw [schemes_curves_mem_lem_36, schemes_curves_mem_lem_36]
  exact forall_congr' fun V => forall_congr' fun hV => by
    rw [schemes_curves_iff_lem_30 T u V hV, schemes_curves_iff_lem_30 T (u + 1) V hV, schemes_curves_iff_lem_190 T u V hV]

theorem abs_iff_lem_152 (u : ℕ) (g : Ω) : T.Int 0 g ↔ T.Int u g := by
  induction u with
  | zero => rfl
  | succ u ih => exact ih.trans (schemes_curves_iff_lem_142 T u g)

theorem artin_galois_iff_lem_806 (u u' : ℕ) (g : Ω) : T.Int u g ↔ T.Int u' g :=
  (abs_iff_lem_152 T u g).symm.trans (abs_iff_lem_152 T u' g)
theorem poly_eq_lem_108 {K L : Type} [Field K] [Field L] [Algebra K L] (f : L) (hf : Transcendental K f)
    {g : L} (hg : g ∈ K⟮f⟯) (M : Polynomial (Polynomial K)) (hM : M.Monic)
    (h : M.eval₂ (Polynomial.aeval f).toRingHom g = 0) : ∃ p : Polynomial K, Polynomial.aeval f p = g := by
  let e := RatFunc.algEquivOfTranscendental f hf
  let ι : RatFunc K →+* L := (K⟮f⟯).val.toRingHom.comp (e : RatFunc K →+* K⟮f⟯)
  have hι : ∀ p : Polynomial K, ι (algebraMap _ _ p) = Polynomial.aeval f p := by
    intro p
    simp [ι, e]
  have h_inj_hyp_116 : Function.Injective ι := ι.injective
  obtain ⟨r, hr⟩ : ∃ r, ι r = g := ⟨e.symm ⟨g, hg⟩, by simp [ι]⟩
  have hcomp : ι.comp (algebraMap (Polynomial K) (RatFunc K)) = (Polynomial.aeval f).toRingHom :=
    RingHom.ext hι
  have hint : IsIntegral (Polynomial K) r := by
    refine ⟨M, hM, h_inj_hyp_116 ?_⟩
    rw [Polynomial.hom_eval₂, hcomp, hr, map_zero]
    exact h
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨p, by rw [← hι, hp, hr]⟩

theorem poly_coeff_prop_lem {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] (P : Polynomial K → Prop)
    (h0 : P 0) (hsub : ∀ a b, P a → P b → P (a - b))
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (c : k) a, P a → P (Polynomial.C (algebraMap k K c) * a)) (q : Polynomial K)
    (hq : ∀ c : k, P (q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X))) (e : ℕ) :
    P (Polynomial.monomial e (q.coeff e)) := by
  classical
  have matrix_linear_le_lem_250 : ∀ a b, P a → P b → P (a + b) := fun a b ha hb => by
    have := hsub a (0 - b) ha (hsub 0 b h0 hb)
    simpa using this
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial K), (∀ i ∈ s, P (f i)) → P (∑ i ∈ s, f i) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact matrix_linear_le_lem_250 _ _ (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))
  have matrix_linear_le_lem_796 : ∀ q : Polynomial K, (∀ c : k, P (q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X))) → P q := by
    intro q hP
    simpa using hP 1
  have key : ∀ N (q : Polynomial K), q.natDegree ≤ N →
      (∀ c : k, P (q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X))) →
      ∀ e, P (Polynomial.monomial e (q.coeff e)) := by
    intro N
    induction N with
    | zero =>
      intro q hq hP e
      have polynomial_rings_eq_lem_774 : P q := matrix_linear_le_lem_796 q hP
      rcases Nat.eq_zero_or_pos e with rfl | he
      · have h2 : Polynomial.monomial 0 (q.coeff 0) = q := by
          rw [Polynomial.monomial_zero_left]
          exact (Polynomial.eq_C_of_natDegree_le_zero hq).symm
        rw [h2]; exact polynomial_rings_eq_lem_774
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact h0
    | succ N ih =>
      intro q hq hP
      set q' := q.comp (Polynomial.C (algebraMap k K 2) * Polynomial.X) -
        Polynomial.C (algebraMap k K (2 ^ (N + 1))) * q with hq'
      have h_step_hyp_40776 : ∀ e, q'.coeff e = (algebraMap k K (2 ^ e - 2 ^ (N + 1))) * q.coeff e := by
        intro e
        simp only [q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
        rw [map_sub, map_pow, map_pow, map_ofNat]
        ring
      have IsPolyCoeffNatDegLePred6 : q'.natDegree ≤ N := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro e he
        rw [h_step_hyp_40776]
        rcases Nat.lt_or_ge (N + 1) e with h | h
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        · have : e = N + 1 := by
            have : N < e := by exact_mod_cast he
            omega
          subst this; simp
      have hP' : ∀ c : k, P (q'.comp (Polynomial.C (algebraMap k K c) * Polynomial.X)) := by
        intro c
        have e1 : q'.comp (Polynomial.C (algebraMap k K c) * Polynomial.X) =
            q.comp (Polynomial.C (algebraMap k K (2 * c)) * Polynomial.X) -
              Polynomial.C (algebraMap k K (2 ^ (N + 1))) *
                q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X) := by
          ext n
          simp only [q', Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp]
          simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
          rw [map_mul, mul_pow]
          ring
        rw [e1]
        exact hsub _ _ (hP _) (polynomial_rings_eq_of_mvpoly_poly_lem_560 _ _ (hP c))
      have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ e, e ≤ N → P (Polynomial.monomial e (q.coeff e)) := by
        intro e he
        have coeff_ne_zero_of_val_lem : (2 : k) ^ e - 2 ^ (N + 1) ≠ 0 := by
          intro h
          have h3 : ((2 ^ e : ℕ) : k) = ((2 ^ (N + 1) : ℕ) : k) := by
            push_cast; exact sub_eq_zero.mp h
          have h4 := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective h3)
          omega
        have h1 := polynomial_rings_eq_of_mvpoly_poly_lem_560 ((2 ^ e - 2 ^ (N + 1))⁻¹) _ (ih q' IsPolyCoeffNatDegLePred6 hP' e)
        convert h1 using 1
        rw [Polynomial.C_mul_monomial, h_step_hyp_40776, ← mul_assoc, ← map_mul, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, map_one, one_mul]
      intro e
      rcases Nat.lt_or_ge (N + 1) e with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact h0
      rcases Nat.lt_or_ge e (N + 1) with h' | h'
      · exact polynomial_rings_le_of_mvpoly_poly_lem_152 e (by omega)
      have he : e = N + 1 := by omega
      subst he
      have hs := Polynomial.as_sum_range' q (N + 2) (by omega)
      rw [Finset.sum_range_succ] at hs
      have h5 : Polynomial.monomial (N + 1) (q.coeff (N + 1)) =
          q - ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (q.coeff i) := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact hs.symm
      rw [h5]
      exact hsub _ _ (matrix_linear_le_lem_796 q hP) (hsum _ _ fun i hi => polynomial_rings_le_of_mvpoly_poly_lem_152 i (by simp at hi; omega))
  exact key _ q le_rfl hq e

theorem schemes_curves_mem_of_submodule_lem_16 {y : Ω} (hy : y ∈ Submodule.span ArtinGaloisStruct462 (Set.range (T.w u))) (i : S.ι) :
    y / T.w u i ∈ T.Φ u := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact subset_adjoin _ _ (Or.inl ⟨j, i, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_div]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, mul_div_assoc]
    exact mul_mem (IntermediateField.algebraMap_mem _ c) hx

theorem schemes_curves_exists_lem_234 (a : Fin (T.t + 1)) : T.s u a / T.s u 0 ∈ T.Φ u := by
  by_cases h0 : T.s u 0 = 0
  · simp [h0]
  obtain ⟨i, hi⟩ : ∃ i, T.w u i ≠ 0 := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    apply h0
    have mvpoly_poly_submodule_exists_lem_6 := T.artin_galois_mem_lem_1372 u 0
    have : Set.range (T.w u) ⊆ ({0} : Set Ω) := by
      rintro _ ⟨j, rfl⟩
      exact coeff_ne_zero_of_val_lem j
    have := Submodule.span_mono (R := ArtinGaloisStruct462) this mvpoly_poly_submodule_exists_lem_6
    simpa using this
  rw [← div_div_div_cancel_right₀ hi]
  exact div_mem (T.schemes_curves_mem_of_submodule_lem_16 (T.artin_galois_mem_lem_1372 u a) i) (T.schemes_curves_mem_of_submodule_lem_16 (T.artin_galois_mem_lem_1372 u 0) i)

theorem schemes_curves_eq_lem_3184 {g : Ω} (hg : g ∈ T.ConvexMeasureNs736 u) (h : T.Int u g) : ∃ c : ℕ →₀ Ω, g = c.sum (fun _ x => x) ∧
    ∀ e, T.Int u (c e) ∧ T.IsArtinGaloisMemPred58 u (c e) e := by
  obtain ⟨matrix_linear_mem_lem_1702, hsup⟩ := T.schemes_curves_eq_lem_3488 u
  have h_ne_zero_hyp_608 : T.s u 0 ≠ 0 := matrix_linear_mem_lem_1702.ne_zero
  let r : Fin (T.t + 1) → T.Φ u := fun a => ⟨T.s u a / T.s u 0, T.schemes_curves_exists_lem_234 a⟩
  have hr : ∀ a, (r a : Ω) * T.s u 0 = T.s u a := fun a => div_mul_cancel₀ _ h_ne_zero_hyp_608
  let ψ : MvPolynomial (Fin (T.t + 1)) ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] Polynomial (T.Φ u) :=
    MvPolynomial.aeval (fun a => Polynomial.C (r a) * Polynomial.X)
  have hψ : ((Polynomial.aeval (T.s u 0)).restrictScalars ArtinGaloisStruct462).comp ψ = MvPolynomial.aeval (T.s u) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [ψ, hr]
  let B := Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))
  let φ : MvPolynomial (Fin (T.t + 1)) ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] B :=
    MvPolynomial.aeval (fun a => ⟨T.s u a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
  have hφ : B.val.comp φ = MvPolynomial.aeval (T.s u) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [φ]
  have h_surj_hyp_32 : Function.Surjective φ := by
    rintro ⟨b, hb⟩
    have hb' : b ∈ (MvPolynomial.aeval (R := ArtinGaloisStruct462) (T.s u)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact hb
    obtain ⟨P, hP⟩ := hb'
    refine ⟨P, Subtype.ext ?_⟩
    show (φ P : Ω) = b
    rw [← hP, ← hφ]
    rfl
  have hcomp : (Polynomial.aeval (T.s u 0)).toRingHom.comp ψ.toRingHom = (algebraMap (↥B) Ω).comp φ.toRingHom := by
    apply RingHom.ext
    intro P
    have h1 := congrArg (fun F => F P) hψ
    have h2 := congrArg (fun F => F P) hφ
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h1 h2
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, ← h2]
    rfl
  obtain ⟨M0, prop_fld_1538, h_step_hyp_52524⟩ := h
  obtain ⟨MatrixLinearNs328, h_step_hyp_46098, -, hM1⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := φ.toRingHom)
    ((Polynomial.lifts_iff_coeff_lifts _).mpr fun n => h_surj_hyp_32 _) prop_fld_1538
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ q : Polynomial (T.Φ u), Polynomial.aeval (T.s u 0) q = g →
      Polynomial.aeval (T.s u 0) (MatrixLinearNs328.eval₂ ψ.toRingHom q) = 0 := by
    intro q hq
    calc Polynomial.aeval (T.s u 0) (MatrixLinearNs328.eval₂ ψ.toRingHom q)
        = (Polynomial.aeval (T.s u 0)).toRingHom (MatrixLinearNs328.eval₂ ψ.toRingHom q) := rfl
      _ = MatrixLinearNs328.eval₂ ((Polynomial.aeval (T.s u 0)).toRingHom.comp ψ.toRingHom)
          ((Polynomial.aeval (T.s u 0)).toRingHom q) := Polynomial.hom_eval₂ _ _ _ _
      _ = MatrixLinearNs328.eval₂ ((algebraMap (↥B) Ω).comp φ.toRingHom) g := by
          rw [hcomp]
          congr 1
      _ = 0 := by
          rw [← Polynomial.eval₂_map, h_step_hyp_46098]
          exact h_step_hyp_52524
  have h_step_hyp_21130 : g ∈ (T.Φ u)⟮T.s u 0⟯ := by
    rw [← IntermediateField.mem_restrictScalars (K := ArtinGaloisStruct462), restrictScalars_adjoin_eq_sup, hsup]
    exact hg
  have hM2 : (MatrixLinearNs328.map ψ.toRingHom).eval₂ (Polynomial.aeval (T.s u 0)).toRingHom g = 0 := by
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.eval₂_map, h_step_hyp_46098]
    exact h_step_hyp_52524
  obtain ⟨p, hp⟩ := poly_eq_lem_108 (T.s u 0) matrix_linear_mem_lem_1702 h_step_hyp_21130 (MatrixLinearNs328.map ψ.toRingHom) (hM1.map _) hM2
  have hinj : Function.Injective (Polynomial.aeval (R := T.Φ u) (T.s u 0)) :=
    (transcendental_iff_injective).mp matrix_linear_mem_lem_1702
  have h_step_hyp_29282 : MatrixLinearNs328.eval₂ ψ.toRingHom p = 0 := hinj (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12 p hp, map_zero])
  let _ : Algebra (MvPolynomial (Fin (T.t + 1)) ArtinGaloisStruct462) (Polynomial (T.Φ u)) := ψ.toRingHom.toAlgebra
  have h_step_hyp_16298 : ∀ c : ArtinGaloisStruct462, IsIntegral (MvPolynomial (Fin (T.t + 1)) ArtinGaloisStruct462)
      (p.comp (Polynomial.C (algebraMap ArtinGaloisStruct462 (T.Φ u) c) * Polynomial.X)) := by
    intro c
    let τ : Polynomial (T.Φ u) →+* Polynomial (T.Φ u) :=
      Polynomial.compRingHom (Polynomial.C (algebraMap ArtinGaloisStruct462 (T.Φ u) c) * Polynomial.X)
    let ρ : MvPolynomial (Fin (T.t + 1)) ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] MvPolynomial (Fin (T.t + 1)) ArtinGaloisStruct462 :=
      MvPolynomial.aeval (fun a => MvPolynomial.C c * MvPolynomial.X a)
    have h_tendsto_hyp_94 : τ.comp ψ.toRingHom = ψ.toRingHom.comp ρ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp [τ, ρ, ψ]
      · intro a
        simp [τ, ρ, ψ]
        ring
    refine ⟨MatrixLinearNs328.map ρ.toRingHom, hM1.map _, ?_⟩
    show Polynomial.eval₂ ψ.toRingHom (τ p) (MatrixLinearNs328.map ρ.toRingHom) = 0
    rw [Polynomial.eval₂_map, ← h_tendsto_hyp_94, ← Polynomial.hom_eval₂, h_step_hyp_29282, map_zero]
  have h_step_hyp_16456 : ∀ e, IsIntegral (MvPolynomial (Fin (T.t + 1)) ArtinGaloisStruct462) (Polynomial.monomial e (p.coeff e)) := by
    intro e
    refine poly_coeff_prop_lem (k := ArtinGaloisStruct462) (fun q => IsIntegral (MvPolynomial (Fin (T.t + 1)) ArtinGaloisStruct462) q)
      isIntegral_zero (fun a b ha hb => ha.sub hb) ?_ p h_step_hyp_16298 e
    intro c a ha
    have hC : Polynomial.C (algebraMap ArtinGaloisStruct462 (T.Φ u) c) =
        algebraMap (MvPolynomial (Fin (T.t + 1)) ArtinGaloisStruct462) (Polynomial (T.Φ u)) (MvPolynomial.C c) := by
      show _ = ψ (MvPolynomial.C c)
      simp [ψ, Polynomial.algebraMap_apply]
    rw [hC]
    exact isIntegral_algebraMap.mul ha
  refine ⟨Finsupp.onFinset p.support (fun e => (p.coeff e : Ω) * T.s u 0 ^ e) ?_, ?_, ?_⟩
  · intro e he
    rw [Polynomial.mem_support_iff]
    intro h0
    apply he
    simp [h0]
  · rw [Finsupp.onFinset_sum _ (fun _ => rfl), ← hp, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
      Polynomial.sum_def]
    rfl
  · intro e
    simp only [Finsupp.onFinset_apply]
    constructor
    · obtain ⟨N, hN, hNe⟩ := h_step_hyp_16456 e
      have h_step_hyp_1882 : N.eval₂ ψ.toRingHom (Polynomial.monomial e (p.coeff e)) = 0 := hNe
      refine ⟨N.map φ.toRingHom, hN.map _, ?_⟩
      have key : (p.coeff e : Ω) * T.s u 0 ^ e =
          (Polynomial.aeval (T.s u 0)).toRingHom (Polynomial.monomial e (p.coeff e)) := by
        simp [Polynomial.aeval_monomial]
      rw [key, Polynomial.eval₂_map, ← hcomp, ← Polynomial.hom_eval₂, h_step_hyp_1882, map_zero]
    · show (p.coeff e : Ω) * T.s u 0 ^ e / T.s u 0 ^ (e : ℤ) ∈ T.Φ u
      rw [zpow_natCast, mul_div_cancel_right₀ _ (pow_ne_zero _ h_ne_zero_hyp_608)]
      exact (p.coeff e).2
theorem schemes_curves_ne_zero_lem_64 (u : ℕ) : T.s u 0 ≠ 0 := (T.schemes_curves_eq_lem_3488 u).1.ne_zero

theorem schemes_curves_ne_zero_lem_104 (u : ℕ) {g : Ω} {e : ℤ} (h : T.IsArtinGaloisMemPred58 u g e) : g ∈ T.ConvexMeasureNs736 u := by
  have hs : T.s u 0 ^ e ≠ 0 := zpow_ne_zero _ (T.schemes_curves_ne_zero_lem_64 u)
  have h1 : g / T.s u 0 ^ e ∈ T.ConvexMeasureNs736 u := T.abs_le_lem_588 u h
  have h2 : T.s u 0 ^ e ∈ T.ConvexMeasureNs736 u := zpow_mem (T.submodule_le_lem_68 u 0) e
  have : g = g / T.s u 0 ^ e * T.s u 0 ^ e := (div_mul_cancel₀ g hs).symm
  rw [this]
  exact mul_mem h1 h2

theorem schemes_curves_eq_lem_1862 (u : ℕ) {g h : Ω} {e f : ℤ} (hg : T.IsArtinGaloisMemPred58 u g e) (hh : T.IsArtinGaloisMemPred58 u h f) : T.IsArtinGaloisMemPred58 u (g * h) (e + f) := by
  unfold IsArtinGaloisMemPred58 at *
  rw [zpow_add₀ (T.schemes_curves_ne_zero_lem_64 u), mul_div_mul_comm]
  exact mul_mem hg hh

theorem schemes_curves_eq_lem_1074 (u : ℕ) {g h : Ω} {e : ℤ} (hg : T.IsArtinGaloisMemPred58 u g e) (hh : T.IsArtinGaloisMemPred58 u h e) : T.IsArtinGaloisMemPred58 u (g + h) e := by
  unfold IsArtinGaloisMemPred58 at *
  rw [add_div]
  exact add_mem hg hh

theorem schemes_curves_eq_lem_566 (u : ℕ) (a : Fin (T.t + 1)) : T.IsArtinGaloisMemPred58 u (T.s u a) 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).mp (T.artin_galois_mem_lem_1372 u a)
  have hP : (∑ i, c i • X i : S.R).IsHomogeneous 1 := by
    apply (mem_homogeneousSubmodule _ _).mp
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X _ _))
  have h := (T.schemes_curves_eq_lem_174 (u := u) hP).1
  have he : aeval (T.w u) (∑ i, c i • X i : S.R) = T.s u a := by
    rw [← hc, map_sum]
    simp [map_smul, aeval_X]
  rw [he] at h
  exact_mod_cast h

theorem schemes_curves_eq_lem_1920 (u : ℕ) : T.IsArtinGaloisMemPred58 u 1 0 := by
  unfold IsArtinGaloisMemPred58
  simp only [zpow_zero, div_one]
  exact one_mem _

theorem abs_eq_lem_988 (u : ℕ) (a : Fin (T.t + 1)) (k : ℕ) : T.IsArtinGaloisMemPred58 u (T.s u a ^ k) (k : ℤ) := by
  induction k with
  | zero => simpa using T.schemes_curves_eq_lem_1920 u
  | succ k ih =>
    rw [pow_succ]
    have := T.schemes_curves_eq_lem_1862 u ih (T.schemes_curves_eq_lem_566 u a)
    exact_mod_cast this

theorem mvpoly_poly_deg_eq_lem_4 (u : ℕ) (α : Fin (T.t + 1) →₀ ℕ) : T.IsArtinGaloisMemPred58 u (aeval (T.s u) (monomial α (1 : ArtinGaloisStruct462))) (α.degree : ℤ) := by
  induction α using Finsupp.induction with
  | zero => simpa using T.schemes_curves_eq_lem_1920 u
  | single_add a k β ha hk ih =>
    have e1 : (monomial (Finsupp.single a k + β) (1 : ArtinGaloisStruct462) : MvPolynomial (Fin (T.t + 1)) ArtinGaloisStruct462) =
        monomial (Finsupp.single a k) 1 * monomial β 1 := by rw [monomial_mul_monomial, one_mul]
    rw [e1, map_mul, ← X_pow_eq_monomial, map_pow, aeval_X, map_add, Finsupp.degree_single]
    have := T.schemes_curves_eq_lem_1862 u (T.abs_eq_lem_988 u a k) ih
    exact_mod_cast this

theorem schemes_curves_eq_zero_of_sum_lem_2 (u : ℕ) (D : Finset ℤ) (x : ℤ → Ω) (hx : ∀ d ∈ D, T.IsArtinGaloisMemPred58 u (x d) d) (hs : ∑ d ∈ D, x d = 0) : ∀ d ∈ D, x d = 0 := by
  set s0 := T.s u 0 with h_step_hyp_37852
  have hs0 : s0 ≠ 0 := T.schemes_curves_ne_zero_lem_64 u
  set m0 : ℤ := -∑ d ∈ D, |d| with hm0
  have hle : ∀ d ∈ D, m0 ≤ d := by
    intro d hd
    have h1 : |d| ≤ ∑ d ∈ D, |d| := Finset.single_le_sum (f := fun d => |d|) (fun i _ => abs_nonneg i) hd
    have h2 := neg_abs_le d
    linarith
  let φ : ℤ → T.Φ u := fun d => if h : d ∈ D then ⟨x d / s0 ^ d, hx d h⟩ else 0
  have hφ : ∀ d ∈ D, ((φ d : T.Φ u) : Ω) = x d / s0 ^ d := by
    intro d hd
    simp [φ, hd]
  let p : Polynomial (T.Φ u) := ∑ d ∈ D, Polynomial.C (φ d) * Polynomial.X ^ (d - m0).toNat
  have hp : Polynomial.aeval s0 p = 0 := by
    have : Polynomial.aeval s0 p = (∑ d ∈ D, x d) * s0 ^ (-m0) := by
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      have h0 : (0 : ℤ) ≤ d - m0 := by linarith [hle d hd]
      have : s0 ^ (d - m0).toNat = s0 ^ (d - m0) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg h0]
      rw [this, IntermediateField.algebraMap_apply, hφ d hd, sub_eq_add_neg, zpow_add₀ hs0]
      field_simp
    rw [this, hs, zero_mul]
  have hp0 : p = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact (T.schemes_curves_eq_lem_3488 u).1 ⟨p, coeff_ne_zero_of_val_lem, hp⟩
  intro d hd
  have hc := congrArg (fun q => Polynomial.coeff q (d - m0).toNat) hp0
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d] at hc
  · simp only [ite_true] at hc
    have h1 := hφ d hd
    rw [hc] at h1
    simp only [ZeroMemClass.coe_zero] at h1
    have := (div_eq_zero_iff.mp h1.symm)
    rcases this with h | h
    · exact h
    · exact absurd h (zpow_ne_zero _ hs0)
  · intro b hb supp_coeff_le_of_mvpoly_poly_lem_80
    rw [if_neg]
    intro heq
    apply supp_coeff_le_of_mvpoly_poly_lem_80
    have h1 : (0 : ℤ) ≤ d - m0 := by linarith [hle d hd]
    have h2 : (0 : ℤ) ≤ b - m0 := by linarith [hle b hb]
    have := congrArg (fun n : ℕ => (n : ℤ)) heq
    simp only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
    linarith
  · intro h; exact absurd hd h


theorem schemes_curves_eq_lem_456 (u : ℕ) :
    (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))).map (T.ConvexMeasureNs736 u).val = Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  rfl

theorem schemes_curves_iff_lem_188 (u : ℕ) (x : T.ConvexMeasureNs736 u) :
    IsIntegral (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) x ↔ T.Int u (x : Ω) := by
  have hmem : ∀ r : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u)),
      ((r : T.ConvexMeasureNs736 u) : Ω) ∈ Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) := by
    intro r
    rw [← T.schemes_curves_eq_lem_456 u]
    exact ⟨r, r.2, rfl⟩
  let f : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u)) →+* Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) :=
    { toFun := fun r => ⟨((r : T.ConvexMeasureNs736 u) : Ω), hmem r⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) => (z : Ω)) h
    · intro r
      have hr : (r : Ω) ∈ (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))).map (T.ConvexMeasureNs736 u).val := by
        rw [T.schemes_curves_eq_lem_456 u]
        exact r.2
      obtain ⟨a, ha, h⟩ := hr
      exact ⟨⟨a, ha⟩, Subtype.ext h⟩
  have hcomp : (algebraMap (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))) Ω).comp f =
      ((T.ConvexMeasureNs736 u).val : T.ConvexMeasureNs736 u →+* Ω).comp (algebraMap (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) (T.ConvexMeasureNs736 u)) := by
    ext r
    rfl
  constructor
  · intro h
    exact IsIntegral.map_of_comp_eq f ((T.ConvexMeasureNs736 u).val : T.ConvexMeasureNs736 u →+* Ω) hcomp h
  · rintro ⟨p, hp, hx⟩
    let e := RingEquiv.ofBijective f hf
    refine ⟨p.map (e.symm : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) →+* Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))),
      hp.map _, ?_⟩
    have coreArithmeticDef_2274 : f.comp (e.symm : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) →+* Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) =
        RingHom.id _ := by
      ext r
      exact congrArg Subtype.val (e.apply_symm_apply r)
    have key : ((T.ConvexMeasureNs736 u).val : T.ConvexMeasureNs736 u →+* Ω)
        ((p.map (e.symm : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) →+* Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u)))).eval₂
          (algebraMap (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) (T.ConvexMeasureNs736 u)) x) = 0 := by
      rw [Polynomial.hom_eval₂, ← hcomp, Polynomial.eval₂_map, RingHom.comp_assoc, coreArithmeticDef_2274, RingHom.comp_id]
      exact hx
    exact ((T.ConvexMeasureNs736 u).val : T.ConvexMeasureNs736 u →+* Ω).injective (by rw [key, map_zero])

open Classical in
theorem submodule_mem_lem_420 (u : ℕ) : ∃ Z : Finset (Ω × ℕ), (∀ p ∈ Z, T.IsArtinGaloisMemPred58 u p.1 p.2) ∧ ∀ g ∈ T.ConvexMeasureNs736 u, T.Int u g →
    g ∈ Submodule.span (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))) ((Z.image Prod.fst : Finset Ω) : Set Ω) := by
  have := T.schemes_curves_iff_lem_14 u
  obtain ⟨CoreArithmeticNs3124, h_diff_hyp⟩ := submodule_iff_of_separable_lem (k := ArtinGaloisStruct462) (T.artinGaloisDef_1286 u)
  have hc : ∀ z : T.ConvexMeasureNs736 u, ∃ c : ℕ →₀ Ω, T.Int u (z : Ω) →
      ((z : Ω) = c.sum (fun _ x => x) ∧ ∀ e, T.Int u (c e) ∧ T.IsArtinGaloisMemPred58 u (c e) e) := by
    intro z
    by_cases h : T.Int u (z : Ω)
    · obtain ⟨c, hc1, norm_le_lem_26⟩ := T.schemes_curves_eq_lem_3184 z.2 h
      exact ⟨c, fun _ => ⟨hc1, norm_le_lem_26⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hc
  have hint : ∀ z ∈ CoreArithmeticNs3124, T.Int u (z : Ω) := fun z hz =>
    (T.schemes_curves_iff_lem_188 u z).1 ((h_diff_hyp z).2 (Submodule.subset_span hz))
  refine ⟨CoreArithmeticNs3124.biUnion (fun z => (c z).support.image (fun e => (c z e, e))), ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨z, hz, e, -, rfl⟩ := hp
    exact ((hc z (hint z hz)).2 e).2
  · have key : ∀ x : T.ConvexMeasureNs736 u, x ∈ Submodule.span (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) (CoreArithmeticNs3124 : Set (T.ConvexMeasureNs736 u)) →
        (x : Ω) ∈ Submodule.span (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)))
          (((CoreArithmeticNs3124.biUnion (fun z => (c z).support.image (fun e => (c z e, e)))).image Prod.fst : Finset Ω) : Set Ω) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rw [(hc x (hint x hx)).1, Finsupp.sum]
        refine Submodule.sum_mem _ (fun e he => Submodule.subset_span ?_)
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨(c x e, e), ⟨x, hx, e, he, rfl⟩, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        have hr : ((r : T.ConvexMeasureNs736 u) : Ω) ∈ Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) := by
          rw [← T.schemes_curves_eq_lem_456 u]
          exact ⟨r, r.2, rfl⟩
        have : ((r • x : T.ConvexMeasureNs736 u) : Ω) =
            (⟨((r : T.ConvexMeasureNs736 u) : Ω), hr⟩ : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))) • ((x : T.ConvexMeasureNs736 u) : Ω) := rfl
        rw [this]
        exact Submodule.smul_mem _ _ hx
    intro g hg hgi
    exact key ⟨g, hg⟩ ((h_diff_hyp _).1 ((T.schemes_curves_iff_lem_188 u ⟨g, hg⟩).2 hgi))

theorem submodule_deg_abs_exists_lem (u : ℕ) {g : Ω} {e : ℤ} (hg : T.IsArtinGaloisMemPred58 u g e) : T.IsArtinGaloisMemPred58 u (-g) e := by
  unfold IsArtinGaloisMemPred58 at *
  rw [neg_div]
  exact neg_mem hg

open Classical in
theorem submodule_deg_abs_exists_lem_2 (u : ℕ) (Z : Finset (Ω × ℕ)) (IsConvexMeasureExistsPred82 : ∀ p ∈ Z, T.IsArtinGaloisMemPred58 u p.1 p.2) {g : Ω} {e : ℤ} (hg : T.IsArtinGaloisMemPred58 u g e)
    (h : g ∈ Submodule.span (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))) ((Z.image Prod.fst : Finset Ω) : Set Ω)) :
    g ∈ Submodule.span ArtinGaloisStruct462 {x | ∃ p ∈ Z, ∃ α : Fin (T.t + 1) →₀ ℕ, (α.degree : ℤ) + p.2 = e ∧
      x = aeval (T.s u) (monomial α (1 : ArtinGaloisStruct462)) * p.1} := by
  let V : ℤ → Submodule ArtinGaloisStruct462 Ω := fun d => Submodule.span ArtinGaloisStruct462 {x | ∃ p ∈ Z, ∃ α : Fin (T.t + 1) →₀ ℕ,
    (α.degree : ℤ) + p.2 = d ∧ x = aeval (T.s u) (monomial α (1 : ArtinGaloisStruct462)) * p.1}
  show g ∈ V e
  have hV : ∀ d, ∀ x ∈ V d, T.IsArtinGaloisMemPred58 u x d := by
    intro d x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, α, hα, rfl⟩ := hx
      rw [← hα]
      exact T.schemes_curves_eq_lem_1862 u (T.mvpoly_poly_deg_eq_lem_4 u α) (IsConvexMeasureExistsPred82 p hp)
    | zero =>
      show (0 : Ω) / _ ∈ T.Φ u
      rw [zero_div]
      exact zero_mem _
    | add x y _ _ hx hy => exact T.schemes_curves_eq_lem_1074 u hx hy
    | smul c x _ hx =>
      unfold IsArtinGaloisMemPred58 at hx ⊢
      rw [smul_div_assoc]
      exact IntermediateField.smul_mem _ hx
  have hS : ∀ a d, ∀ x ∈ V d, T.s u a * x ∈ V (d + 1) := by
    intro a d x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, α, hα, rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨p, hp, α + Finsupp.single a 1, ?_, ?_⟩
      · rw [map_add, Finsupp.degree_single]
        push_cast
        omega
      · rw [monomial_add_single, map_mul, map_pow, aeval_X, pow_one]
        ring
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hx
  let W : Submodule ArtinGaloisStruct462 Ω := ⨆ d, V d
  have h_mem_hyp_1024 : ∀ a, ∀ x ∈ W, T.s u a * x ∈ W := by
    intro a x hx
    exact Submodule.iSup_induction V (motive := fun x => T.s u a * x ∈ W) hx
      (fun d x hx => Submodule.mem_iSup_of_mem (d + 1) (hS a d x hx)) (by simp)
      (fun x y hx hy => by rw [mul_add]; exact add_mem hx hy)
  have h_step_hyp_32752 : ∀ r ∈ Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)), ∀ x ∈ W, r * x ∈ W := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact h_mem_hyp_1024 a
    | algebraMap c =>
      intro x hx
      rw [← Algebra.smul_def]
      exact W.smul_mem c hx
    | add y z _ _ hy hz =>
      intro x hx
      rw [add_mul]
      exact add_mem (hy x hx) (hz x hx)
    | mul y z _ _ hy hz =>
      intro x hx
      rw [mul_assoc]
      exact hy _ (hz x hx)
  have h_mem_hyp_2074 : ∀ x ∈ Submodule.span (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)))
      ((Z.image Prod.fst : Finset Ω) : Set Ω), x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      apply Submodule.mem_iSup_of_mem (p.2 : ℤ)
      apply Submodule.subset_span
      exact ⟨p, hp, 0, by simp, by simp⟩
    | zero => exact W.zero_mem
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact h_step_hyp_32752 r r.2 x hx
  have h_exists_hyp_268 : ∀ x ∈ W, ∃ f : ℤ →₀ Ω, (∀ d, f d ∈ V d) ∧ x = f.sum (fun _ y => y) := by
    intro x hx
    refine Submodule.iSup_induction V (motive := fun x => ∃ f : ℤ →₀ Ω, (∀ d, f d ∈ V d) ∧
      x = f.sum (fun _ y => y)) hx ?_ ?_ ?_
    · intro d x hx
      refine ⟨Finsupp.single d x, fun d' => ?_, by simp [Finsupp.sum_single_index]⟩
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        exact hx
      · exact zero_mem _
    · exact ⟨0, fun _ => by simp, by simp⟩
    · rintro x y ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
      refine ⟨f + f', fun d => by simpa using add_mem (hf d) (hf' d), ?_⟩
      rw [Finsupp.sum_add_index'] <;> simp
  obtain ⟨f, hf, hfg⟩ := h_exists_hyp_268 g (h_mem_hyp_2074 g h)
  have key := T.schemes_curves_eq_zero_of_sum_lem_2 u (insert e f.support) (fun d => f d - if d = e then g else 0) ?_ ?_ e
    (Finset.mem_insert_self _ _)
  · have hfe : f e = g := by simpa [sub_eq_zero] using key
    rw [← hfe]
    exact hf e
  · intro d _
    split_ifs with hd
    · subst hd
      rw [sub_eq_add_neg]
      exact T.schemes_curves_eq_lem_1074 u (hV _ _ (hf _)) (T.submodule_deg_abs_exists_lem u hg)
    · rw [sub_zero]
      exact hV _ _ (hf d)
  · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (insert e f.support) e (fun _ => g)]
    simp only [Finset.mem_insert_self, ite_true, sub_eq_zero]
    rw [hfg, Finsupp.sum]
    exact (Finset.sum_subset (Finset.subset_insert _ _)
      (fun d _ hd => Finsupp.notMem_support_iff.mp hd)).symm

theorem schemes_curves_eq_lem_1802 (u : ℕ) (l : List (Fin (T.t + 1))) : ∃ f : Ω →ₗ[ArtinGaloisStruct462] Ω, ∀ g, f g = deriv_sum_eq_of_coeff_lem (T.D u) l g := by
  refine ⟨{ toFun := fun g => deriv_sum_eq_of_coeff_lem (T.D u) l g, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro x y
    induction l with
    | nil => simp [deriv_sum_eq_of_coeff_lem]
    | cons i l ih => simp only [deriv_sum_eq_of_coeff_lem, List.foldr_cons] at ih ⊢; rw [ih, map_add]
  · intro c x
    induction l with
    | nil => simp [deriv_sum_eq_of_coeff_lem]
    | cons i l ih => simp only [deriv_sum_eq_of_coeff_lem, List.foldr_cons, RingHom.id_apply] at ih ⊢; rw [ih, Derivation.map_smul]

theorem schemes_curves_eq_zero_lem_88 (u : ℕ) (l : List (Fin (T.t + 1))) : deriv_sum_eq_of_coeff_lem (T.D u) l 0 = 0 := by
  obtain ⟨f, hf⟩ := T.schemes_curves_eq_lem_1802 u l
  rw [← hf, map_zero]

theorem schemes_curves_le_of_submodule_lem (M : Submodule ArtinGaloisStruct462 Ω) (hM : 1 ≤ M) {a b : ℕ} (h : a ≤ b) : M ^ a ≤ M ^ b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc M ^ a = M ^ a * 1 := (mul_one _).symm
    _ ≤ M ^ a * M ^ c := mul_le_mul_right (Left.one_le_pow_of_le hM c) _

theorem submodule_lt_lem_14 (u : ℕ) (e : ℤ) : ∃ V : Submodule ArtinGaloisStruct462 Ω, FiniteDimensional ArtinGaloisStruct462 V ∧ (e < 0 → V = ⊥) ∧
    ∀ g, T.Int u g → T.IsArtinGaloisMemPred58 u g e → g ∈ V := by
  classical
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_mem_hyp_2074⟩ := T.submodule_mem_lem_420 u
  refine ⟨Submodule.span ArtinGaloisStruct462 {x | ∃ p ∈ Z, ∃ α : Fin (T.t + 1) →₀ ℕ, (α.degree : ℤ) + p.2 = e ∧
      x = aeval (T.s u) (monomial α (1 : ArtinGaloisStruct462)) * p.1}, ?_, ?_, ?_⟩
  · apply FiniteDimensional.span_of_finite
    let F : Finset (Ω × (Fin (T.t + 1) →₀ ℕ)) := Z.biUnion fun p =>
      ((Finset.univ : Finset (Fin (T.t + 1))).finsuppAntidiag (e - p.2).toNat).image fun α => (p.1, α)
    refine (F.finite_toSet.image fun q => aeval (T.s u) (monomial q.2 (1 : ArtinGaloisStruct462)) * q.1).subset ?_
    rintro x ⟨p, hp, α, hα, rfl⟩
    refine ⟨(p.1, α), ?_, rfl⟩
    simp only [F, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    refine ⟨p, hp, α, ?_, rfl⟩
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    have : α.degree = (e - p.2).toNat := by omega
    rw [← this, Finsupp.degree_eq_sum]
  · intro he
    rw [Submodule.span_eq_bot]
    rintro x ⟨p, -, α, hα, -⟩
    omega
  · intro g hi hh
    exact T.submodule_deg_abs_exists_lem_2 u Z IsConvexMeasureExistsPred82 hh (h_mem_hyp_2074 g (T.schemes_curves_ne_zero_lem_104 u hh) hi)

theorem submodule_mem_lem_188 (u : ℕ) : ∃ Q : Subalgebra ArtinGaloisStruct462 Ω, FiniteDimensional ArtinGaloisStruct462 (Subalgebra.toSubmodule Q) ∧
    ∀ g, T.Int u g → T.IsArtinGaloisMemPred58 u g 0 → g ∈ Q := by
  obtain ⟨V, hV, -, h_mem_hyp_500⟩ := T.submodule_lt_lem_14 u 0
  let Q : Subalgebra ArtinGaloisStruct462 Ω := (T.Φ u).toSubalgebra ⊓
    (integralClosure (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))) Ω).restrictScalars ArtinGaloisStruct462
  have hQ : ∀ g, g ∈ Q ↔ T.Int u g ∧ T.IsArtinGaloisMemPred58 u g 0 := by
    intro g
    simp only [Q, Algebra.mem_inf, Subalgebra.mem_restrictScalars, mem_integralClosure_iff, IsArtinGaloisMemPred58, Int,
      zpow_zero, div_one, IntermediateField.mem_toSubalgebra]
    exact and_comm
  refine ⟨Q, ?_, fun g h1 h2 => (hQ g).2 ⟨h1, h2⟩⟩
  exact Submodule.finiteDimensional_of_le (S₂ := V) fun g hg => h_mem_hyp_500 g ((hQ g).1 hg).1 ((hQ g).1 hg).2

theorem schemes_curves_eq_of_submodule_lem_2 (u n : ℕ) (Q : Subalgebra ArtinGaloisStruct462 Ω) (hQ : ∀ g, T.Int u g → T.IsArtinGaloisMemPred58 u g 0 → g ∈ Q)
    (W : Submodule ArtinGaloisStruct462 Ω) (hW : ∀ (l : List (Fin (T.t + 1))) (g : Ω) (e : ℤ), T.Int u g → T.IsArtinGaloisMemPred58 u g e →
      0 ≤ e → l.length ≤ n → e ≤ 2 * n → deriv_sum_eq_of_coeff_lem (T.D u) l g ∈ W)
    (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) (hL : ∀ p ∈ L, T.Int u p.2.1 ∧ T.IsArtinGaloisMemPred58 u p.2.1 p.2.2)
    (h0 : ∀ p ∈ L, deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1 ≠ 0) (hb : ∀ p ∈ L, p.1.length ≤ n ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 2 * n) :
    (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1).prod ∈
      Subalgebra.toSubmodule Q * (1 ⊔ W) ^ (L.map fun p => p.1.length + p.2.2.toNat).sum := by
  induction L with
  | nil => simpa using Submodule.mul_mem_mul (Subalgebra.one_mem Q) (Submodule.one_le.mp le_sup_left)
  | cons p L ih =>
    have ih' := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) (fun q hq => h0 q (List.mem_cons_of_mem _ hq))
      (fun q hq => hb q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    set k := (L.map fun p => p.1.length + p.2.2.toNat).sum
    have hp := hL p List.mem_cons_self
    have hp0 := h0 p List.mem_cons_self
    have hpb := hb p List.mem_cons_self
    by_cases hc : p.1.length = 0 ∧ p.2.2 = 0
    · have hl : p.1 = [] := List.length_eq_zero_iff.mp hc.1
      have hmem : deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1 ∈ Q := by
        rw [hl]
        exact hQ _ hp.1 (hc.2 ▸ hp.2)
      have : p.1.length + p.2.2.toNat + k = k := by rw [hc.1, hc.2]; simp
      rw [this]
      have h2 := Submodule.mul_mem_mul (show deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1 ∈ Subalgebra.toSubmodule Q from hmem) ih'
      rw [← mul_assoc] at h2
      have h_step_hyp_2524 : Subalgebra.toSubmodule Q * Subalgebra.toSubmodule Q ≤ Subalgebra.toSubmodule Q := by
        simpa using Subalgebra.mul_toSubmodule_le Q Q
      exact mul_le_mul_left h_step_hyp_2524 _ h2
    · have hmem : deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1 ∈ 1 ⊔ W :=
        Submodule.mem_sup_right (hW _ _ _ hp.1 hp.2 hpb.2.1 hpb.1 hpb.2.2)
      have h2 := Submodule.mul_mem_mul hmem ih'
      rw [mul_left_comm, ← pow_succ'] at h2
      have hk : k + 1 ≤ p.1.length + p.2.2.toNat + k := by omega
      exact mul_le_mul_right (schemes_curves_le_of_submodule_lem _ le_sup_left hk) _ h2

theorem schemes_curves_eq_lem_2764 (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) (h : ∀ p ∈ L, 0 ≤ p.2.2) :
    (((L.map fun p => p.1.length + p.2.2.toNat).sum : ℕ) : ℤ) =
      (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum + 2 * (((L.map fun p => p.1.length).sum : ℕ) : ℤ) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h1 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have h2 := h p List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [h1, Int.toNat_of_nonneg h2]
    ring

theorem schemes_curves_le_lem_380 (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) (h : ∀ p ∈ L, 0 ≤ p.2.2) :
    ∀ p ∈ L, p.2.2 ≤ (L.map fun p => p.2.2).sum ∧ p.1.length ≤ (L.map fun p => p.1.length).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    intro p hp
    have h1 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hs : 0 ≤ (L.map fun p => p.2.2).sum :=
      List.sum_nonneg (by simpa using fun c a b hc => h (a, b, c) (List.mem_cons_of_mem _ hc))
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by linarith, by omega⟩
    · have := h1 p hp
      have := h q List.mem_cons_self
      exact ⟨by linarith, by omega⟩

theorem schemes_curves_eq_lem_2818 (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) :
    (L.map fun p => p.2.2).sum = (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum + (((L.map fun p => p.1.length).sum : ℕ) : ℤ) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih]
    ring

theorem schemes_curves_eq_lem_1674 (u n : ℕ) : FiniteDimensional ArtinGaloisStruct462 (T.A u n) := by
  classical
  choose F hF using fun l => T.schemes_curves_eq_lem_1802 u l
  obtain ⟨Q, hQf, hQ⟩ := T.submodule_mem_lem_188 u
  choose V h_step_hyp_4658 h_lt_hyp_1200 h_mem_hyp_500 using fun e : ℤ => T.submodule_lt_lem_14 u e
  let CoreArithmeticNs428 : Finset (List (Fin (T.t + 1))) := (Finset.range (n + 1)).biUnion fun k =>
    (Finset.univ : Finset (Fin k → Fin (T.t + 1))).image List.ofFn
  let W : Submodule ArtinGaloisStruct462 Ω := (Finset.Icc (0 : ℤ) (2 * n) ×ˢ CoreArithmeticNs428).sup fun q => (V q.1).map (F q.2)
  have h_step_hyp_19962 : W.FG := by
    apply Submodule.fg_finset_sup
    intro q _
    exact (Module.Finite.iff_fg.mp (h_step_hyp_4658 q.1)).map _
  have hW : ∀ (l : List (Fin (T.t + 1))) (g : Ω) (e : ℤ), T.Int u g → T.IsArtinGaloisMemPred58 u g e →
      0 ≤ e → l.length ≤ n → e ≤ 2 * n → deriv_sum_eq_of_coeff_lem (T.D u) l g ∈ W := by
    intro l g e hi hh he hl matrix_linear_eq_lem_6442
    have hq : (e, l) ∈ Finset.Icc (0 : ℤ) (2 * n) ×ˢ CoreArithmeticNs428 := by
      rw [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨he, matrix_linear_eq_lem_6442⟩, Finset.mem_biUnion.mpr ⟨l.length, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨l.get, Finset.mem_univ _, List.ofFn_get l⟩⟩⟩
    refine Finset.le_sup (f := fun q => (V q.1).map (F q.2)) hq ?_
    rw [← hF]
    exact Submodule.mem_map_of_mem (h_mem_hyp_500 e g hi hh)
  let M : Submodule ArtinGaloisStruct462 Ω := Subalgebra.toSubmodule Q * (1 ⊔ W) ^ (3 * n)
  have hM : M.FG := (Module.Finite.iff_fg.mp hQf).mul
    (((show (1 : Submodule ArtinGaloisStruct462 Ω).FG from ⟨{1}, by rw [Submodule.one_eq_span]; simp⟩).sup h_step_hyp_19962).pow _)
  have : FiniteDimensional ArtinGaloisStruct462 M := Module.Finite.iff_fg.mpr hM
  refine Submodule.finiteDimensional_of_le (S₂ := M) ?_
  rw [A, Submodule.span_le]
  rintro x ⟨L, hL, hlen, hsum, rfl⟩
  by_cases hz : ∃ p ∈ L, deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1 = 0
  · obtain ⟨p, hp, h0⟩ := hz
    rw [SetLike.mem_coe, List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, h0⟩)]
    exact zero_mem _
  simp only [not_exists, not_and] at hz
  have hpos : ∀ p ∈ L, 0 ≤ p.2.2 := by
    intro p hp
    by_contra hneg
    have hm := h_mem_hyp_500 _ _ (hL p hp).1 (hL p hp).2
    rw [h_lt_hyp_1200 p.2.2 (by omega), Submodule.mem_bot] at hm
    apply hz p hp
    rw [hm]
    exact T.schemes_curves_eq_zero_lem_88 u _
  have hS := T.schemes_curves_eq_lem_2764 L hpos
  have hE := T.schemes_curves_le_lem_380 L hpos
  have h_log_sum_mem_hyp_16 := T.schemes_curves_eq_lem_2818 L
  have hlen' : (((L.map fun p => p.1.length).sum : ℕ) : ℤ) ≤ n := by exact_mod_cast hlen
  have hmem := T.schemes_curves_eq_of_submodule_lem_2 u n Q hQ W hW L hL hz (fun p hp => by
    have h_eq_hyp_6414 := hE p hp
    have hpp := hpos p hp
    refine ⟨le_trans h_eq_hyp_6414.2 hlen, hpp, ?_⟩
    linarith [h_eq_hyp_6414.1])
  refine mul_le_mul_right (schemes_curves_le_of_submodule_lem _ le_sup_left ?_) _ hmem
  have : (((L.map fun p => p.1.length + p.2.2.toNat).sum : ℕ) : ℤ) ≤ 3 * n := by
    rw [hS, hsum]
    linarith
  omega
theorem schemes_curves_ne_zero_lem_196 (u : ℕ) : T.s u 0 ≠ 0 := by
  intro h
  have h1 := T.dual u 0 0
  rw [h, map_zero] at h1
  simp at h1

theorem submodule_iff_lem_156 (u : ℕ) (m : ℤ) : ∃ p : Submodule ArtinGaloisStruct462 Ω, ∀ g, g ∈ p ↔ T.IsArtinGaloisMemPred58 u g m :=
  ⟨(T.Φ u).toSubalgebra.toSubmodule.comap (LinearMap.mulRight ArtinGaloisStruct462 (T.s u 0 ^ m)⁻¹), fun g => by
    simp [ArtinGaloisNs1476.IsArtinGaloisMemPred58, div_eq_mul_inv]⟩

theorem schemes_curves_prop_lem_1350 (u : ℕ) (l : List (Fin (T.t + 1))) (g : Ω) (e : ℤ) (h : T.IsArtinGaloisMemPred58 u g e) :
    T.IsArtinGaloisMemPred58 u (deriv_sum_eq_of_coeff_lem (T.D u) l g) (e - l.length) := by
  induction l with
  | nil => simpa [deriv_sum_eq_of_coeff_lem] using h
  | cons a l ih =>
    show T.IsArtinGaloisMemPred58 u (T.D u a (deriv_sum_eq_of_coeff_lem (T.D u) l g)) (e - ((a :: l).length : ℤ))
    have h2 := T.schemes_curves_ne_zero_lem_60 ih a
    rw [List.length_cons, Nat.cast_succ, ← sub_sub]
    exact h2

theorem schemes_curves_prop_lem_424 (u : ℕ) (a b : Ω) (e f : ℤ) (ha : T.IsArtinGaloisMemPred58 u a e) (hb : T.IsArtinGaloisMemPred58 u b f) :
    T.IsArtinGaloisMemPred58 u (a * b) (e + f) := by
  unfold ArtinGaloisNs1476.IsArtinGaloisMemPred58 at *
  rw [zpow_add₀ (T.schemes_curves_ne_zero_lem_196 u), ← div_mul_div_comm]
  exact mul_mem ha hb

theorem schemes_curves_eq_lem_4084 (u : ℕ) (L : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ L, T.IsArtinGaloisMemPred58 u p.2.1 p.2.2) :
    T.IsArtinGaloisMemPred58 u (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1).prod (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum := by
  induction L with
  | nil => simp [ArtinGaloisNs1476.IsArtinGaloisMemPred58, one_mem]
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact T.schemes_curves_prop_lem_424 u _ _ _ _ (T.schemes_curves_prop_lem_1350 u p.1 p.2.1 p.2.2 (hL p (by simp)))
      (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))

theorem submodule_abs_le_lem_10 (u n m : ℕ) : T.A u n * T.A u m ≤ T.A u (n + m) := by
  unfold ArtinGaloisNs1476.A
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨a, ⟨L, hL, hl, hs, rfl⟩, b, ⟨M, hM, hm, hs', rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨L ++ M, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    exacts [hL p hp, hM p hp]
  · simp only [List.map_append, List.sum_append]
    omega
  · simp only [List.map_append, List.sum_append]
    omega
  · simp [List.map_append, List.prod_append]
theorem schemes_curves_eq_lem_2374 {g : Ω} (h : g ∈ T.A u n) : T.IsArtinGaloisMemPred58 u g n := by
  obtain ⟨p, hp⟩ := T.submodule_iff_lem_156 u n
  rw [← hp]
  unfold ArtinGaloisNs1476.A at h
  refine Submodule.span_le.mpr ?_ h
  rintro x ⟨L, hL, -, hsum, rfl⟩
  rw [SetLike.mem_coe, hp, ← hsum]
  exact T.schemes_curves_eq_lem_4084 u L fun q hq => (hL q hq).2
theorem matrix_linear_iff_lem_1042 {g : Ω} (h : T.Int u g) (h' : T.IsArtinGaloisMemPred58 u g n) : g ∈ T.A u n := by
  unfold ArtinGaloisNs1476.A
  refine Submodule.subset_span ⟨[(([] : List (Fin (T.t + 1))), g, (n : ℤ))], ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨h, h'⟩
  · simp
  · simp
  · simp [deriv_sum_eq_of_coeff_lem]
theorem schemes_curves_eq_zero_of_sum_lem (F : Finset ℕ) (d : ℕ → Ω) (hd : ∀ e ∈ F, T.IsArtinGaloisMemPred58 u (d e) e)
    (hs : ∑ e ∈ F, d e = 0) : ∀ e ∈ F, d e = 0 := by
  classical
  intro e he
  have h0 : T.s u 0 ≠ 0 := by
    intro h0
    apply (T.schemes_curves_eq_lem_3488 u).1
    rw [h0]
    exact isAlgebraic_zero
  let φ : ℕ → T.Φ u := fun e => if h : e ∈ F then ⟨d e / T.s u 0 ^ (e : ℤ), hd e h⟩ else 0
  let p : Polynomial (T.Φ u) := ∑ e ∈ F, Polynomial.monomial e (φ e)
  have hp : Polynomial.aeval (T.s u 0) p = 0 := by
    simp only [p, map_sum, Polynomial.aeval_monomial]
    rw [← hs]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [φ, hb, ↓reduceDIte, zpow_natCast]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hp0 : p = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact (T.schemes_curves_eq_lem_3488 u).1 ⟨p, coeff_ne_zero_of_val_lem, hp⟩
  have hc : p.coeff e = φ e := by
    simp [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, he]
  have h2 : ((φ e : T.Φ u) : Ω) = 0 := by
    rw [← hc, hp0, Polynomial.coeff_zero]
    rfl
  simp only [φ, he, ↓reduceDIte] at h2
  calc d e = d e / T.s u 0 ^ (e : ℤ) * T.s u 0 ^ (e : ℤ) := (div_mul_cancel₀ _ (zpow_ne_zero _ h0)).symm
    _ = 0 := by rw [h2, zero_mul]

theorem schemes_curves_exists_lem_138 {g : Ω} (h : g ∈ T.Φ u) : ∃ (n : ℕ) (a b : Ω), T.Int u a ∧ T.IsArtinGaloisMemPred58 u a n ∧ T.Int u b ∧ T.IsArtinGaloisMemPred58 u b n ∧
    b ≠ 0 ∧ g = a / b := by
  classical
  have hB := T.MatrixLinearStruct10 u
  have := hB.isAlgebraic
  obtain ⟨y, hy0, hyi⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))) g).exists_integral_multiple
  have h_mem_hyp_446 : (y : Ω) ∈ T.ConvexMeasureNs736 u := by
    have hle : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) ≤ (T.ConvexMeasureNs736 u).toSubalgebra := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, rfl⟩
      exact T.submodule_le_lem_68 u a
    exact hle y.2
  have h_mem_hyp_246 : g ∈ T.ConvexMeasureNs736 u := T.abs_le_lem_588 u h
  have hyI : T.Int u (y : Ω) := isIntegral_algebraMap (x := y)
  have h_step_hyp_53204 : T.Int u ((y : Ω) * g) := by
    have := hyi
    rwa [Subalgebra.smul_def] at this
  obtain ⟨c1, hc1, h_ne_zero_hyp_1604⟩ := T.schemes_curves_eq_lem_3184 h_mem_hyp_446 hyI
  obtain ⟨c2, norm_le_lem_26, h_le_hyp_11460⟩ := T.schemes_curves_eq_lem_3184 (mul_mem h_mem_hyp_446 h_mem_hyp_246) h_step_hyp_53204
  let F := c1.support ∪ c2.support
  have e1 : (y : Ω) = ∑ e ∈ F, c1 e := by
    rw [hc1, Finsupp.sum_of_support_subset c1 Finset.subset_union_left _ (fun _ _ => rfl)]
  have e2 : (y : Ω) * g = ∑ e ∈ F, c2 e := by
    rw [norm_le_lem_26, Finsupp.sum_of_support_subset c2 Finset.subset_union_right _ (fun _ _ => rfl)]
  have hsum : ∑ e ∈ F, (c2 e - c1 e * g) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← e1, ← e2, sub_self]
  have hz := T.schemes_curves_eq_zero_of_sum_lem F (fun e => c2 e - c1 e * g) (fun e _ => by
    show (c2 e - c1 e * g) / T.s u 0 ^ (e : ℤ) ∈ T.Φ u
    rw [sub_div, mul_div_right_comm]
    exact sub_mem (h_le_hyp_11460 e).2 (mul_mem (h_ne_zero_hyp_1604 e).2 h)) hsum
  have hy' : (y : Ω) ≠ 0 := fun h' => hy0 (Subtype.ext h')
  have h_ne_zero_hyp_1468 : c1 ≠ 0 := by
    rintro rfl
    apply hy'
    rw [hc1]
    simp
  obtain ⟨e, he⟩ := Finsupp.ne_iff.mp h_ne_zero_hyp_1468
  have matrix_linear_eq_zero_lem_1192 : c1 e ≠ 0 := by simpa using he
  have heF : e ∈ F := Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr matrix_linear_eq_zero_lem_1192)
  have hce : c2 e = c1 e * g := sub_eq_zero.mp (hz e heF)
  refine ⟨e, c2 e, c1 e, (h_le_hyp_11460 e).1, (h_le_hyp_11460 e).2, (h_ne_zero_hyp_1604 e).1, (h_ne_zero_hyp_1604 e).2, matrix_linear_eq_zero_lem_1192, ?_⟩
  rw [hce, mul_div_cancel_left₀ _ matrix_linear_eq_zero_lem_1192]
theorem schemes_curves_eq_zero_lem_138 (X : Set Ω) (D : Derivation ArtinGaloisStruct462 Ω Ω) (hD : ∀ x ∈ X, D x = 0) :
    ∀ x ∈ adjoin ArtinGaloisStruct462 X, D x = 0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem schemes_curves_mem_lem_308 (X : Set Ω) (F : IntermediateField ArtinGaloisStruct462 Ω) (h_eq_hyp_9686 : X ⊆ F) (D : Derivation ArtinGaloisStruct462 Ω Ω)
    (hD : ∀ x ∈ X, D x ∈ F) : ∀ x ∈ adjoin ArtinGaloisStruct462 X, D x ∈ F := by
  have hle : adjoin ArtinGaloisStruct462 X ≤ F := adjoin_le_iff.mpr h_eq_hyp_9686
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap x => rw [D.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx ih =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem (hle hx)) 2)) ih
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (hle hx) ihy) (mul_mem (hle hy) ihx)

theorem poly_deriv_mem_lem_6 (K F : IntermediateField ArtinGaloisStruct462 Ω) (D : Derivation ArtinGaloisStruct462 Ω Ω)
    (hK : ∀ x ∈ K, D x ∈ F) (x : Ω) (hx : x ∈ F) (p : Polynomial K) :
    D (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * D x ∈ F := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := add_mem hp hq
    simp only [map_add, Polynomial.derivative_add]
    convert h using 1
    ring
  | monomial n a =>
    have ha : D (algebraMap K Ω a) ∈ F := hK _ (by simp)
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    convert mul_mem (pow_mem hx n) ha using 1
    ring

theorem poly_deriv_eq_lem_116 (K : IntermediateField ArtinGaloisStruct462 Ω) (D : Derivation ArtinGaloisStruct462 Ω Ω)
    (hK : ∀ x ∈ K, D x = 0) (x : Ω) (p : Polynomial K) :
    D (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.derivative_add, hp, hq]
    ring
  | monomial n a =>
    have ha : D (algebraMap K Ω a) = 0 := hK _ (by simp)
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, ha]
    ring

theorem poly_mem_lem_6 (K F : IntermediateField ArtinGaloisStruct462 Ω) (h_le_hyp_5402 : K ≤ F) (x : Ω) (hx : x ∈ F)
    (p : Polynomial K) : Polynomial.aeval x p ∈ F := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (h_le_hyp_5402 (by simp)) (pow_mem hx n)

theorem poly_deriv_ne_zero_lem_16 (K : IntermediateField ArtinGaloisStruct462 Ω) (hA : Algebra.IsAlgebraic K Ω) (x : Ω) :
    Polynomial.aeval x (Polynomial.derivative (minpoly K x)) ≠ 0 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 Ω).injective
  have : CharZero K := RingHom.charZero (algebraMap K Ω)
  have := hA
  have : Algebra.IsSeparable K Ω := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact (Algebra.IsSeparable.isSeparable K x).aeval_derivative_ne_zero (minpoly.aeval K x)

theorem schemes_curves_eq_zero_lem_26 (K : IntermediateField ArtinGaloisStruct462 Ω) (hA : Algebra.IsAlgebraic K Ω) (D : Derivation ArtinGaloisStruct462 Ω Ω)
    (hK : ∀ x ∈ K, D x = 0) (x : Ω) : D x = 0 := by
  have h := poly_deriv_eq_lem_116 K D hK x (minpoly K x)
  rw [minpoly.aeval, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (poly_deriv_ne_zero_lem_16 K hA x)

theorem schemes_curves_mem_lem_122 (K F : IntermediateField ArtinGaloisStruct462 Ω) (h_le_hyp_5402 : K ≤ F) (hA : Algebra.IsAlgebraic K Ω)
    (D : Derivation ArtinGaloisStruct462 Ω Ω) (hK : ∀ x ∈ K, D x ∈ F) : ∀ x ∈ F, D x ∈ F := by
  intro x hx
  have h := poly_deriv_mem_lem_6 K F D hK x hx (minpoly K x)
  rw [minpoly.aeval, map_zero, zero_sub, neg_mem_iff] at h
  have hq := poly_mem_lem_6 K F h_le_hyp_5402 x hx (Polynomial.derivative (minpoly K x))
  have coeff_ne_zero_of_val_lem := poly_deriv_ne_zero_lem_16 K hA x
  have e : D x = (Polynomial.aeval x (Polynomial.derivative (minpoly K x)))⁻¹ *
      (Polynomial.aeval x (Polynomial.derivative (minpoly K x)) * D x) := by
    rw [← mul_assoc, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, one_mul]
  rw [e]
  exact mul_mem (inv_mem hq) h

theorem sum_mem_lem_72 (ι : Type) (s : Finset ι) (f : ι → Derivation ArtinGaloisStruct462 Ω Ω) (y : Ω) :
    (∑ c ∈ s, f c) y = ∑ c ∈ s, f c y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem sum_eq_lem_580 (u v : ℕ) (a : Fin (T.t + 1)) (x : Ω) :
    T.D u a x = ∑ c, T.D u a (T.s v c) * T.D v c x := by
  let E : Derivation ArtinGaloisStruct462 Ω Ω := T.D u a - ∑ c, (T.D u a (T.s v c)) • T.D v c
  have hE : ∀ y, E y = T.D u a y - ∑ c, T.D u a (T.s v c) * T.D v c y := by
    intro y
    simp only [E, Derivation.sub_apply, sum_mem_lem_72, Derivation.smul_apply, smul_eq_mul]
  have h0 : ∀ y ∈ Set.range (T.s v), E y = 0 := by
    rintro _ ⟨c', rfl⟩
    rw [hE]
    simp [T.dual]
  have h1 := schemes_curves_eq_zero_lem_138 (Set.range (T.s v)) E h0
  have h2 := schemes_curves_eq_zero_lem_26 _ (T.MatrixLinearStruct10 v).isAlgebraic_field E h1 x
  rw [hE, sub_eq_zero] at h2
  exact h2

theorem schemes_curves_mem_lem_320 (v : ℕ) (c : Fin (T.t + 1)) (x : Ω) (hx : x ∈ T.ConvexMeasureNs736 v) : T.D v c x ∈ T.ConvexMeasureNs736 v := by
  have hsub : Set.range (T.s v) ⊆ (T.ConvexMeasureNs736 v : Set Ω) := by
    rintro _ ⟨c', rfl⟩
    exact T.submodule_le_lem_68 v c'
  have h_le_hyp_5402 : adjoin ArtinGaloisStruct462 (Set.range (T.s v)) ≤ T.ConvexMeasureNs736 v := adjoin_le_iff.mpr hsub
  refine schemes_curves_mem_lem_122 _ _ h_le_hyp_5402 (T.MatrixLinearStruct10 v).isAlgebraic_field (T.D v c) ?_ x hx
  refine schemes_curves_mem_lem_308 _ _ hsub (T.D v c) ?_
  rintro _ ⟨c', rfl⟩
  rw [T.dual]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem submodule_abs_exists_lem_70 (v : ℕ) (m m' : ℤ) (k k' : ℕ) (x : Ω) (hm : m = m') (hk : k = k')
    (hx : x ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod}) : x ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m' ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  subst hm; subst hk; exact hx

theorem submodule_abs_exists_lem_20 (v : ℕ) (m : ℤ) (k k' : ℕ) (h : k ≤ k') : Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} ≤ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.span_mono
  rintro x ⟨L, h1, h2, h3, h4⟩
  exact ⟨L, h1, h2.trans h, h3, h4⟩

theorem submodule_abs_exists_lem_72 (v : ℕ) (L1 L2 : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ L1, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) (hL' : ∀ p ∈ L2, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) :
    (L1.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod * (L2.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod ∈
      Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((L1.map fun p => p.1.length).sum + (L2.map fun p => p.1.length).sum) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((L1.map fun p => p.2.2 - (p.1.length : ℤ)).sum + (L2.map fun p => p.2.2 - (p.1.length : ℤ)).sum) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.subset_span
  refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hL p h
    · exact hL' p h
  · simp only [List.map_append, List.sum_append, le_refl]
  · simp only [List.map_append, List.sum_append]
  · simp only [List.map_append, List.prod_append]

theorem submodule_abs_exists_lem_48 (v : ℕ) (m m' : ℤ) (k k' : ℕ) (x y : Ω) (hx : x ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod})
    (hy : y ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m' ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod}) : x * y ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (k + k') ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m + m') ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    induction hy using Submodule.span_induction with
    | mem y hy' =>
      obtain ⟨L, h1, h2, h3, rfl⟩ := hx'
      obtain ⟨L', h_eq_hyp_8490, h2', h_eq_hyp_9622, rfl⟩ := hy'
      have h4 := submodule_abs_exists_lem_72 T v L L' h1 h_eq_hyp_8490
      have h5 := submodule_abs_exists_lem_70 T v _ (m + m') _ _ _ (by rw [h3, h_eq_hyp_9622]) rfl h4
      exact submodule_abs_exists_lem_20 T v (m + m') _ (k + k') (Nat.add_le_add h2 h2') h5
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  | zero => simp
  | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul r x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

theorem submodule_abs_exists_lem_68 (v : ℕ) : (1 : Ω) ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 0 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = 0 ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.subset_span
  exact ⟨[], by simp, by simp, by simp, by simp⟩

theorem submodule_abs_exists_lem_24 (v : ℕ) (l : List (Fin (T.t + 1))) (f : Ω) (e : ℤ) (hI : T.Int v f) (hH : T.IsArtinGaloisMemPred58 v f e) :
    deriv_sum_eq_of_coeff_lem (T.D v) l f ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ l.length ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (e - (l.length : ℤ)) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.subset_span
  refine ⟨[(l, f, e)], ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨hI, hH⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, le_refl]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem submodule_abs_exists_lem_44 (v : ℕ) (c : Fin (T.t + 1)) (L1 : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ L1, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) :
    T.D v c (L1.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod ∈
      Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((L1.map fun p => p.1.length).sum + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((L1.map fun p => p.2.2 - (p.1.length : ℤ)).sum - 1) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  induction L1 with
  | nil => simp
  | cons p L1 ih =>
    have hp := hL p (by simp)
    have ih' := ih (fun q hq => hL q (by simp [hq]))
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Derivation.leibniz]
    apply add_mem
    · have h1 := submodule_abs_exists_lem_24 T v p.1 p.2.1 p.2.2 hp.1 hp.2
      have := submodule_abs_exists_lem_48 T v (p.2.2 - (p.1.length : ℤ)) ((L1.map fun p => p.2.2 - (p.1.length : ℤ)).sum - 1)
        p.1.length ((L1.map fun p => p.1.length).sum + 1) _ _ h1 ih'
      rw [smul_eq_mul]
      refine submodule_abs_exists_lem_70 T v _ _ _ _ _ ?_ ?_ this
      · ring
      · omega
    · have hg : T.D v c (deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1) * (L1.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod ∈
          Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((((c :: p.1, p.2.1, p.2.2) :: L1).map fun p => p.1.length).sum) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((((c :: p.1, p.2.1, p.2.2) :: L1).map fun p => p.2.2 - (p.1.length : ℤ)).sum) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
        apply Submodule.subset_span
        refine ⟨(c :: p.1, p.2.1, p.2.2) :: L1, ?_, le_rfl, rfl, rfl⟩
        intro q hq
        rcases List.mem_cons.mp hq with h | h
        · subst h; exact hp
        · exact hL q (by simp [h])
      rw [smul_eq_mul, mul_comm]
      refine submodule_abs_exists_lem_70 T v _ _ _ _ _ ?_ ?_ hg
      · simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; ring
      · simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem submodule_abs_exists_lem_88 (v : ℕ) (c : Fin (T.t + 1)) (m : ℤ) (k : ℕ) (x : Ω) (hx : x ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod}) :
    T.D v c x ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (k + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m - 1) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨L, h1, h2, h3, rfl⟩ := hx'
    have := submodule_abs_exists_lem_44 T v c L h1
    exact submodule_abs_exists_lem_20 T v (m - 1) _ _ (by omega) (submodule_abs_exists_lem_70 T v _ (m - 1) _ _ _ (by rw [h3]) rfl this)
  | zero => simp
  | add x z _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul r x _ h => rw [Derivation.map_smul]; exact Submodule.smul_mem _ r h

theorem submodule_abs_exists_lem_60 (v : ℕ) (m : ℤ) (k : ℕ) (x : Ω) (n : ℕ) (hx : x ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod}) :
    x ^ n ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (n * k) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (n * m) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact submodule_abs_exists_lem_70 T v 0 _ 0 _ 1 (by simp) (by simp) (submodule_abs_exists_lem_68 T v)
  | succ n ih =>
    rw [pow_succ]
    refine submodule_abs_exists_lem_70 T v _ _ _ _ _ ?_ ?_ (submodule_abs_exists_lem_48 T v (n * m) m (n * k) k _ _ ih hx)
    · push_cast; ring
    · ring

theorem submodule_abs_prod_exists_lem (v : ℕ) (ι : Type) (s : Finset ι) (f : ι → Ω) (δ : ι → ℤ) (len : ι → ℕ)
    (h : ∀ i ∈ s, f i ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (len i) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (δ i) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod}) :
    (∏ i ∈ s, f i) ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (∑ i ∈ s, len i) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (∑ i ∈ s, δ i) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact submodule_abs_exists_lem_70 T v 0 _ 0 _ 1 (by simp) (by simp) (submodule_abs_exists_lem_68 T v)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact submodule_abs_exists_lem_48 T v (δ i) (∑ i ∈ s, δ i) (len i) (∑ i ∈ s, len i) _ _ (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem submodule_det_exists_of_matrix_lem (v : ℕ) (N : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (h : ∀ c a, N c a ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 1 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = δ ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod}) : N.det ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ (fun σ _ => ?_)
  have hp := submodule_abs_prod_exists_lem T v (Fin (T.t + 1)) Finset.univ (fun i => N (σ i) i) (fun _ => δ) (fun _ => 1)
    (fun i _ => h (σ i) i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, nsmul_eq_mul] at hp
  rw [Units.smul_def]
  exact zsmul_mem hp _

theorem submodule_abs_exists_of_matrix_lem_2 (v : ℕ) (N : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (h : ∀ c a, N c a ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 1 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = δ ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod}) (a c : Fin (T.t + 1)) :
    N.adjugate a c ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Submodule.sum_mem _ (fun σ _ => ?_)
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  set i0 := σ.symm c with matrix_linear_eq_zero_lem_1390
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have h1 : (N.updateRow c (Pi.single a 1)) (σ i0) i0 ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 0 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = 0 ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
    have hs : σ i0 = c := by simp [matrix_linear_eq_zero_lem_1390]
    rw [hs, Matrix.updateRow_self]
    by_cases ha : i0 = a
    · subst ha; simpa using submodule_abs_exists_lem_68 T v
    · rw [Pi.single_eq_of_ne ha]; exact zero_mem _
  have hp := submodule_abs_prod_exists_lem T v (Fin (T.t + 1)) (Finset.univ.erase i0)
    (fun i => (N.updateRow c (Pi.single a 1)) (σ i) i) (fun _ => δ) (fun _ => 1) (fun i hi => by
      have coeff_ne_zero_of_val_lem : σ i ≠ c := by
        intro hc; apply (Finset.mem_erase.1 hi).1; rw [matrix_linear_eq_zero_lem_1390, ← hc]; simp
      simp only [Matrix.updateRow_ne coeff_ne_zero_of_val_lem]; exact h (σ i) i)
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul, mul_one, nsmul_eq_mul] at hp
  have := submodule_abs_exists_lem_48 T v 0 _ 0 _ _ _ h1 hp
  simpa using this

theorem submodule_abs_exists_lem_62 (v : ℕ) (m m' : ℤ) (k k' : ℕ) (x : Ω) (hx : x ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod}) (hm : m = m')
    (hk : k = k') : x ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m' ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  subst hm hk; exact hx

theorem schemes_curves_prop_of_submodule_matrix_lem (u v : ℕ) (ideal_zmod_eventually_lem : Ω) (A : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (hrel : ∀ a x, ideal_zmod_eventually_lem * T.D u a x = ∑ c, A a c * T.D v c x)
    (hj0 : ideal_zmod_eventually_lem ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod})
    (hA : ∀ a c, A a c ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod}) (a : Fin (T.t + 1)) (k : ℕ) (y : Ω) (m : ℤ) (l : ℕ)
    (hy : ideal_zmod_eventually_lem ^ (2 * k) * y ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ l ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod}) :
    ideal_zmod_eventually_lem ^ (2 * k + 2) * T.D u a y ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (l + (2 * T.t + 2)) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m + (((2 * T.t + 1 : ℕ) : ℤ) * δ - 1)) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  have key : ideal_zmod_eventually_lem ^ (2 * k + 2) * T.D u a y = ideal_zmod_eventually_lem * (ideal_zmod_eventually_lem * T.D u a (ideal_zmod_eventually_lem ^ (2 * k) * y)) -
      ((2 * k : ℕ) : Ω) * ((ideal_zmod_eventually_lem ^ (2 * k) * y) * (ideal_zmod_eventually_lem * T.D u a ideal_zmod_eventually_lem)) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    rcases k with _ | k
    · simp; ring
    · simp only [smul_eq_mul, nsmul_eq_mul]
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [this]; push_cast; ring
  rw [key, hrel a, hrel a]
  apply sub_mem
  · refine T.submodule_abs_exists_lem_62 v (((T.t + 1 : ℕ) * δ) + ((T.t : ℕ) * δ + (m - 1))) _ ((T.t + 1) + (T.t + (l + 1))) _ _ ?_ ?_ ?_
    · apply T.submodule_abs_exists_lem_48 v _ _ _ _ _ _ hj0
      apply Submodule.sum_mem
      intro c _
      exact T.submodule_abs_exists_lem_48 v _ _ _ _ _ _ (hA a c) (T.submodule_abs_exists_lem_88 v c _ _ _ hy)
    · push_cast; ring
    · ring
  · have h1 : ideal_zmod_eventually_lem ^ (2 * k) * y * ∑ c, A a c * T.D v c ideal_zmod_eventually_lem ∈
        Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (l + (T.t + (T.t + 1 + 1))) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m + ((T.t : ℕ) * δ + ((T.t + 1 : ℕ) * δ - 1))) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
      apply T.submodule_abs_exists_lem_48 v _ _ _ _ _ _ hy
      apply Submodule.sum_mem
      intro c _
      exact T.submodule_abs_exists_lem_48 v _ _ _ _ _ _ (hA a c) (T.submodule_abs_exists_lem_88 v c _ _ _ hj0)
    have h2 := nsmul_mem h1 (2 * k)
    rw [nsmul_eq_mul] at h2
    refine T.submodule_abs_exists_lem_62 v _ _ _ _ _ h2 ?_ ?_
    · push_cast; ring
    · ring

theorem schemes_curves_prop_of_submodule_matrix_lem_4 (u v : ℕ) (ideal_zmod_eventually_lem : Ω) (A : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (hrel : ∀ a x, ideal_zmod_eventually_lem * T.D u a x = ∑ c, A a c * T.D v c x)
    (hj0 : ideal_zmod_eventually_lem ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod})
    (hA : ∀ a c, A a c ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod}) (f : Ω) (e : ℤ) (hI : T.Int v f) (hH : T.IsArtinGaloisMemPred58 v f e) (l : List (Fin (T.t + 1))) :
    ideal_zmod_eventually_lem ^ (2 * l.length) * deriv_sum_eq_of_coeff_lem (T.D u) l f ∈
      Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (l.length * (2 * T.t + 2)) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (e + (l.length : ℤ) * (((2 * T.t + 1 : ℕ) : ℤ) * δ - 1)) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  induction l with
  | nil =>
    have h := T.submodule_abs_exists_lem_24 v [] f e hI hH
    have e1 : ideal_zmod_eventually_lem ^ (2 * ([] : List (Fin (T.t + 1))).length) * deriv_sum_eq_of_coeff_lem (T.D u) [] f = deriv_sum_eq_of_coeff_lem (T.D v) [] f := by
      simp [deriv_sum_eq_of_coeff_lem]
    rw [e1]
    refine T.submodule_abs_exists_lem_62 v _ _ _ _ _ h ?_ ?_
    · simp
    · simp
  | cons a l ih =>
    have h := T.schemes_curves_prop_of_submodule_matrix_lem u v ideal_zmod_eventually_lem A δ hrel hj0 hA a l.length _ _ _ ih
    have e1 : ideal_zmod_eventually_lem ^ (2 * (a :: l).length) * deriv_sum_eq_of_coeff_lem (T.D u) (a :: l) f =
        ideal_zmod_eventually_lem ^ (2 * l.length + 2) * T.D u a (deriv_sum_eq_of_coeff_lem (T.D u) l f) := by
      rw [List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 2 by ring]; rfl
    rw [e1]
    refine T.submodule_abs_exists_lem_62 v _ _ _ _ _ h ?_ ?_
    · rw [List.length_cons]; push_cast; ring
    · rw [List.length_cons]; ring

theorem schemes_curves_prop_of_submodule_matrix_lem_2 (u v : ℕ) (ideal_zmod_eventually_lem : Ω) (A : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (hrel : ∀ a x, ideal_zmod_eventually_lem * T.D u a x = ∑ c, A a c * T.D v c x)
    (hj0 : ideal_zmod_eventually_lem ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod})
    (hA : ∀ a c, A a c ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod}) (Dg : ℤ) (hI : ∀ f, T.Int u f → T.Int v f)
    (hH : ∀ f e, T.IsArtinGaloisMemPred58 u f e → T.IsArtinGaloisMemPred58 v f (Dg * e)) (CoreArithmeticNs428 : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ CoreArithmeticNs428, T.Int u p.2.1 ∧ T.IsArtinGaloisMemPred58 u p.2.1 p.2.2) :
    ideal_zmod_eventually_lem ^ (2 * (CoreArithmeticNs428.map fun p => p.1.length).sum) * (CoreArithmeticNs428.map fun p => deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1).prod ∈
      Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((CoreArithmeticNs428.map fun p => p.1.length).sum * (2 * T.t + 2)) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (Dg * (CoreArithmeticNs428.map fun p => p.2.2 - (p.1.length : ℤ)).sum + ((CoreArithmeticNs428.map fun p => p.1.length).sum : ℤ) * (Dg + (((2 * T.t + 1 : ℕ) : ℤ) * δ - 1))) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
  induction CoreArithmeticNs428 with
  | nil =>
    have h := T.submodule_abs_exists_lem_68 v
    have e1 : ideal_zmod_eventually_lem ^ (2 * (([] : List (List (Fin (T.t + 1)) × Ω × ℤ)).map fun p => p.1.length).sum) *
        (([] : List (List (Fin (T.t + 1)) × Ω × ℤ)).map fun p => deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1).prod = 1 := by simp
    rw [e1]
    refine T.submodule_abs_exists_lem_62 v _ _ _ _ _ h ?_ ?_
    · simp
    · simp
  | cons p CoreArithmeticNs428 ih =>
    have h1 := T.schemes_curves_prop_of_submodule_matrix_lem_4 u v ideal_zmod_eventually_lem A δ hrel hj0 hA p.2.1 (Dg * p.2.2) (hI _ (hL p (by simp)).1)
      (hH _ _ (hL p (by simp)).2) p.1
    have h2 := ih (fun q hq => hL q (by simp [hq]))
    have h3 := T.submodule_abs_exists_lem_48 v _ _ _ _ _ _ h1 h2
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [show ideal_zmod_eventually_lem ^ (2 * (p.1.length + (CoreArithmeticNs428.map fun p => p.1.length).sum)) *
        (deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1 * (CoreArithmeticNs428.map fun p => deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1).prod) =
        (ideal_zmod_eventually_lem ^ (2 * p.1.length) * deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1) *
        (ideal_zmod_eventually_lem ^ (2 * (CoreArithmeticNs428.map fun p => p.1.length).sum) * (CoreArithmeticNs428.map fun p => deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1).prod) by
      rw [mul_add, pow_add]; ring]
    refine T.submodule_abs_exists_lem_62 v _ _ _ _ _ h3 ?_ ?_
    · push_cast; ring
    · ring

theorem schemes_curves_eq_lem_2202 (u : ℕ) (a : Fin (T.t + 1)) : T.Int u (T.s u a) ∧ T.IsArtinGaloisMemPred58 u (T.s u a) 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).1 (T.artin_galois_mem_lem_1372 u a)
  have hP : (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => MvPolynomial.isHomogeneous_C_mul_X (c i) i)
  have h := T.schemes_curves_eq_lem_174 (u := u) hP
  have e1 : aeval (T.w u) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R) = T.s u a := by
    rw [← hc]; simp [Algebra.smul_def]
  rw [e1] at h
  exact ⟨h.2, by exact_mod_cast h.1⟩

theorem schemes_curves_exists_lem_140 (b : ℕ) : ∃ C, ∀ u, ∃ j ∈ T.ConvexMeasureNs736 (u + b), j ≠ 0 ∧ ∀ n, ∀ g ∈ T.A u n, j ^ n * g ∈ T.A (u + b) (C * n) := by
  refine ⟨((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2), fun u => ?_⟩
  set v := u + b with core_arithmetic_eq_lem_15176
  let N : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω := fun c a => T.D v c (T.s u a)
  let M : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω := fun a c => T.D u a (T.s v c)
  have hMN : M * N = 1 := by
    ext a a'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, N]
    rw [← T.sum_eq_lem_580 u v a (T.s u a')]
    exact T.dual u a a'
  have diff_det_eq_of_matrix_lem_6 : N.det ≠ 0 := by
    have h := congrArg Matrix.det hMN
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact right_ne_zero_of_mul_eq_one h
  have hadj : N.adjugate = N.det • M := by
    have h1 : N * M = 1 := mul_eq_one_comm.mp hMN
    calc N.adjugate = N.adjugate * (N * M) := by rw [h1, Matrix.mul_one]
      _ = (N.adjugate * N) * M := by rw [Matrix.mul_assoc]
      _ = N.det • M := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hrel : ∀ a x, N.det * T.D u a x = ∑ c, N.adjugate a c * T.D v c x := by
    intro a x
    rw [T.sum_eq_lem_580 u v a x, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hadj, Matrix.smul_apply, smul_eq_mul]
    simp only [M]; ring
  set δ : ℤ := (S.d : ℤ) ^ b - 1 with hδ
  have h_step_hyp_29630 : ∀ f e, T.IsArtinGaloisMemPred58 u f e → T.IsArtinGaloisMemPred58 v f ((S.d : ℤ) ^ b * e) := by
    intro f e hf
    have h := T.schemes_curves_ne_zero_lem_140 hf b
    push_cast at h
    exact h
  have hN : ∀ c a, N c a ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 1 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = δ ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
    intro c a
    obtain ⟨hI, hH⟩ := T.schemes_curves_eq_lem_2202 u a
    have h := T.submodule_abs_exists_lem_24 v [c] (T.s u a) _ ((T.artin_galois_iff_lem_806 u v _).1 hI) (h_step_hyp_29630 _ _ hH)
    refine T.submodule_abs_exists_lem_62 v _ _ _ _ _ h ?_ ?_
    · simp [hδ]
    · simp
  have hj0 := T.submodule_det_exists_of_matrix_lem v N δ hN
  have hA := T.submodule_abs_exists_of_matrix_lem_2 v N δ hN
  have hs0 : T.s v 0 ≠ 0 := (T.MatrixLinearStruct10 v).1.ne_zero 0
  have hsB : T.s v 0 ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 0 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = 1 ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod} := by
    have h := T.submodule_abs_exists_lem_24 v [] (T.s v 0) 1 (T.schemes_curves_eq_lem_2202 v 0).1 (T.schemes_curves_eq_lem_2202 v 0).2
    exact T.submodule_abs_exists_lem_62 v _ _ _ _ _ h (by simp) (by simp)
  refine ⟨N.det ^ 2 * T.s v 0 ^ (4 * (T.t + 1)), ?_, ?_, ?_⟩
  · have hE : ∀ c a, N c a ∈ T.ConvexMeasureNs736 v := fun c a =>
      T.schemes_curves_mem_lem_320 v c _ (T.artin_galois_le_lem_1866 (Nat.le_add_right u b) (T.submodule_le_lem_68 u a))
    have hD : N.det ∈ T.ConvexMeasureNs736 v := by
      rw [Matrix.det_apply]
      refine sum_mem (fun σ _ => ?_)
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem (fun i _ => hE _ _)) _
    exact mul_mem (pow_mem hD _) (pow_mem (T.submodule_le_lem_68 v 0) _)
  · exact mul_ne_zero (pow_ne_zero _ diff_det_eq_of_matrix_lem_6) (pow_ne_zero _ hs0)
  · intro n g hg
    show _ ∈ Submodule.span ArtinGaloisStruct462 {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsArtinGaloisMemPred58 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2) * n) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2) * n : ℕ) : ℤ) ∧ x = (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D v) p.1 p.2.1).prod}
    change g ∈ Submodule.span ArtinGaloisStruct462 _ at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨L, hL, hlen, IsPolyCoeffNatDegLePred6, rfl⟩ := hx
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hlen
      have h1 := T.schemes_curves_prop_of_submodule_matrix_lem_2 u v N.det N.adjugate δ hrel hj0 hA ((S.d : ℤ) ^ b)
        (fun f hf => (T.artin_galois_iff_lem_806 u v f).1 hf) h_step_hyp_29630 L hL
      have h2 := T.submodule_abs_exists_lem_60 v _ _ N.det (2 * r) hj0
      have h3 := T.submodule_abs_exists_lem_60 v _ _ (T.s v 0) (4 * (T.t + 1) * n) hsB
      have h4 := T.submodule_abs_exists_lem_48 v _ _ _ _ _ _ (T.submodule_abs_exists_lem_48 v _ _ _ _ _ _ h2 h3) h1
      have e1 : (N.det ^ 2 * T.s v 0 ^ (4 * (T.t + 1))) ^ n * (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1).prod =
          N.det ^ (2 * r) * T.s v 0 ^ (4 * (T.t + 1) * n) *
          (N.det ^ (2 * (L.map fun p => p.1.length).sum) * (L.map fun p => deriv_sum_eq_of_coeff_lem (T.D u) p.1 p.2.1).prod) := by
        rw [hr]; ring
      rw [e1]
      have hle : 2 * (T.t + 1) * n ≤ ((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2) * n := by
        apply Nat.mul_le_mul_right
        generalize (2 * T.t + 3) * S.d ^ b = X
        omega
      refine T.submodule_abs_exists_lem_20 v _ (2 * (T.t + 1) * n) _ hle (T.submodule_abs_exists_lem_62 v _ _ _ _ _ h4 ?_ ?_)
      · clear h1 h2 h3 h4 hj0 hA hN hsB hrel h_step_hyp_29630 hL e1
        have hKc : (List.map (fun p => ((p.1.length : ℕ) : ℤ)) L).sum = (((List.map (fun p => p.1.length) L).sum : ℕ) : ℤ) := by
          rw [Nat.cast_list_sum, List.map_map]; rfl
        rw [IsPolyCoeffNatDegLePred6, hKc]
        generalize (List.map (fun p => p.1.length) L).sum = K at hr ⊢
        subst hr; rw [hδ]; push_cast; ring
      · rw [hr]; ring
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
theorem schemes_curves_eq_lem_2714 (u : ℕ) : (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))).map (T.ConvexMeasureNs736 u).val =
    Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl

theorem schemes_curves_prop_lem_1140 (u : ℕ) (x : T.ConvexMeasureNs736 u) (hx : IsIntegral (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) x) :
    T.Int u x := by
  let e := ((Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))).equivMapOfInjective (T.ConvexMeasureNs736 u).val Subtype.val_injective).trans
    (Subalgebra.equivOfEq _ _ (T.schemes_curves_eq_lem_2714 u))
  exact IsIntegral.map_of_comp_eq (e : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u)) →+* Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)))
    (T.ConvexMeasureNs736 u).val.toRingHom (by ext a; rfl) hx

theorem schemes_curves_prop_lem_530 (u : ℕ) (x : T.ConvexMeasureNs736 u) (hx : T.Int u x) :
    IsIntegral (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) x := by
  let e := ((Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))).equivMapOfInjective (T.ConvexMeasureNs736 u).val Subtype.val_injective).trans
    (Subalgebra.equivOfEq _ _ (T.schemes_curves_eq_lem_2714 u))
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hx
  refine ⟨p.map (e.symm : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) →+* Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))),
    matrix_linear_eq_lem_7668.map _, ?_⟩
  apply Subtype.val_injective
  rw [Polynomial.eval₂_map, ZeroMemClass.coe_zero]
  have key := Polynomial.hom_eval₂ p ((algebraMap (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) (T.ConvexMeasureNs736 u)).comp
    (e.symm : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) →+* Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))))
    (T.ConvexMeasureNs736 u).val.toRingHom x
  have hc : (T.ConvexMeasureNs736 u).val.toRingHom.comp ((algebraMap (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) (T.ConvexMeasureNs736 u)).comp
      (e.symm : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) →+* Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u)))) =
      algebraMap (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u))) Ω := by
    ext b
    exact congrArg Subtype.val (e.apply_symm_apply b)
  rw [hc] at key
  exact key.trans hp

theorem schemes_curves_le_lem_414 (u : ℕ) (v : Place ArtinGaloisStruct462 (T.ConvexMeasureNs736 u)) (core_arithmetic_eq_lem_15176 : ∀ i, v.ArtinGaloisNs3068 (T.artinGaloisDef_1286 u i) 0) (x : T.ConvexMeasureNs736 u)
    (hx : IsIntegral (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) x) : v.val x ≤ 1 := by
  have hm : ∀ a : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u)),
      algebraMap (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) (T.ConvexMeasureNs736 u) a ∈ v.val.integer := by
    intro a
    have ha : (a : T.ConvexMeasureNs736 u) ∈ (MvPolynomial.aeval (R := ArtinGaloisStruct462) (T.artinGaloisDef_1286 u)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
    obtain ⟨P, hP⟩ := ha
    change v.val (a : T.ConvexMeasureNs736 u) ≤ 1
    rw [← hP]
    exact v.artin_galois_iff_lem_30.1 (Place.ArtinGaloisNs3068.aeval core_arithmetic_eq_lem_15176 P)
  have h := IsIntegral.map_of_comp_eq ((algebraMap (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) (T.ConvexMeasureNs736 u)).codRestrict _ hm)
    (RingHom.id (T.ConvexMeasureNs736 u)) (by ext a; rfl) hx
  exact (Valuation.integer.integers v.val).mem_of_integral h

theorem schemes_curves_ne_zero_lem_70 (u : ℕ) : T.s u 0 ≠ 0 := fun h => (T.schemes_curves_eq_lem_3488 u).1 (by rw [h]; exact isAlgebraic_zero)

theorem schemes_curves_prop_lem_746 (u : ℕ) (x y : Ω) (a b : ℤ) (hx : T.IsArtinGaloisMemPred58 u x a) (hy : T.IsArtinGaloisMemPred58 u y b) :
    T.IsArtinGaloisMemPred58 u (x * y) (a + b) := by
  unfold IsArtinGaloisMemPred58 at *
  have : x * y / T.s u 0 ^ (a + b) = (x / T.s u 0 ^ a) * (y / T.s u 0 ^ b) := by
    rw [zpow_add₀ (T.schemes_curves_ne_zero_lem_70 u)]; ring
  rw [this]; exact mul_mem hx hy

theorem schemes_curves_prop_lem_940 (u : ℕ) (x y : Ω) (a : ℤ) (hx : T.IsArtinGaloisMemPred58 u x a) (hy : T.IsArtinGaloisMemPred58 u y a) :
    T.IsArtinGaloisMemPred58 u (x - y) a := by
  unfold IsArtinGaloisMemPred58 at *
  rw [sub_div]; exact sub_mem hx hy

theorem schemes_curves_mem_lem_216 (u : ℕ) (a : ℤ) : T.IsArtinGaloisMemPred58 u 0 a := by
  unfold IsArtinGaloisMemPred58; rw [zero_div]; exact zero_mem _

theorem schemes_curves_mem_lem_18 (u : ℕ) (x : Ω) (a : ℤ) (hx : T.IsArtinGaloisMemPred58 u x a) : x ∈ T.ConvexMeasureNs736 u := by
  have : x = x / T.s u 0 ^ a * T.s u 0 ^ a := by
    rw [div_mul_cancel₀ _ (zpow_ne_zero _ (T.schemes_curves_ne_zero_lem_70 u))]
  rw [this]
  exact mul_mem (T.abs_le_lem_588 u hx) (zpow_mem (T.submodule_le_lem_68 u 0) _)

theorem schemes_curves_eq_zero_of_sum_lem_4 (u : ℕ) (F : Finset ℤ) (φ : ℤ → Ω) (hφ : ∀ m ∈ F, T.IsArtinGaloisMemPred58 u (φ m) m)
    (h0 : ∑ m ∈ F, φ m = 0) (m₀ : ℤ) (hm₀ : m₀ ∈ F) : φ m₀ = 0 := by
  classical
  have hX : T.s u 0 ≠ 0 := T.schemes_curves_ne_zero_lem_70 u
  have hN : ∀ m ∈ F, 0 ≤ m + (F.sup (fun m : ℤ => m.natAbs) : ℕ) := by
    intro m hm
    have : m.natAbs ≤ F.sup (fun m : ℤ => m.natAbs) := Finset.le_sup (f := fun m : ℤ => m.natAbs) hm
    omega
  let b : ℤ → T.Φ u := fun m => if h : φ m / T.s u 0 ^ m ∈ T.Φ u then ⟨_, h⟩ else 0
  have hb : ∀ m ∈ F, ((b m : T.Φ u) : Ω) = φ m / T.s u 0 ^ m := by
    intro m hm
    have h : φ m / T.s u 0 ^ m ∈ T.Φ u := hφ m hm
    simp [b, h]
  let P : Polynomial (T.Φ u) :=
    ∑ m ∈ F, Polynomial.monomial (m + (F.sup (fun m : ℤ => m.natAbs) : ℕ)).toNat (b m)
  have hP : Polynomial.aeval (T.s u 0) P = 0 := by
    simp only [P, map_sum, Polynomial.aeval_monomial]
    have : ∀ m ∈ F, algebraMap (T.Φ u) Ω (b m) * T.s u 0 ^ (m + (F.sup (fun m : ℤ => m.natAbs) : ℕ)).toNat =
        T.s u 0 ^ ((F.sup (fun m : ℤ => m.natAbs) : ℕ) : ℤ) * φ m := by
      intro m hm
      rw [IntermediateField.algebraMap_apply, hb m hm, ← zpow_natCast, Int.toNat_of_nonneg (hN m hm),
        zpow_add₀ hX]
      field_simp
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, h0, mul_zero]
  have hP0 : P = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact (T.schemes_curves_eq_lem_3488 u).1 ⟨P, coeff_ne_zero_of_val_lem, hP⟩
  have hc := congrArg (fun Q => Polynomial.coeff Q (m₀ + (F.sup (fun m : ℤ => m.natAbs) : ℕ)).toNat) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m₀] at hc
  · simp only [↓reduceIte] at hc
    have h1 := hb m₀ hm₀
    rw [hc, ZeroMemClass.coe_zero] at h1
    exact (div_eq_zero_iff.1 h1.symm).resolve_right (zpow_ne_zero _ hX)
  · intro m hm coeff_ne_zero_of_val_lem
    refine ite_eq_right_iff.2 (fun heq => absurd ?_ coeff_ne_zero_of_val_lem)
    have := hN m hm
    have := hN m₀ hm₀
    omega
  · intro h; exact absurd hm₀ h

theorem schemes_curves_exists_lem_54 {v} (core_arithmetic_eq_lem_15176 : T.MatrixLinearGenNs u v) {g : T.ConvexMeasureNs736 u} {e : ℤ} (hg : T.IsArtinGaloisMemPred58 u g e) (h : v.ArtinGaloisNs3068 g 0) : ∃ (s : T.ConvexMeasureNs736 u) (e' : ℕ),
    v.val s = 1 ∧ T.Int u s ∧ T.IsArtinGaloisMemPred58 u s e' ∧ T.Int u (s * g) := by
  classical
  have := T.schemes_curves_iff_lem_14 u
  obtain ⟨s, hs1, hsi, h_step_hyp_2384⟩ := artin_galois_exists_lem_176 (T.artinGaloisDef_1286 u) core_arithmetic_eq_lem_15176.1 h
  obtain ⟨c, hcs, hc⟩ := T.schemes_curves_eq_lem_3184 s.2 (T.schemes_curves_prop_lem_1140 u s hsi)
  obtain ⟨d, hds, hd⟩ := T.schemes_curves_eq_lem_3184 (s * g).2 (T.schemes_curves_prop_lem_1140 u (s * g) h_step_hyp_2384)
  have abs_eq_lem_1044 : ∀ n, c n ∈ T.ConvexMeasureNs736 u := fun n => T.schemes_curves_mem_lem_18 u _ _ (hc n).2
  have hcle : ∀ n, v.val ⟨c n, abs_eq_lem_1044 n⟩ ≤ 1 := fun n =>
    T.schemes_curves_le_lem_414 u v core_arithmetic_eq_lem_15176.1.1 _ (T.schemes_curves_prop_lem_530 u _ (hc n).1)
  obtain ⟨e₀, he₀⟩ : ∃ e₀, v.val ⟨c e₀, abs_eq_lem_1044 e₀⟩ = 1 := by
    by_contra coeff_ne_zero_of_val_lem
    simp only [not_exists] at coeff_ne_zero_of_val_lem
    have hlt : ∀ n, v.val ⟨c n, abs_eq_lem_1044 n⟩ < 1 := fun n => lt_of_le_of_ne (hcle n) (coeff_ne_zero_of_val_lem n)
    have hsum : s = ∑ n ∈ c.support, (⟨c n, abs_eq_lem_1044 n⟩ : T.ConvexMeasureNs736 u) := by
      apply Subtype.ext
      rw [hcs, Finsupp.sum]
      simp
    have := v.val.map_sum_lt (one_ne_zero) (fun n _ => hlt n) (s := c.support)
    rw [← hsum, hs1] at this
    exact lt_irrefl _ this
  refine ⟨⟨c e₀, abs_eq_lem_1044 e₀⟩, e₀, he₀, (hc e₀).1, (hc e₀).2, ?_⟩
  change T.Int u (c e₀ * (g : Ω))
  have h_step_hyp_11710 : c e₀ ≠ 0 := by
    intro h0
    have : (⟨c e₀, abs_eq_lem_1044 e₀⟩ : T.ConvexMeasureNs736 u) = 0 := Subtype.ext h0
    rw [this, map_zero] at he₀
    exact zero_ne_one he₀
  let submoduleDef_248 : ℤ → Ω := fun m => if 0 ≤ m - e then c (m - e).toNat else 0
  let mvpoly_poly_tot_deg_le_lem_236 : ℤ → Ω := fun m => if 0 ≤ m then d m.toNat else 0
  let F : Finset ℤ := c.support.image (fun n : ℕ => (n : ℤ) + e) ∪ d.support.image (fun n : ℕ => (n : ℤ))
  have h1 : ∑ n ∈ c.support, c n * (g : Ω) = ∑ m ∈ F, submoduleDef_248 m * (g : Ω) := by
    rw [← Finset.sum_subset Finset.subset_union_left, Finset.sum_image (by intro a _ b _ h; simpa using h)]
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      simp [submoduleDef_248]
    · intro m _ hm
      simp only [submoduleDef_248]
      split_ifs with h_step_hyp_3144
      · have : c (m - e).toNat = 0 := by
          by_contra hc0
          apply hm
          exact Finset.mem_image.2 ⟨(m - e).toNat, Finsupp.mem_support_iff.2 hc0, by omega⟩
        rw [this, zero_mul]
      · rw [zero_mul]
  have h2 : ∑ n ∈ d.support, d n = ∑ m ∈ F, mvpoly_poly_tot_deg_le_lem_236 m := by
    rw [← Finset.sum_subset Finset.subset_union_right, Finset.sum_image (by intro a _ b _ h; simpa using h)]
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      simp [mvpoly_poly_tot_deg_le_lem_236]
    · intro m _ hm
      simp only [mvpoly_poly_tot_deg_le_lem_236]
      split_ifs with h_step_hyp_3144
      · by_contra core_arithmetic_exists_lem_828
        apply hm
        exact Finset.mem_image.2 ⟨m.toNat, Finsupp.mem_support_iff.2 core_arithmetic_exists_lem_828, by omega⟩
      · rfl
  have hsg : ((s * g : T.ConvexMeasureNs736 u) : Ω) = (s : Ω) * g := rfl
  have witt_subspace_eq_zero_lem_174 : ∑ m ∈ F, (submoduleDef_248 m * (g : Ω) - mvpoly_poly_tot_deg_le_lem_236 m) = 0 := by
    rw [Finset.sum_sub_distrib, ← h1, ← h2, ← Finset.sum_mul]
    have e1 : ∑ n ∈ c.support, c n = (s : Ω) := by rw [hcs, Finsupp.sum]
    have e2 : ∑ n ∈ d.support, d n = (s : Ω) * g := by rw [← hsg, hds, Finsupp.sum]
    rw [e1, e2, sub_self]
  have hhom : ∀ m ∈ F, T.IsArtinGaloisMemPred58 u (submoduleDef_248 m * (g : Ω) - mvpoly_poly_tot_deg_le_lem_236 m) m := by
    intro m _
    apply T.schemes_curves_prop_lem_940
    · simp only [submoduleDef_248]
      split_ifs with h_step_hyp_3144
      · have hc' : T.IsArtinGaloisMemPred58 u (c (m - e).toNat) (m - e) := by
          have := (hc (m - e).toNat).2
          rwa [Int.toNat_of_nonneg h_step_hyp_3144] at this
        have := T.schemes_curves_prop_lem_746 u _ _ _ _ hc' hg
        rwa [sub_add_cancel] at this
      · rw [zero_mul]; exact T.schemes_curves_mem_lem_216 u m
    · simp only [mvpoly_poly_tot_deg_le_lem_236]
      split_ifs with h_step_hyp_3144
      · have := (hd m.toNat).2
        rwa [Int.toNat_of_nonneg h_step_hyp_3144] at this
      · exact T.schemes_curves_mem_lem_216 u m
  have hmem : (e₀ : ℤ) + e ∈ F :=
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨e₀, Finsupp.mem_support_iff.2 h_step_hyp_11710, rfl⟩)
  have key := T.schemes_curves_eq_zero_of_sum_lem_4 u F (fun m => submoduleDef_248 m * (g : Ω) - mvpoly_poly_tot_deg_le_lem_236 m) hhom witt_subspace_eq_zero_lem_174 _ hmem
  have hcz : submoduleDef_248 ((e₀ : ℤ) + e) = c e₀ := by simp [submoduleDef_248]
  rw [hcz, sub_eq_zero] at key
  rw [key]
  simp only [mvpoly_poly_tot_deg_le_lem_236]
  split_ifs
  · exact (hd _).1
  · exact isIntegral_zero
theorem schemes_curves_eq_lem_744 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (x : valDef_28 v) :
    zmodZmodDef v (x : K) = IsLocalRing.residue (valDef_28 v) x := by
  simp [zmodZmodDef]

theorem schemes_curves_mem_lem_120 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) {x : K} (h : v.ArtinGaloisNs3068 x 0) :
    x ∈ valDef_28 v := by
  rw [Place.artin_galois_iff_lem_30] at h
  exact (Valuation.mem_valuationSubring_iff _ _).2 h

theorem schemes_curves_eq_lem_1470 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) {x y : K}
    (hx : v.ArtinGaloisNs3068 x 0) (hy : v.ArtinGaloisNs3068 y 0) : zmodZmodDef v (x + y) = zmodZmodDef v x + zmodZmodDef v y := by
  have := schemes_curves_eq_lem_744 v (⟨x, schemes_curves_mem_lem_120 v hx⟩ + ⟨y, schemes_curves_mem_lem_120 v hy⟩)
  rw [map_add, ← schemes_curves_eq_lem_744, ← schemes_curves_eq_lem_744] at this
  simpa using this

theorem schemes_curves_eq_lem_2584 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) {x y : K}
    (hx : v.ArtinGaloisNs3068 x 0) (hy : v.ArtinGaloisNs3068 y 0) : zmodZmodDef v (x * y) = zmodZmodDef v x * zmodZmodDef v y := by
  have := schemes_curves_eq_lem_744 v (⟨x, schemes_curves_mem_lem_120 v hx⟩ * ⟨y, schemes_curves_mem_lem_120 v hy⟩)
  rw [map_mul, ← schemes_curves_eq_lem_744, ← schemes_curves_eq_lem_744] at this
  simpa using this

theorem schemes_curves_eq_lem_4002 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) {x : K}
    (hx : v.ArtinGaloisNs3068 x 0) (n : ℕ) : zmodZmodDef v (x ^ n) = zmodZmodDef v x ^ n := by
  have := schemes_curves_eq_lem_744 v (⟨x, schemes_curves_mem_lem_120 v hx⟩ ^ n)
  rw [map_pow, ← schemes_curves_eq_lem_744] at this
  simpa using this

theorem sum_mem_lem_1632 {k K ι : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (s : Finset ι)
    (f : ι → K) (h : ∀ i ∈ s, v.ArtinGaloisNs3068 (f i) 0) : zmodZmodDef v (∑ i ∈ s, f i) = ∑ i ∈ s, zmodZmodDef v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using schemes_curves_eq_lem_744 v 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, schemes_curves_eq_lem_1470 v (h i (by simp))
      (Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun j hj => h j (by simp [hj])), ih fun j hj => h j (by simp [hj])]

theorem schemes_curves_iff_lem_122 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) {x : K}
    (hx : v.ArtinGaloisNs3068 x 0) : zmodZmodDef v x = 0 ↔ v.ArtinGaloisNs3068 x 1 := by
  rw [← Subtype.coe_mk (p := fun y => y ∈ valDef_28 v) x (schemes_curves_mem_lem_120 v hx), schemes_curves_eq_lem_744,
    IsLocalRing.residue_eq_zero_iff, Place.artin_galois_iff_lem_208, ValuationSubring.valuation_lt_one_iff]
  have h := (Valuation.isEquiv_valuation_valuationSubring v.val).lt_iff_lt (x := x) (y := 1)
  simp only [map_one] at h
  exact h.symm


theorem schemes_curves_eq_lem_630 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) {a : K}
    (h : a ∈ valDef_28 v) : zmodZmodDef v a = IsLocalRing.residue (valDef_28 v) ⟨a, h⟩ := by
  simp [zmodZmodDef, h]

theorem schemes_curves_mem_of_mvpoly_poly_lem_6 {k K ι : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (f : ι → K)
    (hf : ∀ i, f i ∈ valDef_28 v) (P : MvPolynomial ι k) :
    ∃ h : aeval f P ∈ valDef_28 v, zmodZmodDef v (aeval f P) = aeval (fun i => zmodZmodDef v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h0 : aeval f (C a) ∈ valDef_28 v := by rw [aeval_C]; exact artin_galois_mem_lem_718 v a
    refine ⟨h0, ?_⟩
    rw [schemes_curves_eq_lem_630 v h0]
    simp only [aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨h1, e1⟩ := hp
    obtain ⟨h2, e2⟩ := hq
    have h0 : aeval f (p + q) ∈ valDef_28 v := by rw [map_add]; exact add_mem h1 h2
    refine ⟨h0, ?_⟩
    rw [schemes_curves_eq_lem_630 v h0, map_add (aeval fun i => zmodZmodDef v (f i)), ← e1, ← e2,
      schemes_curves_eq_lem_630 v h1, schemes_curves_eq_lem_630 v h2, ← map_add]
    congr 1
    exact Subtype.ext (map_add _ _ _)
  | mul_X p i hp =>
    obtain ⟨h1, e1⟩ := hp
    have h0 : aeval f (p * X i) ∈ valDef_28 v := by rw [map_mul, aeval_X]; exact mul_mem h1 (hf i)
    refine ⟨h0, ?_⟩
    rw [schemes_curves_eq_lem_630 v h0, map_mul (aeval fun i => zmodZmodDef v (f i)), aeval_X, ← e1,
      schemes_curves_eq_lem_630 v h1, schemes_curves_eq_lem_630 v (hf i), ← map_mul]
    congr 1
    exact Subtype.ext (by simp)

theorem schemes_curves_eq_lem_1072 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) {a : K}
    (h : a ∈ valDef_28 v) (hr : zmodZmodDef v a ≠ 0) : v.val a = 1 := by
  by_contra coeff_ne_zero_of_val_lem
  have hlt : v.val a < 1 := lt_of_le_of_ne h coeff_ne_zero_of_val_lem
  apply hr
  rw [schemes_curves_eq_lem_630 v h, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨w, hw⟩
  have h2 : v.val (((w⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) : K) ≤ 1 := ((w⁻¹ : (valDef_28 v)ˣ) : valDef_28 v).2
  have h3 : v.val ((w : valDef_28 v) : K) * v.val (((w⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) : K) = 1 := by
    rw [← map_mul]
    have : ((w : valDef_28 v) : K) * (((w⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) : K) = 1 := by
      exact congrArg (fun x : valDef_28 v => (x : K)) (Units.mul_inv w)
    rw [this, map_one]
  rw [hw] at h3
  have : v.val a * v.val (((w⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) : K) < 1 :=
    (mul_le_mul' le_rfl h2).trans_lt (by rwa [mul_one])
  exact absurd h3 (ne_of_lt this)

theorem schemes_curves_eq_lem_3084 {k K ι : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (f : ι → K)
    (hf : ∀ i, v.ArtinGaloisNs3068 (f i) 0) (hr : AlgebraicIndependent k (fun i => zmodZmodDef v (f i))) {p : K} (hp : v.ArtinGaloisNs3068 p 1)
    (hp0 : p ≠ 0) : AlgebraicIndependent k (fun o : Option ι => o.elim p f) := by
  have hf' : ∀ i, f i ∈ valDef_28 v := fun i => v.artin_galois_iff_lem_30.1 (hf i)
  have hp1 : v.val p < 1 := v.artin_galois_iff_lem_208.1 hp
  have hind : AlgebraicIndependent k f := by
    rw [algebraicIndependent_iff]
    intro P hP
    obtain ⟨h, e⟩ := schemes_curves_mem_of_mvpoly_poly_lem_6 v f hf' P
    apply (algebraicIndependent_iff.1 hr) P
    rw [← e, hP, schemes_curves_eq_lem_630 v (zero_mem _)]
    exact map_zero _
  have hA : ∀ a ∈ Algebra.adjoin k (Set.range f), a ∈ valDef_28 v ∧ (a ≠ 0 → v.val a = 1) := by
    intro a ha
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    change aeval f P ∈ valDef_28 v ∧ (aeval f P ≠ 0 → v.val (aeval f P) = 1)
    obtain ⟨h, e⟩ := schemes_curves_mem_of_mvpoly_poly_lem_6 v f hf' P
    refine ⟨h, fun ha0 => schemes_curves_eq_lem_1072 v h ?_⟩
    rw [e]
    intro h0
    apply ha0
    rw [(algebraicIndependent_iff.1 hr) P h0, map_zero]
  refine AlgebraicIndependent.option_iff.2 ⟨hind, ?_⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ q : Polynomial (Algebra.adjoin k (Set.range f)), Polynomial.aeval p q ∈ valDef_28 v := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => rw [Polynomial.aeval_C]; exact (hA a a.2).1
    | add q r hq hr => rw [map_add]; exact add_mem hq hr
    | monomial n a _ =>
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact mul_mem (hA a a.2).1 (pow_mem (le_of_lt hp1) _)
  rintro ⟨q, polynomial_rings_eq_lem_1442, hq⟩
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ n ih =>
  by_cases hc : q.coeff 0 = 0
  · have hq' : q = Polynomial.X * q.divX := by
      have := Polynomial.X_mul_divX_add q
      rw [hc, map_zero, add_zero] at this
      exact this.symm
    have core_arithmetic_exists_lem_828 : q.divX ≠ 0 := by
      intro h; apply polynomial_rings_eq_lem_1442; rw [hq', h, mul_zero]
    have IsPolyCoeffNatDegLePred6 : q.natDegree ≠ 0 := by
      intro h0
      apply polynomial_rings_eq_lem_1442
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    have h1 : Polynomial.aeval p q.divX = 0 := by
      rw [hq', map_mul, Polynomial.aeval_X] at hq
      exact (mul_eq_zero.1 hq).resolve_left hp0
    exact ih _ (by rw [← hn, Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega) q.divX core_arithmetic_exists_lem_828 h1 rfl
  · have he : Polynomial.aeval p q = p * Polynomial.aeval p q.divX + algebraMap _ K (q.coeff 0) := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add q]
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    have hc1 : v.val (algebraMap (Algebra.adjoin k (Set.range f)) K (q.coeff 0)) = 1 :=
      (hA _ (q.coeff 0).2).2 (by
        intro h0; apply hc; exact Subtype.ext h0)
    have hlt : v.val (p * Polynomial.aeval p q.divX) < v.val (algebraMap _ K (q.coeff 0)) := by
      rw [hc1, map_mul]
      exact (mul_le_mul' le_rfl (matrix_linear_eq_of_mvpoly_poly_lem_12 _)).trans_lt (by rwa [mul_one])
    have := Valuation.map_add_eq_of_lt_right v.val hlt
    rw [← he, hq, map_zero, hc1] at this
    exact zero_ne_one this


theorem card_le_lem_1024 {k A ι β : Type} [Field k] [Field A] [Algebra k A] [Finite ι] [Finite β] (G : ι → A) (ρ : A)
    (hρ : IsAlgebraic (Algebra.adjoin k (Set.range G)) ρ) (R : β → A)
    (hR : ∀ b, R b ∈ Algebra.adjoin k (insert ρ (Set.range G))) (hind : AlgebraicIndependent k R) :
    ∃ J : Set ι, AlgebraicIndependent k (fun j : J => G j) ∧ Nat.card β ≤ Nat.card J := by
  classical
  let M := AlgebraicIndependent.matroid k A
  obtain ⟨B, hB⟩ := M.exists_isBasis (Set.range G) (by simp [M])
  have h_subset_hyp_154 : B ⊆ Set.range G := hB.subset
  have polynomial_rings_eq_lem_148 : ∀ b, R b ∈ M.closure B := by
    intro b
    rw [hB.closure_eq_closure, AlgebraicIndependent.matroid_closure_eq]
    have hle : Algebra.adjoin k (insert ρ (Set.range G)) ≤
        (Subalgebra.algebraicClosure (Algebra.adjoin k (Set.range G)) A).restrictScalars k := by
      rw [Algebra.adjoin_le_iff]
      rintro x (rfl | ⟨i, rfl⟩)
      · exact (Subalgebra.mem_algebraicClosure _ _).2 hρ
      · exact (Subalgebra.mem_algebraicClosure _ _).2
          (isAlgebraic_algebraMap (⟨G i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range G)))
    exact hle (hR b)
  have hI : M.Indep (Set.range R) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hind.to_subtype_range
  have artin_galois_eq_lem_1764 : M.IsBasis B (M.closure B) := hB.indep.isBasis_closure
  have hcard := hI.cardinalMk_le_isBasis artin_galois_eq_lem_1764 (by rintro _ ⟨b, rfl⟩; exact polynomial_rings_eq_lem_148 b)
  have h_supp_finite_hyp_4 : B.Finite := (Set.finite_range G).subset h_subset_hyp_154
  have h_step_hyp_7254 : ∀ b : B, G (h_subset_hyp_154 b.2).choose = b := fun b => (h_subset_hyp_154 b.2).choose_spec
  let sec : B → ι := fun b => (h_subset_hyp_154 b.2).choose
  have h_inj_hyp_292 : Function.Injective sec := by
    intro mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 h
    apply Subtype.ext
    rw [← h_step_hyp_7254 mvpoly_poly_eq_lem_1986, ← h_step_hyp_7254 polynomial_rings_eq_lem_4406]
    exact congrArg G h
  have hmem : ∀ j : Set.range sec, G j ∈ B := by
    rintro ⟨_, b, rfl⟩
    change G (h_subset_hyp_154 b.2).choose ∈ B
    rw [h_step_hyp_7254 b]; exact b.2
  let φ : Set.range sec → B := fun j => ⟨G j, hmem j⟩
  have hφ : Function.Injective φ := by
    rintro ⟨_, mvpoly_poly_eq_lem_1986, rfl⟩ ⟨_, polynomial_rings_eq_lem_4406, rfl⟩ h
    have h' : G (sec mvpoly_poly_eq_lem_1986) = G (sec polynomial_rings_eq_lem_4406) := congrArg Subtype.val h
    change G (h_subset_hyp_154 mvpoly_poly_eq_lem_1986.2).choose = G (h_subset_hyp_154 polynomial_rings_eq_lem_4406.2).choose at h'
    rw [h_step_hyp_7254 mvpoly_poly_eq_lem_1986, h_step_hyp_7254 polynomial_rings_eq_lem_4406] at h'
    rw [Subtype.ext h']
  have hBi : AlgebraicIndependent k (fun x : B => (x : A)) :=
    (AlgebraicIndependent.matroid_indep_iff).1 hB.indep
  refine ⟨Set.range sec, hBi.comp φ hφ, ?_⟩
  have h1 : Nat.card β = Nat.card (Set.range R) := (Nat.card_range_of_injective hind.injective).symm
  have h2 : Nat.card (Set.range sec) = Nat.card B := Nat.card_range_of_injective h_inj_hyp_292
  have hBf : Finite B := h_supp_finite_hyp_4.to_subtype
  have h3 : Nat.card (Set.range R) ≤ Nat.card B :=
    Cardinal.toNat_le_toNat hcard (Cardinal.lt_aleph0_of_finite _)
  omega


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem schemes_curves_eq_lem_70 {F E : Type} [Field F] [Field E] [Algebra F E] (s : Set E) :
    Algebra.trdeg F (Algebra.adjoin F s) = Algebra.trdeg F (IntermediateField.adjoin F s) := by
  have : Nontrivial (Algebra.adjoin F s) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have : FaithfulSMul F (Algebra.adjoin F s) :=
    (faithfulSMul_iff_algebraMap_injective F _).mpr (algebraMap F (Algebra.adjoin F s)).injective
  have h := trdeg_add_eq F (Algebra.adjoin F s) (A := IntermediateField.adjoin F s)
  have h0 : Algebra.trdeg (Algebra.adjoin F s) (IntermediateField.adjoin F s) = 0 := trdeg_eq_zero
  rw [h0, add_zero] at h
  exact h


theorem schemes_curves_eq_lem_714 (T : ArtinGaloisNs1476 S Ω) (u : ℕ) : Algebra.trdeg ArtinGaloisStruct462 (T.ConvexMeasureNs736 u) = (T.t : Cardinal) + 1 := by
  have hb := T.MatrixLinearStruct10 u
  have h1 : AlgebraicIndependent ArtinGaloisStruct462 (T.artinGaloisDef_1286 u) := by
    have : AlgebraicIndependent ArtinGaloisStruct462 ((T.ConvexMeasureNs736 u).val ∘ T.artinGaloisDef_1286 u) := hb.1
    exact this.of_comp
  have h_step_hyp_61992 : Algebra.trdeg ArtinGaloisStruct462 Ω = (T.t : Cardinal) + 1 := by
    rw [← hb.cardinalMk_eq_trdeg]; simp
  apply le_antisymm
  · rw [← h_step_hyp_61992]; exact trdeg_le_of_injective (T.ConvexMeasureNs736 u).val Subtype.val_injective
  · have := h1.cardinalMk_le_trdeg; simpa using this

theorem card_le_lem_442 {v : Place ArtinGaloisStruct462 (T.ConvexMeasureNs736 u)} (core_arithmetic_eq_lem_15176 : T.MatrixLinearGenNs u v) :
    ∃ J : Set (Fin (T.t + 1)), AlgebraicIndependent ArtinGaloisStruct462 (fun b : J => zmodZmodDef v (T.artinGaloisDef_1286 u b)) ∧ T.t ≤ Nat.card J := by
  classical
  set r : Fin (T.t + 1) → TensorRestricts v := fun i => zmodZmodDef v (T.artinGaloisDef_1286 u i) with hr
  have hH := core_arithmetic_eq_lem_15176.1.2
  rw [schemes_curves_eq_lem_714] at hH
  unfold mvpoly_poly_eq_lem_4 at hH
  have hE : Algebra.trdeg ArtinGaloisStruct462 (Algebra.adjoin ArtinGaloisStruct462 (Set.range r)) = T.t := by
    rw [schemes_curves_eq_lem_70]
    have hlt : Algebra.trdeg ArtinGaloisStruct462 (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range r)) < Cardinal.aleph0 := by
      have hle : Algebra.trdeg ArtinGaloisStruct462 (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range r)) ≤
        Algebra.trdeg ArtinGaloisStruct462 (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range r)) + 1 := le_self_add
      refine lt_of_le_of_lt hle ?_
      rw [hH]; exact_mod_cast Cardinal.natCast_lt_aleph0 (n := T.t + 1)
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
    rw [hm] at hH ⊢
    norm_cast at hH ⊢
    omega
  let ArtinGaloisNs1916 := Algebra.adjoin ArtinGaloisStruct462 (Set.range r)
  have : Nontrivial ArtinGaloisNs1916 := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have : FaithfulSMul ArtinGaloisStruct462 ArtinGaloisNs1916 :=
    (faithfulSMul_iff_algebraMap_injective ArtinGaloisStruct462 _).mpr (algebraMap ArtinGaloisStruct462 ArtinGaloisNs1916).injective
  let r' : Fin (T.t + 1) → ArtinGaloisNs1916 := fun i => ⟨r i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have htop : Algebra.adjoin ArtinGaloisStruct462 (Set.range r') = ⊤ := by
    have h2 := Algebra.adjoin_adjoin_coe_preimage (R := ArtinGaloisStruct462) (s := Set.range r)
    convert h2 using 2
    ext x
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ArtinGaloisStruct462 (Set.range r')) ArtinGaloisNs1916 := by
    rw [htop]
    exact ⟨fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : Subalgebra ArtinGaloisStruct462 ArtinGaloisNs1916))⟩
  obtain ⟨t0, matrix_linear_exists_lem_1318, hB⟩ := exists_isTranscendenceBasis_subset (R := ArtinGaloisStruct462) (Set.range r')
  have hcard : Cardinal.mk t0 = T.t := by rw [hB.cardinalMk_eq_trdeg, hE]
  have hpre : ∀ x : t0, ∃ i, r' i = x := fun x => matrix_linear_exists_lem_1318 x.2
  choose g hg using hpre
  have ginj : Function.Injective g := fun a b h => Subtype.ext (by rw [← hg a, ← hg b, h])
  refine ⟨Set.range g, ?_, ?_⟩
  · have hA : AlgebraicIndependent ArtinGaloisStruct462 (fun x : t0 => ((x : ArtinGaloisNs1916) : TensorRestricts v)) :=
      hB.1.map' (f := ArtinGaloisNs1916.val) Subtype.val_injective
    have hC := hA.comp (Equiv.ofInjective g ginj).symm (Equiv.injective _)
    convert hC using 1
    funext ⟨b, hb⟩
    obtain ⟨x, rfl⟩ := hb
    simp only [Function.comp]
    have hx : (Equiv.ofInjective g ginj).symm ⟨g x, ⟨x, rfl⟩⟩ = x := Equiv.ofInjective_symm_apply ginj x
    rw [hx, ← hg x]
  · rw [Nat.card_congr (Equiv.ofInjective g ginj).symm]
    show T.t ≤ Cardinal.toNat (Cardinal.mk t0)
    rw [hcard]
    simp

theorem card_le_lem_1126 {v : Place ArtinGaloisStruct462 (T.ConvexMeasureNs736 u)} (core_arithmetic_eq_lem_15176 : T.MatrixLinearGenNs u v) {ι : Type} [Finite ι] (f : ι → T.ConvexMeasureNs736 u)
    (hf : ∀ i, (f i : Ω) ∈ T.Φ u) (core_arithmetic_eq_zero_lem_46 : ∀ i, v.ArtinGaloisNs3068 (f i) 0) (hr : AlgebraicIndependent ArtinGaloisStruct462 (fun i => zmodZmodDef v (f i))) :
    Nat.card ι + 1 ≤ T.t := by
  obtain ⟨_, a, h_step_hyp_24348, ha⟩ := core_arithmetic_eq_lem_15176
  have ha0 : a ≠ 0 := by rintro rfl; exact ha v.artin_galois_eq_zero_lem_4
  obtain ⟨p, hp, hp0, h_step_hyp_40290⟩ : ∃ p : T.ConvexMeasureNs736 u, v.ArtinGaloisNs3068 p 1 ∧ p ≠ 0 ∧ (p : Ω) ∈ T.Φ u := by
    by_cases h1 : v.ArtinGaloisNs3068 a 1
    · exact ⟨a, h1, ha0, h_step_hyp_24348⟩
    · refine ⟨a⁻¹, ?_, inv_ne_zero ha0, ?_⟩
      · rw [v.artin_galois_iff_lem_16 (inv_ne_zero ha0), v.artin_galois_eq_lem_9850]
        rw [v.artin_galois_iff_lem_16 ha0] at h1
        omega
      · rw [IntermediateField.coe_inv]
        exact inv_mem h_step_hyp_24348
  have hg := schemes_curves_eq_lem_3084 v f core_arithmetic_eq_zero_lem_46 hr hp hp0
  have hg' := hg.map' (f := (T.ConvexMeasureNs736 u).val) Subtype.val_injective
  let g' : Option ι → T.Φ u := fun o => ⟨((o.elim p f : T.ConvexMeasureNs736 u) : Ω), by
    cases o with
    | none => exact h_step_hyp_40290
    | some i => exact hf i⟩
  have h_step_hyp_62804 : AlgebraicIndependent ArtinGaloisStruct462 g' := by
    apply AlgebraicIndependent.of_comp (T.Φ u).val
    convert hg' using 1
    funext o
    cases o <;> rfl
  have hc := h_step_hyp_62804.cardinalMk_le_trdeg
  rw [T.schemes_curves_eq_lem_1450 u, ← Nat.cast_card, Nat.cast_le] at hc
  haveI := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hc
  exact hc


theorem schemes_curves_eq_lem_1364 (u : ℕ) : (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))).map (T.ConvexMeasureNs736 u).val =
    Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  rfl

theorem schemes_curves_eq_lem_2136 {x : T.ConvexMeasureNs736 u} (h : IsIntegral (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) x) : T.Int u x := by
  let e := (Subalgebra.equivMapOfInjective (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) (T.ConvexMeasureNs736 u).val
    Subtype.val_injective).trans (Subalgebra.equivOfEq _ _ (T.schemes_curves_eq_lem_1364 u))
  exact IsIntegral.map_of_comp_eq (φ := e.toRingEquiv.toRingHom) (ψ := (T.ConvexMeasureNs736 u).val.toRingHom)
    (by ext y; rfl) h

theorem schemes_curves_prop_lem_1430 {v : Place ArtinGaloisStruct462 (T.ConvexMeasureNs736 u)} (core_arithmetic_eq_lem_15176 : IsArtinGaloisMemPred50 (T.artinGaloisDef_1286 u) v) {g : T.ConvexMeasureNs736 u} (h : T.Int u g) :
    v.ArtinGaloisNs3068 g 0 := by
  classical
  have h_step_hyp_18912 : ∀ x ∈ Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u)), v.ArtinGaloisNs3068 x 0 := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact core_arithmetic_eq_lem_15176.1 a
    | algebraMap r => exact v.artin_galois_eq_lem_1500 r
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => simpa using hx.mul hy
  let e := (Subalgebra.equivMapOfInjective (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) (T.ConvexMeasureNs736 u).val
    Subtype.val_injective).trans (Subalgebra.equivOfEq _ _ (T.schemes_curves_eq_lem_1364 u))
  letI : Algebra (valDef_28 v) Ω := ((T.ConvexMeasureNs736 u).val.toRingHom.comp (algebraMap (valDef_28 v) (T.ConvexMeasureNs736 u))).toAlgebra
  let φ : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) →+* valDef_28 v :=
    ((Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))).val.toRingHom.comp e.symm.toRingEquiv.toRingHom).codRestrict
      (valDef_28 v) (fun y => schemes_curves_mem_lem_120 v (h_step_hyp_18912 _ (e.symm y).2))
  have h1 : IsIntegral (valDef_28 v) (g : Ω) := by
    refine IsIntegral.map_of_comp_eq (φ := φ) (ψ := RingHom.id Ω) ?_ h
    ext y
    have := congrArg Subtype.val (e.apply_symm_apply y)
    exact this
  let f : T.ConvexMeasureNs736 u →ₐ[valDef_28 v] Ω := { (T.ConvexMeasureNs736 u).val.toRingHom with commutes' := fun r => rfl }
  have h2 : IsIntegral (valDef_28 v) g := (isIntegral_algHom_iff f Subtype.val_injective).1 h1
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  rw [Place.artin_galois_iff_lem_30, ← Valuation.mem_valuationSubring_iff, ← hy]
  exact y.2

theorem schemes_curves_eq_lem_942 (a) : T.IsArtinGaloisMemPred58 u (T.s u a) 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).1 (T.artin_galois_mem_lem_1372 u a)
  have hP : (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ _
  have := (T.schemes_curves_eq_lem_174 (u := u) hP).1
  have he : aeval (T.w u) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R) = T.s u a := by
    rw [← hc]; simp [map_sum, Algebra.smul_def]
  rw [he] at this
  exact_mod_cast this

theorem schemes_curves_exists_lem_134 {v : Place ArtinGaloisStruct462 (T.ConvexMeasureNs736 u)} (core_arithmetic_eq_lem_15176 : T.MatrixLinearGenNs u v) :
    ∃ (s : T.ConvexMeasureNs736 u) (e : ℕ), v.nat_deg_exists_lem s = 1 ∧ T.Int u s ∧ T.IsArtinGaloisMemPred58 u s e := by
  classical
  haveI := T.schemes_curves_iff_lem_14 u
  obtain ⟨J, matrix_eq_zero_lem_168, hJt⟩ := T.card_le_lem_442 core_arithmetic_eq_lem_15176
  have h_ideal_ne_zero_hyp : Nonempty J := by
    have : 0 < Nat.card J := lt_of_lt_of_le T.convex_measure_le_lem_750 hJt
    exact (Nat.card_pos_iff.1 this).1
  obtain ⟨⟨a, haJ⟩⟩ := h_ideal_ne_zero_hyp
  set q := T.artinGaloisDef_1286 u a with h_step_hyp_4582
  have polynomial_rings_eq_lem_1442 : v.ArtinGaloisNs3068 q 0 := core_arithmetic_eq_lem_15176.1.1 a
  have hqr : zmodZmodDef v q ≠ 0 := matrix_eq_zero_lem_168.ne_zero ⟨a, haJ⟩
  have polynomial_rings_eq_lem_774 : v.val q = 1 := schemes_curves_eq_lem_1072 v (schemes_curves_mem_lem_120 v polynomial_rings_eq_lem_1442) hqr
  have h_step_hyp_29984 : q ≠ 0 := fun h => by rw [h, map_zero] at polynomial_rings_eq_lem_774; exact zero_ne_one polynomial_rings_eq_lem_774
  have hπ : v.ArtinGaloisNs3068 v.deriv_norm_eventually_lem 0 := v.artin_galois_iff_lem_442.2 (Or.inr (by simp))
  obtain ⟨s, hs1, -, h_val_hyp_226⟩ := artin_galois_exists_lem_176 (T.artinGaloisDef_1286 u) core_arithmetic_eq_lem_15176.1 hπ
  set x : T.ConvexMeasureNs736 u := s * v.deriv_norm_eventually_lem with h_step_hyp_6264
  have hs0 : s ≠ 0 := fun h => by rw [h, map_zero] at hs1; exact zero_ne_one hs1
  have h_step_hyp_45754 : v.nat_deg_exists_lem x = 1 := by
    rw [h_step_hyp_6264, Place.artin_galois_ne_zero_lem_4 _ hs0 v.artin_galois_ne_zero_lem_320, Place.artin_galois_eq_zero_lem_734]; simp [Place.nat_deg_exists_lem, hs1]
  have hx0 : x ≠ 0 := mul_ne_zero hs0 v.artin_galois_ne_zero_lem_320
  have hxi : T.Int u x := T.schemes_curves_eq_lem_2136 h_val_hyp_226
  obtain ⟨c, hcx, hc⟩ := T.schemes_curves_eq_lem_3184 x.2 hxi
  have hS0 : T.s u 0 ≠ 0 := (T.MatrixLinearStruct10 u).1.ne_zero 0
  have h_step_hyp_37940 : ∀ e : ℕ, c e / T.s u 0 ^ e ∈ T.Φ u := fun e => by
    have := (hc e).2
    simpa [IsArtinGaloisMemPred58, zpow_natCast] using this
  have h_mem_hyp_1790 : ∀ e, c e ∈ T.ConvexMeasureNs736 u := fun e => by
    have h1 : c e = (c e / T.s u 0 ^ e) * T.s u 0 ^ e := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hS0)]
    rw [h1]; exact mul_mem (T.abs_le_lem_588 u (h_step_hyp_37940 e)) (pow_mem (T.submodule_le_lem_68 u 0) _)
  let c' : ℕ → T.ConvexMeasureNs736 u := fun e => ⟨c e, h_mem_hyp_1790 e⟩
  have IsSumExistsPred28 : ∀ e, v.ArtinGaloisNs3068 (c' e) 0 := fun e => T.schemes_curves_prop_lem_1430 core_arithmetic_eq_lem_15176.1 (hc e).1
  by_contra hno
  have coeff_ne_zero_of_val_lem : ∀ e, v.nat_deg_exists_lem (c' e) ≠ 1 := fun e h => hno ⟨c' e, e, h, (hc e).1, (hc e).2⟩
  have h_step_hyp_44132 : x = ∑ e ∈ c.support, c' e := by
    apply Subtype.ext
    rw [hcx, Finsupp.sum]
    change _ = (T.ConvexMeasureNs736 u).val _
    rw [map_sum]; rfl
  set PolynomialRingsNs1206 := c.support.filter (fun e => ¬ v.ArtinGaloisNs3068 (c' e) 1) with h_step_hyp_52820
  set CoreArithmeticNs3744 := c.support.filter (fun e => v.ArtinGaloisNs3068 (c' e) 1) with h_step_hyp_53016
  have h2 : v.ArtinGaloisNs3068 (∑ e ∈ CoreArithmeticNs3744, c' e) 2 := Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun e he => by
    have h1 := (Finset.mem_filter.1 he).2
    rcases v.artin_galois_iff_lem_442.1 h1 with h0 | h0
    · rw [h0]; exact v.matrix_linear_eq_lem_12404 2
    · exact v.artin_galois_iff_lem_442.2 (Or.inr (by have := coeff_ne_zero_of_val_lem e; omega))
  have hsplit : ∑ e ∈ CoreArithmeticNs3744, c' e + ∑ e ∈ PolynomialRingsNs1206, c' e = x := by
    rw [h_step_hyp_44132]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hx1 : v.ArtinGaloisNs3068 x 1 := v.artin_galois_iff_lem_442.2 (Or.inr h_step_hyp_45754.ge)
  have hy : v.ArtinGaloisNs3068 (∑ e ∈ PolynomialRingsNs1206, c' e) 1 := by
    have : ∑ e ∈ PolynomialRingsNs1206, c' e = x - ∑ e ∈ CoreArithmeticNs3744, c' e := by rw [← hsplit]; ring
    rw [this]; exact hx1.core_arithmetic_prop_lem_12 (h2.mono (by norm_num))
  have h_step_hyp_4904 : PolynomialRingsNs1206.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.1 h0, Finset.sum_empty, add_zero] at hsplit
    have h3 := hsplit ▸ h2
    rw [v.artin_galois_iff_lem_16 hx0] at h3; omega
  obtain ⟨e0, he0⟩ := h_step_hyp_4904
  have h_mem_hyp_436 : (q : Ω) / T.s u 0 ∈ T.Φ u := by
    have := T.schemes_curves_eq_lem_942 (u := u) a
    show T.s u a / T.s u 0 ∈ T.Φ u
    simpa [IsArtinGaloisMemPred58] using this
  let d : ℕ → T.ConvexMeasureNs736 u := fun e => c' e / q ^ e
  have h_step_hyp_19122 : ∀ e, ((d e : T.ConvexMeasureNs736 u) : Ω) ∈ T.Φ u := fun e => by
    have hq' : (q : Ω) ≠ 0 := fun h => h_step_hyp_29984 (Subtype.ext h)
    have h1 : ((d e : T.ConvexMeasureNs736 u) : Ω) = (c e / T.s u 0 ^ e) / ((q : Ω) / T.s u 0) ^ e := by
      simp only [d, c', IntermediateField.coe_div, IntermediateField.coe_pow]
      rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero _ hS0)]
    rw [h1]; exact div_mem (h_step_hyp_37940 e) (pow_mem h_mem_hyp_436 e)
  have h_step_hyp_31728 : ∀ e, v.ArtinGaloisNs3068 (d e) 0 := fun e => by
    have := IsSumExistsPred28 e
    rw [Place.artin_galois_iff_lem_30] at this ⊢
    simpa [d, map_div₀, map_pow, polynomial_rings_eq_lem_774] using this
  have hcd : ∀ e, c' e = d e * q ^ e := fun e => by
    simp only [d]; rw [div_mul_cancel₀ _ (pow_ne_zero _ h_step_hyp_29984)]
  let IsCoreArithmeticLtPred24 : Fin (T.t + 1) → T.ConvexMeasureNs736 u := fun b => T.artinGaloisDef_1286 u b / q
  have h_step_hyp_12850 : ∀ b, ((IsCoreArithmeticLtPred24 b : T.ConvexMeasureNs736 u) : Ω) ∈ T.Φ u := fun b => by
    have hq' : (q : Ω) ≠ 0 := fun h => h_step_hyp_29984 (Subtype.ext h)
    have hb : (T.s u b) / T.s u 0 ∈ T.Φ u := by
      have := T.schemes_curves_eq_lem_942 (u := u) b
      simpa [IsArtinGaloisMemPred58] using this
    have h1 : ((IsCoreArithmeticLtPred24 b : T.ConvexMeasureNs736 u) : Ω) = (T.s u b / T.s u 0) / ((q : Ω) / T.s u 0) := by
      simp only [IsCoreArithmeticLtPred24, IntermediateField.coe_div]
      field_simp
      rfl
    rw [h1]; exact div_mem hb h_mem_hyp_436
  have h_step_hyp_7096 : ∀ b, v.ArtinGaloisNs3068 (IsCoreArithmeticLtPred24 b) 0 := fun b => by
    have := core_arithmetic_eq_lem_15176.1.1 b
    rw [Place.artin_galois_iff_lem_30] at this ⊢
    simpa [IsCoreArithmeticLtPred24, map_div₀, polynomial_rings_eq_lem_774] using this
  have h_step_hyp_17714 : ∀ b, T.artinGaloisDef_1286 u b = IsCoreArithmeticLtPred24 b * q := fun b => by
    simp only [IsCoreArithmeticLtPred24]; rw [div_mul_cancel₀ _ h_step_hyp_29984]
  let F : (↥c.support ⊕ Fin (T.t + 1)) → T.ConvexMeasureNs736 u := Sum.elim (fun e => d e.1) IsCoreArithmeticLtPred24
  let G : (↥c.support ⊕ Fin (T.t + 1)) → TensorRestricts v := fun i => zmodZmodDef v (F i)
  have h_step_hyp_39738 : ∀ i, ((F i : T.ConvexMeasureNs736 u) : Ω) ∈ T.Φ u := by
    rintro (e | b)
    · exact h_step_hyp_19122 e.1
    · exact h_step_hyp_12850 b
  have h_step_hyp_62854 : ∀ i, v.ArtinGaloisNs3068 (F i) 0 := by
    rintro (e | b)
    · exact h_step_hyp_31728 e.1
    · exact h_step_hyp_7096 b
  let h_step_hyp_4308 : ℕ → Algebra.adjoin ArtinGaloisStruct462 (Set.range G) := fun e =>
    if h : e ∈ c.support then ⟨zmodZmodDef v (d e), Algebra.subset_adjoin ⟨Sum.inl ⟨e, h⟩, rfl⟩⟩ else 0
  let P : Polynomial (Algebra.adjoin ArtinGaloisStruct462 (Set.range G)) := ∑ e ∈ PolynomialRingsNs1206, Polynomial.monomial e (h_step_hyp_4308 e)
  have h_supp_mem_hyp_74 : e0 ∈ c.support := (Finset.mem_filter.1 he0).1
  have hP0 : P ≠ 0 := by
    intro hP
    have h1 : P.coeff e0 = h_step_hyp_4308 e0 := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' PolynomialRingsNs1206 e0 (fun e => h_step_hyp_4308 e), if_pos he0]
    rw [hP, Polynomial.coeff_zero] at h1
    have h2 : zmodZmodDef v (d e0) = 0 := by
      rw [show h_step_hyp_4308 e0 = ⟨zmodZmodDef v (d e0), Algebra.subset_adjoin ⟨Sum.inl ⟨e0, h_supp_mem_hyp_74⟩, rfl⟩⟩ from dif_pos h_supp_mem_hyp_74] at h1
      exact congrArg Subtype.val h1.symm
    rw [schemes_curves_iff_lem_122 v (h_step_hyp_31728 e0)] at h2
    have h3 : v.ArtinGaloisNs3068 (c' e0) 1 := by
      rw [hcd e0]; simpa using h2.mul (polynomial_rings_eq_lem_1442.pow e0)
    exact (Finset.mem_filter.1 he0).2 h3
  have h_poly_hyp_74 : Polynomial.aeval (zmodZmodDef v q) P = 0 := by
    simp only [P, map_sum, Polynomial.aeval_monomial]
    have h1 : ∀ e ∈ PolynomialRingsNs1206, (algebraMap (Algebra.adjoin ArtinGaloisStruct462 (Set.range G)) (TensorRestricts v) (h_step_hyp_4308 e)) * zmodZmodDef v q ^ e =
        zmodZmodDef v (c' e) := fun e he => by
      have core_arithmetic_eq_lem_4516 : e ∈ c.support := (Finset.mem_filter.1 he).1
      rw [hcd e, schemes_curves_eq_lem_2584 v (h_step_hyp_31728 e) (polynomial_rings_eq_lem_1442.pow e |>.mono (by simp)), schemes_curves_eq_lem_4002 v polynomial_rings_eq_lem_1442,
        show h_step_hyp_4308 e = ⟨zmodZmodDef v (d e), Algebra.subset_adjoin ⟨Sum.inl ⟨e, core_arithmetic_eq_lem_4516⟩, rfl⟩⟩ from dif_pos core_arithmetic_eq_lem_4516]
      rfl
    rw [Finset.sum_congr rfl h1, ← sum_mem_lem_1632 v PolynomialRingsNs1206 _ (fun e _ => IsSumExistsPred28 e)]
    exact (schemes_curves_iff_lem_122 v (Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun e _ => IsSumExistsPred28 e)).2 hy
  have hρ : IsAlgebraic (Algebra.adjoin ArtinGaloisStruct462 (Set.range G)) (zmodZmodDef v q) := ⟨P, hP0, h_poly_hyp_74⟩
  have hR : ∀ b : J, zmodZmodDef v (T.artinGaloisDef_1286 u b) ∈ Algebra.adjoin ArtinGaloisStruct462 (insert (zmodZmodDef v q) (Set.range G)) := fun b => by
    rw [h_step_hyp_17714 b, schemes_curves_eq_lem_2584 v (h_step_hyp_7096 b) polynomial_rings_eq_lem_1442]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨Sum.inr b.1, rfl⟩))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  obtain ⟨J', hJ', hcard⟩ := card_le_lem_1024 G (zmodZmodDef v q) hρ (fun b : J => zmodZmodDef v (T.artinGaloisDef_1286 u b)) hR matrix_eq_zero_lem_168
  have := T.card_le_lem_1126 core_arithmetic_eq_lem_15176 (fun j : J' => F j) (fun j => h_step_hyp_39738 j) (fun j => h_step_hyp_62854 j) hJ'
  omega

theorem mvpoly_poly_exists_lem_186 {v} (core_arithmetic_eq_lem_15176 : T.MatrixLinearGenNs u v) : ∃ (s : T.ConvexMeasureNs736 u) (e : ℕ), v.nat_deg_exists_lem s = 1 ∧ T.Int u s ∧ T.IsArtinGaloisMemPred58 u s e := T.schemes_curves_exists_lem_134 core_arithmetic_eq_lem_15176
theorem schemes_curves_eq_of_mvpoly_poly_lem_2 {k K σ' : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (x : σ' → K)
    (hx : ∀ i, v.ArtinGaloisNs3068 (x i) 0) (P : MvPolynomial σ' k) :
    zmodZmodDef v (aeval x P) = aeval (fun i => zmodZmodDef v (x i)) P := by
  have h_step_hyp_26672 : ∀ a (h : a ∈ valDef_28 v), zmodZmodDef v a = IsLocalRing.residue _ ⟨a, h⟩ := fun a h => by simp only [zmodZmodDef, h, ↓reduceDIte]
  have hmem : ∀ Q : MvPolynomial σ' k, aeval x Q ∈ valDef_28 v := fun Q =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.artin_galois_iff_lem_30.1 (Place.ArtinGaloisNs3068.aeval hx Q))
  have hxm : ∀ i, x i ∈ valDef_28 v := fun i => (Valuation.mem_valuationSubring_iff _ _).2 (v.artin_galois_iff_lem_30.1 (hx i))
  have core_arithmetic_eq_lem_13084 : ∀ a b, a ∈ valDef_28 v → b ∈ valDef_28 v → zmodZmodDef v (a + b) = zmodZmodDef v a + zmodZmodDef v b := by
    intro a b ha hb
    rw [h_step_hyp_26672 _ (add_mem ha hb), h_step_hyp_26672 a ha, h_step_hyp_26672 b hb, ← map_add]
    rfl
  have matrix_linear_mem_lem_1030 : ∀ a b, a ∈ valDef_28 v → b ∈ valDef_28 v → zmodZmodDef v (a * b) = zmodZmodDef v a * zmodZmodDef v b := by
    intro a b ha hb
    rw [h_step_hyp_26672 _ (mul_mem ha hb), h_step_hyp_26672 a ha, h_step_hyp_26672 b hb, ← map_mul]
    rfl
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C, h_step_hyp_26672 _ (artin_galois_mem_lem_718 v c)]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, core_arithmetic_eq_lem_13084 _ _ (hmem p) (hmem q), hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, matrix_linear_mem_lem_1030 _ _ (hmem p) (hxm i), hp]

theorem schemes_curves_prop_lem_242 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (n : ℕ) (z : Fin n → K)
    (hz : ∀ i, v.ArtinGaloisNs3068 (z i) 0) (hr : AlgebraicIndependent k fun i => zmodZmodDef v (z i)) (a : K) (ha : v.nat_deg_exists_lem a ≠ 0) :
    AlgebraicIndependent k (Fin.cons a z : Fin (n + 1) → K) := by
  have h_step_hyp_26672 : ∀ b (h : b ∈ valDef_28 v), zmodZmodDef v b = IsLocalRing.residue _ ⟨b, h⟩ := fun b h => by simp only [zmodZmodDef, h, ↓reduceDIte]
  have matrix_linear_le_lem_796 : ∀ b, v.ArtinGaloisNs3068 b 0 → zmodZmodDef v b ≠ 0 → v.val b = 1 := by
    intro b hb polynomial_rings_eq_lem_496
    have artin_galois_exists_lem_376 : b ∈ valDef_28 v := (Valuation.mem_valuationSubring_iff _ _).2 (v.artin_galois_iff_lem_30.1 hb)
    refine le_antisymm (v.artin_galois_iff_lem_30.1 hb) (not_lt.1 fun hlt => polynomial_rings_eq_lem_496 ?_)
    rw [h_step_hyp_26672 b artin_galois_exists_lem_376, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨w, hw⟩
    have hmul : (⟨b, artin_galois_exists_lem_376⟩ : valDef_28 v) * ((w⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) = 1 := by rw [← hw]; exact w.mul_inv
    have h1 := congrArg (fun y : valDef_28 v => v.val (y : K)) hmul
    simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at h1
    have h2 : v.val (((w⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) : K) ≤ 1 :=
      (Valuation.mem_valuationSubring_iff _ _).1 (((w⁻¹ : (valDef_28 v)ˣ) : valDef_28 v)).2
    have h3 : v.val b * v.val (((w⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) : K) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
    exact absurd h1 (ne_of_lt h3)
  have hzi : AlgebraicIndependent k z := by
    rw [algebraicIndependent_iff] at hr ⊢
    intro P hP
    apply hr P
    rw [← schemes_curves_eq_of_mvpoly_poly_lem_2 v z hz P, hP, h_step_hyp_26672 0 (zero_mem _)]
    exact map_zero _
  have hunit : ∀ q : Algebra.adjoin k (Set.range z), q ≠ 0 → v.val (q : K) = 1 := by
    intro q hq
    obtain ⟨P, hP⟩ : ∃ P, aeval z P = (q : K) := by
      have : (q : K) ∈ (MvPolynomial.aeval (R := k) z).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]; exact q.2
      obtain ⟨P, hP⟩ := this
      exact ⟨P, hP⟩
    have hq' : (q : K) ≠ 0 := fun h => hq (Subtype.ext h)
    have hP0 : P ≠ 0 := by rintro rfl; simp at hP; exact hq' hP.symm
    have IsSumExistsPred28 : v.ArtinGaloisNs3068 (q : K) 0 := hP ▸ Place.ArtinGaloisNs3068.aeval hz P
    refine matrix_linear_le_lem_796 _ IsSumExistsPred28 ?_
    rw [← hP, schemes_curves_eq_of_mvpoly_poly_lem_2 v z hz P]
    exact fun h0 => hP0 ((algebraicIndependent_iff.1 hr) P h0)
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have matrix_linear_mem_lem_1702 : Transcendental (Algebra.adjoin k (Set.range z)) a := by
    rw [transcendental_iff]
    intro p hp
    by_contra hp0
    have coeff_ne_zero_of_val_lem : p.support.Nonempty := Polynomial.support_nonempty.2 hp0
    set d := v.nat_deg_exists_lem a with hd
    let j := if 0 < d then p.support.min' coeff_ne_zero_of_val_lem else p.support.max' coeff_ne_zero_of_val_lem
    have hj : j ∈ p.support := by
      simp only [j]; split_ifs
      · exact p.support.min'_mem coeff_ne_zero_of_val_lem
      · exact p.support.max'_mem coeff_ne_zero_of_val_lem
    have h_abs_hyp_36 : ∀ i ∈ p.support, v.val (algebraMap (Algebra.adjoin k (Set.range z)) K (p.coeff i) * a ^ i) =
        WithZero.exp (-((i : ℤ) * d)) := by
      intro i hi
      have hc : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
      have hc1 : v.val ((p.coeff i : Algebra.adjoin k (Set.range z)) : K) = 1 := hunit _ hc
      have h_le_hyp_15204 : ((p.coeff i : Algebra.adjoin k (Set.range z)) : K) ≠ 0 := fun h => hc (Subtype.ext h)
      rw [map_mul, map_pow, v.matrix_linear_eq_lem_226 ha0, ← hd]
      change v.val ((p.coeff i : Algebra.adjoin k (Set.range z)) : K) * _ = _
      rw [hc1, one_mul, ← WithZero.exp_nsmul]
      congr 1
      simp [nsmul_eq_mul]
    have hsum : Polynomial.aeval a p = ∑ i ∈ p.support, algebraMap (Algebra.adjoin k (Set.range z)) K (p.coeff i) * a ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    have zmodDef_48 : v.val (Polynomial.aeval a p) = WithZero.exp (-((j : ℤ) * d)) := by
      classical
      rw [hsum, Valuation.map_sum_eq_of_lt _ hj, h_abs_hyp_36 j hj]
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      rw [h_abs_hyp_36 i hi.1, h_abs_hyp_36 j hj, WithZero.exp_lt_exp]
      have hij : i ≠ j := hi.2
      by_cases core_arithmetic_exists_lem_828 : 0 < d
      · have hle : j ≤ i := by
          simp only [j, core_arithmetic_exists_lem_828, ↓reduceIte]; exact p.support.min'_le i hi.1
        have hlt : (j : ℤ) < i := by exact_mod_cast lt_of_le_of_ne hle (Ne.symm hij)
        nlinarith
      · have hdn : d < 0 := lt_of_le_of_ne (not_lt.1 core_arithmetic_exists_lem_828) ha
        have hle : i ≤ j := by
          simp only [j, core_arithmetic_exists_lem_828, ↓reduceIte]; exact p.support.le_max' i hi.1
        have hlt : (i : ℤ) < j := by exact_mod_cast lt_of_le_of_ne hle hij
        nlinarith
    rw [hp, map_zero] at zmodDef_48
    exact WithZero.exp_ne_zero zmodDef_48.symm
  have h_step_hyp_51478 := (hzi.option_iff_transcendental a).2 matrix_linear_mem_lem_1702
  refine (algebraicIndependent_equiv' (finSuccEquiv n) ?_).2 h_step_hyp_51478
  funext i
  cases i using Fin.cases <;> simp

theorem schemes_curves_eq_lem_3246 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) {x : K}
    (hx : x ∈ valDef_28 v) : zmodZmodDef v x = IsLocalRing.residue (valDef_28 v) ⟨x, hx⟩ := by
  simp [zmodZmodDef, hx]

theorem schemes_curves_iff_lem_198 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) {x : K}
    (hx : v.val x ≤ 1) : zmodZmodDef v x = 0 ↔ v.val x < 1 := by
  have hx' : x ∈ valDef_28 v := (Valuation.mem_valuationSubring_iff _ _).2 hx
  rw [schemes_curves_eq_lem_3246 v hx', IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne hx fun h1 => h ?_
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, (Valuation.mem_valuationSubring_iff _ _).2 (by rw [map_inv₀, h1, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ hx0)⟩
  · intro h hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have h2 : v.val (x * (w : K)) = 1 := by
      have := congrArg (fun z : valDef_28 v => v.val (z : K)) hw
      simpa using this
    have hw1 : v.val (w : K) ≤ 1 := w.2
    rw [map_mul] at h2
    have : v.val x * v.val (w : K) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' hw1) h
    rw [h2] at this
    exact lt_irrefl _ this

theorem schemes_curves_eq_lem_2404 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) {x y : K}
    (hx : v.val x ≤ 1) (hy : v.val y ≤ 1) :
    zmodZmodDef v (x + y) = zmodZmodDef v x + zmodZmodDef v y ∧ zmodZmodDef v (x * y) = zmodZmodDef v x * zmodZmodDef v y := by
  have hx' : x ∈ valDef_28 v := (Valuation.mem_valuationSubring_iff _ _).2 hx
  have hy' : y ∈ valDef_28 v := (Valuation.mem_valuationSubring_iff _ _).2 hy
  refine ⟨?_, ?_⟩
  · rw [schemes_curves_eq_lem_3246 v (add_mem hx' hy'), schemes_curves_eq_lem_3246 v hx', schemes_curves_eq_lem_3246 v hy', ← map_add]
    rfl
  · rw [schemes_curves_eq_lem_3246 v (mul_mem hx' hy'), schemes_curves_eq_lem_3246 v hx', schemes_curves_eq_lem_3246 v hy', ← map_mul]
    rfl

theorem sum_mem_lem_800 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (s : Finset ℕ)
    (g : ℕ → K) (hg : ∀ e ∈ s, v.val (g e) ≤ 1) : zmodZmodDef v (∑ e ∈ s, g e) = ∑ e ∈ s, zmodZmodDef v (g e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (schemes_curves_iff_lem_198 v (x := 0) (by simp)).2 (by simp)
  | insert e s he ih =>
    rw [Finset.sum_insert he, Finset.sum_insert he]
    have hs : v.val (∑ i ∈ s, g i) ≤ 1 := Valuation.map_sum_le _ fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [(schemes_curves_eq_lem_2404 v (hg e (Finset.mem_insert_self e s)) hs).1,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

theorem schemes_curves_prop_of_sum_lem_4 {k K ι' : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (p : K → Prop) (n : ℕ)
    (hp : ∀ f : Fin (n + 1) → K, (∀ i, p (f i)) → ¬ AlgebraicIndependent k f) (a : K) (ha : p a) (hao : v.nat_deg_exists_lem a ≠ 0)
    (r : ι' → K) (hr : ∀ i, v.ArtinGaloisNs3068 (r i) 0) (matrix_linear_mem_lem_1702 : (n : Cardinal) ≤ mvpoly_poly_eq_lem_4 k (Set.range fun i => zmodZmodDef v (r i)))
    (σ : K) (hσ : v.val σ = 1) (hy : ∀ i, p (r i / σ)) (E : Finset ℕ) (hE : E.Nonempty) (ψ : ℕ → K)
    (hψ : ∀ e ∈ E, p (ψ e) ∧ v.val (ψ e) = 1) (hs : v.val (∑ e ∈ E, ψ e * σ ^ e) < 1) : False := by
  classical
  have hyv : ∀ i, v.val (r i / σ) ≤ 1 := fun i => by
    rw [map_div₀, hσ, div_one]; exact v.artin_galois_iff_lem_30.1 (hr i)
  have h_le_hyp_11494 : σ ≠ 0 := by
    intro h
    rw [h, map_zero] at hσ
    exact zero_ne_one hσ
  have deriv_coeff_nat_deg_le_lem_6 : ∀ e : ℕ, v.val (σ ^ e) = 1 := fun e => by rw [map_pow, hσ, one_pow]
  have h_step_hyp_11762 : ∀ e : ℕ, zmodZmodDef v (σ ^ e) = zmodZmodDef v σ ^ e := by
    intro e
    induction e with
    | zero =>
      have h1 := (schemes_curves_eq_lem_2404 v (x := 1) (y := 1) (by simp) (by simp)).2
      simp only [mul_one, pow_zero] at h1 ⊢
      have h0 : zmodZmodDef v (1 : K) ≠ 0 := by
        rw [Ne, schemes_curves_iff_lem_198 v (by simp)]; simp
      exact (mul_eq_left₀ h0).mp h1.symm
    | succ e ih => rw [pow_succ, (schemes_curves_eq_lem_2404 v (deriv_coeff_nat_deg_le_lem_6 e).le hσ.le).2, ih, pow_succ]
  set G : Set (TensorRestricts v) := Set.range (fun i => zmodZmodDef v (r i / σ)) ∪ (fun e => zmodZmodDef v (ψ e)) '' (E : Set ℕ) with hG
  set ρ := zmodZmodDef v σ with h_step_hyp_49854
  have h_mem_hyp_822 : ∀ e ∈ E, zmodZmodDef v (ψ e) ∈ Algebra.adjoin k G := fun e he =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨e, he, rfl⟩)
  have hρ : IsAlgebraic (Algebra.adjoin k G) ρ := by
    obtain ⟨e0, he0⟩ := hE
    let c : ℕ → Algebra.adjoin k G := fun e => if h : e ∈ E then ⟨zmodZmodDef v (ψ e), h_mem_hyp_822 e h⟩ else 0
    refine ⟨∑ e ∈ E, Polynomial.C (c e) * Polynomial.X ^ e, ?_, ?_⟩
    · intro hQ
      have h1 := congrArg (fun q => Polynomial.coeff q e0) hQ
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h1
      simp only [Finset.sum_ite_eq, he0, ↓reduceIte] at h1
      have h2 : zmodZmodDef v (ψ e0) = 0 := by
        have := congrArg Subtype.val h1
        simpa [c, he0] using this
      rw [schemes_curves_iff_lem_198 v (hψ e0 he0).2.le, (hψ e0 he0).2] at h2
      exact lt_irrefl _ h2
    · have hsum : zmodZmodDef v (∑ e ∈ E, ψ e * σ ^ e) = 0 :=
        (schemes_curves_iff_lem_198 v hs.le).2 hs
      rw [sum_mem_lem_800 v E _ (fun e he => by rw [map_mul, (hψ e he).2, deriv_coeff_nat_deg_le_lem_6, one_mul])] at hsum
      rw [← hsum, map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        (schemes_curves_eq_lem_2404 v (hψ e he).2.le (deriv_coeff_nat_deg_le_lem_6 e).le).2, h_step_hyp_11762]
      simp [c, he, ρ]
  set MatrixLinearNs1918 : Set (TensorRestricts v) := Set.range fun i => zmodZmodDef v (r i) with h_step_hyp_58482
  have h_step_hyp_14068 : ∀ x ∈ MatrixLinearNs1918, IsAlgebraic (Algebra.adjoin k G) x := by
    rintro _ ⟨i, rfl⟩
    have hri : zmodZmodDef v (r i) = zmodZmodDef v (r i / σ) * ρ := by
      rw [h_step_hyp_49854, ← (schemes_curves_eq_lem_2404 v (hyv i) hσ.le).2, div_mul_cancel₀ _ h_le_hyp_11494]
    have core_arithmetic_prop_lem_2620 : zmodZmodDef v (r i) ∈ Algebra.adjoin k (insert ρ G) := by
      rw [hri]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_union_left _ ⟨i, rfl⟩)))
        (Algebra.subset_adjoin (Set.mem_insert _ _))
    have h1 : IsAlgebraic (Algebra.adjoin k (insert ρ G)) (zmodZmodDef v (r i)) :=
      isAlgebraic_algebraMap (⟨_, core_arithmetic_prop_lem_2620⟩ : Algebra.adjoin k (insert ρ G))
    refine h1.adjoin_of_forall_isAlgebraic ?_
    rintro x ⟨hx, h_step_hyp_56972⟩
    rcases hx with rfl | hx
    · exact hρ
    · exact absurd hx h_step_hyp_56972
  have hfR : FaithfulSMul k (TensorRestricts v) := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (TensorRestricts v)).injective
  have h_le_hyp_8228 : FaithfulSMul k (IntermediateField.adjoin k MatrixLinearNs1918) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (IntermediateField.adjoin k MatrixLinearNs1918)).injective
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis k (IntermediateField.adjoin k MatrixLinearNs1918)
  have core_arithmetic_prop_lem_3428 : Cardinal.mk (Fin n) ≤ Cardinal.mk b := by
    rw [hb.cardinalMk_eq_trdeg, Cardinal.mk_fin]
    exact matrix_linear_mem_lem_1702
  obtain ⟨emb⟩ := core_arithmetic_prop_lem_3428
  let z : Fin n → TensorRestricts v := fun i => ((emb i : b) : IntermediateField.adjoin k MatrixLinearNs1918)
  have h_step_hyp_48012 : AlgebraicIndependent k z :=
    (hb.1.comp emb emb.injective).map' (f := (IntermediateField.adjoin k MatrixLinearNs1918).val) (IntermediateField.adjoin k MatrixLinearNs1918).val.injective
  have h_step_hyp_57454 : ∀ i, IsAlgebraic (Algebra.adjoin k G) (z i) := by
    intro i
    have h1 : IsAlgebraic (IntermediateField.adjoin k MatrixLinearNs1918) (z i) :=
      isAlgebraic_algebraMap ((emb i : b) : IntermediateField.adjoin k MatrixLinearNs1918)
    rw [IntermediateField.isAlgebraic_adjoin_iff] at h1
    exact h1.adjoin_of_forall_isAlgebraic fun x hx => h_step_hyp_14068 x hx.1
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid k (TensorRestricts v)).exists_isBasis G
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  have val_fld_2436 : (AlgebraicIndependent.matroid k (TensorRestricts v)).IsBasis B (G ∪ Set.range z) := by
    refine AlgebraicIndependent.matroid_isBasis_iff.2 ⟨hB.1, hB.2.1.trans Set.subset_union_left, ?_⟩
    rintro x (hx | ⟨i, rfl⟩)
    · exact hB.2.2 x hx
    · exact (h_step_hyp_57454 i).adjoin_of_forall_isAlgebraic fun x hx => hB.2.2 x hx.1
  have IsConvexMeasureExistsPred82 : (AlgebraicIndependent.matroid k (TensorRestricts v)).Indep (Set.range z) :=
    AlgebraicIndependent.matroid_indep_iff.2 h_step_hyp_48012.to_subtype_range
  have hcard := IsConvexMeasureExistsPred82.cardinalMk_le_isBasis val_fld_2436 Set.subset_union_right
  rw [Cardinal.mk_range_eq z h_step_hyp_48012.injective] at hcard
  obtain ⟨card_mem_lem_36⟩ := hcard
  have hlift : ∀ g ∈ G, ∃ w, p w ∧ v.ArtinGaloisNs3068 w 0 ∧ zmodZmodDef v w = g := by
    rintro g (⟨i, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨_, hy i, v.artin_galois_iff_lem_30.2 (hyv i), rfl⟩
    · exact ⟨_, (hψ e he).1, v.artin_galois_iff_lem_30.2 (hψ e he).2.le, rfl⟩
  choose w hwp h_exp_le_hyp_40 h_step_hyp_22948 using fun i : Fin n => hlift _ (hB.2.1 (card_mem_lem_36 i).2)
  have hres : AlgebraicIndependent k fun i => zmodZmodDef v (w i) := by
    have : (fun i => zmodZmodDef v (w i)) = (fun x : B => (x : TensorRestricts v)) ∘ card_mem_lem_36 := funext fun i => h_step_hyp_22948 i
    rw [this]
    exact hB.1.comp card_mem_lem_36 card_mem_lem_36.injective
  refine hp _ ?_ (schemes_curves_prop_lem_242 v n w h_exp_le_hyp_40 hres a hao)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using ha
  · simpa using hwp j

theorem schemes_curves_ne_zero_lem_180 {g : Ω} {e : ℤ} (h : T.IsArtinGaloisMemPred58 u g e) : g ∈ T.ConvexMeasureNs736 u := by
  have h0 : T.s u 0 ≠ 0 := (T.MatrixLinearStruct10 u).1.ne_zero 0
  have h1 : g / T.s u 0 ^ e ∈ T.ConvexMeasureNs736 u := T.abs_le_lem_588 u h
  have h2 : T.s u 0 ^ e ∈ T.ConvexMeasureNs736 u := zpow_mem (T.submodule_le_lem_68 u 0) e
  have h3 : g = g / T.s u 0 ^ e * T.s u 0 ^ e := by
    rw [div_mul_cancel₀]
    exact zpow_ne_zero e h0
  rw [h3]
  exact mul_mem h1 h2

theorem schemes_curves_prop_lem_1404 (x : T.ConvexMeasureNs736 u) (hx : IsIntegral (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))) x) :
    T.Int u (x : Ω) := by
  have mvpoly_poly_coeff_eq_lem_106 : (Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u))).map (T.ConvexMeasureNs736 u).val =
      Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have hmem : ∀ y : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u)),
      ((y : T.ConvexMeasureNs736 u) : Ω) ∈ Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) := fun y =>
    mvpoly_poly_coeff_eq_lem_106 ▸ Subalgebra.mem_map.2 ⟨y, y.2, rfl⟩
  let φ : Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.artinGaloisDef_1286 u)) →+* Algebra.adjoin ArtinGaloisStruct462 (Set.range (T.s u)) :=
    { toFun := fun y => ⟨_, hmem y⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (T.ConvexMeasureNs736 u).val.toRingHom rfl hx

theorem schemes_curves_ne_zero_lem_144 (a : Fin (T.t + 1)) : T.s u a ≠ 0 := (T.MatrixLinearStruct10 u).1.ne_zero a

theorem submodule_mem_lem_380 (a : Fin (T.t + 1)) : T.IsArtinGaloisMemPred58 u (T.s u a) 1 := by
  have key : ∀ g ∈ Submodule.span ArtinGaloisStruct462 (Set.range (T.w u)), g / T.s u 0 ∈ T.Φ u := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have := (T.schemes_curves_eq_lem_174 (u := u) (isHomogeneous_X ArtinGaloisStruct462 i)).1
      simpa [IsArtinGaloisMemPred58] using this
    | zero => simp
    | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def, mul_div_assoc]
      exact mul_mem (IntermediateField.algebraMap_mem _ c) hx
  have := key _ (T.artin_galois_mem_lem_1372 u a)
  simpa [IsArtinGaloisMemPred58] using this

theorem schemes_curves_mem_lem_174 {g : Ω} {e : ℤ} (h : T.IsArtinGaloisMemPred58 u g e) (a : Fin (T.t + 1)) : g / T.s u a ^ e ∈ T.Φ u := by
  have h0 := T.schemes_curves_ne_zero_lem_144 (u := u) 0
  have ha := T.schemes_curves_ne_zero_lem_144 (u := u) a
  have h1 : T.s u a / T.s u 0 ∈ T.Φ u := by simpa [IsArtinGaloisMemPred58] using T.submodule_mem_lem_380 (u := u) a
  have : g / T.s u a ^ e = (g / T.s u 0 ^ e) / (T.s u a / T.s u 0) ^ e := by
    rw [div_zpow]
    field_simp
  rw [this]
  exact div_mem h (zpow_mem h1 e)

theorem schemes_curves_not_lem_6 (f : Fin (T.t + 1) → T.ConvexMeasureNs736 u) (hf : ∀ i, (f i : Ω) ∈ T.Φ u) :
    ¬ AlgebraicIndependent ArtinGaloisStruct462 f := by
  intro hind
  let g : Fin (T.t + 1) → T.Φ u := fun i => ⟨f i, hf i⟩
  have hg : AlgebraicIndependent ArtinGaloisStruct462 g :=
    AlgebraicIndependent.of_comp (IntermediateField.inclusion (T.abs_le_lem_588 u)) (by exact hind)
  have := hg.cardinalMk_le_trdeg
  rw [T.schemes_curves_eq_lem_1450 u, Cardinal.mk_fin] at this
  norm_cast at this
  omega

theorem schemes_curves_le_lem_314 : ((T.t + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ArtinGaloisStruct462 (T.ConvexMeasureNs736 u) := by
  have hind : AlgebraicIndependent ArtinGaloisStruct462 (T.artinGaloisDef_1286 u) :=
    AlgebraicIndependent.of_comp (T.ConvexMeasureNs736 u).val (by exact (T.MatrixLinearStruct10 u).1)
  simpa using hind.cardinalMk_le_trdeg

theorem schemes_curves_le_lem_116 {v : Place ArtinGaloisStruct462 (T.ConvexMeasureNs736 u)} (core_arithmetic_eq_lem_15176 : IsArtinGaloisMemPred50 (T.artinGaloisDef_1286 u) v) :
    (T.t : Cardinal) ≤ mvpoly_poly_eq_lem_4 ArtinGaloisStruct462 (Set.range fun a => zmodZmodDef v (T.artinGaloisDef_1286 u a)) := by
  have h := core_arithmetic_eq_lem_15176.2
  have h2 := T.schemes_curves_le_lem_314 (u := u)
  rw [← h] at h2
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (hlt.trans (Cardinal.natCast_lt_aleph0))
  rw [hm] at hlt h2
  norm_cast at hlt h2
  omega

theorem schemes_curves_exists_lem_150 {v : Place ArtinGaloisStruct462 (T.ConvexMeasureNs736 u)} (core_arithmetic_eq_lem_15176 : IsArtinGaloisMemPred50 (T.artinGaloisDef_1286 u) v) : ∃ a, v.val (T.artinGaloisDef_1286 u a) = 1 := by
  by_contra hno
  push Not at hno
  have hz : ∀ a, zmodZmodDef v (T.artinGaloisDef_1286 u a) = 0 := by
    intro a
    have hle : v.val (T.artinGaloisDef_1286 u a) ≤ 1 := v.artin_galois_iff_lem_30.1 (core_arithmetic_eq_lem_15176.1 a)
    have hlt : v.val (T.artinGaloisDef_1286 u a) < 1 := lt_of_le_of_ne hle (hno a)
    have hmem : (T.artinGaloisDef_1286 u a) ∈ valDef_28 v := hle
    rw [zmodZmodDef, dif_pos hmem]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((Valuation.mem_maximalIdeal_iff (v := v.val)).2 hlt)
  have matrix_linear_mem_lem_1702 := T.schemes_curves_le_lem_116 core_arithmetic_eq_lem_15176
  have hbot : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range fun a => zmodZmodDef v (T.artinGaloisDef_1286 u a)) = ⊥ := by
    rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    show zmodZmodDef v (T.artinGaloisDef_1286 u a) ∈ ((⊥ : IntermediateField ArtinGaloisStruct462 (TensorRestricts v)) : Set (TensorRestricts v))
    rw [hz a]
    exact zero_mem _
  have h0 : mvpoly_poly_eq_lem_4 ArtinGaloisStruct462 (Set.range fun a => zmodZmodDef v (T.artinGaloisDef_1286 u a)) = 0 := by
    unfold mvpoly_poly_eq_lem_4
    rw [hbot]
    exact le_antisymm ((trdeg_le_of_injective (IntermediateField.botEquiv ArtinGaloisStruct462 (TensorRestricts v)).toAlgHom
      (IntermediateField.botEquiv ArtinGaloisStruct462 (TensorRestricts v)).injective).trans_eq trdeg_eq_zero) zero_le
  rw [h0] at matrix_linear_mem_lem_1702
  have := T.convex_measure_le_lem_750
  norm_cast at matrix_linear_mem_lem_1702
  omega

theorem schemes_curves_le_lem_128 {v} (core_arithmetic_eq_lem_15176 : T.MatrixLinearGenNs u v) (c : ℕ →₀ Ω) (hc : ∀ e, T.IsArtinGaloisMemPred58 u (c e) e) (x : T.ConvexMeasureNs736 u)
    (hx : (x : Ω) = c.sum (fun _ y => y)) (e : ℕ) : v.val ⟨c e, T.schemes_curves_ne_zero_lem_180 (hc e)⟩ ≤ v.val x := by
  classical
  by_contra hlt
  push Not at hlt
  let f : ℕ → T.ConvexMeasureNs736 u := fun e => ⟨c e, T.schemes_curves_ne_zero_lem_180 (hc e)⟩
  have hfe : ∀ e, ((f e : T.ConvexMeasureNs736 u) : Ω) = c e := fun e => rfl
  have hxs : x = ∑ e ∈ c.support, f e := by
    apply Subtype.ext
    rw [hx, Finsupp.sum]
    push_cast
    rfl
  change v.val x < v.val (f e) at hlt
  have h_supp_mem_hyp_34 : e ∈ c.support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    have : f e = 0 := Subtype.ext (by simp [hfe, h0])
    rw [this, map_zero] at hlt
    exact not_lt_zero hlt
  obtain ⟨e0, he0, hmax⟩ := c.support.exists_max_image (fun e => v.val (f e)) ⟨e, h_supp_mem_hyp_34⟩
  have hxm : v.val x < v.val (f e0) := lt_of_lt_of_le hlt (hmax e h_supp_mem_hyp_34)
  have hm0 : v.val (f e0) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hxm)
  obtain ⟨a, ha⟩ := T.schemes_curves_exists_lem_150 core_arithmetic_eq_lem_15176.1
  have h_le_hyp_11494 : T.artinGaloisDef_1286 u a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha
    exact zero_ne_one ha
  have core_arithmetic_eq_zero_lem_46 : f e0 ≠ 0 := by
    intro h0
    apply hm0
    rw [h0, map_zero]
  have h_le_hyp_11608 : f e0 / T.artinGaloisDef_1286 u a ^ e0 ≠ 0 := div_ne_zero core_arithmetic_eq_zero_lem_46 (pow_ne_zero _ h_le_hyp_11494)
  have h_step_hyp_26680 : v.val (f e0 / T.artinGaloisDef_1286 u a ^ e0) = v.val (f e0) := by
    rw [map_div₀, map_pow, ha, one_pow, div_one]
  obtain ⟨b, h_step_hyp_59980, h_step_hyp_30400⟩ := core_arithmetic_eq_lem_15176.2
  refine schemes_curves_prop_of_sum_lem_4 v (fun y : T.ConvexMeasureNs736 u => (y : Ω) ∈ T.Φ u) T.t T.schemes_curves_not_lem_6 b h_step_hyp_59980 h_step_hyp_30400 (T.artinGaloisDef_1286 u)
    core_arithmetic_eq_lem_15176.1.1 (T.schemes_curves_le_lem_116 core_arithmetic_eq_lem_15176.1) (T.artinGaloisDef_1286 u a) ha ?_ (c.support.filter fun e' => v.val (f e') = v.val (f e0))
    ⟨e0, Finset.mem_filter.2 ⟨he0, rfl⟩⟩ (fun e' => f e' / (T.artinGaloisDef_1286 u a ^ e' * (f e0 / T.artinGaloisDef_1286 u a ^ e0))) ?_ ?_
  · intro i
    have q := T.schemes_curves_mem_lem_174 (T.submodule_mem_lem_380 (u := u) i) a
    simpa [artinGaloisDef_1286] using q
  · intro e' matrix_linear_eq_zero_lem_1192
    constructor
    · have witt_subspace_eq_lem_336 := T.schemes_curves_mem_lem_174 (hc e') a
      have core_arithmetic_exists_lem_182 := T.schemes_curves_mem_lem_174 (hc e0) a
      rw [zpow_natCast] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
      have : (((f e' / (T.artinGaloisDef_1286 u a ^ e' * (f e0 / T.artinGaloisDef_1286 u a ^ e0))) : T.ConvexMeasureNs736 u) : Ω) =
          (c e' / T.s u a ^ e') / (c e0 / T.s u a ^ e0) := by
        simp only [IntermediateField.coe_div, IntermediateField.coe_mul, IntermediateField.coe_pow, hfe, artinGaloisDef_1286]
        ring
      show _ ∈ T.Φ u
      rw [this]
      exact div_mem witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
    · rw [map_div₀, map_mul, map_pow, ha, one_pow, one_mul, h_step_hyp_26680, (Finset.mem_filter.1 matrix_linear_eq_zero_lem_1192).2, div_self hm0]
  · have h_abs_hyp_36 : ∀ e', f e' / (T.artinGaloisDef_1286 u a ^ e' * (f e0 / T.artinGaloisDef_1286 u a ^ e0)) * T.artinGaloisDef_1286 u a ^ e' =
        f e' / (f e0 / T.artinGaloisDef_1286 u a ^ e0) := by
      intro e'
      field_simp
    simp_rw [h_abs_hyp_36]
    rw [← Finset.sum_div, map_div₀, h_step_hyp_26680]
    have hsplit : ∑ e' ∈ c.support.filter (fun e' => v.val (f e') = v.val (f e0)), f e' =
        x - ∑ e' ∈ c.support.filter (fun e' => ¬ v.val (f e') = v.val (f e0)), f e' := by
      rw [hxs, ← Finset.sum_filter_add_sum_filter_not c.support (fun e' => v.val (f e') = v.val (f e0))]
      ring
    have h_prod_mem_hyp_4 : v.val (∑ e' ∈ c.support.filter (fun e' => ¬ v.val (f e') = v.val (f e0)), f e') < v.val (f e0) :=
      Valuation.map_sum_lt _ hm0 (fun e' matrix_linear_eq_zero_lem_1192 => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 matrix_linear_eq_zero_lem_1192
        exact lt_of_le_of_ne (hmax e' h1) h2)
    have h_eq_hyp_4868 : v.val (∑ e' ∈ c.support.filter (fun e' => v.val (f e') = v.val (f e0)), f e') < v.val (f e0) := by
      rw [hsplit]
      exact Valuation.map_sub_lt _ hxm h_prod_mem_hyp_4
    exact (div_lt_one₀ (zero_lt_iff.2 hm0)).2 h_eq_hyp_4868

theorem schemes_curves_exists_lem_118 {v v'} (core_arithmetic_eq_lem_15176 : T.MatrixLinearGenNs u v) (hv' : T.MatrixLinearGenNs u v') (h : v ≠ v') : ∃ (s : T.ConvexMeasureNs736 u) (e : ℕ), v.val s = 1 ∧
    v'.val s < 1 ∧ T.Int u s ∧ T.IsArtinGaloisMemPred58 u s e := by
  have := T.schemes_curves_iff_lem_14 u
  obtain ⟨x, hxi, hv1, h_step_hyp_55756⟩ := artin_galois_exists_lem_282 (T.artinGaloisDef_1286 u) core_arithmetic_eq_lem_15176.1 hv'.1 h
  obtain ⟨c, hcx, hc⟩ := T.schemes_curves_eq_lem_3184 x.2 (T.schemes_curves_prop_lem_1404 x hxi)
  have key : ∃ e, 1 ≤ v.val ⟨c e, T.schemes_curves_ne_zero_lem_180 (hc e).2⟩ := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    have hsum : (x : T.ConvexMeasureNs736 u) = ∑ e ∈ c.support, (⟨c e, T.schemes_curves_ne_zero_lem_180 (hc e).2⟩ : T.ConvexMeasureNs736 u) := by
      apply Subtype.ext
      rw [hcx]
      simp [Finsupp.sum]
    have : v.val x < 1 := by
      rw [hsum]
      exact Valuation.map_sum_lt _ one_ne_zero (fun e _ => coeff_ne_zero_of_val_lem e)
    rw [hv1] at this
    exact lt_irrefl _ this
  obtain ⟨e, he⟩ := key
  refine ⟨⟨c e, T.schemes_curves_ne_zero_lem_180 (hc e).2⟩, e, le_antisymm ?_ he,
    lt_of_le_of_lt (T.schemes_curves_le_lem_128 hv' c (fun e => (hc e).2) x hcx e) h_step_hyp_55756, (hc e).1, (hc e).2⟩
  rw [← hv1]
  exact T.schemes_curves_le_lem_128 core_arithmetic_eq_lem_15176 c (fun e => (hc e).2) x hcx e
theorem schemes_curves_mem_of_submodule_lem_8 (x y : Ω) (hx : x ∈ Submodule.span ArtinGaloisStruct462 (Set.range (T.w u)))
    (hy : y ∈ Submodule.span ArtinGaloisStruct462 (Set.range (T.w u))) (hy0 : y ≠ 0) : x / y ∈ T.Φ u := by
  have hw : ∃ j, T.w u j ≠ 0 := by
    by_contra h
    push Not at h
    apply hy0
    have h' : Set.range (T.w u) ⊆ ((⊥ : Submodule ArtinGaloisStruct462 Ω) : Set Ω) := by
      rintro _ ⟨j, rfl⟩
      simp [h j]
    simpa using Submodule.span_le.2 h' hy
  obtain ⟨j, hj⟩ := hw
  have key : ∀ z ∈ Submodule.span ArtinGaloisStruct462 (Set.range (T.w u)), z / T.w u j ∈ T.Φ u := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact subset_adjoin ArtinGaloisStruct462 _ (Or.inl ⟨i, j, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [add_div]; exact add_mem ha hb
    | smul c a _ ha => rw [Algebra.smul_def, mul_div_assoc]; exact mul_mem (IntermediateField.algebraMap_mem _ c) ha
  have e : x / y = (x / T.w u j) / (y / T.w u j) := by field_simp
  rw [e]
  exact div_mem (key x hx) (key y hy)

theorem schemes_curves_iff_lem_210 {k K L Γ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [LinearOrderedCommGroupWithZero Γ] (φ : K →ₐ[k] L) (v : Place k K) (ν : Valuation L Γ)
    (h1 : ∀ c, ν (φ c) ≤ 1 ↔ v.val c ≤ 1) (h2 : ∀ a, ∃ c, ν a = ν (φ c)) :
    ∃ w : Place k L, (∀ a b, w.val a ≤ w.val b ↔ ν a ≤ ν b) ∧ ∀ c, w.val (φ c) = v.val c := by
  have hK : ∀ c c', ν (φ c) ≤ ν (φ c') ↔ v.val c ≤ v.val c' := by
    intro c c'
    by_cases hc' : c' = 0
    · subst hc'
      simp
    · have h0 : v.val c' ≠ 0 := by simpa using hc'
      have h_deriv_hyp_28 : ν (φ c') ≠ 0 := by simpa using hc'
      rw [← div_le_one₀ (zero_lt_iff.2 h_deriv_hyp_28), ← map_div₀ ν, ← map_div₀ φ, h1, map_div₀,
        div_le_one₀ (zero_lt_iff.2 h0)]
  obtain ⟨ch, hch⟩ : ∃ ch : L → K, ∀ a, ν a = ν (φ (ch a)) :=
    ⟨fun a => (h2 a).choose, fun a => (h2 a).choose_spec⟩
  have h_step_hyp_30152 : ∀ a b, v.val (ch a) ≤ v.val (ch b) ↔ ν a ≤ ν b := by
    intro a b
    rw [hch a, hch b, hK]
  have heq : ∀ a b, ν a = ν b → v.val (ch a) = v.val (ch b) :=
    fun a b h => le_antisymm ((h_step_hyp_30152 a b).2 h.le) ((h_step_hyp_30152 b a).2 h.ge)
  have hφ : ∀ c, v.val (ch (φ c)) = v.val c :=
    fun c => le_antisymm ((hK _ _).1 (hch (φ c)).ge) ((hK _ _).1 (hch (φ c)).le)
  let val : Valuation L (WithZero (Multiplicative ℤ)) :=
    { toFun := fun a => v.val (ch a)
      map_zero' := by simpa using hφ 0
      map_one' := by simpa using hφ 1
      map_mul' := fun a b => by
        show v.val (ch (a * b)) = v.val (ch a) * v.val (ch b)
        rw [← map_mul v.val, ← hφ (ch a * ch b)]
        apply heq
        rw [map_mul φ, map_mul ν, map_mul ν, ← hch a, ← hch b]
      map_add_le_max' := fun a b => by
        show v.val (ch (a + b)) ≤ max (v.val (ch a)) (v.val (ch b))
        rcases le_total (ν a) (ν b) with h | h
        · rw [max_eq_right ((h_step_hyp_30152 a b).2 h)]
          exact (h_step_hyp_30152 _ _).2 ((ν.map_add a b).trans (max_eq_right h).le)
        · rw [max_eq_left ((h_step_hyp_30152 b a).2 h)]
          exact (h_step_hyp_30152 _ _).2 ((ν.map_add a b).trans (max_eq_left h).le) }
  refine ⟨⟨val, ?_, ?_⟩, fun a b => h_step_hyp_30152 a b, fun c => hφ c⟩
  · intro n
    obtain ⟨c, rfl⟩ := v.surj n
    exact ⟨φ c, hφ c⟩
  · intro c hc
    show v.val (ch (algebraMap k L c)) = 1
    rw [← φ.commutes c, hφ]
    exact v.const c hc

theorem core_arithmetic_ne_zero_of_matrix_lem_4 (v : Place ArtinGaloisStruct462 (T.Φ u)) : ∃ w : Place ArtinGaloisStruct462 (T.ConvexMeasureNs736 u), IsArtinGaloisPropPred20 (inclusion (T.abs_le_lem_588 u)) w v 1 ∧
    (∀ a, w.ArtinGaloisNs3068 (T.artinGaloisDef_1286 u a) 0) ∧ ∃ a, w.nat_deg_exists_lem (T.artinGaloisDef_1286 u a) = 0 := by
  classical
  obtain ⟨matrix_linear_mem_lem_1702, hsup⟩ := T.schemes_curves_eq_lem_3488 u
  have hs0 : T.s u 0 ≠ 0 := matrix_linear_mem_lem_1702.ne_zero
  have hr : ∀ a, T.s u a / T.s u 0 ∈ T.Φ u :=
    fun a => T.schemes_curves_mem_of_submodule_lem_8 _ _ (T.artin_galois_mem_lem_1372 u a) (T.artin_galois_mem_lem_1372 u 0) hs0
  let r : Fin (T.t + 1) → T.Φ u := fun a => ⟨_, hr a⟩
  have e1 : ∀ a, T.s u a = (r a : Ω) * T.s u 0 := fun a => by
    show T.s u a = T.s u a / T.s u 0 * T.s u 0
    rw [div_mul_cancel₀ _ hs0]
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun a => v.val (r a)) Finset.univ_nonempty
  have core_arithmetic_eq_lem_22782 : r b ≠ 0 := by
    intro h
    have h1 := hb 0 (Finset.mem_univ _)
    have hr0 : r 0 = 1 := Subtype.ext (div_self hs0)
    simp [h, hr0] at h1
  have h_ne_zero_hyp_1704 : (r b : Ω) ≠ 0 := fun h => core_arithmetic_eq_lem_22782 (Subtype.ext h)
  have hsa : ∀ a, T.s u a = algebraMap (T.Φ u) Ω (r a / r b) * T.s u b := by
    intro a
    rw [e1 a, e1 b, map_div₀]
    show _ = (r a : Ω) / (r b : Ω) * ((r b : Ω) * T.s u 0)
    field_simp
  have val_prod_le_lem_4 : Transcendental (T.Φ u) (T.s u b) := by
    intro halg
    apply matrix_linear_mem_lem_1702
    rw [e1 b] at halg
    exact IsAlgebraic.of_mul (y := algebraMap (T.Φ u) Ω (r b))
      (mem_nonZeroDivisors_of_ne_zero h_ne_zero_hyp_1704) (isAlgebraic_algebraMap _) halg
  have hind : AlgebraicIndependent (T.Φ u) (fun _ : Unit => T.s u b) :=
    algebraicIndependent_unique_type_iff.2 val_prod_le_lem_4
  obtain ⟨O, hO, hG⟩ := sum_eq_lem_2034 (valDef_28 v) (fun _ : Unit => T.s u b) hind
  have hmem : ∀ c : T.Φ u, O.valuation (algebraMap (T.Φ u) Ω c) ≤ 1 ↔ v.val c ≤ 1 := by
    intro c
    rw [ValuationSubring.valuation_le_one_iff, ← ValuationSubring.mem_comap, hO]
    exact Iff.rfl
  have mvpoly_poly_log_height_exists_lem_14 : ∀ P : MvPolynomial Unit (T.Φ u), ∃ c : T.Φ u,
      O.valuation (aeval (fun _ : Unit => T.s u b) P) = O.valuation (algebraMap (T.Φ u) Ω c) := by
    intro P
    rcases P.support.eq_empty_or_nonempty with h | h
    · refine ⟨0, ?_⟩
      rw [MvPolynomial.support_eq_empty.1 h]
      simp
    · obtain ⟨α, -, hα⟩ := Finset.exists_mem_eq_sup _ h
        (fun α => O.valuation (algebraMap (T.Φ u) Ω (P.coeff α)))
      exact ⟨P.coeff α, by rw [hG, hα]⟩
  have hx1 : O.valuation (T.s u b) = 1 := by
    have := hG (MvPolynomial.X ())
    rw [MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X] at this
    simpa using this
  have zmodDef_48 : ∀ a : T.ConvexMeasureNs736 u, ∃ c : T.Φ u, O.valuation (a : Ω) = O.valuation (algebraMap (T.Φ u) Ω c) := by
    intro a
    have hF : T.ConvexMeasureNs736 u ≤ (adjoin (T.Φ u) (Set.range fun _ : Unit => T.s u b)).restrictScalars ArtinGaloisStruct462 := by
      rw [← hsup]
      refine sup_le (fun z hz => ?_) ?_
      · exact (IntermediateField.mem_restrictScalars ArtinGaloisStruct462).2
          ((adjoin (T.Φ u) (Set.range fun _ : Unit => T.s u b)).algebraMap_mem ⟨z, hz⟩)
      · rw [adjoin_simple_le_iff, IntermediateField.mem_restrictScalars]
        have e : T.s u 0 = algebraMap (T.Φ u) Ω (r b)⁻¹ * T.s u b := by
          rw [e1 b, map_inv₀, ← mul_assoc]
          show T.s u 0 = ((r b : Ω))⁻¹ * (r b : Ω) * T.s u 0
          rw [inv_mul_cancel₀ h_ne_zero_hyp_1704, one_mul]
        rw [e]
        exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨(), rfl⟩)
    have ha := hF a.2
    rw [IntermediateField.mem_restrictScalars, mem_adjoin_iff_div,
      Algebra.adjoin_range_eq_range_aeval] at ha
    simp only [AlgHom.mem_range] at ha
    obtain ⟨_, ⟨P, rfl⟩, _, ⟨Q, rfl⟩, hpq⟩ := ha
    obtain ⟨cp, hp⟩ := mvpoly_poly_log_height_exists_lem_14 P
    obtain ⟨matrix_linear_prop_of_prime_lem_26, hq⟩ := mvpoly_poly_log_height_exists_lem_14 Q
    refine ⟨cp / matrix_linear_prop_of_prime_lem_26, ?_⟩
    rw [hpq, map_div₀, hp, hq, map_div₀ (algebraMap (T.Φ u) Ω), map_div₀ O.valuation]
  obtain ⟨w, hw, h_step_hyp_42620⟩ := schemes_curves_iff_lem_210 (inclusion (T.abs_le_lem_588 u)) v
    (O.valuation.comap (algebraMap (T.ConvexMeasureNs736 u) Ω)) (fun c => hmem c) (fun a => zmodDef_48 a)
  refine ⟨w, ⟨Nat.one_pos, fun c => ?_⟩, fun a => ?_, b, ?_⟩
  · simp [Place.nat_deg_exists_lem, h_step_hyp_42620]
  · rw [Place.artin_galois_iff_lem_30, ← map_one w.val, hw]
    show O.valuation (T.s u a) ≤ O.valuation 1
    rw [hsa a, map_mul, hx1, mul_one, map_one, hmem, map_div₀,
      div_le_one₀ (zero_lt_iff.2 (by simpa using core_arithmetic_eq_lem_22782))]
    exact hb a (Finset.mem_univ _)
  · have hν : (O.valuation.comap (algebraMap (T.ConvexMeasureNs736 u) Ω)) (T.artinGaloisDef_1286 u b) =
        (O.valuation.comap (algebraMap (T.ConvexMeasureNs736 u) Ω)) 1 := by
      show O.valuation (T.s u b) = O.valuation 1
      rw [hx1, map_one]
    have h : w.val (T.artinGaloisDef_1286 u b) = 1 := by
      rw [← map_one w.val]
      exact le_antisymm ((hw _ _).2 hν.le) ((hw _ _).2 hν.ge)
    simp [Place.nat_deg_exists_lem, h]
theorem deriv_sum_eq_of_mvpoly_poly_lem_158 {σ : Type} [Fintype σ] (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (D : Derivation ArtinGaloisStruct462 Ω Ω)
    (y : σ → Ω) (P : MvPolynomial σ ArtinGaloisStruct462) : D (aeval y P) = ∑ j, aeval y (pderiv j P) * D (y j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add, aeval_X, pderiv_X, add_mul,
      Finset.sum_add_distrib, Pi.single_apply]
    simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc, add_comm]

theorem deriv_coeff_mem_of_mvpoly_poly_lem {σ : Type} [Fintype σ] (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (D : Derivation ArtinGaloisStruct462 Ω Ω)
    (y : σ → Ω) (t : Ω) (q : Polynomial (MvPolynomial σ ArtinGaloisStruct462)) :
    D ((q.map (aeval y).toRingHom).eval t) = (q.derivative.map (aeval y).toRingHom).eval t * D t +
      ∑ j, (∑ k ∈ Finset.range (q.natDegree + 1), aeval y (pderiv j (q.coeff k)) * t ^ k) * D (y j) := by
  classical
  have hN : (q.map (aeval y).toRingHom).natDegree < q.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
  rw [← Polynomial.derivative_map, Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) _ hN,
    Polynomial.eval_eq_sum_range' hN, map_sum]
  simp only [Derivation.leibniz, Derivation.leibniz_pow, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    deriv_sum_eq_of_mvpoly_poly_lem_158, smul_eq_mul, nsmul_eq_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring

theorem poly_deriv_prop_of_mvpoly_lem_10 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (i : S.ι) (χ : Polynomial (MvPolynomial S.ι ArtinGaloisStruct462))
    (hχ : ∀ j, (bind₁ S.F (χ.coeff j)).IsHomogeneous (χ.natDegree - j)) (k : ℕ) :
    (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[k] χ)).IsHomogeneous (χ.natDegree - k) := by
  classical
  rw [Polynomial.eval₂_eq_sum_range]
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  rw [Polynomial.coeff_iterate_derivative]
  by_cases hj : j + k ≤ χ.natDegree
  · have h1 : (bind₁ S.F ((j + k).descFactorial k • χ.coeff (j + k))).IsHomogeneous (χ.natDegree - (j + k)) := by
      rw [map_nsmul]
      have := (mem_homogeneousSubmodule _ _).mpr (hχ (j + k))
      exact (mem_homogeneousSubmodule _ _).mp (nsmul_mem this _)
    have h2 := h1.mul (isHomogeneous_X_pow i j)
    have h3 : χ.natDegree - (j + k) + j = χ.natDegree - k := by omega
    rw [h3] at h2
    simpa using h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [isHomogeneous_zero]

theorem val_iff_lem_432 (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (O : ValuationSubring Ω)
    (E : IntermediateField ArtinGaloisStruct462 Ω) (v : Place ArtinGaloisStruct462 E) (core_arithmetic_eq_lem_15176 : O.comap (algebraMap E Ω) = valDef_28 v) (x y : E) :
    O.valuation (x : Ω) ≤ O.valuation (y : Ω) ↔ v.val x ≤ v.val y := by
  have h1 : (O.valuation.comap (algebraMap E Ω)).IsEquiv v.val := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro z
    have : z ∈ O.comap (algebraMap E Ω) ↔ z ∈ valDef_28 v := by rw [core_arithmetic_eq_lem_15176]
    rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
    exact this
  exact h1 x y

theorem schemes_curves_eq_of_val_lem_2 (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (O : ValuationSubring Ω)
    (E : IntermediateField ArtinGaloisStruct462 Ω) (v : Place ArtinGaloisStruct462 E) (core_arithmetic_eq_lem_15176 : O.comap (algebraMap E Ω) = valDef_28 v) (x y : E)
    (h : O.valuation (x : Ω) = O.valuation (y : Ω)) : v.val x = v.val y :=
  le_antisymm ((val_iff_lem_432 Ω O E v core_arithmetic_eq_lem_15176 x y).1 h.le) ((val_iff_lem_432 Ω O E v core_arithmetic_eq_lem_15176 y x).1 h.ge)

theorem schemes_curves_eq_lem_1138 (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (O : ValuationSubring Ω) (E E' : IntermediateField ArtinGaloisStruct462 Ω)
    (hle : E ≤ E') (v : Place ArtinGaloisStruct462 E) (core_arithmetic_eq_lem_15176 : O.comap (algebraMap E Ω) = valDef_28 v) (h : IsValExistsPred116 O E' E) :
    ∃ v' : Place ArtinGaloisStruct462 E', O.comap (algebraMap E' Ω) = valDef_28 v' := by
  have hb : ∀ a : E', ∃ b : E, O.valuation (a : Ω) = O.valuation (b : Ω) := by
    intro a
    obtain ⟨b, h_eq_hyp_6258, hb⟩ := h a a.2
    exact ⟨⟨b, h_eq_hyp_6258⟩, hb⟩
  choose b hb using hb
  have K := val_iff_lem_432 Ω O E v core_arithmetic_eq_lem_15176
  have K' := schemes_curves_eq_of_val_lem_2 Ω O E v core_arithmetic_eq_lem_15176
  let val' : Valuation E' (WithZero (Multiplicative ℤ)) :=
    { toFun := fun a => v.val (b a)
      map_zero' := by
        show v.val (b 0) = 0
        rw [K' (b 0) 0 (by rw [← hb]; simp)]; simp
      map_one' := by
        show v.val (b 1) = 1
        rw [K' (b 1) 1 (by rw [← hb]; simp)]; simp
      map_mul' := by
        intro x y
        show v.val (b (x * y)) = v.val (b x) * v.val (b y)
        rw [← map_mul]
        apply K'
        rw [← hb]
        push_cast
        rw [map_mul, map_mul, hb, hb]
      map_add_le_max' := by
        intro x y
        show v.val (b (x + y)) ≤ max (v.val (b x)) (v.val (b y))
        have hxy : O.valuation ((b (x + y) : E) : Ω) ≤ max (O.valuation ((b x : E) : Ω)) (O.valuation ((b y : E) : Ω)) := by
          rw [← hb, ← hb, ← hb]
          push_cast
          exact O.valuation.map_add _ _
        rcases le_total (O.valuation ((b x : E) : Ω)) (O.valuation ((b y : E) : Ω)) with hl | hl
        · rw [max_eq_right hl] at hxy
          exact ((K _ _).1 hxy).trans (le_max_right _ _)
        · rw [max_eq_left hl] at hxy
          exact ((K _ _).1 hxy).trans (le_max_left _ _) }
  refine ⟨⟨val', ?_, ?_⟩, ?_⟩
  · intro z
    obtain ⟨c, hc⟩ := v.surj z
    refine ⟨⟨c, hle c.2⟩, ?_⟩
    show v.val (b ⟨c, hle c.2⟩) = z
    rw [← hc]
    apply K'
    rw [← hb]
  · intro c hc
    show v.val (b (algebraMap ArtinGaloisStruct462 E' c)) = 1
    rw [K' _ (algebraMap ArtinGaloisStruct462 E c) (by rw [← hb]; rfl)]
    exact v.const c hc
  · ext a
    rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff]
    show O.valuation (a : Ω) ≤ 1 ↔ v.val (b a) ≤ 1
    rw [hb, ← map_one v.val, ← K]
    simp

theorem schemes_curves_mem_lem_378 (Ω : Type) [Field Ω] (V : ValuationSubring Ω) (g : Ω) (hg : IsIntegral V g) : g ∈ V := by
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hg
  rw [← hx]; exact x.2

theorem schemes_curves_prop_lem_596 (Ω : Type) [Field Ω] (R : Type) [CommRing R] [Algebra R Ω] (g : Ω)
    (hg : g ∈ Algebra.adjoin R {g⁻¹}) : IsIntegral R g := by
  by_cases h0 : g = 0
  · rw [h0]; exact isIntegral_zero
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨p, hp⟩ := hg
  let _ : Invertible g⁻¹ := invertibleOfNonzero (inv_ne_zero h0)
  have key := Polynomial.eval₂_reflect_mul_pow (algebraMap R Ω) g⁻¹ p.natDegree p le_rfl
  have hinv : (⅟ g⁻¹ : Ω) = g := by rw [invOf_eq_inv, inv_inv]
  rw [hinv] at key
  refine ⟨Polynomial.X ^ (p.natDegree + 1) - p.reflect p.natDegree, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    calc (p.reflect p.natDegree).degree ≤ ((p.reflect p.natDegree).natDegree : WithBot ℕ) :=
          Polynomial.degree_le_natDegree
      _ < ((p.natDegree + 1 : ℕ) : WithBot ℕ) := by
          have := (Polynomial.natDegree_reflect_le (N := p.natDegree) (p := p))
          exact_mod_cast (by omega)
  · have hp' : Polynomial.eval₂ (algebraMap R Ω) g⁻¹ p = g := by
      simpa [Polynomial.aeval_def] using hp
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, sub_eq_zero]
    have h2 : Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree) = g * g ^ p.natDegree := by
      rw [hp'] at key
      calc Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree)
          = Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree) * (g⁻¹ ^ p.natDegree * g ^ p.natDegree) := by
            rw [← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one]
        _ = (Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree) * g⁻¹ ^ p.natDegree) * g ^ p.natDegree := by
            ring
        _ = g * g ^ p.natDegree := by rw [key]
    rw [h2, pow_succ, mul_comm]

theorem schemes_curves_mem_lem_132 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (y : S.ι → Ω) (hy : S.ArtinGaloisNs2186 y)
    (O : ValuationSubring Ω) (hO : Over ArtinGaloisStruct462 O) (hinl : ∀ i, y (Sum.inl i) ∈ O) (j : Fin S.M) :
    y (Sum.inr j) ∈ O := by
  obtain ⟨χ, hm, hχ⟩ := S.integral j
  have h0 := hy hχ
  rw [polyIdealPrimeDef, RingHom.mem_ker] at h0
  let ψ : MvPolynomial (Fin S.n) ArtinGaloisStruct462 →+* O :=
    MvPolynomial.eval₂Hom ((algebraMap ArtinGaloisStruct462 Ω).codRestrict O hO) (fun i => ⟨y (Sum.inl i), hinl i⟩)
  have hcomp : (algebraMap O Ω).comp ψ =
      ((aeval y).toRingHom.comp (rename Sum.inl : MvPolynomial (Fin S.n) ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] S.R).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ψ]
      rfl
    · intro i; simp [ψ]
  apply schemes_curves_mem_lem_378 Ω O
  refine ⟨χ.map ψ, hm.map ψ, ?_⟩
  rw [Polynomial.eval₂_map, hcomp]
  have h1 := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] S.R).toRingHom
    (aeval y).toRingHom (X (Sum.inr j))
  have h2 : (aeval (R := ArtinGaloisStruct462) y).toRingHom (X (Sum.inr j)) = y (Sum.inr j) := by simp
  rw [← h2]
  exact h1.symm.trans h0

theorem schemes_curves_prop_lem_896 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (y : S.ι → Ω) (hy : S.ArtinGaloisNs2186 y) (j : S.ι) :
    IsIntegral (Algebra.adjoin ArtinGaloisStruct462 (Set.range (S.matrix_linear_exists_lem_20 y))) (y j) := by
  set R := Algebra.adjoin ArtinGaloisStruct462 (Set.range (S.matrix_linear_exists_lem_20 y)) with hR
  by_contra hg
  have matrixLinearDef_936 : y j ≠ 0 := fun h => hg (by rw [h]; exact isIntegral_zero)
  set B := Algebra.adjoin R {(y j)⁻¹} with hB
  have hgB : y j ∉ B := fun h => hg (schemes_curves_prop_lem_596 Ω R (y j) h)
  let ComplexAnalyticNs18 : Subring Ω := B.toSubring
  let gi : ComplexAnalyticNs18 := ⟨(y j)⁻¹, Algebra.subset_adjoin rfl⟩
  have h_eq_hyp_2426 : ¬ IsUnit gi := by
    intro hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    apply hgB
    have hb' : (y j)⁻¹ * (b : Ω) = 1 := congrArg Subtype.val hb
    have : (b : Ω) = y j := by
      field_simp at hb'
      exact hb'
    rw [← this]; exact b.2
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {gi}) (by rwa [Ne, Ideal.span_singleton_eq_top])
  let _ := Ideal.Quotient.field M
  let ξ : ComplexAnalyticNs18 →+* AlgebraicClosure (ComplexAnalyticNs18 ⧸ M) := (algebraMap (ComplexAnalyticNs18 ⧸ M) (AlgebraicClosure (ComplexAnalyticNs18 ⧸ M))).comp (Ideal.Quotient.mk M)
  obtain ⟨O, h_eq_hyp_8564, val_fld_48, h_step_hyp_30254, hz⟩ := val_iff_lem_320 ComplexAnalyticNs18 ξ
  have h_val_hyp_296 : O.valuation (y j)⁻¹ < 1 := by
    have := (hz ⟨(y j)⁻¹, h_eq_hyp_8564 gi.2⟩).1 (by
      rw [h_step_hyp_30254 gi]
      show algebraMap _ _ (Ideal.Quotient.mk M gi) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span rfl)), map_zero])
    exact this
  have h_step_hyp_18912 : ∀ r ∈ R, r ∈ O := fun r hr => h_eq_hyp_8564 (Subalgebra.algebraMap_mem B (⟨r, hr⟩ : R))
  have hO : Over ArtinGaloisStruct462 O := fun c => h_step_hyp_18912 _ (Subalgebra.algebraMap_mem R c)
  have happ : ∀ i, S.matrix_linear_exists_lem_20 y i ∈ O := fun i => h_step_hyp_18912 _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  have h_step_hyp_59630 := S.pole Ω y O hO hy
  have hL : max 1 (valDef_34 O fun i => aeval y (S.F (Sum.inl i))) = 1 := by
    apply max_eq_left
    apply Finset.sup_le
    intro i _
    exact (O.valuation_le_one_iff _).2 (happ _)
  rw [hL] at h_step_hyp_59630
  have hinl : ∀ i, y (Sum.inl i) ∈ O := by
    intro i
    have hmax : max 1 (valDef_34 O fun i => y (Sum.inl i)) ≤ 1 := by
      by_contra hc
      push Not at hc
      have h2 := one_lt_pow' hc (k := S.d) (by have := S.two_le; omega)
      rw [← h_step_hyp_59630] at h2
      exact lt_irrefl _ h2
    have : O.valuation (y (Sum.inl i)) ≤ 1 :=
      le_trans (Finset.le_sup (f := fun i => O.valuation (y (Sum.inl i))) (Finset.mem_univ i))
        (le_trans (le_max_right _ _) hmax)
    exact (O.valuation_le_one_iff _).1 this
  have core_arithmetic_eq_lem_7230 : ∀ k, y k ∈ O := by
    rintro (i | i)
    · exact hinl i
    · exact schemes_curves_mem_lem_132 S Ω y hy O hO hinl i
  have h_mem_hyp_4208 : O.valuation (y j) ≤ 1 := (O.valuation_le_one_iff _).2 (core_arithmetic_eq_lem_7230 j)
  have hmul : O.valuation (y j) * O.valuation (y j)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ matrixLinearDef_936, map_one]
  have : O.valuation (y j) * O.valuation (y j)⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' h_mem_hyp_4208) h_val_hyp_296
  rw [hmul] at this
  exact lt_irrefl _ this


theorem mvpoly_poly_mem_lem_240 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (i : S.ι) : ∃ χ : Polynomial (MvPolynomial S.ι ArtinGaloisStruct462), χ.Monic ∧
    Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ ∈ S.I := by
  have := S.prime
  let y₀ : S.ι → FractionRing (S.R ⧸ S.I) :=
    fun j => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X j))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : S.R, aeval y₀ P =
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I P) := by
    intro P
    have : (aeval y₀ : S.R →ₐ[ArtinGaloisStruct462] FractionRing (S.R ⧸ S.I)) =
        (IsScalarTower.toAlgHom ArtinGaloisStruct462 (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp
          (Ideal.Quotient.mkₐ ArtinGaloisStruct462 S.I) := by
      ext j; simp [y₀]
    rw [this]; rfl
  have det_exists_lem_30 : ∀ P : S.R, aeval y₀ P = 0 ↔ P ∈ S.I := by
    intro P
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hon : S.ArtinGaloisNs2186 y₀ := by
    intro P hP
    exact (det_exists_lem_30 P).2 hP
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := schemes_curves_prop_lem_896 S (FractionRing (S.R ⧸ S.I)) y₀ hon i
  set f : MvPolynomial S.ι ArtinGaloisStruct462 →+* FractionRing (S.R ⧸ S.I) := (aeval (S.matrix_linear_exists_lem_20 y₀)).toRingHom
  have hl : p.map (algebraMap (Algebra.adjoin ArtinGaloisStruct462 (Set.range (S.matrix_linear_exists_lem_20 y₀))) (FractionRing (S.R ⧸ S.I))) ∈
      Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    have h2 : ((p.coeff n : Algebra.adjoin ArtinGaloisStruct462 (Set.range (S.matrix_linear_exists_lem_20 y₀))) : FractionRing (S.R ⧸ S.I)) ∈
        (aeval (R := ArtinGaloisStruct462) (S.matrix_linear_exists_lem_20 y₀)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (p.coeff n).2
    obtain ⟨P, hP⟩ := h2
    exact ⟨P, by simpa [f] using hP⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (matrix_linear_eq_lem_7668.map _)
  refine ⟨q, hqm, (det_exists_lem_30 _).1 ?_⟩
  have hcomp : (aeval y₀).toRingHom.comp (bind₁ S.F).toRingHom = f := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f]
    · intro j; simp [f, aeval_bind₁, ArtinGaloisNs1976.matrix_linear_exists_lem_20]
  have := Polynomial.hom_eval₂ q (bind₁ S.F).toRingHom (aeval y₀).toRingHom (X i)
  rw [hcomp] at this
  change (aeval y₀).toRingHom (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) q) = 0
  rw [this, ← Polynomial.eval_map, hq, Polynomial.eval_map]
  simpa [y₀] using hp

theorem sum_mem_of_mvpoly_poly_lem_82 {σ β : Type} (s : Finset β) (q : β → MvPolynomial σ ArtinGaloisStruct462) (e : β → ℕ)
    (hq : ∀ b ∈ s, (q b).IsHomogeneous (e b)) (n : ℕ) :
    homogeneousComponent n (∑ b ∈ s, q b) = ∑ b ∈ s with e b = n, q b := by
  classical
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [homogeneousComponent_of_mem (hq b hb)]
  by_cases h : e b = n
  · simp [h]
  · simp [h, Ne.symm h]

theorem mvpoly_poly_coeff_mem_lem_54 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (i : S.ι) (χ : Polynomial (MvPolynomial S.ι ArtinGaloisStruct462)) (hm : χ.Monic)
    (hI : Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ ∈ S.I) : ∃ χ' : Polynomial (MvPolynomial S.ι ArtinGaloisStruct462), χ'.Monic ∧
    (∀ j, (bind₁ S.F (χ'.coeff j)).IsHomogeneous (χ'.natDegree - j)) ∧
    Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ' ∈ S.I := by
  classical
  set m := χ.natDegree with h_step_hyp_22828
  let c' : ℕ → MvPolynomial S.ι ArtinGaloisStruct462 := fun k => ∑ b ∈ Finset.range ((χ.coeff k).totalDegree + 1) with S.d * b = m - k,
    homogeneousComponent b (χ.coeff k)
  let χ' : Polynomial (MvPolynomial S.ι ArtinGaloisStruct462) := ∑ k ∈ Finset.range (m + 1), Polynomial.C (c' k) * Polynomial.X ^ k
  have hcoeff : ∀ j, χ'.coeff j = if j ≤ m then c' j else 0 := by
    intro j
    simp only [χ', Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range, Nat.lt_succ_iff]
  have h_step_hyp_11884 : c' m = 1 := by
    have h1 : χ.coeff m = 1 := hm.coeff_natDegree
    simp only [c', h1]
    simp
    rw [Finset.filter_true_of_mem (by simp)]
    simp
  have hle : χ'.natDegree ≤ m :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 (fun N hN => by rw [hcoeff, if_neg (by omega)])
  have abs_eq_lem_1044 : χ'.coeff m = 1 := by rw [hcoeff, if_pos le_rfl, h_step_hyp_11884]
  have log_height_abs_le_lem : χ'.natDegree = m :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [abs_eq_lem_1044]; exact one_ne_zero)
  refine ⟨χ', Polynomial.monic_of_natDegree_le_of_coeff_eq_one m hle abs_eq_lem_1044, ?_, ?_⟩
  · intro j
    rw [log_height_abs_le_lem, hcoeff]
    split_ifs with hj
    · simp only [c', map_sum]
      apply IsHomogeneous.sum
      intro b hb
      rw [Finset.mem_filter] at hb
      rw [← hb.2]
      exact (homogeneousComponent_isHomogeneous b (χ.coeff j)).aeval S.F S.artin_galois_eq_lem_1890
    · rw [map_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · have key : Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ' =
        homogeneousComponent m (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ) := by
      rw [Polynomial.eval₂_eq_sum_range (p := χ)]
      simp only [χ', Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, map_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have artin_galois_eq_lem_8704 : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      conv_rhs => rw [← sum_homogeneousComponent (χ.coeff k), map_sum, Finset.sum_mul]
      rw [sum_mem_of_mvpoly_poly_lem_82 _ _ (fun b => S.d * b + k)]
      · simp only [c', map_sum, Finset.sum_mul]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext b
        simp only [Finset.mem_filter, Finset.mem_range]
        generalize S.d * b = z
        omega
      · intro b _
        exact ((homogeneousComponent_isHomogeneous b _).aeval S.F S.artin_galois_eq_lem_1890).mul (isHomogeneous_X_pow i k)
    rw [key]
    exact S.hom _ hI m

theorem poly_eq_of_mvpoly_lem_164 (S : WittSubspaceNs1120 ArtinGaloisStruct462) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (w : S.ι → Ω) (i : S.ι)
    (q : Polynomial (MvPolynomial S.ι ArtinGaloisStruct462)) : aeval w (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) q) =
      (q.map (aeval (S.matrix_linear_exists_lem_20 w)).toRingHom).eval (w i) := by
  simp [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, aeval_bind₁, ArtinGaloisNs1976.matrix_linear_exists_lem_20]
  rfl

theorem poly_deriv_nat_deg_exists_lem_4 (Ω : Type) [Field Ω] [CharZero Ω] (p : Polynomial Ω) (hp : p.Monic) (θ : Ω)
    (h0 : p.eval θ = 0) : ∃ r, 1 ≤ r ∧ r ≤ p.natDegree ∧ (Polynomial.derivative^[r - 1] p).eval θ = 0 ∧
      (Polynomial.derivative^[r] p).eval θ ≠ 0 := by
  classical
  have hn : (Polynomial.derivative^[p.natDegree] p).eval θ ≠ 0 := by
    have hd : Polynomial.derivative^[p.natDegree] p = Polynomial.C ((p.natDegree.factorial : Ω)) := by
      rw [Polynomial.eq_C_of_natDegree_le_zero (p := Polynomial.derivative^[p.natDegree] p)
        (by simpa using Polynomial.natDegree_iterate_derivative p p.natDegree)]
      congr 1
      rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, hp.coeff_natDegree,
        nsmul_eq_mul, mul_one]
    rw [hd, Polynomial.eval_C]
    exact_mod_cast Nat.factorial_ne_zero _
  have hex : ∃ k, (Polynomial.derivative^[k] p).eval θ ≠ 0 := ⟨_, hn⟩
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    exact this h0
  refine ⟨Nat.find hex, Nat.one_le_iff_ne_zero.2 hpos, Nat.find_le hn, ?_, Nat.find_spec hex⟩
  have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  simpa using this

theorem poly_deriv_nat_deg_prop_lem (Ω : Type) [Field Ω] [CharZero Ω] (p : Polynomial Ω) (hp : p.Monic) (k : ℕ)
    (hk : k ≤ p.natDegree) :
    (Polynomial.C ((p.natDegree.descFactorial k : Ω)⁻¹) * Polynomial.derivative^[k] p).Monic := by
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one (p.natDegree - k)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_iterate_derivative p k)
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hk,
      hp.coeff_natDegree, nsmul_eq_mul, mul_one]
    have : (p.natDegree.descFactorial k : Ω) ≠ 0 := by
      have : p.natDegree.descFactorial k ≠ 0 := by
        rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
      exact_mod_cast this
    exact inv_mul_cancel₀ this

theorem schemes_curves_mem_of_mvpoly_poly_lem_18 (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (O : ValuationSubring Ω) {σ : Type} (w : σ → Ω)
    (hO : Over ArtinGaloisStruct462 O) (hw : ∀ i, w i ∈ O) (P : MvPolynomial σ ArtinGaloisStruct462) : aeval w P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | mul_X p i hp => simpa using O.mul_mem _ _ hp (hw i)

theorem val_eq_lem_456 (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (O : ValuationSubring Ω) (hO : Over ArtinGaloisStruct462 O) (c : ArtinGaloisStruct462)
    (hc : c ≠ 0) : O.valuation (algebraMap ArtinGaloisStruct462 Ω c) = 1 := by
  have h1 : O.valuation (algebraMap ArtinGaloisStruct462 Ω c) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 : O.valuation (algebraMap ArtinGaloisStruct462 Ω c⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have coeff_ne_zero_of_val_lem : O.valuation (algebraMap ArtinGaloisStruct462 Ω c) ≠ 0 := by simp [hc]
  refine le_antisymm h1 ?_
  calc (1 : O.ValueGroup) = O.valuation (algebraMap ArtinGaloisStruct462 Ω c) * (O.valuation (algebraMap ArtinGaloisStruct462 Ω c))⁻¹ :=
        (mul_inv_cancel₀ coeff_ne_zero_of_val_lem).symm
    _ ≤ O.valuation (algebraMap ArtinGaloisStruct462 Ω c) * 1 := mul_le_mul' le_rfl h2
    _ = _ := mul_one _

theorem schemes_curves_mem_of_mvpoly_poly_lem_16 (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] {σ : Type} (y : σ → Ω) (c : MvPolynomial σ ArtinGaloisStruct462) :
    aeval y c ∈ adjoin ArtinGaloisStruct462 (Set.range y) := by
  apply IntermediateField.algebra_adjoin_le_adjoin ArtinGaloisStruct462 (Set.range y)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨c, rfl⟩

theorem schemes_curves_prop_lem_516 (Ω : Type) [Field Ω] (O : ValuationSubring Ω) (A B C : Set Ω) (h₁ : IsValExistsPred116 O A B)
    (h₂ : IsValExistsPred116 O B C) : IsValExistsPred116 O A C := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := h₁ a ha
  obtain ⟨c, hc, hbc⟩ := h₂ b hb
  exact ⟨c, hc, hab.trans hbc⟩

theorem schemes_curves_prop_lem_1046 (Ω : Type) [Field Ω] (O : ValuationSubring Ω) (A B C : Set Ω) (h : A ⊆ B)
    (h₂ : IsValExistsPred116 O B C) : IsValExistsPred116 O A C := fun a ha => h₂ a (h ha)

theorem schemes_curves_prop_lem_1014 (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (O : ValuationSubring Ω) (E : IntermediateField ArtinGaloisStruct462 Ω)
    (v : Place ArtinGaloisStruct462 E) (core_arithmetic_eq_lem_15176 : O.comap (algebraMap E Ω) = valDef_28 v) {σ : Type} (w : σ → Ω)
    (h_step_hyp_37360 : ∀ i, ∀ E' : IntermediateField ArtinGaloisStruct462 Ω, E ≤ E' → ∀ v' : Place ArtinGaloisStruct462 E',
      O.comap (algebraMap E' Ω) = valDef_28 v' → IsValExistsPred116 O (E' ⊔ ArtinGaloisStruct462⟮w i⟯ : IntermediateField ArtinGaloisStruct462 Ω) E')
    (s : Finset σ) : IsValExistsPred116 O (E ⊔ adjoin ArtinGaloisStruct462 (w '' (s : Set σ)) : IntermediateField ArtinGaloisStruct462 Ω) E := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine schemes_curves_prop_lem_1046 Ω O _ E E ?_ (fun a ha => ⟨a, ha, rfl⟩)
    exact sup_le le_rfl (adjoin_le_iff.2 (by simp))
  | insert i s hi ih =>
    obtain ⟨v', hv'⟩ := schemes_curves_eq_lem_1138 Ω O E (E ⊔ adjoin ArtinGaloisStruct462 (w '' (s : Set σ))) le_sup_left v core_arithmetic_eq_lem_15176 ih
    have h2 := h_step_hyp_37360 i _ le_sup_left v' hv'
    refine schemes_curves_prop_lem_1046 Ω O _ _ E ?_ (schemes_curves_prop_lem_516 Ω O _ _ _ h2 ih)
    refine sup_le (le_sup_left.trans le_sup_left) (adjoin_le_iff.2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hj
    rcases hj with rfl | hj'
    · exact (le_sup_right : ArtinGaloisStruct462⟮w j⟯ ≤ _) (mem_adjoin_simple_self ArtinGaloisStruct462 (w j))
    · exact (le_sup_left : E ⊔ adjoin ArtinGaloisStruct462 (w '' (s : Set σ)) ≤ _)
        ((le_sup_right : adjoin ArtinGaloisStruct462 (w '' (s : Set σ)) ≤ _) (subset_adjoin ArtinGaloisStruct462 _ ⟨j, hj', rfl⟩))

theorem matrix_nat_deg_exists_of_mvpoly_poly_lem (S : WittSubspaceNs1120 ArtinGaloisStruct462) (χ : S.ι → Polynomial (MvPolynomial S.ι ArtinGaloisStruct462)) (h_step_hyp_18768 : ∀ i, (χ i).Monic)
    (hhom : ∀ i j, (bind₁ S.F ((χ i).coeff j)).IsHomogeneous ((χ i).natDegree - j))
    (hI : ∀ i, Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (χ i) ∈ S.I)
    (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (w : S.ι → Ω) (hw : S.ArtinGaloisNs2186 w) :
    ∃ (h : S.R) (e : ℕ) (N : Matrix S.ι S.ι S.R), e ≤ ∑ i, (χ i).natDegree ∧ h.IsHomogeneous e ∧ aeval w h ≠ 0 ∧
      (∀ (D : Derivation ArtinGaloisStruct462 Ω Ω) (i), aeval w h * D (w i) = ∑ j, aeval w (N i j) * D (S.matrix_linear_exists_lem_20 w j)) ∧
      ∀ (O : ValuationSubring Ω) (P) (E : IntermediateField ArtinGaloisStruct462 Ω) (v : Place ArtinGaloisStruct462 E),
        O.comap (algebraMap E Ω) = valDef_28 v → IsMvpolyPolyPropPred34 O w P → h ∉ P → S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 w) ≤ E →
        IsValExistsPred116 O (E ⊔ S.polynomialRingsDef_528 w : IntermediateField ArtinGaloisStruct462 Ω) E := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 Ω).injective
  have hb : ∀ c : S.R, aeval w (bind₁ S.F c) = aeval (S.matrix_linear_exists_lem_20 w) c := fun c => by
    rw [aeval_bind₁]; rfl
  have hp0 : ∀ i, ((χ i).map (aeval (S.matrix_linear_exists_lem_20 w)).toRingHom).eval (w i) = 0 := by
    intro i
    rw [← poly_eq_of_mvpoly_lem_164]
    exact RingHom.mem_ker.1 (hw (hI i))
  choose r hr1 h_card_le_hyp_374 hr0 h_eq_hyp_4180 using fun i => poly_deriv_nat_deg_exists_lem_4 Ω _ ((h_step_hyp_18768 i).map (aeval (S.matrix_linear_exists_lem_20 w)).toRingHom) (w i) (hp0 i)
  have hH : ∀ i, aeval w (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[r i] (χ i))) =
      (Polynomial.derivative^[r i] ((χ i).map (aeval (S.matrix_linear_exists_lem_20 w)).toRingHom)).eval (w i) := by
    intro i; rw [poly_eq_of_mvpoly_lem_164, Polynomial.iterate_derivative_map]
  refine ⟨∏ i, Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[r i] (χ i)),
    ∑ i, ((χ i).natDegree - r i),
    fun i j => -(∏ l ∈ Finset.univ.erase i, Polynomial.eval₂ (bind₁ S.F).toRingHom (X l) (Polynomial.derivative^[r l] (χ l))) *
      ∑ k ∈ Finset.range ((Polynomial.derivative^[r i - 1] (χ i)).natDegree + 1),
        bind₁ S.F (pderiv j ((Polynomial.derivative^[r i - 1] (χ i)).coeff k)) * X i ^ k, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _
  · exact IsHomogeneous.prod _ _ _ fun i _ => poly_deriv_prop_of_mvpoly_lem_10 S i (χ i) (hhom i) (r i)
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [hH]; exact h_eq_hyp_4180 i
  · intro D i
    have key := deriv_coeff_mem_of_mvpoly_poly_lem Ω D (S.matrix_linear_exists_lem_20 w) (w i) (Polynomial.derivative^[r i - 1] (χ i))
    have h_ne_zero_hyp_1506 : ((Polynomial.derivative^[r i - 1] (χ i)).map (aeval (S.matrix_linear_exists_lem_20 w)).toRingHom).eval (w i) = 0 := by
      rw [← Polynomial.iterate_derivative_map]; exact hr0 i
    have hd : Polynomial.derivative (Polynomial.derivative^[r i - 1] (χ i)) = Polynomial.derivative^[r i] (χ i) := by
      rw [← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one, Nat.sub_add_cancel (hr1 i)]
    rw [h_ne_zero_hyp_1506, map_zero, hd, ← poly_eq_of_mvpoly_lem_164] at key
    rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [map_mul, map_neg, map_prod, map_sum, map_pow, aeval_X, hb]
    simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    linear_combination (-(∏ l ∈ Finset.univ.erase i, aeval w
      (Polynomial.eval₂ (bind₁ S.F).toRingHom (X l) (Polynomial.derivative^[r l] (χ l))))) * key
  · intro O P E v core_arithmetic_eq_lem_15176 h_mem_hyp_3636 hP hE
    obtain ⟨hO, h_ideal_mem_hyp_32, hPc⟩ := h_mem_hyp_3636
    have hmem : ∀ Q : S.R, aeval w Q ∈ O := schemes_curves_mem_of_mvpoly_poly_lem_18 Ω O w hO h_ideal_mem_hyp_32
    have h_eq_hyp_5626 : ∀ i, O.valuation (aeval w
        (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[r i] (χ i)))) = 1 := by
      intro i
      have h_le_hyp_7034 : O.valuation (aeval w (∏ l, Polynomial.eval₂ (bind₁ S.F).toRingHom (X l)
          (Polynomial.derivative^[r l] (χ l)))) = 1 :=
        le_antisymm ((O.valuation_le_one_iff _).2 (hmem _)) (not_lt.1 fun hlt => hP ((hPc _).2 hlt))
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul] at h_le_hyp_7034
      have h1 := (O.valuation_le_one_iff _).2 (hmem (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i)
        (Polynomial.derivative^[r i] (χ i))))
      have h2 : O.valuation (∏ l ∈ Finset.univ.erase i, aeval w (Polynomial.eval₂ (bind₁ S.F).toRingHom (X l)
          (Polynomial.derivative^[r l] (χ l)))) ≤ 1 := by
        rw [← map_prod]; exact (O.valuation_le_one_iff _).2 (hmem _)
      refine le_antisymm h1 ?_
      calc (1 : O.ValueGroup) = _ := h_le_hyp_7034.symm
        _ ≤ _ := mul_le_of_le_one_right' h2
    have h_step_hyp_37360 : ∀ i, ∀ E' : IntermediateField ArtinGaloisStruct462 Ω, E ≤ E' → ∀ v' : Place ArtinGaloisStruct462 E',
        O.comap (algebraMap E' Ω) = valDef_28 v' → IsValExistsPred116 O (E' ⊔ ArtinGaloisStruct462⟮w i⟯ : IntermediateField ArtinGaloisStruct462 Ω) E' := by
      intro i E' h_step_hyp_45422 v' hv'
      have matrix_linear_eq_lem_7668 : ((χ i).map (aeval (S.matrix_linear_exists_lem_20 w)).toRingHom).Monic := (h_step_hyp_18768 i).map _
      have hk : r i - 1 ≤ ((χ i).map (aeval (S.matrix_linear_exists_lem_20 w)).toRingHom).natDegree := (Nat.sub_le _ _).trans (h_card_le_hyp_374 i)
      have hnz : ((((χ i).map (aeval (S.matrix_linear_exists_lem_20 w)).toRingHom).natDegree.descFactorial (r i - 1) : ℕ) : ArtinGaloisStruct462) ≠ 0 := by
        have : ((χ i).map (aeval (S.matrix_linear_exists_lem_20 w)).toRingHom).natDegree.descFactorial (r i - 1) ≠ 0 := by
          rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
        exact_mod_cast this
      have hcast : ((((χ i).map (aeval (S.matrix_linear_exists_lem_20 w)).toRingHom).natDegree.descFactorial (r i - 1) : Ω))⁻¹ =
          algebraMap ArtinGaloisStruct462 Ω ((((χ i).map (aeval (S.matrix_linear_exists_lem_20 w)).toRingHom).natDegree.descFactorial (r i - 1) : ArtinGaloisStruct462))⁻¹ := by
        simp
      refine artin_galois_prop_of_poly_deriv_lem_2 O E' v' hv' _ (poly_deriv_nat_deg_prop_lem Ω _ matrix_linear_eq_lem_7668 _ hk) ?_ ?_ ?_
      · intro n
        rw [Polynomial.coeff_C_mul, Polynomial.iterate_derivative_map, Polynomial.coeff_map]
        constructor
        · refine E'.mul_mem (E'.inv_mem (E'.natCast_mem _)) (h_step_hyp_45422 (hE ?_))
          exact schemes_curves_mem_of_mvpoly_poly_lem_16 Ω (S.matrix_linear_exists_lem_20 w) _
        · refine O.mul_mem _ _ ?_ ?_
          · rw [hcast]; exact hO _
          · have := hmem (bind₁ S.F ((Polynomial.derivative^[r i - 1] (χ i)).coeff n))
            rw [hb] at this; exact this
      · rw [Polynomial.eval_mul, Polynomial.eval_C, hr0 i, mul_zero]
      · rw [Polynomial.derivative_C_mul, ← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (hr1 i), Polynomial.eval_mul, Polynomial.eval_C, map_mul, ← hH, h_eq_hyp_5626 i, mul_one, hcast]
        exact val_eq_lem_456 Ω O hO _ (inv_ne_zero hnz)
    refine schemes_curves_prop_lem_1046 Ω O _ _ E ?_ (schemes_curves_prop_lem_1014 Ω O E v core_arithmetic_eq_lem_15176 w h_step_hyp_37360 Finset.univ)
    intro a ha
    simpa [ArtinGaloisNs1976.polynomialRingsDef_528, Set.image_univ] using ha

theorem MatrixSumStruct (S : WittSubspaceNs1120 ArtinGaloisStruct462) : ∃ c₀, ∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (w : S.ι → Ω), S.ArtinGaloisNs2186 w → w ≠ 0 →
    Hom (polyIdealPrimeDef ArtinGaloisStruct462 w) → ∃ (h : S.R) (e : ℕ) (N : Matrix S.ι S.ι S.R), e ≤ c₀ ∧ h.IsHomogeneous e ∧ aeval w h ≠ 0 ∧
      (∀ (D : Derivation ArtinGaloisStruct462 Ω Ω) (i), aeval w h * D (w i) = ∑ j, aeval w (N i j) * D (S.matrix_linear_exists_lem_20 w j)) ∧
      ∀ (O : ValuationSubring Ω) (P) (E : IntermediateField ArtinGaloisStruct462 Ω) (v : Place ArtinGaloisStruct462 E),
        O.comap (algebraMap E Ω) = valDef_28 v → IsMvpolyPolyPropPred34 O w P → h ∉ P → S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 w) ≤ E →
        IsValExistsPred116 O (E ⊔ S.polynomialRingsDef_528 w : IntermediateField ArtinGaloisStruct462 Ω) E := by
  have hχ : ∀ i : S.ι, ∃ χ : Polynomial (MvPolynomial S.ι ArtinGaloisStruct462), χ.Monic ∧
      (∀ j, (bind₁ S.F (χ.coeff j)).IsHomogeneous (χ.natDegree - j)) ∧
      Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ ∈ S.I := fun i => by
    obtain ⟨χ, hm, hI⟩ := mvpoly_poly_mem_lem_240 S i
    exact mvpoly_poly_coeff_mem_lem_54 S i χ hm hI
  choose χ h_step_hyp_18768 hhom hI using hχ
  exact ⟨∑ i, (χ i).natDegree, fun Ω _ _ w hw _ _ => matrix_nat_deg_exists_of_mvpoly_poly_lem S χ h_step_hyp_18768 hhom hI Ω w hw⟩

theorem idealDef_4 (S : WittSubspaceNs1120 ArtinGaloisStruct462) : ∃ c₀, ∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (w : S.ι → Ω), S.ArtinGaloisNs2186 w → w ≠ 0 →
    Hom (polyIdealPrimeDef ArtinGaloisStruct462 w) → ∃ (h : S.R) (e : ℕ) (N : Matrix S.ι S.ι S.R), e ≤ c₀ ∧ h.IsHomogeneous e ∧ aeval w h ≠ 0 ∧
      (∀ (D : Derivation ArtinGaloisStruct462 Ω Ω) (i), aeval w h * D (w i) = ∑ j, aeval w (N i j) * D (S.matrix_linear_exists_lem_20 w j)) ∧
      ∀ (O : ValuationSubring Ω) (P) (E : IntermediateField ArtinGaloisStruct462 Ω) (v : Place ArtinGaloisStruct462 E),
        O.comap (algebraMap E Ω) = valDef_28 v → IsMvpolyPolyPropPred34 O w P → h ∉ P → S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 w) ≤ E →
        IsValExistsPred116 O (E ⊔ S.polynomialRingsDef_528 w : IntermediateField ArtinGaloisStruct462 Ω) E := MatrixSumStruct S
end ArtinGaloisNs1476
end
end ArtinGaloisNs3042
