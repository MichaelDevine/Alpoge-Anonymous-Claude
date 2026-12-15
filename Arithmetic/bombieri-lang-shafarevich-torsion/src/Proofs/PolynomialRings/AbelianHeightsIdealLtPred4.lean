module
public import Proofs.WittSubspace.AbelianHeightsCoreArithmetic68
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ}

abbrev PolynomialRingsNs1208.IsIdealLtPred4 (P : PolynomialRingsNs1208 g M) : Subalgebra ℤ P.coreArithmeticDef_68 :=
  Algebra.adjoin ℤ {Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inr P.root))}

private theorem polynomial_rings_nonempty_lem_10 {A L L' : Type} [CommRing A] [Countable A] [Field L] [Field L']
    [IsAlgClosed L] [IsAlgClosed L'] [iL : Algebra A L] [h_step_hyp_10786 : Algebra A L'] [fL : FaithfulSMul A L]
    [fL' : FaithfulSMul A L'] (hL : Cardinal.aleph0 < Cardinal.mk L) (h_mem_hyp_3192 : Cardinal.mk L = Cardinal.mk L') :
    Nonempty (L ≃ₐ[A] L') := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A L).isDomain _
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A L'
  have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    (Cardinal.mk_le_aleph0 (α := A)) hL
  have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    (Cardinal.mk_le_aleph0 (α := A)) (h_mem_hyp_3192 ▸ hL)
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.1 (h1.symm.trans (h_mem_hyp_3192.trans h2))
  let E : Algebra.adjoin A (Set.range ((↑) : s → L)) ≃ₐ[A] Algebra.adjoin A (Set.range ((↑) : t → L')) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv A e).trans ht.1.aevalEquiv)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv L L' E.toRingEquiv) fun a => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap L L' E.toRingEquiv (algebraMap A _ a)
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes] at h
  exact h

private theorem polynomial_rings_prop_lem_1600 {R B C C' : Type*} [CommRing R] [CommRing B] [CommRing C]
    [CommRing C'] [Algebra R B] [iC : Algebra R C] [h_step_hyp_43456 : Algebra R C'] (e : C ≃ₐ[R] C')
    [IsDomain (C' ⊗[R] B)] : IsDomain (C ⊗[R] B) :=
  (Algebra.TensorProduct.congr e AlgEquiv.refl).toMulEquiv.isDomain _

private theorem card_exists_of_log_height_lem {ι : Type*} (s : Finset ι) (v : ι → WittSubspaceStruct322 g)
    (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ matrixLinearDef_302 g M) :
    ∃ d ∈ matrixLinearDef_674 g M, d ≠ 0 ∧ ∀ i ∈ s, d * v i ∈ matrixLinearDef_674 g M := by
  classical
  have polynomial_rings_eq_lem_148 : ∀ y ∈ Subring.closure (matrixLinearDef_674 g M : Set (WittSubspaceStruct322 g)), y ∈ matrixLinearDef_674 g M :=
    fun y hy => (Subring.closure_le (t := (matrixLinearDef_674 g M).toSubring)).2 (fun x hx => hx) hy
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, hd, core_arithmetic_exists_lem_828, hds⟩ := ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (core_arithmetic_eq_lem_15176 a)
    by_cases h_step_hyp_21172 : z = 0
    · refine ⟨d, hd, core_arithmetic_exists_lem_828, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, h_step_hyp_21172, div_zero, mul_zero]; exact zero_mem _
      · exact hds i hi
    · refine ⟨d * z, mul_mem hd (polynomial_rings_eq_lem_148 z hz), mul_ne_zero core_arithmetic_exists_lem_828 h_step_hyp_21172, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, mul_assoc, mul_div_cancel₀ _ h_step_hyp_21172]; exact mul_mem hd (polynomial_rings_eq_lem_148 y hy)
      · rw [mul_comm d z, mul_assoc]; exact mul_mem (polynomial_rings_eq_lem_148 z hz) (hds i hi)

private theorem lin_indep_prop_lem_100 (log_height_finrank_le_lem_62 : LinIndepStruct8 g M) {ι : Type} (v : ι → WittSubspaceStruct322 g)
    (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ matrixLinearDef_302 g M)
    (hli : LinearIndependent (IntermediateField.adjoin ℚ {matrixLinearDef_1310 M}) v) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨d, -, core_arithmetic_exists_lem_828, hds⟩ := card_exists_of_log_height_lem s v core_arithmetic_eq_lem_15176
  have hF : ∀ i : s, ∃ F ∈ IsAbsMemPred30 g M, algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F = d * v i :=
    fun i => Subalgebra.mem_map.1 (hds i i.2)
  choose F h_eq_hyp_1120 h_norm_lt_hyp_86 using hF
  have hsum : ∀ (t : Finset s) (c : s → ℂ),
      algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (∑ i ∈ t, c i • F i) = d * ∑ i ∈ t, c i • v i := by
    intro t c
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g), h_norm_lt_hyp_86,
      Algebra.smul_def]
    ring
  have hK : LinearIndependent (IntermediateField.adjoin ℚ {matrixLinearDef_1310 M}) F := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    have h1 := hsum t (fun j => (c j : ℂ))
    rw [show ∑ j ∈ t, (c j : ℂ) • F j = ∑ j ∈ t, c j • F j from rfl, hc, map_zero] at h1
    have h2 : ∑ j ∈ t, c j • (v ∘ Subtype.val) j = 0 :=
      (mul_eq_zero.1 h1.symm).resolve_left core_arithmetic_exists_lem_828
    exact linearIndependent_iff'.1 (hli.comp Subtype.val Subtype.val_injective) t c h2 i hi
  have hC := log_height_finrank_le_lem_62 s F h_eq_hyp_1120 hK
  rw [linearIndependent_iff'] at hC ⊢
  intro t c hc i hi
  refine hC t c ?_ i hi
  apply IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
  rw [hsum, map_zero]
  simp only [Function.comp_apply] at hc
  rw [hc, mul_zero]


private theorem polynomial_rings_prop_of_inj_lem_26 {A S H : Type} [CommRing A] [IsDomain A] [CommRing S]
    [Algebra A S] [Field H] [Algebra ℂ H] (ψ : A →+* ℂ) (h_inj_hyp_124 : Function.Injective ψ) (ev : S →+* H)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : Function.Injective ev) (hψ : ∀ a, algebraMap ℂ H (ψ a) = ev (algebraMap A S a))
    (F : Subfield H) (hF : ∀ x, ev x ∈ F) (K' : IntermediateField ℚ ℂ)
    (hK' : ∀ c ∈ K', ∃ k : FractionRing A, IsFractionRing.lift h_inj_hyp_124 k = c)
    (h_eq_hyp_322 : ∀ {ι : Type} (v : ι → H), (∀ i, v i ∈ F) → LinearIndependent K' v → LinearIndependent ℂ v) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[A] S) := by
  let := ψ.toAlgebra
  let j := algebraMap ℂ H
  let : Algebra (FractionRing A) ℂ := (IsFractionRing.lift h_inj_hyp_124).toAlgebra
  have : IsScalarTower A (FractionRing A) ℂ :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap h_inj_hyp_124 a).symm
  let : Algebra (FractionRing A) H := (j.comp (algebraMap (FractionRing A) ℂ)).toAlgebra
  have : IsScalarTower (FractionRing A) ℂ H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra A H := (j.comp ψ).toAlgebra
  have : IsScalarTower A (FractionRing A) H := IsScalarTower.of_algebraMap_eq fun a => by
    change j (ψ a) = j (IsFractionRing.lift h_inj_hyp_124 (algebraMap A (FractionRing A) a))
    rw [IsFractionRing.lift_algebraMap]
  let polynomialRingsDef_784 : S →ₐ[A] H := { ev with commutes' := fun a => (hψ a).symm }
  let β : FractionRing A ⊗[A] S →ₐ[FractionRing A] H :=
    Algebra.TensorProduct.lift (Algebra.ofId (FractionRing A) H) polynomialRingsDef_784 fun _ _ => Commute.all _ _
  have hβ : ∀ k x, β (k ⊗ₜ x) = j (IsFractionRing.lift h_inj_hyp_124 k) * ev x := fun k x =>
    Algebra.TensorProduct.lift_tmul _ _ _ k x
  have matrix_linear_mem_of_ideal_lem_42 : ∀ (c : A) (x : S),
      algebraMap A (FractionRing A) c • ((1 : FractionRing A) ⊗ₜ[A] x) = 1 ⊗ₜ (c • x) := by
    intro c x
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  have hden : ∀ z : FractionRing A ⊗[A] S, ∃ b : A, b ≠ 0 ∧
      ∃ x : S, algebraMap A (FractionRing A) b • z = 1 ⊗ₜ x := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) k
      refine ⟨b, nonZeroDivisors.coe_ne_zero b, a • x, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hab, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add z w hz hw =>
      obtain ⟨b, hb, x, hx⟩ := hz
      obtain ⟨b', hb', x', hx'⟩ := hw
      refine ⟨b * b', mul_ne_zero hb hb', b' • x + b • x', ?_⟩
      have e1 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • z =
          1 ⊗ₜ (b' • x) := by rw [mul_comm, mul_smul, hx, matrix_linear_mem_of_ideal_lem_42]
      have e2 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • w =
          1 ⊗ₜ (b • x') := by rw [mul_smul, hx', matrix_linear_mem_of_ideal_lem_42]
      rw [map_mul, smul_add, e1, e2, TensorProduct.tmul_add]
  have h_step_hyp_13420 : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b, hb, x, hx⟩ := hden z
    have h1 : β (1 ⊗ₜ x) = 0 := by rw [← hx, map_smul, hz, smul_zero]
    rw [hβ, map_one, map_one, one_mul, ← map_zero ev] at h1
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12 h1, TensorProduct.tmul_zero] at hx
    have hb' : algebraMap A (FractionRing A) b ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hb
    exact (smul_eq_zero.1 hx).resolve_left hb'
  have h_mem_hyp_1822 : ∀ z, β z ∈ F := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      rw [hβ]
      refine mul_mem ?_ (hF x)
      obtain ⟨a, b, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) k
      rw [IsFractionRing.lift_mk', map_div₀, hψ, hψ]
      exact div_mem (hF _) (hF _)
    | add z w hz hw => rw [map_add]; exact add_mem hz hw
  let b := Module.Basis.ofVectorSpace (FractionRing A) (FractionRing A ⊗[A] S)
  have h_lin_indep_hyp_2 : LinearIndependent (FractionRing A) fun i => β (b i) :=
    b.linearIndependent.map' β.toLinearMap (LinearMap.ker_eq_bot.2 h_step_hyp_13420)
  have h_lin_indep_hyp_58 : LinearIndependent K' fun i => β (b i) := by
    rw [linearIndependent_iff'] at h_lin_indep_hyp_2 ⊢
    intro t c hc i hi
    choose k hk using fun i => hK' (c i) (c i).2
    have h := h_lin_indep_hyp_2 t k (by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      change j (IsFractionRing.lift h_inj_hyp_124 (k i)) * _ = (c i : ℂ) • β (b i)
      rw [Algebra.smul_def, hk])
    have := hk i
    rw [h i hi, map_zero] at this
    exact Subtype.ext this.symm
  have hli := h_eq_hyp_322 _ (fun i => h_mem_hyp_1822 (b i)) h_lin_indep_hyp_58
  let L := AlgHom.liftEquiv (FractionRing A) ℂ (FractionRing A ⊗[A] S) H β
  have hL : Function.Injective L := by
    classical
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective z
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at hz ⊢
    have hc : c = 0 := by
      apply linearIndependent_iff.1 hli
      rw [Finsupp.linearCombination_apply, ← hz, map_finsuppSum]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [AlgHom.liftEquiv_tmul]
    simp [hc]
  have : IsDomain (ℂ ⊗[FractionRing A] (FractionRing A ⊗[A] S)) := Function.Injective.isDomain L hL
  exact (Algebra.TensorProduct.cancelBaseChange A (FractionRing A) (FractionRing A) ℂ S).symm.toMulEquiv.isDomain _

namespace PolynomialRingsNs1208

variable (P : PolynomialRingsNs1208 g M)

private abbrev mvpolyPolyIdealDef_134 : P.coreArithmeticDef_68 →ₐ[ℤ] WittSubspaceStruct322 g :=
  Ideal.kerLiftAlg (aeval P.wittSubspaceDef_824 : MvPolynomial P.WittSubspaceNs16 ℤ →ₐ[ℤ] WittSubspaceStruct322 g)

private theorem mvpoly_poly_ideal_eq_lem_46 : Function.Injective P.mvpolyPolyIdealDef_134 :=
  Ideal.kerLiftAlg_injective _

private theorem ideal_eq_of_mvpoly_poly_lem_30 (G : MvPolynomial P.WittSubspaceNs16 ℤ) :
    P.mvpolyPolyIdealDef_134 (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G) = aeval P.wittSubspaceDef_824 G :=
  Ideal.kerLiftAlg_mk _ _

private theorem polynomial_rings_mem_lem_42 (x : P.coreArithmeticDef_68) : P.mvpolyPolyIdealDef_134 x ∈ matrixLinearDef_302 g M := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [ideal_eq_of_mvpoly_poly_lem_30]
  induction G using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul, aeval_X]
    refine mul_mem hp ?_
    rcases v with a | y
    · exact matrix_linear_subset_lem_82 g M
        (Subalgebra.mem_map.2 ⟨_, matrix_linear_mem_lem_1004 M a, rfl⟩)
    · exact P.prop_fld_2066 y

instance : P.mvpolyPolyIdealDef_2.IsPrime := RingHom.ker_isPrime (aeval P.wittSubspaceDef_824 : MvPolynomial P.WittSubspaceNs16 ℤ →ₐ[ℤ] WittSubspaceStruct322 g)

private def idealDef_248 : P.IsIdealLtPred4 := ⟨Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inr P.root)), Algebra.subset_adjoin rfl⟩

private theorem polynomial_rings_exists_lem_552 : P.mvpolyPolyIdealDef_134 (P.idealDef_248 : P.coreArithmeticDef_68) = algebraMap ℂ (WittSubspaceStruct322 g) (matrixLinearDef_1310 M) := by
  rw [idealDef_248, ideal_eq_of_mvpoly_poly_lem_30, aeval_X]
  exact P.polynomial_rings_eq_lem_1064

private theorem abs_lt_lem_198 : ∃ N : ℕ, 0 < N ∧ matrixLinearDef_1310 M ^ N = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, one_pos, by simp [matrixLinearDef_1310]⟩
  · refine ⟨8 * M ^ 2, by positivity, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)).pow_eq_one
    rw [matrixLinearDef_1310]
    push_cast at h
    exact h

private theorem polynomial_rings_eq_lem_160 : IsIntegral ℤ (P.idealDef_248 : P.coreArithmeticDef_68) := by
  obtain ⟨N, hN, hζ⟩ := abs_lt_lem_198 (M := M)
  have h : (P.idealDef_248 : P.coreArithmeticDef_68) ^ N = 1 :=
    P.mvpoly_poly_ideal_eq_lem_46 (by rw [map_pow, polynomial_rings_exists_lem_552, ← map_pow, hζ, map_one, map_one])
  refine ⟨Polynomial.X ^ N - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', ?_⟩
  simp [h]

private theorem inj_eq_lem_562 : Algebra.IsIntegral ℤ P.IsIdealLtPred4 :=
  Algebra.IsIntegral.adjoin fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact P.polynomial_rings_eq_lem_160

private theorem inj_eq_lem_296 (φ : P.IsIdealLtPred4 →+* ℂ) : Function.Injective φ := by
  have := P.inj_eq_lem_562
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  obtain ⟨r, hr, c, hc⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) a).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha0)
  apply hr
  have h := congrArg φ hc
  rw [map_mul, ha, zero_mul, eq_intCast, map_intCast] at h
  exact_mod_cast h

private theorem polynomial_rings_eq_lem_6274 : ∃ ψ : P.IsIdealLtPred4 →+* ℂ,
    ∀ a, algebraMap ℂ (WittSubspaceStruct322 g) (ψ a) = P.mvpolyPolyIdealDef_134 (a : P.coreArithmeticDef_68) := by
  let j := algebraMap ℂ (WittSubspaceStruct322 g)
  have hj : Function.Injective j := j.injective
  have hmem : ∀ a : P.IsIdealLtPred4, P.mvpolyPolyIdealDef_134 (a : P.coreArithmeticDef_68) ∈ j.range := by
    rintro ⟨a, ha⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨matrixLinearDef_1310 M, (P.polynomial_rings_exists_lem_552).symm⟩
    | algebraMap n => exact ⟨n, by simp⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hj)
  refine ⟨e.symm.toRingHom.comp
    (((P.mvpolyPolyIdealDef_134 : P.coreArithmeticDef_68 →+* WittSubspaceStruct322 g).comp P.IsIdealLtPred4.val.toRingHom).codRestrict j.range hmem),
    fun a => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [RingEquiv.ofLeftInverse_symm_apply]
  exact Function.invFun_eq (hmem a)


private theorem polynomial_rings_prop_lem_242 (log_height_finrank_le_lem_62 : LinIndepStruct8 g M) (ψ : P.IsIdealLtPred4 →+* ℂ)
    (hψ : ∀ a, algebraMap ℂ (WittSubspaceStruct322 g) (ψ a) = P.mvpolyPolyIdealDef_134 (a : P.coreArithmeticDef_68)) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68) := by
  have h_inj_hyp_124 : Function.Injective ψ := fun a b h =>
    Subtype.ext (P.mvpoly_poly_ideal_eq_lem_46 (by rw [← hψ, ← hψ, h]))
  refine polynomial_rings_prop_of_inj_lem_26 ψ h_inj_hyp_124 (P.mvpolyPolyIdealDef_134 : P.coreArithmeticDef_68 →+* WittSubspaceStruct322 g) P.mvpoly_poly_ideal_eq_lem_46
    hψ (matrixLinearDef_302 g M) P.polynomial_rings_mem_lem_42 (IntermediateField.adjoin ℚ {matrixLinearDef_1310 M}) ?_
    (fun v core_arithmetic_eq_lem_15176 hli => lin_indep_prop_lem_100 log_height_finrank_le_lem_62 v core_arithmetic_eq_lem_15176 hli)
  let E : IntermediateField ℚ ℂ :=
    Subfield.toIntermediateField (IsFractionRing.lift (K := FractionRing P.IsIdealLtPred4) h_inj_hyp_124).fieldRange
      fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  have hζ : matrixLinearDef_1310 M ∈ E := by
    refine ⟨algebraMap P.IsIdealLtPred4 (FractionRing P.IsIdealLtPred4) P.idealDef_248, ?_⟩
    rw [IsFractionRing.lift_algebraMap]
    apply (algebraMap ℂ (WittSubspaceStruct322 g)).injective
    rw [hψ, polynomial_rings_exists_lem_552]
  intro c hc
  exact IntermediateField.adjoin_simple_le_iff.2 hζ hc

end PolynomialRingsNs1208

theorem PolynomialRingsNs1208.polynomial_rings_prop_lem_1686 (log_height_finrank_le_lem_62 : LinIndepStruct8 g M) (P : PolynomialRingsNs1208 g M)
    (φ : P.IsIdealLtPred4 →+* ℂ) : letI := φ.toAlgebra; IsDomain (ℂ ⊗[P.IsIdealLtPred4] P.coreArithmeticDef_68) := by
  obtain ⟨ψ, hψ⟩ := P.polynomial_rings_eq_lem_6274
  have h_eq_hyp_5802 := P.polynomial_rings_prop_lem_242 log_height_finrank_le_lem_62 ψ hψ
  have : Countable P.coreArithmeticDef_68 := Ideal.Quotient.mk_surjective.countable
  have hc : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := polynomial_rings_nonempty_lem_10 (A := P.IsIdealLtPred4) (L := ℂ) (L' := ℂ)
    (iL := φ.toAlgebra) (h_step_hyp_10786 := ψ.toAlgebra)
    (fL := by let := φ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.inj_eq_lem_296 φ))
    (fL' := by let := ψ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.inj_eq_lem_296 ψ))
    hc rfl
  exact polynomial_rings_prop_lem_1600 (iC := φ.toAlgebra) (h_step_hyp_43456 := ψ.toAlgebra) e

end Arithmetic2.AbelianHeights
