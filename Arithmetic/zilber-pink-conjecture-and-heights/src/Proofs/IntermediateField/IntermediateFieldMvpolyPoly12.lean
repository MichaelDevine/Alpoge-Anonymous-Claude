module
public import Proofs.Derivation.DerivationMvpolyMatrix53
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ}

abbrev AuxNs3551.idealSubalgebraDef_7 (P : AuxNs3551 g M) : Subalgebra ℤ P.aux_decl_310 :=
  Algebra.adjoin ℤ {Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inr P.root))}

private theorem alg_hom_nonempty_lem_2 {A L L' : Type} [CommRing A] [Countable A] [Field L] [Field L']
    [IsAlgClosed L] [IsAlgClosed L'] [iL : Algebra A L] [h_step_9468 : Algebra A L'] [fL : FaithfulSMul A L]
    [fL' : FaithfulSMul A L'] (hL : Cardinal.aleph0 < Cardinal.mk L) (h_step_41376 : Cardinal.mk L = Cardinal.mk L') :
    Nonempty (L ≃ₐ[A] L') := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A L).isDomain _
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A L'
  have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    (Cardinal.mk_le_aleph0 (α := A)) hL
  have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    (Cardinal.mk_le_aleph0 (α := A)) (h_step_41376 ▸ hL)
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.1 (h1.symm.trans (h_step_41376.trans h2))
  let E : Algebra.adjoin A (Set.range ((↑) : s → L)) ≃ₐ[A] Algebra.adjoin A (Set.range ((↑) : t → L')) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv A e).trans ht.1.aevalEquiv)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv L L' E.toRingEquiv) fun a => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap L L' E.toRingEquiv (algebraMap A _ a)
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes] at h
  exact h

private theorem of_alg_hom_lem_178 {R B C C' : Type*} [CommRing R] [CommRing B] [CommRing C]
    [CommRing C'] [Algebra R B] [iC : Algebra R C] [h_step_38380 : Algebra R C'] (e : C ≃ₐ[R] C')
    [IsDomain (C' ⊗[R] B)] : IsDomain (C ⊗[R] B) :=
  (Algebra.TensorProduct.congr e AlgEquiv.refl).toMulEquiv.isDomain _

private theorem aux_lem_13370 {ι : Type*} (s : Finset ι) (v : ι → aux_sym_10545 g)
    (aux_sym_6589 : ∀ i, v i ∈ subfieldDef_2 g M) :
    ∃ d ∈ subalgebraDef_12 g M, d ≠ 0 ∧ ∀ i ∈ s, d * v i ∈ subalgebraDef_12 g M := by
  classical
  have aux_sym_446 : ∀ y ∈ Subring.closure (subalgebraDef_12 g M : Set (aux_sym_10545 g)), y ∈ subalgebraDef_12 g M :=
    fun y hy => (Subring.closure_le (t := (subalgebraDef_12 g M).toSubring)).2 (fun x hx => hx) hy
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, hd, aux_sym_6653, hds⟩ := ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (aux_sym_6589 a)
    by_cases h_step_18726 : z = 0
    · refine ⟨d, hd, aux_sym_6653, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, h_step_18726, div_zero, mul_zero]; exact zero_mem _
      · exact hds i hi
    · refine ⟨d * z, mul_mem hd (aux_sym_446 z hz), mul_ne_zero aux_sym_6653 h_step_18726, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, mul_assoc, mul_div_cancel₀ _ h_step_18726]; exact mul_mem hd (aux_sym_446 y hy)
      · rw [mul_comm d z, mul_assoc]; exact mul_mem (aux_sym_446 z hz) (hds i hi)

private theorem lin_indep_complex_of_intermediate_field_lem_2 (aux_sym_8683 : intermediateFieldLinIndepComplexDef g M) {ι : Type} (v : ι → aux_sym_10545 g)
    (aux_sym_6589 : ∀ i, v i ∈ subfieldDef_2 g M)
    (hli : LinearIndependent (IntermediateField.adjoin ℚ {auxDef_11426 M}) v) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨d, -, aux_sym_6653, hds⟩ := aux_lem_13370 s v aux_sym_6589
  have hF : ∀ i : s, ∃ F ∈ aux_sym_7552 g M, algebraMap (aux_sym_765 g) (aux_sym_10545 g) F = d * v i :=
    fun i => Subalgebra.mem_map.1 (hds i i.2)
  choose F h_step_6425 h_step_47360 using hF
  have hsum : ∀ (t : Finset s) (c : s → ℂ),
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) (∑ i ∈ t, c i • F i) = d * ∑ i ∈ t, c i • v i := by
    intro t c
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ (aux_sym_765 g) (aux_sym_10545 g), h_step_47360,
      Algebra.smul_def]
    ring
  have hK : LinearIndependent (IntermediateField.adjoin ℚ {auxDef_11426 M}) F := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    have h1 := hsum t (fun j => (c j : ℂ))
    rw [show ∑ j ∈ t, (c j : ℂ) • F j = ∑ j ∈ t, c j • F j from rfl, hc, map_zero] at h1
    have h2 : ∑ j ∈ t, c j • (v ∘ Subtype.val) j = 0 :=
      (mul_eq_zero.1 h1.symm).resolve_left aux_sym_6653
    exact linearIndependent_iff'.1 (hli.comp Subtype.val Subtype.val_injective) t c h2 i hi
  have hC := aux_sym_8683 s F h_step_6425 hK
  rw [linearIndependent_iff'] at hC ⊢
  intro t c hc i hi
  refine hC t c ?_ i hi
  apply IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g)
  rw [hsum, map_zero]
  simp only [Function.comp_apply] at hc
  rw [hc, mul_zero]


private theorem of_intermediate_field_lin_indep_lem_2 {A S H : Type} [CommRing A] [IsDomain A] [CommRing S]
    [Algebra A S] [Field H] [Algebra ℂ H] (ψ : A →+* ℂ) (h_step_20690 : Function.Injective ψ) (ev : S →+* H)
    (aux_sym_398 : Function.Injective ev) (hψ : ∀ a, algebraMap ℂ H (ψ a) = ev (algebraMap A S a))
    (F : Subfield H) (hF : ∀ x, ev x ∈ F) (K' : IntermediateField ℚ ℂ)
    (hK' : ∀ c ∈ K', ∃ k : FractionRing A, IsFractionRing.lift h_step_20690 k = c)
    (h_step_2030 : ∀ {ι : Type} (v : ι → H), (∀ i, v i ∈ F) → LinearIndependent K' v → LinearIndependent ℂ v) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[A] S) := by
  let := ψ.toAlgebra
  let j := algebraMap ℂ H
  let : Algebra (FractionRing A) ℂ := (IsFractionRing.lift h_step_20690).toAlgebra
  have : IsScalarTower A (FractionRing A) ℂ :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap h_step_20690 a).symm
  let : Algebra (FractionRing A) H := (j.comp (algebraMap (FractionRing A) ℂ)).toAlgebra
  have : IsScalarTower (FractionRing A) ℂ H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra A H := (j.comp ψ).toAlgebra
  have : IsScalarTower A (FractionRing A) H := IsScalarTower.of_algebraMap_eq fun a => by
    change j (ψ a) = j (IsFractionRing.lift h_step_20690 (algebraMap A (FractionRing A) a))
    rw [IsFractionRing.lift_algebraMap]
  let aux_sym_6737 : S →ₐ[A] H := { ev with commutes' := fun a => (hψ a).symm }
  let β : FractionRing A ⊗[A] S →ₐ[FractionRing A] H :=
    Algebra.TensorProduct.lift (Algebra.ofId (FractionRing A) H) aux_sym_6737 fun _ _ => Commute.all _ _
  have hβ : ∀ k x, β (k ⊗ₜ x) = j (IsFractionRing.lift h_step_20690 k) * ev x := fun k x =>
    Algebra.TensorProduct.lift_tmul _ _ _ k x
  have aux_sym_4717 : ∀ (c : A) (x : S),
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
          1 ⊗ₜ (b' • x) := by rw [mul_comm, mul_smul, hx, aux_sym_4717]
      have e2 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • w =
          1 ⊗ₜ (b • x') := by rw [mul_smul, hx', aux_sym_4717]
      rw [map_mul, smul_add, e1, e2, TensorProduct.tmul_add]
  have h_step_11827 : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b, hb, x, hx⟩ := hden z
    have h1 : β (1 ⊗ₜ x) = 0 := by rw [← hx, map_smul, hz, smul_zero]
    rw [hβ, map_one, map_one, one_mul, ← map_zero ev] at h1
    rw [aux_sym_398 h1, TensorProduct.tmul_zero] at hx
    have hb' : algebraMap A (FractionRing A) b ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hb
    exact (smul_eq_zero.1 hx).resolve_left hb'
  have h_step_22992 : ∀ z, β z ∈ F := by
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
  have h_step_1266 : LinearIndependent (FractionRing A) fun i => β (b i) :=
    b.linearIndependent.map' β.toLinearMap (LinearMap.ker_eq_bot.2 h_step_11827)
  have h_step_21558 : LinearIndependent K' fun i => β (b i) := by
    rw [linearIndependent_iff'] at h_step_1266 ⊢
    intro t c hc i hi
    choose k hk using fun i => hK' (c i) (c i).2
    have h := h_step_1266 t k (by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      change j (IsFractionRing.lift h_step_20690 (k i)) * _ = (c i : ℂ) • β (b i)
      rw [Algebra.smul_def, hk])
    have := hk i
    rw [h i hi, map_zero] at this
    exact Subtype.ext this.symm
  have hli := h_step_2030 _ (fun i => h_step_22992 (b i)) h_step_21558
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

namespace AuxNs3551

variable (P : AuxNs3551 g M)

private abbrev mvpolyIdealAlgHomDef_16 : P.aux_decl_310 →ₐ[ℤ] aux_sym_10545 g :=
  Ideal.kerLiftAlg (aeval P.auxDef_10981 : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] aux_sym_10545 g)

private theorem aux_injective_lem_137 : Function.Injective P.mvpolyIdealAlgHomDef_16 :=
  Ideal.kerLiftAlg_injective _

private theorem ideal_aeval_eq_of_mvpoly_lem_3 (G : MvPolynomial P.AuxNs73 ℤ) :
    P.mvpolyIdealAlgHomDef_16 (Ideal.Quotient.mk P.aux_decl_323 G) = aeval P.auxDef_10981 G :=
  Ideal.kerLiftAlg_mk _ _

private theorem aux_mem_lem_155 (x : P.aux_decl_310) : P.mvpolyIdealAlgHomDef_16 x ∈ subfieldDef_2 g M := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [ideal_aeval_eq_of_mvpoly_lem_3]
  induction G using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul, aeval_X]
    refine mul_mem hp ?_
    rcases v with a | y
    · exact aux_subset_lem_195 g M
        (Subalgebra.mem_map.2 ⟨_, aux_sym_4061 M a, rfl⟩)
    · exact P.fld_2579 y

instance : P.aux_decl_323.IsPrime := RingHom.ker_isPrime (aeval P.auxDef_10981 : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] aux_sym_10545 g)

private def idealDef_94 : P.idealSubalgebraDef_7 := ⟨Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inr P.root)), Algebra.subset_adjoin rfl⟩

private theorem alg_hom_complex_eq_lem_21 : P.mvpolyIdealAlgHomDef_16 (P.idealDef_94 : P.aux_decl_310) = algebraMap ℂ (aux_sym_10545 g) (auxDef_11426 M) := by
  rw [idealDef_94, ideal_aeval_eq_of_mvpoly_lem_3, aeval_X]
  exact P.aux_sym_1871

private theorem aux_lt_lem_493 : ∃ N : ℕ, 0 < N ∧ auxDef_11426 M ^ N = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, one_pos, by simp [auxDef_11426]⟩
  · refine ⟨8 * M ^ 2, by positivity, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)).pow_eq_one
    rw [auxDef_11426]
    push_cast at h
    exact h

private theorem aux_lem_873 : IsIntegral ℤ (P.idealDef_94 : P.aux_decl_310) := by
  obtain ⟨N, hN, hζ⟩ := aux_lt_lem_493 (M := M)
  have h : (P.idealDef_94 : P.aux_decl_310) ^ N = 1 :=
    P.aux_injective_lem_137 (by rw [map_pow, alg_hom_complex_eq_lem_21, ← map_pow, hζ, map_one, map_one])
  refine ⟨Polynomial.X ^ N - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', ?_⟩
  simp [h]

private theorem aux_lem_32306 : Algebra.IsIntegral ℤ P.idealSubalgebraDef_7 :=
  Algebra.IsIntegral.adjoin fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact P.aux_lem_873

private theorem injective_of_ring_hom_complex_lem_4 (φ : P.idealSubalgebraDef_7 →+* ℂ) : Function.Injective φ := by
  have := P.aux_lem_32306
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  obtain ⟨r, hr, c, hc⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) a).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha0)
  apply hr
  have h := congrArg φ hc
  rw [map_mul, ha, zero_mul, eq_intCast, map_intCast] at h
  exact_mod_cast h

private theorem ring_hom_alg_hom_eq_lem_41 : ∃ ψ : P.idealSubalgebraDef_7 →+* ℂ,
    ∀ a, algebraMap ℂ (aux_sym_10545 g) (ψ a) = P.mvpolyIdealAlgHomDef_16 (a : P.aux_decl_310) := by
  let j := algebraMap ℂ (aux_sym_10545 g)
  have hj : Function.Injective j := j.injective
  have hmem : ∀ a : P.idealSubalgebraDef_7, P.mvpolyIdealAlgHomDef_16 (a : P.aux_decl_310) ∈ j.range := by
    rintro ⟨a, ha⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨auxDef_11426 M, (P.alg_hom_complex_eq_lem_21).symm⟩
    | algebraMap n => exact ⟨n, by simp⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hj)
  refine ⟨e.symm.toRingHom.comp
    (((P.mvpolyIdealAlgHomDef_16 : P.aux_decl_310 →+* aux_sym_10545 g).comp P.idealSubalgebraDef_7.val.toRingHom).codRestrict j.range hmem),
    fun a => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [RingEquiv.ofLeftInverse_symm_apply]
  exact Function.invFun_eq (hmem a)


private theorem of_ring_hom_alg_hom_lem_6 (aux_sym_8683 : intermediateFieldLinIndepComplexDef g M) (ψ : P.idealSubalgebraDef_7 →+* ℂ)
    (hψ : ∀ a, algebraMap ℂ (aux_sym_10545 g) (ψ a) = P.mvpolyIdealAlgHomDef_16 (a : P.aux_decl_310)) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[P.idealSubalgebraDef_7] P.aux_decl_310) := by
  have h_step_20690 : Function.Injective ψ := fun a b h =>
    Subtype.ext (P.aux_injective_lem_137 (by rw [← hψ, ← hψ, h]))
  refine of_intermediate_field_lin_indep_lem_2 ψ h_step_20690 (P.mvpolyIdealAlgHomDef_16 : P.aux_decl_310 →+* aux_sym_10545 g) P.aux_injective_lem_137
    hψ (subfieldDef_2 g M) P.aux_mem_lem_155 (IntermediateField.adjoin ℚ {auxDef_11426 M}) ?_
    (fun v aux_sym_6589 hli => lin_indep_complex_of_intermediate_field_lem_2 aux_sym_8683 v aux_sym_6589 hli)
  let E : IntermediateField ℚ ℂ :=
    Subfield.toIntermediateField (IsFractionRing.lift (K := FractionRing P.idealSubalgebraDef_7) h_step_20690).fieldRange
      fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  have hζ : auxDef_11426 M ∈ E := by
    refine ⟨algebraMap P.idealSubalgebraDef_7 (FractionRing P.idealSubalgebraDef_7) P.idealDef_94, ?_⟩
    rw [IsFractionRing.lift_algebraMap]
    apply (algebraMap ℂ (aux_sym_10545 g)).injective
    rw [hψ, alg_hom_complex_eq_lem_21]
  intro c hc
  exact IntermediateField.adjoin_simple_le_iff.2 hζ hc

end AuxNs3551

theorem AuxNs3551.of_ring_hom_complex_lem_69 (aux_sym_8683 : intermediateFieldLinIndepComplexDef g M) (P : AuxNs3551 g M)
    (φ : P.idealSubalgebraDef_7 →+* ℂ) : letI := φ.toAlgebra; IsDomain (ℂ ⊗[P.idealSubalgebraDef_7] P.aux_decl_310) := by
  obtain ⟨ψ, hψ⟩ := P.ring_hom_alg_hom_eq_lem_41
  have h_step_33362 := P.of_ring_hom_alg_hom_lem_6 aux_sym_8683 ψ hψ
  have : Countable P.aux_decl_310 := Ideal.Quotient.mk_surjective.countable
  have hc : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := alg_hom_nonempty_lem_2 (A := P.idealSubalgebraDef_7) (L := ℂ) (L' := ℂ)
    (iL := φ.toAlgebra) (h_step_9468 := ψ.toAlgebra)
    (fL := by let := φ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.injective_of_ring_hom_complex_lem_4 φ))
    (fL' := by let := ψ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.injective_of_ring_hom_complex_lem_4 ψ))
    hc rfl
  exact of_alg_hom_lem_178 (iC := φ.toAlgebra) (h_step_38380 := ψ.toAlgebra) e

end aux_sym_5167.aux_sym_6953
