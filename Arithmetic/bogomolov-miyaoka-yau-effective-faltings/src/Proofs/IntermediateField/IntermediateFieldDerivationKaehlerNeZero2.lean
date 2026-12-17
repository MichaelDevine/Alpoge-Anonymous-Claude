module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation44
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Jacobson.Ring

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1690
open Module MvPolynomial

theorem derivation_sum_ne_zero_of_alg_hom_lem {E A K : Type} [Field E] [CommRing A] [IsDomain A] [Field K] [Algebra E A]
    [Algebra A K] [Algebra E K] [IsScalarTower E A K] [IsFractionRing A K] {s : Type} [Fintype s] (a x : s → A)
    (hD : ∀ D : Derivation E K K, ∑ i, algebraMap A K (a i) * D (algebraMap A K (x i)) = 0) :
    ∃ h : A, h ≠ 0 ∧ ∀ (M : Type) [AddCommGroup M] [Module A M] [Module E M] [IsScalarTower E A M]
      (d : Derivation E A M), h • ∑ i, a i • d (x i) = 0 := by
  set u : Ω[A⁄E] := ∑ i, a i • KaehlerDifferential.D E A (x i)
  have hu : KaehlerDifferential.map E E A K u = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff K _).mp fun f => ?_
    have := hD ((f.restrictScalars K).compDer (KaehlerDifferential.D E K))
    simpa [u, map_sum, Algebra.smul_def, KaehlerDifferential.map_D] using this
  obtain ⟨⟨h, hh⟩, h_step_21538⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A) (KaehlerDifferential.map E E A K)).mp hu
  refine ⟨h, nonZeroDivisors.ne_zero hh, fun M _ _ _ _ d => ?_⟩
  have := congrArg d.liftKaehlerDifferential h_step_21538
  simpa [u, map_sum, map_smul] using this

theorem ideal_exists_lem_2 {C A : Type} [Field C] [CommRing A] [IsDomain A] [Algebra C A]
    [Algebra.FiniteType C A] {h : A} (hh : h ≠ 0) : ∃ m : Ideal A, m.IsMaximal ∧ h ∉ m := by
  haveI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := C)
  have hj : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out ‹_› Ideal.isRadical_bot
  by_contra hc
  push_neg at hc
  apply hh
  rw [← Ideal.mem_bot, ← hj, Ideal.jacobson, Ideal.mem_sInf]
  exact fun J aux_sym_5952 => hc J aux_sym_5952.2

theorem aux_lem_29186 {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K]
    [Algebra C K] [IsScalarTower E C K] {n : ℕ} {ξ : Fin n → K} (hK : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    {p m : ℕ} (q : Fin p → Fin n → MvPolynomial (Fin n) C) (y : Fin m → C) (t : Fin p → Fin m → C)
    (h : ∀ (D : Derivation E K K) i,
      ∑ l, aeval ξ (q i l) * D (ξ l) = ∑ j, algebraMap C K (t i j) * D (algebraMap C K (y j))) :
    ∃ (C₁ : Type) (_ : Field C₁) (_ : Algebra C C₁) (_ : FiniteDimensional C C₁) (x : Fin n → C₁),
      (∀ f : MvPolynomial (Fin n) C, aeval ξ f = 0 → aeval x f = 0) ∧
      ∀ (L : Type) [Field L] [Algebra E L] [Algebra C L] [IsScalarTower E C L] (σ : C₁ →ₐ[C] L)
        (D : Derivation E L L) i,
        ∑ l, σ (aeval x (q i l)) * D (σ (x l)) = ∑ j, algebraMap C L (t i j) * D (algebraMap C L (y j)) := by
  classical
  let A : Subalgebra C K := Algebra.adjoin C (Set.range ξ)
  let h_step_40291 : Fin n → A := fun l => ⟨ξ l, Algebra.subset_adjoin (Set.mem_range_self l)⟩
  have aux_sym_1515 : ∀ f : MvPolynomial (Fin n) C, algebraMap A K (aeval h_step_40291 f) = aeval ξ f := fun f => by
    change A.val (aeval h_step_40291 f) = _
    rw [comp_aeval_apply]
    rfl
  have h_step_50307 : ∀ l, algebraMap A K (h_step_40291 l) = ξ l := fun _ => rfl
  haveI : IsFractionRing A K := IsFractionRing.of_field A K fun z => by
    have hz : z ∈ IntermediateField.adjoin C (Set.range ξ) := by
      have hle : IntermediateField.adjoin E (Set.range ξ) ≤
          (IntermediateField.adjoin C (Set.range ξ)).restrictScalars E :=
        IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin C (Set.range ξ))
      rw [hK] at hle
      exact hle IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  haveI : Algebra.FiniteType C A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range ξ)
  let a : Fin p → Fin n ⊕ Fin m → A := fun i => Sum.elim (fun l => aeval h_step_40291 (q i l)) fun j => -algebraMap C A (t i j)
  let xs : Fin n ⊕ Fin m → A := Sum.elim h_step_40291 fun j => algebraMap C A (y j)
  have hrel : ∀ i, ∃ hi : A, hi ≠ 0 ∧ ∀ (M : Type) [AddCommGroup M] [Module A M] [Module E M] [IsScalarTower E A M]
      (d : Derivation E A M), hi • ∑ s, a i s • d (xs s) = 0 := fun i => by
      refine derivation_sum_ne_zero_of_alg_hom_lem (E := E) (K := K) (a i) xs fun D => ?_
      rw [Fintype.sum_sum_type]
      simp only [a, xs, Sum.elim_inl, Sum.elim_inr]
      have e1 : ∀ l, algebraMap A K (aeval h_step_40291 (q i l)) * D (algebraMap A K (h_step_40291 l)) = aeval ξ (q i l) * D (ξ l) :=
        fun l => by rw [aux_sym_1515, h_step_50307]
      have e2 : ∀ j, algebraMap A K (-algebraMap C A (t i j)) * D (algebraMap A K (algebraMap C A (y j))) =
          -(algebraMap C K (t i j) * D (algebraMap C K (y j))) := fun j => by
        rw [map_neg, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, neg_mul]
      rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_congr rfl fun j _ => e2 j, Finset.sum_neg_distrib, h D i,
        add_neg_cancel]
  choose hd aux_sym_6653 h_step_31379 using hrel
  obtain ⟨μ, hμ, h_step_27654⟩ := ideal_exists_lem_2 (C := C) (Finset.prod_ne_zero_iff.mpr fun i _ => aux_sym_6653 i)
  letI : Field (A ⧸ μ) := Ideal.Quotient.field μ
  haveI : Algebra.FiniteType C (A ⧸ μ) := inferInstance
  haveI : FiniteDimensional C (A ⧸ μ) := finite_of_finite_type_of_isJacobsonRing C (A ⧸ μ)
  refine ⟨A ⧸ μ, inferInstance, inferInstance, inferInstance, fun l => Ideal.Quotient.mk μ (h_step_40291 l), fun f hf => ?_,
    fun L _ _ _ _ σ D i => ?_⟩
  · have h0 : aeval h_step_40291 f = 0 := by
      apply IsFractionRing.injective A K
      rw [aux_sym_1515, hf, map_zero]
    change aeval (fun l => Ideal.Quotient.mkₐ C μ (h_step_40291 l)) f = 0
    rw [← comp_aeval_apply, h0, map_zero]
  · let ψ : A →ₐ[C] L := σ.comp (Ideal.Quotient.mkₐ C μ)
    letI : Algebra A L := ψ.toRingHom.toAlgebra
    haveI : IsScalarTower E A L := IsScalarTower.of_algebraMap_eq fun e => by
      change algebraMap E L e = ψ (algebraMap E A e)
      rw [IsScalarTower.algebraMap_apply E C A, ψ.commutes, ← IsScalarTower.algebraMap_apply E C L]
    have hψ : ψ (∏ i, hd i) ≠ 0 := by
      change σ (Ideal.Quotient.mk μ _) ≠ 0
      rw [map_ne_zero_iff σ σ.toRingHom.injective, Ne, Ideal.Quotient.eq_zero_iff_mem]
      exact h_step_27654
    rw [map_prod] at hψ
    have key := h_step_31379 i L (D.compAlgebraMap A)
    rw [Algebra.smul_def, mul_eq_zero] at key
    rcases key with key | key
    · exact absurd key (Finset.prod_ne_zero_iff.mp hψ i (Finset.mem_univ i))
    rw [Fintype.sum_sum_type] at key
    simp only [a, xs, Sum.elim_inl, Sum.elim_inr] at key
    have f1 : ∀ l, aeval h_step_40291 (q i l) • (D.compAlgebraMap A) (h_step_40291 l) =
        σ (aeval (fun l => Ideal.Quotient.mk μ (h_step_40291 l)) (q i l)) * D (σ (Ideal.Quotient.mk μ (h_step_40291 l))) := fun l => by
      rw [Algebra.smul_def, Derivation.compAlgebraMap_apply]
      change ψ (aeval h_step_40291 (q i l)) * D (ψ (h_step_40291 l)) = _
      rw [AlgHom.comp_apply, comp_aeval_apply]
      rfl
    have f2 : ∀ j, (-algebraMap C A (t i j)) • (D.compAlgebraMap A) (algebraMap C A (y j)) =
        -(algebraMap C L (t i j) * D (algebraMap C L (y j))) := fun j => by
      rw [Algebra.smul_def, Derivation.compAlgebraMap_apply, map_neg, neg_mul]
      change -(ψ (algebraMap C A (t i j)) * D (ψ (algebraMap C A (y j)))) = _
      rw [ψ.commutes, ψ.commutes]
    rw [Finset.sum_congr rfl fun l _ => f1 l, Finset.sum_congr rfl fun j _ => f2 j, Finset.sum_neg_distrib,
      ← sub_eq_add_neg, sub_eq_zero] at key
    exact key

end AuxNs3019.AuxNs3294.AuxNs1690
