module
public import Proofs.MvPolynomial.MvpolyPolyRingHom8
public import Proofs.Derivation.DerivationMvpolyMatrixEq6
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial Cardinal

variable {g M : ℕ}

namespace AuxNs3551

variable (P : AuxNs3551 g M)

private theorem aux_mem_lem_1753 (a : aux_sym_10374 g M) : algHomDef_40 M a ∈ subalgebraDef_12 g M :=
  Subalgebra.mem_map.mpr ⟨aux_sym_3115 M a, aux_sym_4061 M a, rfl⟩

private theorem eval_mem_of_mvpoly_lem_4 (p : MvPolynomial (aux_sym_10374 g M) ℤ) :
    eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M) p ∈ subalgebraDef_12 g M := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p a hp => simpa using mul_mem hp (aux_mem_lem_1753 a)

private theorem aux_lem_24047 (i : P.AuxNs73) : IsIntegral (subalgebraDef_12 g M) (P.auxDef_10981 i) := by
  cases i with
  | inl a => exact isIntegral_algebraMap (x := (⟨algHomDef_40 M a, aux_mem_lem_1753 a⟩ : subalgebraDef_12 g M))
  | inr y =>
    obtain ⟨q, hq, aux_sym_2439⟩ := P.integral y
    let φ := (eval₂Hom (Int.castRingHom (aux_sym_10545 g)) (algHomDef_40 M)).codRestrict (subalgebraDef_12 g M)
      eval_mem_of_mvpoly_lem_4
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact aux_sym_2439

private theorem aeval_mem_of_mvpoly_lem_54 (G : MvPolynomial P.AuxNs73 ℤ) : aeval P.auxDef_10981 G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

private theorem aux_le_lem_4373 : subalgebraDef_12 g M ≤ P.ring := P.fld_1130

end AuxNs3551

theorem AuxNs3551.card_le_lem_12 (aux_sym_6778 : cardDef_86 g M) (P : AuxNs3551 g M) :
    Algebra.trdeg ℚ P.ring ≤ Fintype.card (optionDef_95 g) := by
  set S := subalgebraDef_12 g M
  have hSK : Function.Injective (IsScalarTower.toAlgHom ℚ (aux_sym_765 g) (aux_sym_10545 g)) :=
    IsFractionRing.injective (aux_sym_765 g) (aux_sym_10545 g)
  have hS : Algebra.trdeg ℚ S = Algebra.trdeg ℚ (aux_sym_7552 g M) :=
    (Subalgebra.equivMapOfInjective _ _ hSK).symm.trdeg_eq
  let _ : Algebra S P.ring := (Subalgebra.inclusion P.aux_le_lem_4373).toRingHom.toAlgebra
  have : IsScalarTower ℚ S P.ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul S P.ring :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective _)
  let v : P.ring →ₐ[S] aux_sym_10545 g := { P.ring.val.toRingHom with commutes' := fun _ => rfl }
  have : FaithfulSMul ℚ S :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℚ S).injective
  have : Algebra.IsAlgebraic S P.ring := by
    refine ⟨fun x => (IsIntegral.isAlgebraic ?_)⟩
    refine (isIntegral_algHom_iff v Subtype.val_injective).mp ?_
    have hle : P.ring ≤ (integralClosure S (aux_sym_10545 g)).restrictScalars ℚ :=
      Algebra.adjoin_le (Set.range_subset_iff.mpr P.aux_lem_24047)
    exact hle x.2
  rw [← trdeg_add_eq ℚ S (A := P.ring), trdeg_eq_zero (R := S) (A := P.ring), add_zero, hS]
  exact aux_sym_6778

theorem AuxNs3551.aux_le_lem_8484 (aux_sym_6778 : cardDef_86 g M) (P : AuxNs3551 g M) :
    Algebra.trdeg ℤ (MvPolynomial P.AuxNs73 ℤ ⧸ P.aux_decl_323) ≤ Fintype.card (optionDef_95 g) := by
  refine (ciSup_le' fun s => ?_).trans (P.card_le_lem_12 aux_sym_6778)
  let f : (MvPolynomial P.AuxNs73 ℤ ⧸ P.aux_decl_323) →ₐ[ℤ] aux_sym_10545 g :=
    Ideal.kerLiftAlg (aeval P.auxDef_10981 : MvPolynomial P.AuxNs73 ℤ →ₐ[ℤ] aux_sym_10545 g)
  have hfi : Function.Injective f := Ideal.kerLiftAlg_injective _
  let x : s.1 → MvPolynomial P.AuxNs73 ℤ ⧸ P.aux_decl_323 := Subtype.val
  have hf : AlgebraicIndependent ℤ (f ∘ x) := s.2.map' hfi
  have hmem : ∀ r, f r ∈ P.ring := by
    rintro ⟨G⟩
    exact P.aeval_mem_of_mvpoly_lem_54 G
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hq : AlgebraicIndependent ℚ (f ∘ x) := hf.extendScalars ℚ
  exact (AlgebraicIndependent.of_comp P.ring.val
    (x := fun i : s.1 => (⟨f i, hmem i⟩ : P.ring)) hq).cardinalMk_le_trdeg

end aux_sym_5167.aux_sym_6953
