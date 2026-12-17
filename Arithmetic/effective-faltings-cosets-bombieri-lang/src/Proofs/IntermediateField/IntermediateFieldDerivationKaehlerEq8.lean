module
public import Proofs.NumberField.NumberFieldDerivationMvpoly42
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly77

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4625
open MvPolynomial

variable (S : AuxNs1802) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  (K : IntermediateField S.E Ω)

private theorem aeval_eq_lem_38 {ξ : Fin (S.r + 1) → Ω} (h_step_48506 : ∀ l, ξ l ∈ K) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (fun l => (⟨ξ l, h_step_48506 l⟩ : K)) p : K) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, IntermediateField.coe_mul, hp]

private theorem aeval_lem {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) (x : Fin (S.r + 1) → K) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    g (aeval x p) = aeval (fun l => g (x l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply S.k S.E K, g.commutes,
      ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, hp]

private theorem of_alg_hom_lem_196 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → K} (hx : S.ω.auxDef_5983 o x) :
    S.ω.auxDef_5983 o fun l => g (x l) :=
  ⟨hx.1, show g (x o) = 1 by rw [hx.2.1, map_one], fun i => by rw [← aeval_lem S K g x, hx.2.2 i, map_zero]⟩

private def aux_sym_198 {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → K) (i : Fin p) :
    KaehlerDifferential S.E K :=
  ∑ a, ∑ l, (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) • KaehlerDifferential.D S.E K (x l)

private theorem aux_lem_4785 {N : Type} [AddCommGroup N] [Module K N] (L : KaehlerDifferential S.E K →ₗ[K] N)
    {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → K) (i : Fin p) :
    L (aux_sym_198 S K lam o x i) = ∑ a, ∑ l, (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) •
      L (KaehlerDifferential.D S.E K (x l)) := by
  simp only [aux_sym_198, map_sum, map_smul]

private theorem alg_hom_aeval_of_derivation_lem {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → K} (hx : S.ω.auxDef_5983 o x) {Q : S.G.AuxStruct13 M}
    (hQ : Q.AuxNs346 fun l => g (x l)) (D : Derivation S.E M M) {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (i : Fin p) :
    ∑ a, lam i a • S.derivationDef_128 D Q a =
      ∑ a, ∑ l, g (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) * D (g (x l)) := by
  simp only [AuxNs3388.AuxNs5888.eq_of_derivation_lem_555 S hQ (of_alg_hom_lem_196 S K g hx) D, AuxNs3590.aux_sym_42,
    Algebra.smul_def, Finset.mul_sum, map_mul, AlgHom.commutes, aeval_lem S K g, mul_assoc]

theorem aux_lem_10770 (S : AuxNs1802) {Ω Ω' : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field Ω'] [Algebra S.k Ω'] [Algebra S.E Ω'] [IsScalarTower S.k S.E Ω']
    (K : IntermediateField S.E Ω) (f : K →ₐ[S.E] Ω') {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (hP : P.AuxNs346 ξ) (ho : S.ω.auxDef_5983 o ξ) (h_step_48506 : ∀ l, ξ l ∈ K) {p : ℕ}
    (lam : Fin p → Fin S.ω.g → S.E) (z : K)
    (h_step_12634 : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ a, lam i a • S.derivationDef_128 D P a = 0) → D z = 0)
    {P' : S.G.AuxStruct13 Ω'} (hP' : P'.AuxNs346 fun l => f ⟨ξ l, h_step_48506 l⟩) (D : Derivation S.E Ω' Ω')
    (hD : ∀ i, ∑ a, lam i a • S.derivationDef_128 D P' a = 0) : D (f z) = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  set x : Fin (S.r + 1) → K := fun l => ⟨ξ l, h_step_48506 l⟩
  have hxc : S.ω.auxDef_5983 o x :=
    ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.ext ((aeval_eq_lem_38 S K h_step_48506 (S.ρ i)).trans (ho.2.2 i))⟩
  have hmem : KaehlerDifferential.D S.E K z ∈ Submodule.span K (Set.range (aux_sym_198 S K lam o x)) := by
    by_contra hz
    obtain ⟨ℓ, h_step_50103, hℓ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
    have h_step_48811 : ∀ i, ℓ (aux_sym_198 S K lam o x i) = 0 := fun i => by
      have h := Submodule.mem_map_of_mem (f := ℓ) (Submodule.subset_span ⟨i, rfl⟩ :
        aux_sym_198 S K lam o x i ∈ Submodule.span K (Set.range (aux_sym_198 S K lam o x)))
      rwa [hℓ, Submodule.mem_bot] at h
    obtain ⟨aux_sym_2727, h_step_14152⟩ := IntermediateFieldDerivationNs38.aux_lem_544 (E := S.E) (C := K) (K := Ω)
      ((Algebra.linearMap K Ω).compDer (ℓ.compDer (KaehlerDifferential.D S.E K)))
    have aux_sym_6589 : ∀ y : K, aux_sym_2727 (y : Ω) = algebraMap K Ω (ℓ (KaehlerDifferential.D S.E K y)) := fun y => h_step_14152 y
    apply h_step_50103
    apply (algebraMap K Ω).injective
    rw [map_zero, ← aux_sym_6589]
    refine h_step_12634 aux_sym_2727 fun i => ?_
    rw [alg_hom_aeval_of_derivation_lem S K K.val hxc hP aux_sym_2727 lam i, ← map_zero (algebraMap K Ω), ← h_step_48811 i, aux_lem_4785]
    simp only [map_sum, map_mul, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by rw [← aux_sym_6589]; rfl
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  let _ : Algebra K Ω' := f.toRingHom.toAlgebra
  have : IsScalarTower S.E K Ω' := IsScalarTower.of_algebraMap_eq fun e => (f.commutes e).symm
  have hL : ∀ y : K, (D.compAlgebraMap K).liftKaehlerDifferential (KaehlerDifferential.D S.E K y) = D (f y) :=
    fun y => (D.compAlgebraMap K).liftKaehlerDifferential_comp_D y
  rw [← hL, ← hc, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, aux_lem_4785]
  have h := alg_hom_aeval_of_derivation_lem S K f hxc hP' D lam i
  rw [hD i] at h
  simp only [hL]
  exact (congrArg (c i • ·) h.symm).trans (smul_zero _)

end AuxNs3019.AuxNs3294.AuxNs4625
