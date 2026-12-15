module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs2214
public import Proofs.ArtinGalois.ArtinGaloisNs1502CombinatoricsGraphEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1844
open MvPolynomial

variable (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  (K : IntermediateField S.E Ω)

private theorem mvpoly_poly_exists_lem_72 {ξ : Fin (S.r + 1) → Ω} (h_eq_hyp_8486 : ∀ l, ξ l ∈ K) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (fun l => (⟨ξ l, h_eq_hyp_8486 l⟩ : K)) p : K) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, IntermediateField.coe_mul, hp]

private theorem mvpoly_poly_eq_lem_6 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) (x : Fin (S.r + 1) → K) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    g (aeval x p) = aeval (fun l => g (x l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply S.k S.E K, g.commutes,
      ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, hp]

private theorem artin_galois_eq_lem_9176 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → K} (hx : S.ω.IsAbelianHeightsEqZeroPred8 o x) :
    S.ω.IsAbelianHeightsEqZeroPred8 o fun l => g (x l) :=
  ⟨hx.1, show g (x o) = 1 by rw [hx.2.1, map_one], fun i => by rw [← mvpoly_poly_eq_lem_6 S K g x, hx.2.2 i, map_zero]⟩

private def sum_eq_lem_32 {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → K) (i : Fin p) :
    KaehlerDifferential S.E K :=
  ∑ a, ∑ l, (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) • KaehlerDifferential.D S.E K (x l)

private theorem mvpoly_poly_eq_lem_366 {N : Type} [AddCommGroup N] [Module K N] (L : KaehlerDifferential S.E K →ₗ[K] N)
    {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → K) (i : Fin p) :
    L (sum_eq_lem_32 S K lam o x i) = ∑ a, ∑ l, (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) •
      L (KaehlerDifferential.D S.E K (x l)) := by
  simp only [sum_eq_lem_32, map_sum, map_smul]

private theorem sum_eq_lem_102 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → K} (hx : S.ω.IsAbelianHeightsEqZeroPred8 o x) {Q : S.G.CoreArithmeticNs62 M}
    (hQ : Q.ConvexMeasureNs74 fun l => g (x l)) (D : Derivation S.E M M) {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (i : Fin p) :
    ∑ a, lam i a • S.artinGaloisDef_1510 D Q a =
      ∑ a, ∑ l, g (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) * D (g (x l)) := by
  simp only [ArtinGaloisNs1502.CoreArithmeticProdNs.artin_galois_eq_lem_7614 S hQ (artin_galois_eq_lem_9176 S K g hx) D, PolynomialRingsNs1216.value_2,
    Algebra.smul_def, Finset.mul_sum, map_mul, AlgHom.commutes, mvpoly_poly_eq_lem_6 S K g, mul_assoc]

theorem artin_galois_prop_lem_1062 (S : MatrixLinearNs708) {Ω Ω' : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field Ω'] [Algebra S.k Ω'] [Algebra S.E Ω'] [IsScalarTower S.k S.E Ω']
    (K : IntermediateField S.E Ω) (f : K →ₐ[S.E] Ω') {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (hP : P.ConvexMeasureNs74 ξ) (ho : S.ω.IsAbelianHeightsEqZeroPred8 o ξ) (h_eq_hyp_8486 : ∀ l, ξ l ∈ K) {p : ℕ}
    (lam : Fin p → Fin S.ω.g → S.E) (z : K)
    (h_step_hyp_14332 : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ a, lam i a • S.artinGaloisDef_1510 D P a = 0) → D z = 0)
    {P' : S.G.CoreArithmeticNs62 Ω'} (hP' : P'.ConvexMeasureNs74 fun l => f ⟨ξ l, h_eq_hyp_8486 l⟩) (D : Derivation S.E Ω' Ω')
    (hD : ∀ i, ∑ a, lam i a • S.artinGaloisDef_1510 D P' a = 0) : D (f z) = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  set x : Fin (S.r + 1) → K := fun l => ⟨ξ l, h_eq_hyp_8486 l⟩
  have hxc : S.ω.IsAbelianHeightsEqZeroPred8 o x :=
    ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.ext ((mvpoly_poly_exists_lem_72 S K h_eq_hyp_8486 (S.ρ i)).trans (ho.2.2 i))⟩
  have hmem : KaehlerDifferential.D S.E K z ∈ Submodule.span K (Set.range (sum_eq_lem_32 S K lam o x)) := by
    by_contra hz
    obtain ⟨ℓ, h_step_hyp_56602, hℓ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
    have h_step_hyp_55138 : ∀ i, ℓ (sum_eq_lem_32 S K lam o x i) = 0 := fun i => by
      have h := Submodule.mem_map_of_mem (f := ℓ) (Submodule.subset_span ⟨i, rfl⟩ :
        sum_eq_lem_32 S K lam o x i ∈ Submodule.span K (Set.range (sum_eq_lem_32 S K lam o x)))
      rwa [hℓ, Submodule.mem_bot] at h
    obtain ⟨derivCoeffNatDegDef, h_coeff_ne_zero_hyp_14⟩ := MatrixLinearNs1930.core_arithmetic_eq_lem_266 (E := S.E) (C := K) (K := Ω)
      ((Algebra.linearMap K Ω).compDer (ℓ.compDer (KaehlerDifferential.D S.E K)))
    have core_arithmetic_eq_lem_15176 : ∀ y : K, derivCoeffNatDegDef (y : Ω) = algebraMap K Ω (ℓ (KaehlerDifferential.D S.E K y)) := fun y => h_coeff_ne_zero_hyp_14 y
    apply h_step_hyp_56602
    apply (algebraMap K Ω).injective
    rw [map_zero, ← core_arithmetic_eq_lem_15176]
    refine h_step_hyp_14332 derivCoeffNatDegDef fun i => ?_
    rw [sum_eq_lem_102 S K K.val hxc hP derivCoeffNatDegDef lam i, ← map_zero (algebraMap K Ω), ← h_step_hyp_55138 i, mvpoly_poly_eq_lem_366]
    simp only [map_sum, map_mul, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by rw [← core_arithmetic_eq_lem_15176]; rfl
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  let _ : Algebra K Ω' := f.toRingHom.toAlgebra
  have : IsScalarTower S.E K Ω' := IsScalarTower.of_algebraMap_eq fun e => (f.commutes e).symm
  have hL : ∀ y : K, (D.compAlgebraMap K).liftKaehlerDifferential (KaehlerDifferential.D S.E K y) = D (f y) :=
    fun y => (D.compAlgebraMap K).liftKaehlerDifferential_comp_D y
  rw [← hL, ← hc, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, mvpoly_poly_eq_lem_366]
  have h := sum_eq_lem_102 S K f hxc hP' D lam i
  rw [hD i] at h
  simp only [hL]
  exact (congrArg (c i • ·) h.symm).trans (smul_zero _)

end Corollaries.LogCotangent.MatrixLinearNs1844
