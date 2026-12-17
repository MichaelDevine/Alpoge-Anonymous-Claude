module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.NumberField.NumberFieldMvpolyPolyEqZero5
public import Proofs.Derivation.DerivationMvpolySubmodule10
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4208
open MvPolynomial TensorProduct AuxNs3590

private def mvpolyLinearMapCoeffDef_4 {σ F A : Type} [Field F] [Field A] [Algebra F A] (f : A →ₗ[F] F) (G : MvPolynomial σ A) :
    MvPolynomial σ F :=
  ∑ α ∈ G.support, monomial α (f (G.coeff α))

private theorem alg_hom_coeff_eq_of_mvpoly_lem_5 {σ F A T : Type} [Field F] [Field A] [Algebra F A] [CommRing T] [Algebra F T]
    (f : A →ₗ[F] F) (G : MvPolynomial σ A) (y : σ → T) :
    aeval y (mvpolyLinearMapCoeffDef_4 f G) = ∑ α ∈ G.support, algebraMap F T (f (G.coeff α)) * α.prod fun l k => y l ^ k := by
  simp [mvpolyLinearMapCoeffDef_4, map_sum, aeval_monomial]

private theorem alg_hom_aeval_eq_of_mvpoly_lem_24 {σ F A : Type} [Field F] [Field A] [Algebra F A] (f : A →ₗ[F] F)
    (G : MvPolynomial σ A) (c : σ → F) :
    aeval c (mvpolyLinearMapCoeffDef_4 f G) = f (aeval (fun l => algebraMap F A (c l)) G) := by
  rw [alg_hom_coeff_eq_of_mvpoly_lem_5]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have aux_sym_8200 : (α.prod fun l k => algebraMap F A (c l) ^ k) = algebraMap F A (α.prod fun l k => c l ^ k) := by
    simp [Finsupp.prod, map_prod, map_pow]
  rw [aux_sym_8200, mul_comm (G.coeff α), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]

private theorem aeval_eq_zero_of_mvpoly_lem_43 {σ F A B C : Type} [Field F] [Field A] [Field B] [Field C] [Algebra F A]
    [Algebra F B] [Algebra F C] (i : A →ₐ[F] C) (j : B →ₐ[F] C) (G : MvPolynomial σ A) (y : σ → B)
    (h : ∀ β, aeval y (mvpolyLinearMapCoeffDef_4 ((Module.Basis.ofVectorSpace F A).coord β) G) = 0) :
    aeval (fun l => j (y l)) (map (i : A →+* C) G) = 0 := by
  classical
  set b := Module.Basis.ofVectorSpace F A
  set T : A ⊗[F] B := ∑ α ∈ G.support, G.coeff α ⊗ₜ (α.prod fun l k => y l ^ k) with hT
  have h0 : TensorProduct.equivFinsuppOfBasisLeft b T = 0 := by
    ext β
    have := h β
    rw [alg_hom_coeff_eq_of_mvpoly_lem_5] at this
    simpa [hT, map_sum, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Algebra.smul_def] using this
  have aux_sym_4786 : T = 0 := (TensorProduct.equivFinsuppOfBasisLeft b).injective (by rw [h0, map_zero])
  have aux_sym_8200 := congrArg (Algebra.TensorProduct.productMap i j) aux_sym_4786
  rw [map_zero] at aux_sym_8200
  rw [← aux_sym_8200]
  conv_lhs => rw [G.as_sum]
  simp [hT, map_sum, aeval_monomial, Algebra.TensorProduct.productMap_apply_tmul, Finsupp.prod, map_prod, map_pow]
  exact eval₂_eq _ _ _

variable (S : AuxNs1802) {K L M : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]

private def pull (q : MvPolynomial (Fin (S.r + 1)) S.E) (ξ : Fin (S.r + 1) → K) (j₀ : Fin S.G.n) :
    MvPolynomial (Fin (S.r + 1)) K :=
  aeval (fun l => aeval (Sum.elim (fun m => C (ξ m)) X) (S.G.law j₀ l)) q

private theorem aeval_of_mvpoly_alg_hom_lem_7 {A : Type} [CommRing A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
    (Ψ : MvPolynomial (Fin (S.r + 1)) K →ₐ[S.E] A) (q : MvPolynomial (Fin (S.r + 1)) S.E)
    (ξ : Fin (S.r + 1) → K) (j₀ : Fin S.G.n) :
    Ψ (pull S q ξ j₀) =
      aeval (fun l => aeval (Sum.elim (fun m => Ψ (C (ξ m))) fun m => Ψ (X m)) (S.G.law j₀ l)) q := by
  rw [pull, ← AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5]
  refine congrArg (fun w => aeval w q) (funext fun l => ?_)
  have := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (Ψ.restrictScalars S.k) (Sum.elim (fun m => C (ξ m)) X) (S.G.law j₀ l)
  rw [AlgHom.restrictScalars_apply] at this
  rw [← this]
  refine congrArg (fun w => aeval w (S.G.law j₀ l)) (funext fun s => ?_)
  cases s <;> rfl

private theorem aux_lem_19143 {P : S.G.AuxStruct13 K} {b : S.G.AuxStruct13 S.E} (hb : b ∈ S.aux_sym_9847 P) :
    P.AuxNs3351 S.E (P + S.const K b) := by
  have h0 : S.mvpolyAevalDef_87 (S.aux_sym_2671 P) P := (S.aux_iff_lem_537 P P).2 fun q e hq h => h
  have h1 := AuxNs4302.aux_lem_8037 S h0 b
  refine (S.aux_iff_lem_537 P _).1 fun q e hq h_step_17180 => h1 q e hq ?_
  rintro _ ⟨p, hp, rfl⟩
  exact h_step_17180 _ ((S.aux_iff_lem_1318 P b).1 hb p hp)

theorem of_alg_hom_lem_198 (P : S.G.AuxStruct13 K) (δ : S.G.AuxStruct13 L)
    (hδ : S.mvpolyAevalDef_87 (S.aux_sym_9847 P) δ) (i : K →ₐ[S.E] M) (j : L →ₐ[S.E] M) :
    P.AuxNs3351 S.E (S.G.map S.homogeneous (i.restrictScalars S.k) P +
      S.G.map S.homogeneous (j.restrictScalars S.k) δ) := by
  classical
  have aux_sym_5513 : S.mvpolyAevalDef_87 (S.aux_sym_9847 P) (-δ) := by
    intro q e hq h_step_17180
    have h := AuxNs855.aux_lem_31425 S hδ (-1) q e hq (by
      rintro _ ⟨p, hp, rfl⟩
      exact h_step_17180 _ (zsmul_mem hp _))
    simpa using h
  set ξ := P.1.rep
  set y := (-δ).1.rep
  have h_step_14342 : (S.G.map S.homogeneous (i.restrictScalars S.k) P).AuxNs346 fun l => i (ξ l) :=
    S.G.aux_lem_17408 S.homogeneous _ (AuxStruct13.aux_lem_21389 P)
  have h_step_47704 : (S.G.map S.homogeneous (j.restrictScalars S.k) (-δ)).AuxNs346 fun l => j (y l) :=
    S.G.aux_lem_17408 S.homogeneous _ (AuxStruct13.aux_lem_21389 (-δ))
  obtain ⟨j₀, l₀, hjl⟩ := S.G.complete M _ _ _ _ h_step_14342 h_step_47704
  have h_step_40667 : (S.G.map S.homogeneous (i.restrictScalars S.k) P -
      S.G.map S.homogeneous (j.restrictScalars S.k) (-δ)).AuxNs346 fun l =>
        aeval (Sum.elim (fun l => i (ξ l)) fun l => j (y l)) (S.G.law j₀ l) :=
    S.G.sound M _ _ _ _ h_step_14342 h_step_47704 j₀ l₀ hjl
  rw [map_neg, sub_neg_eq_add] at h_step_40667
  intro q e hq h_step_38416
  refine (AuxNs4302.aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 _) h_step_40667 hq).2 ?_
  set G := pull S q ξ j₀
  have h_step_21487 : ∀ p ∈ S.aux_sym_9847 P, ∀ t : S.E, t ≠ 0 →
      aeval (fun l => algebraMap S.E K ((t • p.1.rep) l)) G = 0 := by
    intro p hp t ht
    have hw : (S.const K p).AuxNs346 fun l => algebraMap S.E K ((t • p.1.rep) l) := by
      have := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) ((AuxStruct13.aux_lem_21389 p).smul ht)
      simp only [IsScalarTower.toAlgHom_apply] at this
      exact this
    have aux_sym_1515 := aeval_of_mvpoly_alg_hom_lem_7 S ((aeval fun l => algebraMap S.E K ((t • p.1.rep) l) :
      MvPolynomial (Fin (S.r + 1)) K →ₐ[K] K).restrictScalars S.E) q ξ j₀
    simp only [AlgHom.restrictScalars_apply, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at aux_sym_1515
    rw [aux_sym_1515]
    by_cases hz : ∃ l, aeval (Sum.elim ξ fun l => algebraMap S.E K ((t • p.1.rep) l)) (S.G.law j₀ l) ≠ 0
    · obtain ⟨l, hl⟩ := hz
      have hs := S.G.sound K P (S.const K p) _ _ (AuxStruct13.aux_lem_21389 P) hw j₀ l hl
      have aux_sym_2720 : P.AuxNs3351 S.E (P - S.const K p) := by
        have := aux_lem_19143 S (neg_mem hp)
        rwa [map_neg, ← sub_eq_add_neg] at this
      exact (AuxNs4302.aeval_iff_of_mvpoly_lem_7 S (AuxStruct13.aux_lem_21389 _) hs hq).1 (aux_sym_2720 q e hq h_step_38416)
    · push_neg at hz
      rw [show (fun l => aeval (Sum.elim ξ fun l => algebraMap S.E K ((t • p.1.rep) l)) (S.G.law j₀ l)) = 0 from
        funext hz]
      have h0 := AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq (0 : K) ξ
      rwa [zero_smul, h_step_38416, mul_zero] at h0
  have hcomp : ∀ β, aeval y (mvpolyLinearMapCoeffDef_4 ((Module.Basis.ofVectorSpace S.E K).coord β) G) = 0 := by
    intro β
    rw [← sum_homogeneousComponent (mvpolyLinearMapCoeffDef_4 _ G), map_sum]
    refine Finset.sum_eq_zero fun d _ => aux_sym_5513 _ d (homogeneousComponent_isHomogeneous d _) fun p hp => ?_
    refine AuxNs4302.aeval_eq_zero_of_mvpoly_lem _ _ (fun t ht => ?_) d
    rw [alg_hom_aeval_eq_of_mvpoly_lem_24, h_step_21487 p hp t ht, map_zero]
  have hfin := aeval_eq_zero_of_mvpoly_lem_43 i j G y hcomp
  have aux_sym_1515 := aeval_of_mvpoly_alg_hom_lem_7 S (((aeval fun l => j (y l)) : MvPolynomial (Fin (S.r + 1)) M →ₐ[M] M).restrictScalars S.E
    |>.comp (mapAlgHom i)) q ξ j₀
  simp only [AlgHom.comp_apply, mapAlgHom_apply, AlgHom.restrictScalars_apply, map_C, map_X, aeval_C, aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.coe_coe] at aux_sym_1515
  rw [← aux_sym_1515]
  exact hfin

end AuxNs3019.AuxNs3294.AuxNs4208
