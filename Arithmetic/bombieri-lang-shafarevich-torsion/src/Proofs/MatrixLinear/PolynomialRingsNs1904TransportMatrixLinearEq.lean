module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.PolynomialRings.AbelianHeightsSumMemMvpoly
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.MvPolynomial.Localization

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Arithmetic2.PolynomialRingsNs260 Arithmetic2.AbelianHeights Fintype TensorProduct
open scoped Nat

variable {g M : ℕ}

section Transport

variable {C R R' N N' : Type*} [LinearOrder C] [CommRing R] [CommRing R'] [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R' N'] (e : N ≃+ N') {y : C → Module.End R N} {y' : C → Module.End R' N'}

private lemma matrix_linear_eq_lem_7824 {f : Module.End R N} {f' : Module.End R' N'}
    (h : ∀ z, e (f z) = f' (e z)) (n : ℕ) (z : N) : e ((f ^ n) z) = (f' ^ n) (e z) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ', Module.End.mul_apply]

private lemma matrix_linear_eq_lem_13902 (h : ∀ c z, e (y c z) = y' c (e z)) (I : Finset C) (z : N) :
    e (MatrixLinearNs8.IsSubmoduleLePred14 y I z) = MatrixLinearNs8.IsSubmoduleLePred14 y' I (e z) := by
  have key : ∀ l : List C, e ((l.map y).prod z) = (l.map y').prod (e z) := by
    intro l
    induction l generalizing z with
    | nil => simp
    | cons c l ih => simp [Module.End.mul_apply, h, ih]
  exact key _

private lemma matrix_linear_eq_lem_2864 (h : ∀ c z, e (y c z) = y' c (e z)) (n : ℕ) (b : Finset C → N)
    (J : Finset C) : e (MatrixLinearNs8.IsCardSumLtPred2 y n b J) = MatrixLinearNs8.IsCardSumLtPred2 y' n (fun I => e (b I)) J := by
  simp [MatrixLinearNs8.IsCardSumLtPred2, matrix_linear_eq_lem_7824 e (h _)]

private theorem matrix_linear_prop_of_submodule_lem_76 {ℳ : ℕ → Submodule R N} {ℳ' : ℕ → Submodule R' N'}
    (hy : ∀ c z, e (y c z) = y' c (e z)) (h_iff_hyp_40 : ∀ d z, z ∈ ℳ d ↔ e z ∈ ℳ' d) {q m : ℕ}
    (h : MatrixLinearNs8.WittSubspaceVanishingNs2 y' ℳ' q m) : MatrixLinearNs8.WittSubspaceVanishingNs2 y ℳ q m := by
  intro n c hc hcyc
  obtain ⟨n', b, hb, hcb⟩ := h n (fun I => e (c I)) (fun I hI => (h_iff_hyp_40 _ _).1 (hc I hI)) fun J matrix_eq_zero_lem_168 => by
    obtain ⟨k, hk⟩ := hcyc J matrix_eq_zero_lem_168
    refine ⟨k, ?_⟩
    have := congrArg e hk
    rwa [matrix_linear_eq_lem_7824 e (matrix_linear_eq_lem_13902 e hy J), matrix_linear_eq_lem_2864 e hy, map_zero] at this
  refine ⟨n', fun I => e.symm (b I), fun I hI => (h_iff_hyp_40 _ _).2 (by simpa using hb I hI), fun I hI => ?_⟩
  apply e.injective
  rw [matrix_linear_eq_lem_7824 e (matrix_linear_eq_lem_13902 e hy I), matrix_linear_eq_lem_2864 e hy, hcb I hI]
  simp

end Transport

section BaseChange

universe u

variable {ι B B' ν : Type u} [CommRing B] [CommRing B'] [Algebra B B'] [DecidableEq ν]
  (𝔞 : Ideal (MvPolynomial ι B))

private def mvpolyPolyDef_1438 :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] B' ≃+*
      MvPolynomial ι B' ⧸ 𝔞.map (MvPolynomial.map (algebraMap B B')) :=
  (Algebra.TensorProduct.quotientTensorEquiv (R := B) B B' _ 𝔞).toRingEquiv.trans <|
    Ideal.quotientEquiv _ _
      ((Algebra.TensorProduct.comm B _ B').toRingEquiv.trans
        (algebraTensorAlgEquiv B B').toRingEquiv) <| by
      rw [Ideal.map_map]
      congr 1
      ext p <;> simp

private lemma mvpoly_poly_ideal_eq_lem_84 (p : MvPolynomial ι B) (b : B') :
    mvpolyPolyDef_1438 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ b) =
      Ideal.Quotient.mk _ (b • MvPolynomial.map (algebraMap B B') p) := by
  simp [mvpolyPolyDef_1438]

private def mvpolyPolyDef_658 :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] (ν →₀ B') ≃+
      (ν →₀ MvPolynomial ι B' ⧸ 𝔞.map (MvPolynomial.map (algebraMap B B'))) :=
  (finsuppRight B B (MvPolynomial ι B ⧸ 𝔞) B' ν).toAddEquiv.trans
    (Finsupp.mapRange.addEquiv (mvpolyPolyDef_1438 𝔞).toAddEquiv)

private lemma mvpoly_poly_ideal_eq_lem_94 (p : MvPolynomial ι B) (f : ν →₀ B') (i : ν) :
    mvpolyPolyDef_658 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ f) i =
      Ideal.Quotient.mk _ (f i • MvPolynomial.map (algebraMap B B') p) := by
  simp [mvpolyPolyDef_658, mvpoly_poly_ideal_eq_lem_84]

private lemma ideal_eq_lem_206 (c : ι) (z) (i : ν) :
    mvpolyPolyDef_658 𝔞 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 𝔞 (ν →₀ B') c z) i =
      Ideal.Quotient.mk _ (X c) * mvpolyPolyDef_658 𝔞 z i := by
  induction z using TensorProduct.inductionOn with
  | tmul u f =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    simp only [MatrixLinearNs8.mvpolyPolyMvpolyDef_116, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← map_mul,
      mvpoly_poly_ideal_eq_lem_94]
    rw [map_mul, map_X, mul_smul_comm]
  | add z w hz hw => simp_all [mul_add]

private lemma mvpoly_poly_ideal_iff_lem_16 (d : ℕ) (z) :
    z ∈ MatrixLinearNs8.mvpolyPolySubmoduleDef_4 𝔞 (ν →₀ B') d ↔ ∀ i, mvpolyPolyDef_658 𝔞 z i ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ B' (𝔞.map (MvPolynomial.map (algebraMap B B')))).toLinearMap ∘ₗ
        (homogeneousSubmodule ι B' d).subtype) := by
  constructor
  · rintro ⟨t, rfl⟩ i
    induction t using TensorProduct.inductionOn with
    | tmul s f =>
      have hs := ((mem_homogeneousSubmodule _ _).1 s.2).map (algebraMap B B')
      refine ⟨⟨f i • MvPolynomial.map (algebraMap B B') s,
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 hs)⟩, ?_⟩
      simp [mvpoly_poly_ideal_eq_lem_94]
    | add t t' ht ht' => simpa using add_mem ht ht'
  · intro h
    have hmono : ∀ i (μ : ι →₀ ℕ) (b : B'), μ.degree = d →
        (mvpolyPolyDef_658 𝔞).symm (Finsupp.single i
          (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (monomial μ b))) ∈
          MatrixLinearNs8.mvpolyPolySubmoduleDef_4 𝔞 (ν →₀ B') d := by
      intro i μ b hμ
      have : (mvpolyPolyDef_658 𝔞).symm (Finsupp.single i
          (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (monomial μ b))) =
          Ideal.Quotient.mk 𝔞 (monomial μ 1) ⊗ₜ Finsupp.single i b := by
        rw [AddEquiv.symm_apply_eq]
        ext j
        by_cases hj : i = j <;>
          simp [mvpoly_poly_ideal_eq_lem_94, hj, smul_monomial]
      rw [this]
      exact ⟨⟨monomial μ 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ hμ)⟩ ⊗ₜ
        Finsupp.single i b, by simp⟩
    rw [← (mvpolyPolyDef_658 𝔞).symm_apply_apply z, ← (mvpolyPolyDef_658 𝔞 z).sum_single,
      Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨⟨s, hs⟩, artin_galois_eq_lem_7136⟩ := h i
    rw [← artin_galois_eq_lem_7136, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_mk,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, s.as_sum, map_sum,
      Finsupp.single_finsetSum, map_sum]
    refine Submodule.sum_mem _ fun μ hμ => hmono i μ _ ?_
    rw [Finsupp.degree_eq_weight_one]
    exact (mem_homogeneousSubmodule _ _).1 hs (mem_support_iff.mp hμ)

omit [Algebra B B'] [DecidableEq ν] in
private lemma ideal_submodule_iff_of_mvpoly_poly_lem {J J' : Ideal (MvPolynomial ι B')} (h : J = J') (d : ℕ)
    (w : MvPolynomial ι B' ⧸ J) :
    Ideal.quotEquivOfEq h w ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ B' J').toLinearMap ∘ₗ (homogeneousSubmodule ι B' d).subtype) ↔
    w ∈ LinearMap.range ((Ideal.Quotient.mkₐ B' J).toLinearMap ∘ₗ (homogeneousSubmodule ι B' d).subtype) := by
  subst h
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
  rfl

end BaseChange

section Relations

attribute [local instance] algebraMvPolynomial

variable {B K ι B' : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K] [FaithfulSMul B K]
  (y : ι → K) [CommRing B'] [Algebra (coreArithmeticDef_690 B K) B']

private lemma matrix_linear_prop_lem_2372 :
    letI : Algebra B B' := ((algebraMap (coreArithmeticDef_690 B K) B').comp
      (algebraMap B (coreArithmeticDef_690 B K))).toAlgebra
    (RingHom.ker (aeval (R := coreArithmeticDef_690 B K) y)).map
        (MvPolynomial.map (algebraMap (coreArithmeticDef_690 B K) B')) =
      (RingHom.ker (aeval (R := B) y)).map (MvPolynomial.map (algebraMap B B')) := by
  let _ : Algebra B B' := ((algebraMap (coreArithmeticDef_690 B K) B').comp
    (algebraMap B (coreArithmeticDef_690 B K))).toAlgebra
  have mvpoly_poly_coeff_eq_lem_106 : ∀ p : MvPolynomial ι B, MvPolynomial.map (algebraMap B B') p =
      MvPolynomial.map (algebraMap (coreArithmeticDef_690 B K) B')
        (MvPolynomial.map (algebraMap B (coreArithmeticDef_690 B K)) p) := fun p => by
    rw [MvPolynomial.map_map]
    rfl
  have h_poly_hyp_84 : ∀ p : MvPolynomial ι B,
      aeval y (MvPolynomial.map (algebraMap B (coreArithmeticDef_690 B K)) p) = aeval y p :=
    fun p => aeval_map_algebraMap _ _ _
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap]
    obtain ⟨⟨p₀, ⟨_, n, hn, rfl⟩⟩, hp₀⟩ := IsLocalization.surj
      ((Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)).map (C (σ := ι))) p
    simp only [algebraMap_def, map_C] at hp₀
    have hu : IsUnit (algebraMap (coreArithmeticDef_690 B K) B' (algebraMap B (coreArithmeticDef_690 B K) n)) :=
      (IsLocalization.map_units (coreArithmeticDef_690 B K) ⟨n, hn⟩).map _
    have h_mem_hyp_3494 : p₀ ∈ RingHom.ker (aeval (R := B) y) := by
      rw [RingHom.mem_ker, ← h_poly_hyp_84, ← hp₀, map_mul, (RingHom.mem_ker).1 hp, zero_mul]
    have := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap B B')) h_mem_hyp_3494
    rw [mvpoly_poly_coeff_eq_lem_106, ← hp₀, map_mul, map_C] at this
    exact (Ideal.mul_unit_mem_iff_mem _ (hu.map C)).1 this
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, mvpoly_poly_coeff_eq_lem_106]
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker, h_poly_hyp_84]
    exact hp

end Relations

theorem matrix_linear_prop_lem_1650 {B K ι : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    [FaithfulSMul B K] [LinearOrder ι] (y : ι → K) {q m : ℕ}
    (h : ∀ (B' : Type) [CommRing B'] [Algebra B B'], MatrixLinearNs8.WittSubspaceVanishingNs2
      (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B'))
      (MatrixLinearNs8.mvpolyPolySubmoduleDef_4 (RingHom.ker (aeval (R := B) y)) (Unit →₀ B')) q m)
    (B' : Type) [CommRing B'] [Algebra (coreArithmeticDef_690 B K) B'] : MatrixLinearNs8.WittSubspaceVanishingNs2
      (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 (RingHom.ker (aeval (R := coreArithmeticDef_690 B K) y)) (Unit →₀ B'))
      (MatrixLinearNs8.mvpolyPolySubmoduleDef_4 (RingHom.ker (aeval (R := coreArithmeticDef_690 B K) y)) (Unit →₀ B')) q m := by
  let _ : Algebra B B' := ((algebraMap (coreArithmeticDef_690 B K) B').comp
    (algebraMap B (coreArithmeticDef_690 B K))).toAlgebra
  have hI := matrix_linear_prop_lem_2372 (B := B) (K := K) (B' := B') y
  let e := (mvpolyPolyDef_658 (ν := Unit) (B' := B') (RingHom.ker (aeval (R := coreArithmeticDef_690 B K) y))).trans
    ((Finsupp.mapRange.addEquiv (Ideal.quotEquivOfEq hI).toAddEquiv).trans
      (mvpolyPolyDef_658 (ν := Unit) (B' := B') (RingHom.ker (aeval (R := B) y))).symm)
  have he : ∀ z i, mvpolyPolyDef_658 (RingHom.ker (aeval (R := B) y)) (e z) i =
      Ideal.quotEquivOfEq hI (mvpolyPolyDef_658 (RingHom.ker (aeval (R := coreArithmeticDef_690 B K) y)) z i) :=
    fun z i => by simp [e]
  refine matrix_linear_prop_of_submodule_lem_76 e (fun c z => ?_) (fun d z => ?_) (h B')
  · apply (mvpolyPolyDef_658 (ν := Unit) (B' := B') (RingHom.ker (aeval (R := B) y))).injective
    refine Finsupp.ext fun i => ?_
    rw [ideal_eq_lem_206, he, he, ideal_eq_lem_206, map_mul,
      Ideal.quotEquivOfEq_mk]
  · rw [mvpoly_poly_ideal_iff_lem_16, mvpoly_poly_ideal_iff_lem_16]
    simp only [he, ideal_submodule_iff_of_mvpoly_poly_lem]

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
