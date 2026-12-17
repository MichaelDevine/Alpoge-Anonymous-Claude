module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.Measure.MeasureDerivationMvpolyEq2
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.MvPolynomial.Localization

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 aux_sym_5167.AuxStruct51 aux_sym_5167.aux_sym_6953 Fintype TensorProduct
open scoped Nat

variable {g M : ℕ}

section Transport

variable {C R R' N N' : Type*} [LinearOrder C] [CommRing R] [CommRing R'] [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R' N'] (e : N ≃+ N') {y : C → Module.End R N} {y' : C → Module.End R' N'}

private lemma aux_eq_lem_9155 {f : Module.End R N} {f' : Module.End R' N'}
    (h : ∀ z, e (f z) = f' (e z)) (n : ℕ) (z : N) : e ((f ^ n) z) = (f' ^ n) (e z) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ', Module.End.mul_apply]

private lemma eq_of_finset_lem_439 (h : ∀ c z, e (y c z) = y' c (e z)) (I : Finset C) (z : N) :
    e (AuxNs41.finsetProdDef_20 y I z) = AuxNs41.finsetProdDef_20 y' I (e z) := by
  have key : ∀ l : List C, e ((l.map y).prod z) = (l.map y').prod (e z) := by
    intro l
    induction l generalizing z with
    | nil => simp
    | cons c l ih => simp [Module.End.mul_apply, h, ih]
  exact key _

private lemma eq_of_finset_lem_95 (h : ∀ c z, e (y c z) = y' c (e z)) (n : ℕ) (b : Finset C → N)
    (J : Finset C) : e (AuxNs41.aux_sym_6721 y n b J) = AuxNs41.aux_sym_6721 y' n (fun I => e (b I)) J := by
  simp [AuxNs41.aux_sym_6721, aux_eq_lem_9155 e (h _)]

private theorem of_submodule_lem_30 {ℳ : ℕ → Submodule R N} {ℳ' : ℕ → Submodule R' N'}
    (hy : ∀ c z, e (y c z) = y' c (e z)) (h_step_19639 : ∀ d z, z ∈ ℳ d ↔ e z ∈ ℳ' d) {q m : ℕ}
    (h : AuxNs41.AuxNs5088 y' ℳ' q m) : AuxNs41.AuxNs5088 y ℳ q m := by
  intro n c hc hcyc
  obtain ⟨n', b, hb, hcb⟩ := h n (fun I => e (c I)) (fun I hI => (h_step_19639 _ _).1 (hc I hI)) fun J aux_sym_5952 => by
    obtain ⟨k, hk⟩ := hcyc J aux_sym_5952
    refine ⟨k, ?_⟩
    have := congrArg e hk
    rwa [aux_eq_lem_9155 e (eq_of_finset_lem_439 e hy J), eq_of_finset_lem_95 e hy, map_zero] at this
  refine ⟨n', fun I => e.symm (b I), fun I hI => (h_step_19639 _ _).2 (by simpa using hb I hI), fun I hI => ?_⟩
  apply e.injective
  rw [aux_eq_lem_9155 e (eq_of_finset_lem_439 e hy I), eq_of_finset_lem_95 e hy, hcb I hI]
  simp

end Transport

section BaseChange

universe u

variable {ι B B' ν : Type u} [CommRing B] [CommRing B'] [Algebra B B'] [DecidableEq ν]
  (𝔞 : Ideal (MvPolynomial ι B))

private def mvpolyIdealRingHomDef_42 :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] B' ≃+*
      MvPolynomial ι B' ⧸ 𝔞.map (MvPolynomial.map (algebraMap B B')) :=
  (Algebra.TensorProduct.quotientTensorEquiv (R := B) B B' _ 𝔞).toRingEquiv.trans <|
    Ideal.quotientEquiv _ _
      ((Algebra.TensorProduct.comm B _ B').toRingEquiv.trans
        (algebraTensorAlgEquiv B B').toRingEquiv) <| by
      rw [Ideal.map_map]
      congr 1
      ext p <;> simp

private lemma mvpoly_ideal_lem_12 (p : MvPolynomial ι B) (b : B') :
    mvpolyIdealRingHomDef_42 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ b) =
      Ideal.Quotient.mk _ (b • MvPolynomial.map (algebraMap B B') p) := by
  simp [mvpolyIdealRingHomDef_42]

private def mvpolyAlgHomFinsuppDef :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] (ν →₀ B') ≃+
      (ν →₀ MvPolynomial ι B' ⧸ 𝔞.map (MvPolynomial.map (algebraMap B B'))) :=
  (finsuppRight B B (MvPolynomial ι B ⧸ 𝔞) B' ν).toAddEquiv.trans
    (Finsupp.mapRange.addEquiv (mvpolyIdealRingHomDef_42 𝔞).toAddEquiv)

private lemma mvpoly_ideal_lem_15 (p : MvPolynomial ι B) (f : ν →₀ B') (i : ν) :
    mvpolyAlgHomFinsuppDef 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ f) i =
      Ideal.Quotient.mk _ (f i • MvPolynomial.map (algebraMap B B') p) := by
  simp [mvpolyAlgHomFinsuppDef, mvpoly_ideal_lem_12]

private lemma ideal_lem_14 (c : ι) (z) (i : ν) :
    mvpolyAlgHomFinsuppDef 𝔞 (AuxNs41.mvpolyLinearMapIdealDef 𝔞 (ν →₀ B') c z) i =
      Ideal.Quotient.mk _ (X c) * mvpolyAlgHomFinsuppDef 𝔞 z i := by
  induction z using TensorProduct.inductionOn with
  | tmul u f =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    simp only [AuxNs41.mvpolyLinearMapIdealDef, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← map_mul,
      mvpoly_ideal_lem_15]
    rw [map_mul, map_X, mul_smul_comm]
  | add z w hz hw => simp_all [mul_add]

private lemma mvpoly_linear_map_iff_lem_2 (d : ℕ) (z) :
    z ∈ AuxNs41.mvpolySubmoduleLinearMapDef 𝔞 (ν →₀ B') d ↔ ∀ i, mvpolyAlgHomFinsuppDef 𝔞 z i ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ B' (𝔞.map (MvPolynomial.map (algebraMap B B')))).toLinearMap ∘ₗ
        (homogeneousSubmodule ι B' d).subtype) := by
  constructor
  · rintro ⟨t, rfl⟩ i
    induction t using TensorProduct.inductionOn with
    | tmul s f =>
      have hs := ((mem_homogeneousSubmodule _ _).1 s.2).map (algebraMap B B')
      refine ⟨⟨f i • MvPolynomial.map (algebraMap B B') s,
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 hs)⟩, ?_⟩
      simp [mvpoly_ideal_lem_15]
    | add t t' ht ht' => simpa using add_mem ht ht'
  · intro h
    have hmono : ∀ i (μ : ι →₀ ℕ) (b : B'), μ.degree = d →
        (mvpolyAlgHomFinsuppDef 𝔞).symm (Finsupp.single i
          (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (monomial μ b))) ∈
          AuxNs41.mvpolySubmoduleLinearMapDef 𝔞 (ν →₀ B') d := by
      intro i μ b hμ
      have : (mvpolyAlgHomFinsuppDef 𝔞).symm (Finsupp.single i
          (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (monomial μ b))) =
          Ideal.Quotient.mk 𝔞 (monomial μ 1) ⊗ₜ Finsupp.single i b := by
        rw [AddEquiv.symm_apply_eq]
        ext j
        by_cases hj : i = j <;>
          simp [mvpoly_ideal_lem_15, hj, smul_monomial]
      rw [this]
      exact ⟨⟨monomial μ 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ hμ)⟩ ⊗ₜ
        Finsupp.single i b, by simp⟩
    rw [← (mvpolyAlgHomFinsuppDef 𝔞).symm_apply_apply z, ← (mvpolyAlgHomFinsuppDef 𝔞 z).sum_single,
      Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨⟨s, hs⟩, aux_sym_7598⟩ := h i
    rw [← aux_sym_7598, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_mk,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, s.as_sum, map_sum,
      Finsupp.single_finsetSum, map_sum]
    refine Submodule.sum_mem _ fun μ hμ => hmono i μ _ ?_
    rw [Finsupp.degree_eq_weight_one]
    exact (mem_homogeneousSubmodule _ _).1 hs (mem_support_iff.mp hμ)

omit [Algebra B B'] [DecidableEq ν] in
private lemma linear_map_ideal_iff_of_mvpoly_lem {J J' : Ideal (MvPolynomial ι B')} (h : J = J') (d : ℕ)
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
  (y : ι → K) [CommRing B'] [Algebra (auxDef_3188 B K) B']

private lemma aux_lem_30669 :
    letI : Algebra B B' := ((algebraMap (auxDef_3188 B K) B').comp
      (algebraMap B (auxDef_3188 B K))).toAlgebra
    (RingHom.ker (aeval (R := auxDef_3188 B K) y)).map
        (MvPolynomial.map (algebraMap (auxDef_3188 B K) B')) =
      (RingHom.ker (aeval (R := B) y)).map (MvPolynomial.map (algebraMap B B')) := by
  let _ : Algebra B B' := ((algebraMap (auxDef_3188 B K) B').comp
    (algebraMap B (auxDef_3188 B K))).toAlgebra
  have aux_sym_5060 : ∀ p : MvPolynomial ι B, MvPolynomial.map (algebraMap B B') p =
      MvPolynomial.map (algebraMap (auxDef_3188 B K) B')
        (MvPolynomial.map (algebraMap B (auxDef_3188 B K)) p) := fun p => by
    rw [MvPolynomial.map_map]
    rfl
  have h_step_47145 : ∀ p : MvPolynomial ι B,
      aeval y (MvPolynomial.map (algebraMap B (auxDef_3188 B K)) p) = aeval y p :=
    fun p => aeval_map_algebraMap _ _ _
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap]
    obtain ⟨⟨p₀, ⟨_, n, hn, rfl⟩⟩, hp₀⟩ := IsLocalization.surj
      ((Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)).map (C (σ := ι))) p
    simp only [algebraMap_def, map_C] at hp₀
    have hu : IsUnit (algebraMap (auxDef_3188 B K) B' (algebraMap B (auxDef_3188 B K) n)) :=
      (IsLocalization.map_units (auxDef_3188 B K) ⟨n, hn⟩).map _
    have h_step_45216 : p₀ ∈ RingHom.ker (aeval (R := B) y) := by
      rw [RingHom.mem_ker, ← h_step_47145, ← hp₀, map_mul, (RingHom.mem_ker).1 hp, zero_mul]
    have := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap B B')) h_step_45216
    rw [aux_sym_5060, ← hp₀, map_mul, map_C] at this
    exact (Ideal.mul_unit_mem_iff_mem _ (hu.map C)).1 this
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, aux_sym_5060]
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker, h_step_47145]
    exact hp

end Relations

theorem ring_hom_aeval_lem_2 {B K ι : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    [FaithfulSMul B K] [LinearOrder ι] (y : ι → K) {q m : ℕ}
    (h : ∀ (B' : Type) [CommRing B'] [Algebra B B'], AuxNs41.AuxNs5088
      (AuxNs41.mvpolyLinearMapIdealDef (RingHom.ker (aeval (R := B) y)) (Unit →₀ B'))
      (AuxNs41.mvpolySubmoduleLinearMapDef (RingHom.ker (aeval (R := B) y)) (Unit →₀ B')) q m)
    (B' : Type) [CommRing B'] [Algebra (auxDef_3188 B K) B'] : AuxNs41.AuxNs5088
      (AuxNs41.mvpolyLinearMapIdealDef (RingHom.ker (aeval (R := auxDef_3188 B K) y)) (Unit →₀ B'))
      (AuxNs41.mvpolySubmoduleLinearMapDef (RingHom.ker (aeval (R := auxDef_3188 B K) y)) (Unit →₀ B')) q m := by
  let _ : Algebra B B' := ((algebraMap (auxDef_3188 B K) B').comp
    (algebraMap B (auxDef_3188 B K))).toAlgebra
  have hI := aux_lem_30669 (B := B) (K := K) (B' := B') y
  let e := (mvpolyAlgHomFinsuppDef (ν := Unit) (B' := B') (RingHom.ker (aeval (R := auxDef_3188 B K) y))).trans
    ((Finsupp.mapRange.addEquiv (Ideal.quotEquivOfEq hI).toAddEquiv).trans
      (mvpolyAlgHomFinsuppDef (ν := Unit) (B' := B') (RingHom.ker (aeval (R := B) y))).symm)
  have he : ∀ z i, mvpolyAlgHomFinsuppDef (RingHom.ker (aeval (R := B) y)) (e z) i =
      Ideal.quotEquivOfEq hI (mvpolyAlgHomFinsuppDef (RingHom.ker (aeval (R := auxDef_3188 B K) y)) z i) :=
    fun z i => by simp [e]
  refine of_submodule_lem_30 e (fun c z => ?_) (fun d z => ?_) (h B')
  · apply (mvpolyAlgHomFinsuppDef (ν := Unit) (B' := B') (RingHom.ker (aeval (R := B) y))).injective
    refine Finsupp.ext fun i => ?_
    rw [ideal_lem_14, he, he, ideal_lem_14, map_mul,
      Ideal.quotEquivOfEq_mk]
  · rw [mvpoly_linear_map_iff_lem_2, mvpoly_linear_map_iff_lem_2]
    simp only [he, linear_map_ideal_iff_of_mvpoly_lem]

end aux_sym_5167.aux_sym_6953.AuxNs5683
