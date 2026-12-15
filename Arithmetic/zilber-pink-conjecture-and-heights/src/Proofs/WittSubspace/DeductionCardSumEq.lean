import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem card_sum_eq_lem_50 {Y T : Type*} [Finite T] [Nonempty T] (g : Y → ℂ) :
    ∑' q : Y × T, g q.1 = (Nat.card T : ℂ) * ∑' y, g y := by
  classical
  have := Fintype.ofFinite T
  by_cases hg : Summable g
  · have h : HasSum (fun q : Y × T => g q.1) (∑ _t : T, ∑' y, g y) := by
      have e : (fun q : Y × T => g q.1) = fun q => ∑ t : T, (if q.2 = t then g q.1 else 0) := by
        funext q
        simp
      rw [e]
      refine hasSum_sum fun t _ => ?_
      have hinj : Function.Injective (fun y : Y => (y, t)) := fun a b h => (Prod.mk.inj h).1
      rw [← hinj.hasSum_iff]
      · have e2 : ((fun q : Y × T => if q.2 = t then g q.1 else 0) ∘ fun y => (y, t)) = g := by
          funext y
          simp
        rw [e2]
        exact hg.hasSum
      · rintro ⟨y, t'⟩ hq
        have ht : t' ≠ t := by
          rintro rfl
          exact hq ⟨y, rfl⟩
        simp [ht]
    rw [h.tsum_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  · obtain ⟨t⟩ := ‹Nonempty T›
    have hn : ¬ Summable (fun q : Y × T => g q.1) := by
      intro h
      exact hg (h.comp_injective (i := fun y : Y => (y, t)) (fun a b h => (Prod.mk.inj h).1))
    rw [tsum_eq_zero_of_not_summable hn, tsum_eq_zero_of_not_summable hg, mul_zero]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private noncomputable def idealIdealDef_54 (J : (Ideal (𝓞 K))⁰)
    (z : {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ (J : Ideal (𝓞 K))}) :
    {x : K // x ∈ (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K) ∧
      mixedEmbedding K x ∈ fundamentalCone K} :=
  ⟨((preimageOfMemIntegerSet z.1 : 𝓞 K) : K),
    (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).2 ⟨_, z.2, rfl⟩, by
      rw [mixedEmbedding_preimageOfMemIntegerSet]
      exact z.1.2.1⟩

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private theorem bij_prop_of_ideal_lem (J : (Ideal (𝓞 K))⁰) :
    Function.Bijective (idealIdealDef_54 (K := K) J) := by
  constructor
  · intro z₁ z₂ h
    have h₀ := congrArg (mixedEmbedding K) (congrArg Subtype.val h)
    have h' : (z₁.1 : mixedSpace K) = z₂.1 := by
      simpa only [idealIdealDef_54, mixedEmbedding_preimageOfMemIntegerSet] using h₀
    exact Subtype.ext (Subtype.ext h')
  · rintro ⟨x, hxJ, hxC⟩
    obtain ⟨x', h_step_hyp_11446, hx'⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).1 hxJ
    subst hx'
    have ha : mixedEmbedding K ((x' : 𝓞 K) : K) ∈ integerSet K :=
      mem_integerSet.2 ⟨hxC, x', rfl⟩
    have hp : preimageOfMemIntegerSet ⟨_, ha⟩ = x' := preimageOfMemIntegerSet_mixedEmbedding ha
    refine ⟨⟨⟨_, ha⟩, by rw [hp]; exact h_step_hyp_11446⟩, ?_⟩
    apply Subtype.ext
    simp only [idealIdealDef_54, hp]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private noncomputable def idealIdealDef_42 (J : (Ideal (𝓞 K))⁰) :
    {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ (J : Ideal (𝓞 K))} ≃
      {P : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal} ×
        Units.torsion K :=
  (Equiv.subtypeEquiv (integerSetEquiv K)
      (q := fun q => (J : Ideal (𝓞 K)) ∣ ((q.1.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)))
      fun a => by rw [integerSetEquiv_apply_fst, Ideal.dvd_span_singleton]).trans
    ((Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun P : {I : (Ideal (𝓞 K))⁰ // Submodule.IsPrincipal I.val} =>
        (J : Ideal (𝓞 K)) ∣ ((P.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)))).trans
      (Equiv.prodCongrLeft fun _ =>
        (Equiv.subtypeSubtypeEquivSubtypeInter
          (fun I : (Ideal (𝓞 K))⁰ => Submodule.IsPrincipal (I : Ideal (𝓞 K)))
          (fun I => (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)))).trans
        (Equiv.subtypeEquivRight fun _ => and_comm)))

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private theorem ideal_eq_lem_188 (J : (Ideal (𝓞 K))⁰)
    (z : {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ (J : Ideal (𝓞 K))}) :
    (((idealIdealDef_42 J z).1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) =
      Ideal.span {(preimageOfMemIntegerSet z.1 : 𝓞 K)} := rfl

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private theorem ideal_norm_ideal_abs_eq_lem (a : integerSet K) :
    |((Algebra.norm ℚ ((preimageOfMemIntegerSet a : 𝓞 K) : K) : ℚ) : ℝ)| =
      ((Ideal.absNorm (Ideal.span {(preimageOfMemIntegerSet a : 𝓞 K)}) : ℕ) : ℝ) := by
  rw [Ideal.absNorm_span_singleton, ← Rat.cast_abs, ← mixedEmbedding.norm_eq_norm,
    mixedEmbedding_preimageOfMemIntegerSet, ← intNorm_coe]
  rfl

theorem ideal_norm_ideal_dvd_of_sum_lem (J : (Ideal (𝓞 K))⁰) (W : K → ℂ) (f : Ideal (𝓞 K) → ℂ)
    (hf : ∀ a : 𝓞 K, a ≠ 0 → W (a : K) = f (Ideal.span {a})) (s : ℂ) :
    absSumDef_20 (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K) W s =
      ((Units.torsionOrder K : ℕ) : ℂ) *
        ∑' P : {P : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
          f P * ((Ideal.absNorm (P : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) := by
  unfold absSumDef_20
  rw [← Equiv.tsum_eq (Equiv.ofBijective _ (bij_prop_of_ideal_lem J))]
  rw [← Equiv.tsum_eq (idealIdealDef_42 J).symm]
  rw [Units.torsionOrder, ← card_sum_eq_lem_50]
  refine tsum_congr fun q => ?_
  set z := (idealIdealDef_42 J).symm q with hz
  have hq : q = idealIdealDef_42 J z := by rw [hz, Equiv.apply_symm_apply]
  rw [hq, ideal_eq_lem_188]
  simp only [Equiv.ofBijective_apply, idealIdealDef_54]
  rw [hf _ (nonZeroDivisors.coe_ne_zero _), ideal_norm_ideal_abs_eq_lem, Complex.ofReal_natCast]

end ZetaLSeriesNs44

end Deduction
