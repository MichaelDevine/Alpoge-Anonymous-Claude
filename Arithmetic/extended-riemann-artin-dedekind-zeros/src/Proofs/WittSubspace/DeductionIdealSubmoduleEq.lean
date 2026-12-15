import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionIdealIdealExists

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem ideal_submodule_eq_of_coprime_lem (c : ZetaLSeriesNs6 K) (J : (Ideal (𝓞 K))⁰)
    (matrix_eq_zero_lem_168 : IsCoprime (J : Ideal (𝓞 K)) c.modulus) :
    infPlaceCardSumDef (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).toAddSubgroup
        (((c.modulus * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
          Submodule (𝓞 K) K).toAddSubgroup (IsIdealIdealExistsPred8 c J) 0 =
      (c.toFun J)⁻¹ * idealCardSumDef c := by
  classical
  set Λ : AddSubgroup K := (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
    Submodule (𝓞 K) K).toAddSubgroup with hΛ
  set M : AddSubgroup K := (((c.modulus * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
    Submodule (𝓞 K) K).toAddSubgroup with hM
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have has_deriv_norm_le_of_abs_lem : ∀ (I : Ideal (𝓞 K)) (x : K), x ∈ (((I : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K).toAddSubgroup) ↔ ∃ a ∈ I, algebraMap (𝓞 K) K a = x := by
    intro I x
    rw [Submodule.mem_toAddSubgroup, FractionalIdeal.mem_coe, FractionalIdeal.mem_coeIdeal]
  have hex : ∀ x : Λ, ∃ a ∈ (J : Ideal (𝓞 K)), algebraMap (𝓞 K) K a = x := fun x =>
    (has_deriv_norm_le_of_abs_lem _ _).1 x.2
  let pre : Λ → 𝓞 K := fun x => (hex x).choose
  have h_step_hyp_29388 : ∀ x : Λ, pre x ∈ (J : Ideal (𝓞 K)) := fun x => (hex x).choose_spec.1
  have h_step_hyp_42720 : ∀ x : Λ, algebraMap (𝓞 K) K (pre x) = x := fun x => (hex x).choose_spec.2
  have pre_eq : ∀ (x : Λ) (a : 𝓞 K), algebraMap (𝓞 K) K a = x → pre x = a := fun x a h =>
    hinj (by rw [h_step_hyp_42720, h])
  have h_step_hyp_27638 : ∀ x y : Λ, pre (x + y) = pre x + pre y := fun x y =>
    pre_eq _ _ (by rw [map_add, h_step_hyp_42720, h_step_hyp_42720]; rfl)
  let ψ : Λ →+ 𝓞 K ⧸ c.modulus :=
    AddMonoidHom.mk' (fun x => Ideal.Quotient.mk c.modulus (pre x))
      (fun x y => by simp only [h_step_hyp_27638, map_add])
  have hψ : ∀ x : Λ, ψ x = Ideal.Quotient.mk c.modulus (pre x) := fun _ => rfl
  have hinf : c.modulus ⊓ (J : Ideal (𝓞 K)) = c.modulus * J :=
    (Ideal.mul_eq_inf_of_isCoprime matrix_eq_zero_lem_168.symm).symm
  have det_exists_lem_30 : M.addSubgroupOf Λ = ψ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, hψ, Ideal.Quotient.eq_zero_iff_mem,
      has_deriv_norm_le_of_abs_lem]
    constructor
    · rintro ⟨a, ha, hax⟩
      rw [pre_eq x a hax]
      exact (Ideal.mul_le_inf.trans inf_le_left) ha
    · intro h
      refine ⟨pre x, ?_, h_step_hyp_42720 x⟩
      rw [← hinf]
      exact ⟨h, h_step_hyp_29388 x⟩
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : (1 : 𝓞 K) ∈ (J : Ideal (𝓞 K)) ⊔ c.modulus := by
      rw [(Ideal.isCoprime_iff_sup_eq).1 matrix_eq_zero_lem_168]; exact Submodule.mem_top
    obtain ⟨j, hj, m, hm, hjm⟩ := Submodule.mem_sup.1 h1
    have h_step_hyp_364 : z * j ∈ (J : Ideal (𝓞 K)) := Ideal.mul_mem_left _ z hj
    refine ⟨⟨algebraMap (𝓞 K) K (z * j), (has_deriv_norm_le_of_abs_lem _ _).2 ⟨z * j, h_step_hyp_364, rfl⟩⟩, ?_⟩
    rw [hψ, pre_eq _ (z * j) rfl, Ideal.Quotient.eq]
    have : z * j - z = -(z * m) := by
      have : z = z * j + z * m := by rw [← mul_add, hjm, mul_one]
      nth_rewrite 2 [this]; ring
    rw [this]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ z hm)
  let e : (Λ ⧸ M.addSubgroupOf Λ) ≃+ (𝓞 K ⧸ c.modulus) :=
    (QuotientAddGroup.quotientAddEquivOfEq det_exists_lem_30).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)
  have he : ∀ x : Λ, e (x : Λ ⧸ M.addSubgroupOf Λ) = ψ x := fun _ => rfl
  have hcard : Nat.card (Λ ⧸ M.addSubgroupOf Λ) = Nat.card (𝓞 K ⧸ c.modulus) :=
    Nat.card_congr e.toEquiv
  have matrix_linear_exists_lem_288 : ∀ r : Λ ⧸ M.addSubgroupOf Λ,
      IsIdealIdealExistsPred8 c J ((Quotient.out r : Λ) : K) *
          exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((Quotient.out r : Λ) * 0) : ℚ) : ℂ)) =
        (fun y : 𝓞 K ⧸ c.modulus => (c.toFun J)⁻¹ * wittSubspaceDef_628 c (Quotient.out y)) (e.toEquiv r) := by
    intro r
    simp only [mul_zero, map_zero, Rat.cast_zero, Complex.exp_zero, mul_one]
    have hr : e r = Ideal.Quotient.mk c.modulus (pre (Quotient.out r)) := by
      rw [← hψ, ← he, QuotientAddGroup.out_eq']
    have hx : ((Quotient.out r : Λ) : K) = ((pre (Quotient.out r) : 𝓞 K) : K) :=
      (h_step_hyp_42720 _).symm
    rw [hx, witt_subspace_eq_of_ideal_lem_20, div_eq_inv_mul]
    congr 1
    apply witt_subspace_eq_lem_2964
    rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
    exact hr.symm
  unfold infPlaceCardSumDef idealCardSumDef
  rw [finsum_congr matrix_linear_exists_lem_288, finsum_comp_equiv e.toEquiv (f := fun y : 𝓞 K ⧸ c.modulus =>
      (c.toFun J)⁻¹ * wittSubspaceDef_628 c (Quotient.out y)), ← mul_finsum, hcard]
  ring

end ZetaLSeriesNs44

end Deduction
