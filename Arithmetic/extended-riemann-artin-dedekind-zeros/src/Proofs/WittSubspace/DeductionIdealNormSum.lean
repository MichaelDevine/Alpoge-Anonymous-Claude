import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionIdealNormIdealPart2
import Proofs.WittSubspace.DeductionIdealCoprimeEq
import Proofs.WittSubspace.DeductionSumEqZero
import Proofs.WittSubspace.DeductionIdealSubmoduleEq
import Proofs.WittSubspace.DeductionWittSubspaceEqPart9

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem ideal_norm_sum_exists_lem (c : ZetaLSeriesNs6 K) :
    ∃ (n : ℕ) (Λ M : Fin n → FractionalIdeal (𝓞 K)⁰ K) (w : Fin n → K → ℂ) (a : Fin n → ℂ)
      (β : Fin n → ℝ) (B : ℝ),
      (∀ i, Λ i ≠ 0 ∧ M i ≠ 0 ∧ M i ≤ Λ i ∧ (∀ x ∈ Λ i, ∀ m ∈ M i, w i (x + m) = w i x) ∧
        (∀ x, ‖w i x‖ ≤ B) ∧
        (∀ (ε : (𝓞 K)ˣ) (x : K), w i ((ε : K) * x) * infPlaceProdInfPlaceDef c.inf_place_fld ((ε : 𝓞 K) : K) = w i x) ∧
        0 < β i) ∧
      (∀ s : ℂ, 1 < s.re → c.lseriesCoeffDef s =
        ∑ i, a i * (β i : ℂ) ^ s * absSumDef_20 (Λ i : Set K) (fun x ↦ w i x * infPlaceProdInfPlaceDef c.inf_place_fld x) s) ∧
      (c.inf_place_fld = ∅ → ¬ c.IdealSuppSchemeStruct → ∑ i, a i * w i 0 = 0) ∧
      (c.inf_place_fld = ∅ → ¬ c.IdealSuppSchemeStruct → ∑ i, a i * (β i : ℂ) *
        infPlaceCardSumDef (Λ i : Submodule (𝓞 K) K).toAddSubgroup (M i : Submodule (𝓞 K) K).toAddSubgroup
          (w i) 0 / ((FractionalIdeal.absNorm (Λ i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) = 0) := by
  classical
  have hrep : ∀ C : ClassGroup (𝓞 K), ∃ J : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 J = C ∧ IsCoprime (J : Ideal (𝓞 K)) c.modulus :=
    fun C ↦ ideal_coprime_eq_lem c.modulus c.val_fld_6644 C
  choose R hR using hrep
  set e := Fintype.equivFin (ClassGroup (𝓞 K)) with he
  set J : Fin (Fintype.card (ClassGroup (𝓞 K))) → (Ideal (𝓞 K))⁰ := fun i ↦ R (e.symm i) with h_log_height_sum_hyp_2
  have h_eq_hyp_5164 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i) := by
    have : (fun i ↦ ClassGroup.mk0 (J i)) = e.symm := funext fun i ↦ (hR _).1
    rw [this]
    exact e.symm.bijective
  have hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus := fun i ↦ (hR _).2
  have h_ideal_ne_zero_hyp : ∀ i, (J i : Ideal (𝓞 K)) ≠ ⊥ := fun i ↦ by
    simpa using nonZeroDivisors.coe_ne_zero (J i)
  have h_step_hyp_17692 : ∀ i, c.toFun (J i) ≠ 0 := fun i h ↦
    ((c.eq_zero_iff _ (h_ideal_ne_zero_hyp i)).mp h) (hcop i)
  have hN : ∀ i, Ideal.absNorm (J i : Ideal (𝓞 K)) ≠ 0 := fun i h ↦
    h_ideal_ne_zero_hyp i (Ideal.absNorm_eq_zero_iff.mp h)
  refine ⟨Fintype.card (ClassGroup (𝓞 K)),
    fun i ↦ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    fun i ↦ ((c.modulus * J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    fun i ↦ IsIdealIdealExistsPred8 c (J i), fun _ ↦ ((Units.torsionOrder K : ℕ) : ℂ)⁻¹,
    fun i ↦ (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ), ∑ i, ‖c.toFun (J i)‖⁻¹,
    fun i ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact FractionalIdeal.coeIdeal_ne_zero.mpr (h_ideal_ne_zero_hyp i)
  · exact FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero c.val_fld_6644 (h_ideal_ne_zero_hyp i))
  · exact (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr Ideal.mul_le_right
  · exact fun x hx m hm ↦ witt_subspace_eq_of_ideal_lem_24 c (J i) hx hm
  · intro x
    refine (norm_le_of_ideal_lem_4 c (J i) x).trans ?_
    exact Finset.single_le_sum (f := fun j ↦ ‖c.toFun (J j)‖⁻¹)
      (fun j _ ↦ inv_nonneg.mpr (norm_nonneg _)) (Finset.mem_univ i)
  · exact fun ε x ↦ witt_subspace_eq_of_ideal_lem_4 c (J i) ε x
  · show (0 : ℝ) < (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (hN i)
  · intro s hs
    rw [ideal_norm_ideal_eq_of_coprime_lem c J h_eq_hyp_5164 hcop hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  · intro hA hnp
    have h0 : ∀ i, IsIdealIdealExistsPred8 c (J i) 0 = wittSubspaceDef_628 c 0 / c.toFun (J i) := fun i ↦ by
      simpa using witt_subspace_eq_of_ideal_lem_20 c (J i) 0
    have h_deriv_hyp_28 : ∀ i, IsIdealIdealExistsPred8 c (J i) 0 = (if c.modulus = ⊤ then 1 else 0) / c.toFun (J i) :=
      fun i ↦ by rw [h0]; simp [wittSubspaceDef_628]
    simp only [h_deriv_hyp_28]
    by_cases htop : c.modulus = ⊤
    · simp only [htop, ↓reduceIte, one_div]
      rw [← Finset.mul_sum]
      have hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (Ideal.span {a}) c.modulus →
          c.toFun (Ideal.span {a}) = 1 := fun a ha _ ↦ by
        rw [c.map_span a ha (by rw [htop]; exact Submodule.mem_top), hA, Finset.prod_empty]
      rw [sum_eq_zero_of_ideal_coprime_lem c hc hnp J h_eq_hyp_5164 hcop, mul_zero]
    · simp [htop]
  · intro hA hnp
    have h_abs_hyp_36 : ∀ i, ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
        (((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ)) : ℂ) *
        infPlaceCardSumDef (((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
            Submodule (𝓞 K) K).toAddSubgroup
          (((c.modulus * J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
            Submodule (𝓞 K) K).toAddSubgroup (IsIdealIdealExistsPred8 c (J i)) 0 /
        ((FractionalIdeal.absNorm ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) =
        ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ * idealCardSumDef c * (c.toFun (J i))⁻¹ := fun i ↦ by
      rw [ideal_submodule_eq_of_coprime_lem c (J i) (hcop i), FractionalIdeal.coeIdeal_absNorm]
      have : ((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hN i
      push_cast at this ⊢
      field_simp
    simp_rw [h_abs_hyp_36]
    rw [← Finset.mul_sum]
    by_cases hκ : idealCardSumDef c = 0
    · rw [hκ, mul_zero, zero_mul]
    · have hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (Ideal.span {a}) c.modulus →
          c.toFun (Ideal.span {a}) = 1 := by
        intro a ha h_step_hyp_21580
        by_contra h1
        apply hκ
        refine witt_subspace_eq_zero_of_coprime_lem c ha h_step_hyp_21580 ?_
        rw [wittSubspaceDef_628, hA, inf_place_eq_lem_6, mul_one]
        simp only [ha, ↓reduceIte]
        exact h1
      rw [sum_eq_zero_of_ideal_coprime_lem c hc hnp J h_eq_hyp_5164 hcop, mul_zero]

end ZetaLSeriesNs44

end Deduction
