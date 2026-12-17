import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.NumberField.NumberFieldPlaceIdealEq26
import Proofs.NumberField.NumberFieldPlaceIdealEq18
import Proofs.NumberField.NumberFieldPlaceIdealEqZero3
import Proofs.NumberField.NumberFieldPlaceTrace10
import Proofs.NumberField.NumberFieldPlaceIdealEqZero5

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem submodule_complex_ne_zero_lem (c : aux_sym_851 K) :
    ∃ (n : ℕ) (Λ M : Fin n → FractionalIdeal (𝓞 K)⁰ K) (w : Fin n → K → ℂ) (a : Fin n → ℂ)
      (β : Fin n → ℝ) (B : ℝ),
      (∀ i, Λ i ≠ 0 ∧ M i ≠ 0 ∧ M i ≤ Λ i ∧ (∀ x ∈ Λ i, ∀ m ∈ M i, w i (x + m) = w i x) ∧
        (∀ x, ‖w i x‖ ≤ B) ∧
        (∀ (ε : (𝓞 K)ˣ) (x : K), w i ((ε : K) * x) * aux_sym_2475 c.aux_sym_4017 ((ε : 𝓞 K) : K) = w i x) ∧
        0 < β i) ∧
      (∀ s : ℂ, 1 < s.re → c.complexCoeffDef s =
        ∑ i, a i * (β i : ℂ) ^ s * complexNormSumDef_7 (Λ i : Set K) (fun x ↦ w i x * aux_sym_2475 c.aux_sym_4017 x) s) ∧
      (c.aux_sym_4017 = ∅ → ¬ c.aux_sym_72 → ∑ i, a i * w i 0 = 0) ∧
      (c.aux_sym_4017 = ∅ → ¬ c.aux_sym_72 → ∑ i, a i * (β i : ℂ) *
        aux_sym_2490 (Λ i : Submodule (𝓞 K) K).toAddSubgroup (M i : Submodule (𝓞 K) K).toAddSubgroup
          (w i) 0 / ((FractionalIdeal.absNorm (Λ i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) = 0) := by
  classical
  have hrep : ∀ C : ClassGroup (𝓞 K), ∃ J : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 J = C ∧ IsCoprime (J : Ideal (𝓞 K)) c.modulus :=
    fun C ↦ aux_sym_7154 c.modulus c.aux_sym_10837 C
  choose R hR using hrep
  set e := Fintype.equivFin (ClassGroup (𝓞 K)) with he
  set J : Fin (Fintype.card (ClassGroup (𝓞 K))) → (Ideal (𝓞 K))⁰ := fun i ↦ R (e.symm i) with h_step_5234
  have h_step_29992 : Function.Bijective fun i ↦ ClassGroup.mk0 (J i) := by
    have : (fun i ↦ ClassGroup.mk0 (J i)) = e.symm := funext fun i ↦ (hR _).1
    rw [this]
    exact e.symm.bijective
  have hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus := fun i ↦ (hR _).2
  have h_step_9750 : ∀ i, (J i : Ideal (𝓞 K)) ≠ ⊥ := fun i ↦ by
    simpa using nonZeroDivisors.coe_ne_zero (J i)
  have h_step_15598 : ∀ i, c.toFun (J i) ≠ 0 := fun i h ↦
    ((c.eq_zero_iff _ (h_step_9750 i)).mp h) (hcop i)
  have hN : ∀ i, Ideal.absNorm (J i : Ideal (𝓞 K)) ≠ 0 := fun i h ↦
    h_step_9750 i (Ideal.absNorm_eq_zero_iff.mp h)
  refine ⟨Fintype.card (ClassGroup (𝓞 K)),
    fun i ↦ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    fun i ↦ ((c.modulus * J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    fun i ↦ aux_sym_7394 c (J i), fun _ ↦ ((Units.torsionOrder K : ℕ) : ℂ)⁻¹,
    fun i ↦ (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ), ∑ i, ‖c.toFun (J i)‖⁻¹,
    fun i ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact FractionalIdeal.coeIdeal_ne_zero.mpr (h_step_9750 i)
  · exact FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero c.aux_sym_10837 (h_step_9750 i))
  · exact (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr Ideal.mul_le_right
  · exact fun x hx m hm ↦ aux_sym_7470 c (J i) hx hm
  · intro x
    refine (norm_le_of_ideal_lem c (J i) x).trans ?_
    exact Finset.single_le_sum (f := fun j ↦ ‖c.toFun (J j)‖⁻¹)
      (fun j _ ↦ inv_nonneg.mpr (norm_nonneg _)) (Finset.mem_univ i)
  · exact fun ε x ↦ aux_sym_2238 c (J i) ε x
  · show (0 : ℝ) < (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (hN i)
  · intro s hs
    rw [ideal_complex_eq_lem_6 c J h_step_29992 hcop hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  · intro hA hnp
    have h0 : ∀ i, aux_sym_7394 c (J i) 0 = aux_sym_6469 c 0 / c.toFun (J i) := fun i ↦ by
      simpa using eq_of_ideal_lem_64 c (J i) 0
    have h_step_51736 : ∀ i, aux_sym_7394 c (J i) 0 = (if c.modulus = ⊤ then 1 else 0) / c.toFun (J i) :=
      fun i ↦ by rw [h0]; simp [aux_sym_6469]
    simp only [h_step_51736]
    by_cases htop : c.modulus = ⊤
    · simp only [htop, ↓reduceIte, one_div]
      rw [← Finset.mul_sum]
      have hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (Ideal.span {a}) c.modulus →
          c.toFun (Ideal.span {a}) = 1 := fun a ha _ ↦ by
        rw [c.map_span a ha (by rw [htop]; exact Submodule.mem_top), hA, Finset.prod_empty]
      rw [sum_eq_zero_of_ideal_lem c hc hnp J h_step_29992 hcop, mul_zero]
    · simp [htop]
  · intro hA hnp
    have h_step_12338 : ∀ i, ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
        (((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ)) : ℂ) *
        aux_sym_2490 (((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
            Submodule (𝓞 K) K).toAddSubgroup
          (((c.modulus * J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
            Submodule (𝓞 K) K).toAddSubgroup (aux_sym_7394 c (J i)) 0 /
        ((FractionalIdeal.absNorm ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) =
        ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ * complexCardSumDef_3 c * (c.toFun (J i))⁻¹ := fun i ↦ by
      rw [submodule_ideal_lem c (J i) (hcop i), FractionalIdeal.coeIdeal_absNorm]
      have : ((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hN i
      push_cast at this ⊢
      field_simp
    simp_rw [h_step_12338]
    rw [← Finset.mul_sum]
    by_cases hκ : complexCardSumDef_3 c = 0
    · rw [hκ, mul_zero, zero_mul]
    · have hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (Ideal.span {a}) c.modulus →
          c.toFun (Ideal.span {a}) = 1 := by
        intro a ha h_step_19083
        by_contra h1
        apply hκ
        refine aux_eq_zero_lem_1083 c ha h_step_19083 ?_
        rw [aux_sym_6469, hA, place_finset_eq_lem, mul_one]
        simp only [ha, ↓reduceIte]
        exact h1
      rw [sum_eq_zero_of_ideal_lem c hc hnp J h_step_29992 hcop, mul_zero]

end aux_sym_9369

end AuxNs288
