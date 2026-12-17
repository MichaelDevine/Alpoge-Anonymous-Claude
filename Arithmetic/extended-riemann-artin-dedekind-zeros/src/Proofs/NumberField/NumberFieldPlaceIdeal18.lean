import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.NumberField.NumberFieldPlaceSubmoduleIff2

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Classical in
noncomputable def aux_sym_7394 (c : aux_sym_851 K) (J : Ideal (𝓞 K)) (x : K) : ℂ :=
  if h : ∃ a : 𝓞 K, (a : K) = x then aux_sym_6469 c h.choose / c.toFun J else 0

theorem eq_of_ideal_lem_64 (c : aux_sym_851 K) (J : Ideal (𝓞 K)) (a : 𝓞 K) :
    aux_sym_7394 c J (a : K) = aux_sym_6469 c a / c.toFun J := by
  have h : ∃ b : 𝓞 K, (b : K) = (a : K) := ⟨a, rfl⟩
  have hb : h.choose = a := RingOfIntegers.ext h.choose_spec
  unfold aux_sym_7394
  rw [dite_eq_left h, hb]

theorem aux_sym_2238 (c : aux_sym_851 K) (J : Ideal (𝓞 K)) (ε : (𝓞 K)ˣ) (x : K) :
    aux_sym_7394 c J ((ε : 𝓞 K) * x) * aux_sym_2475 c.aux_sym_4017 ((ε : 𝓞 K) : K) = aux_sym_7394 c J x := by
  have hε : ((ε : 𝓞 K) : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero
  by_cases hx : ∃ a : 𝓞 K, (a : K) = x
  · obtain ⟨a, rfl⟩ := hx
    have e : ((ε : 𝓞 K) : K) * (a : K) = (((ε : 𝓞 K) * a : 𝓞 K) : K) := by push_cast; rfl
    rw [e, eq_of_ideal_lem_64, eq_of_ideal_lem_64, aux_eq_lem_5077]
    have hs := eq_of_place_finset_lem_3 c.aux_sym_4017 hε
    calc aux_sym_2475 c.aux_sym_4017 ((ε : 𝓞 K) : K) * aux_sym_6469 c a / c.toFun J * aux_sym_2475 c.aux_sym_4017 ((ε : 𝓞 K) : K)
        = (aux_sym_2475 c.aux_sym_4017 ((ε : 𝓞 K) : K) * aux_sym_2475 c.aux_sym_4017 ((ε : 𝓞 K) : K)) * aux_sym_6469 c a
            / c.toFun J := by ring
      _ = aux_sym_6469 c a / c.toFun J := by rw [hs, one_mul]
  · have hx' : ¬ ∃ a : 𝓞 K, (a : K) = (ε : 𝓞 K) * x := by
      rintro ⟨b, hb⟩
      apply hx
      refine ⟨((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b, ?_⟩
      have h1 : (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) = 1 := by
        rw [← map_mul (algebraMap (𝓞 K) K), Units.inv_mul, map_one]
      calc ((((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b : 𝓞 K) : K)
          = (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * (b : K) := map_mul (algebraMap (𝓞 K) K) _ _
        _ = (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) * x := by rw [hb, mul_assoc]
        _ = x := by rw [h1, one_mul]
    unfold aux_sym_7394
    rw [dite_eq_right hx', dite_eq_right hx, zero_mul]

theorem aux_sym_7470 (c : aux_sym_851 K) (J : Ideal (𝓞 K)) {x m : K}
    (hx : x ∈ (J : FractionalIdeal (𝓞 K)⁰ K))
    (hm : m ∈ ((c.modulus * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :
    aux_sym_7394 c J (x + m) = aux_sym_7394 c J x := by
  obtain ⟨x', h_step_10046, hxe⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hx
  obtain ⟨m', hm', h_step_2717⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hm
  have hle : c.modulus * J ≤ c.modulus := Ideal.mul_le_left
  have hm1 : m' ∈ c.modulus := hle hm'
  have ex : ((x' : 𝓞 K) : K) = x := hxe
  have e : (((x' + m' : 𝓞 K)) : K) = x + m := by
    rw [← hxe, ← h_step_2717]
    exact map_add (algebraMap (𝓞 K) K) x' m'
  have hs : (x' + m') - x' ∈ c.modulus := by
    rw [add_sub_cancel_left]
    exact hm1
  rw [← e, ← ex, eq_of_ideal_lem_64, eq_of_ideal_lem_64, aux_eq_lem_13827 c hs]

theorem norm_le_of_ideal_lem (c : aux_sym_851 K) (J : Ideal (𝓞 K)) (x : K) :
    ‖aux_sym_7394 c J x‖ ≤ ‖c.toFun J‖⁻¹ := by
  unfold aux_sym_7394
  split_ifs with h
  · rw [norm_div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (norm_nonneg _)) (norm_le_lem_78 c _)
  · rw [norm_zero]
    exact inv_nonneg.2 (norm_nonneg _)

end aux_sym_9369

end AuxNs288
