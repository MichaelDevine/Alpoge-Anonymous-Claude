import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionWittSubspaceMem

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Classical in
noncomputable def IsIdealIdealExistsPred8 (c : ZetaLSeriesNs6 K) (J : Ideal (𝓞 K)) (x : K) : ℂ :=
  if h : ∃ a : 𝓞 K, (a : K) = x then wittSubspaceDef_628 c h.choose / c.toFun J else 0

theorem witt_subspace_eq_of_ideal_lem_20 (c : ZetaLSeriesNs6 K) (J : Ideal (𝓞 K)) (a : 𝓞 K) :
    IsIdealIdealExistsPred8 c J (a : K) = wittSubspaceDef_628 c a / c.toFun J := by
  have h : ∃ b : 𝓞 K, (b : K) = (a : K) := ⟨a, rfl⟩
  have hb : h.choose = a := RingOfIntegers.ext h.choose_spec
  unfold IsIdealIdealExistsPred8
  rw [dite_eq_left h, hb]

theorem witt_subspace_eq_of_ideal_lem_4 (c : ZetaLSeriesNs6 K) (J : Ideal (𝓞 K)) (ε : (𝓞 K)ˣ) (x : K) :
    IsIdealIdealExistsPred8 c J ((ε : 𝓞 K) * x) * infPlaceProdInfPlaceDef c.inf_place_fld ((ε : 𝓞 K) : K) = IsIdealIdealExistsPred8 c J x := by
  have hε : ((ε : 𝓞 K) : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero
  by_cases hx : ∃ a : 𝓞 K, (a : K) = x
  · obtain ⟨a, rfl⟩ := hx
    have e : ((ε : 𝓞 K) : K) * (a : K) = (((ε : 𝓞 K) * a : 𝓞 K) : K) := by push_cast; rfl
    rw [e, witt_subspace_eq_of_ideal_lem_20, witt_subspace_eq_of_ideal_lem_20, witt_subspace_eq_lem_1056]
    have hs := witt_subspace_eq_of_inf_place_lem_18 c.inf_place_fld hε
    calc infPlaceProdInfPlaceDef c.inf_place_fld ((ε : 𝓞 K) : K) * wittSubspaceDef_628 c a / c.toFun J * infPlaceProdInfPlaceDef c.inf_place_fld ((ε : 𝓞 K) : K)
        = (infPlaceProdInfPlaceDef c.inf_place_fld ((ε : 𝓞 K) : K) * infPlaceProdInfPlaceDef c.inf_place_fld ((ε : 𝓞 K) : K)) * wittSubspaceDef_628 c a
            / c.toFun J := by ring
      _ = wittSubspaceDef_628 c a / c.toFun J := by rw [hs, one_mul]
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
    unfold IsIdealIdealExistsPred8
    rw [dite_eq_right hx', dite_eq_right hx, zero_mul]

theorem witt_subspace_eq_of_ideal_lem_24 (c : ZetaLSeriesNs6 K) (J : Ideal (𝓞 K)) {x m : K}
    (hx : x ∈ (J : FractionalIdeal (𝓞 K)⁰ K))
    (hm : m ∈ ((c.modulus * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :
    IsIdealIdealExistsPred8 c J (x + m) = IsIdealIdealExistsPred8 c J x := by
  obtain ⟨x', h_step_hyp_11446, hxe⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hx
  obtain ⟨m', hm', h_step_hyp_3144⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hm
  have hle : c.modulus * J ≤ c.modulus := Ideal.mul_le_left
  have hm1 : m' ∈ c.modulus := hle hm'
  have ex : ((x' : 𝓞 K) : K) = x := hxe
  have e : (((x' + m' : 𝓞 K)) : K) = x + m := by
    rw [← hxe, ← h_step_hyp_3144]
    exact map_add (algebraMap (𝓞 K) K) x' m'
  have hs : (x' + m') - x' ∈ c.modulus := by
    rw [add_sub_cancel_left]
    exact hm1
  rw [← e, ← ex, witt_subspace_eq_of_ideal_lem_20, witt_subspace_eq_of_ideal_lem_20, witt_subspace_eq_lem_2964 c hs]

theorem norm_le_of_ideal_lem_4 (c : ZetaLSeriesNs6 K) (J : Ideal (𝓞 K)) (x : K) :
    ‖IsIdealIdealExistsPred8 c J x‖ ≤ ‖c.toFun J‖⁻¹ := by
  unfold IsIdealIdealExistsPred8
  split_ifs with h
  · rw [norm_div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (norm_nonneg _)) (ideal_norm_ne_zero_lem c _)
  · rw [norm_zero]
    exact inv_nonneg.2 (norm_nonneg _)

end ZetaLSeriesNs44

end Deduction
