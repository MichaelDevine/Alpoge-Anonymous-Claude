import Proofs.PolynomialRings.LinearRecurrenceNs130ExpNormLe
import Proofs.LinearRecurrence.LinearRecurrenceNs130LinearRecurrenceDvd

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : Plane k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}

private theorem computable_surj_coeff_exists_lem (H : IsChart φ f b u x) {T : ℂ} (hT : (u.F T).Separable) :
    ∃ z : Fin k → ℂ × ℂ, BijOn z univ (u.polynomial_rings_mem_of_has_deriv_deriv_lem {T}) := by
  obtain ⟨w, hw, hr⟩ := inj_eq_of_ncard_lem H.pos (H.card_ncard_eq_lem_10 hT)
  have hb := H.linear_recurrence_prop_of_separable_lem_14 hT
  choose z hz hxz using fun i => hb.surjOn (hr ▸ mem_range_self i : w i ∈ matrix_linear_nonempty_lem_12 φ T)
  refine ⟨z, fun i _ => hz i, fun i _ j _ hij => hw (by rw [← hxz, hij, hxz]), fun v core_arithmetic_eq_lem_15176 => ?_⟩
  obtain ⟨i, hi⟩ : x v ∈ range w := hr ▸ hb.mapsTo core_arithmetic_eq_lem_15176
  exact ⟨i, mem_univ i, hb.injOn (hz i) core_arithmetic_eq_lem_15176 (by rw [hxz, hi])⟩

theorem IsChart.abelian_heights_exists_lem_114 (H : IsChart φ f b u x) (hM : IsMvpolyPolyProdExistsPred2) (hS : (tensorLiouvilleDef_92 u Δ).IsMvpolyPolyAbsNeZeroPred2)
    (hL : TensorLiouvilleNs50 u Δ) : ∃ G : ℂ[X], (∀ T, (u.F T).Separable → G.eval T ≠ 0) ∧
      ∀ h, LinearRecurrenceNs u Δ h → ∃ y, ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, G.eval z.1 * h z = x z y := by
  have hn : ∀ T, (u.F T).Separable → (u.polynomial_rings_mem_of_has_deriv_deriv_lem {T}).ncard = k := fun T hT => by
    have hb := H.linear_recurrence_prop_of_separable_lem_14 hT
    rw [← hb.injOn.ncard_image, hb.image_eq, H.card_ncard_eq_lem_10 hT]
  have tr : ∀ h, LinearRecurrenceNs u Δ h → ∃ p : Fin k → ℂ[X], ∀ T, (u.F T).Separable → ∀ z : Fin k → ℂ × ℂ,
      BijOn z univ (u.polynomial_rings_mem_of_has_deriv_deriv_lem {T}) → ∀ a, (p a).eval T = ∑ i, x (z i) (b a) * h (z i) := fun h hh => by
    choose p hp using fun a => ((H.core_arithmetic_prop_lem_50 Δ (b a)).mul hM hS hh).separable_sum_mem_of_ncard_lem hM hS hL H.pos hn
    refine ⟨p, fun T hT z hz a => ?_⟩
    rw [← hp a T hT, ← finsum_mem_eq_of_bijOn z hz fun _ _ => rfl, finsum_mem_univ, finsum_eq_sum_of_fintype]
    rfl
  choose t ht using fun a' => tr _ (H.core_arithmetic_prop_lem_50 Δ (b a'))
  set M : Matrix (Fin k) (Fin k) ℂ[X] := Matrix.of fun a a' => t a' a with h_step_hyp_22732
  have hV : ∀ T, (u.F T).Separable → ∀ z : Fin k → ℂ × ℂ, BijOn z univ (u.polynomial_rings_mem_of_has_deriv_deriv_lem {T}) →
      (Matrix.of fun i a => x (z i) (b a)).det ≠ 0 := fun T hT z hz =>
    have hb := (H.linear_recurrence_prop_of_separable_lem_14 hT).comp hz
    H.basis.det_ne_zero_of_fin_place_matrix_lem (w := x ∘ z) (injOn_univ.1 hb.injOn) fun i => hb.mapsTo (mem_univ i)
  refine ⟨M.det, fun T hT => ?_, fun h hh => ?_⟩
  · obtain ⟨z, hz⟩ := computable_surj_coeff_exists_lem H hT
    have e : (evalRingHom T).mapMatrix M =
        (Matrix.of fun i a => x (z i) (b a)).transpose * Matrix.of fun i a => x (z i) (b a) := by
      ext a a'
      exact ht a' T hT z hz a
    rw [← coe_evalRingHom, RingHom.map_det, e, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (hV T hT z hz) (hV T hT z hz)
  · obtain ⟨p, hp⟩ := tr h hh
    refine ⟨∑ a, aeval φ (M.cramer p a) * b a, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    obtain ⟨z, hz⟩ := computable_surj_coeff_exists_lem H core_arithmetic_eq_lem_15176.2.1
    obtain ⟨j, -, rfl⟩ := hz.surjOn (⟨rfl, core_arithmetic_eq_lem_15176.2⟩ : v ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem {v.1})
    set T := (z j).1
    have key : (Matrix.of fun i a => x (z i) (b a)).transpose.mulVec
        (fun i => M.det.eval T * h (z i) - ∑ a, (M.cramer p a).eval T * x (z i) (b a)) = 0 := by
      funext a
      have e := congrArg (eval T) (congrFun (M.mulVec_cramer p) a)
      simp only [Matrix.mulVec, dotProduct, eval_finsetSum, eval_mul, Pi.smul_apply, smul_eq_mul, h_step_hyp_22732,
        Matrix.of_apply, ht _ T core_arithmetic_eq_lem_15176.2.1 z hz, hp T core_arithmetic_eq_lem_15176.2.1 z hz, Finset.sum_mul] at e
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib,
        Pi.zero_apply, Finset.mul_sum, h_step_hyp_22732]
      rw [Finset.sum_comm, Finset.mul_sum] at e
      rw [sub_eq_zero]
      refine (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _).trans (e.symm.trans ?_)
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a' _ => by ring
    rw [sum_eq_lem_2240 (T := T) (H.point _ core_arithmetic_eq_lem_15176).1, ← sub_eq_zero]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (by rw [Matrix.det_transpose]; exact hV T core_arithmetic_eq_lem_15176.2.1 z hz) key) j

private theorem linear_recurrence_dvd_lem_6 {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    {g y : R} (hg : g ≠ 0) (h : ∀ n, g ^ n ∣ g * y ^ n) : g ∣ y := by
  have hg' : algebraMap R (FractionRing R) g ≠ 0 := by rwa [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  have hi : IsAlmostIntegral R (algebraMap R (FractionRing R) y / algebraMap R (FractionRing R) g) := by
    refine ⟨g, mem_nonZeroDivisors_of_ne_zero hg, fun n => ?_⟩
    obtain ⟨c, hc⟩ := h n
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero n hg'), ← map_pow, ← map_pow, ← map_mul,
      ← map_mul, hc, mul_comm]
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi.isIntegral
  rw [eq_div_iff hg', ← map_mul] at hs
  exact ⟨s, by rw [← FaithfulSMul.algebraMap_injective _ _ hs, mul_comm]⟩

theorem IsChart.lin_indep_matrix_det_exists_lem (H : IsChart φ f b u x) (hM : IsMvpolyPolyProdExistsPred2) (hS : (tensorLiouvilleDef_92 u Δ).IsMvpolyPolyAbsNeZeroPred2)
    (hL : TensorLiouvilleNs50 u Δ) (hB : IsIntegrallyClosed B) {h : ℂ × ℂ → ℂ} (hh : LinearRecurrenceNs u Δ h) :
    ∃ y, ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, h z = x z y := by
  obtain ⟨G, hG, hy⟩ := H.abelian_heights_exists_lem_114 hM hS hL
  choose y hy using fun n => hy _ (hh.pow hM hS n)
  have zmodDef_48 : ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, x z (aeval φ G) = G.eval z.1 := fun z hz => by
    rw [← aeval_algHom_apply, coe_aeval_eq_eval, (H.point z hz).1]
  have hg : aeval φ G ≠ 0 := fun e => by
    obtain ⟨T, hT⟩ := H.cofinite.exists
    obtain ⟨z, hz⟩ := computable_surj_coeff_exists_lem H hT
    have hz₀ := hz.mapsTo (mem_univ ⟨0, H.pos⟩)
    exact hG _ hz₀.2.1 (by rw [← zmodDef_48 _ ⟨mem_univ _, hz₀.2⟩, e, map_zero])
  have hrel : ∀ n, aeval φ G * y 1 ^ n = aeval φ G ^ n * y n := fun n => sub_eq_zero.1 <| H.polynomial_rings_eq_zero_lem_8 fun z hz => by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, zmodDef_48 z hz, ← hy 1 z hz, ← hy n z hz, Pi.pow_apply, Pi.pow_apply]
    ring
  have := H.basis.matrix_linear_eq_lem_94
  obtain ⟨s, hs⟩ := linear_recurrence_dvd_lem_6 hg fun n => ⟨y n, hrel n⟩
  refine ⟨s, fun z hz => mul_left_cancel₀ (hG _ hz.2.1) ?_⟩
  have e := hy 1 z hz
  rwa [pow_one, hs, map_mul, zmodDef_48 z hz] at e

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
