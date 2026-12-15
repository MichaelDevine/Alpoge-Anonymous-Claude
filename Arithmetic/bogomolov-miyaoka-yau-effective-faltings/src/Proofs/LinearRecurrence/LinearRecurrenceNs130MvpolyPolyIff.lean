import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10
import Proofs.LinearRecurrence.LinearRecurrenceNs130Chart
import Proofs.MatrixLinear.LinearRecurrenceNs130SumEq2240

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : Plane k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}


private theorem mvpoly_poly_iff_lem_114 {p : ℂ[X]} (hp : p.Monic) {Y : ℂ} : Y ∈ p.rootSet ℂ ↔ p.IsRoot Y := by
  rw [mem_rootSet, coe_aeval_eq_eval]
  exact and_iff_right hp.ne_zero

theorem linear_recurrence_eq_of_mvpoly_poly_lem_10 (u : Plane k d) (Δ : MvPolynomial (Fin 1) ℂ) (ξ : Fin 1 → ℂ) :
    (tensorLiouvilleDef_92 u Δ).abs_le_lem_6 ξ = u.polynomial_rings_mem_of_has_deriv_deriv_lem {ξ 0} := by
  ext z
  simp only [MatrixLinearNs626.abs_le_lem_6, tensorLiouvilleDef_92, Plane.polynomial_rings_mem_of_has_deriv_deriv_lem, mem_inter_iff, mem_ofPred_eq, mem_univ, true_and, mem_preimage,
    mem_singleton_iff, funext_iff, Fin.forall_fin_one]
  exact and_comm

theorem linear_recurrence_prop_lem_104 (hF : IsSeparableNatDegEventuallyPred) {γ : ℕ} (hB : CoreArithmeticEchelonNs B γ) (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1)
    (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) (he : coeff_tot_deg_le_of_abs_lem u.1 φ f = 0) (hb : LinearRecurrenceNs4 φ b)
    (hx : ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, x z φ = z.1 ∧ x z f = z.2) : IsChart φ f b u x := by
  obtain ⟨-, -, hfin, hu⟩ := hF B γ k φ f hB hk hφ hf
  obtain ⟨h_eq_hyp_4600, hT⟩ := hu d u he
  exact ⟨hk, hb, hfin, h_eq_hyp_4600, fun T => (hT T).1, fun T => (hT T).2.1, fun T => (hT T).2.2, hx⟩

theorem polynomial_rings_exists_of_mvpoly_poly_lem_58 (hF : IsSeparableNatDegEventuallyPred) {γ : ℕ} (hB : CoreArithmeticEchelonNs B γ) (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1)
    (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) (he : coeff_tot_deg_le_of_abs_lem u.1 φ f = 0) :
    ∃ (b : Fin k → B) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), IsChart φ f b u x := by
  classical
  obtain ⟨⟨b, hb⟩, -, -, hu⟩ := hF B γ k φ f hB hk hφ hf
  obtain ⟨h_eq_hyp_4600, hT⟩ := hu d u he
  have hw : ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, ∃ w : B →ₐ[ℂ] ℂ, w φ = z.1 ∧ w f = z.2 := fun z hz =>
    ((hT z.1).2.2 hz.2.1).surjOn ((mvpoly_poly_iff_lem_114 (hT z.1).1).2 hz.2.2)
  obtain ⟨T, hs⟩ := h_eq_hyp_4600.exists
  obtain ⟨Y, hY⟩ := IsAlgClosed.exists_root (u.F T) (natDegree_pos_iff_degree_pos.1 ((hT T).2.1.symm ▸ hk)).ne'
  obtain ⟨w₀, -⟩ := hw (T, Y) ⟨mem_univ _, hs, hY⟩
  refine ⟨b, fun z => if h : z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ then (hw z h).choose else w₀,
    linear_recurrence_prop_lem_104 hF hB hk hφ hf he hb fun z hz => ?_⟩
  rw [dite_eq_left hz]
  exact (hw z hz).choose_spec

theorem IsChart.card_ncard_eq_lem_10 (H : IsChart φ f b u x) {T : ℂ} (hT : (u.F T).Separable) : (matrix_linear_nonempty_lem_12 φ T).ncard = k := by
  refine (H.bijOn T hT).ncard_eq.trans (Eq.trans ?_ (H.natDegree T))
  rw [← card_rootSet_eq_natDegree (K := ℂ) hT (IsAlgClosed.splits _), ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

theorem IsChart.linear_recurrence_mem_of_separable_lem (H : IsChart φ f b u x) {w : B →ₐ[ℂ] ℂ} (hw : (u.F (w φ)).Separable) :
    (w φ, w f) ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ ∧ x (w φ, w f) = w := by
  have hb := H.bijOn _ hw
  have hz : (w φ, w f) ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ :=
    ⟨mem_univ _, hw, (mvpoly_poly_iff_lem_114 (H.monic _)).1 (hb.mapsTo (x := w) rfl)⟩
  exact ⟨hz, hb.injOn (H.point _ hz).1 rfl (H.point _ hz).2⟩

theorem IsChart.linear_recurrence_prop_of_separable_lem_14 (H : IsChart φ f b u x) {T : ℂ} (hT : (u.F T).Separable) :
    BijOn x (u.polynomial_rings_mem_of_has_deriv_deriv_lem {T}) (matrix_linear_nonempty_lem_12 φ T) := by
  have hp : ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem {T}, x z φ = z.1 ∧ x z f = z.2 := fun z hz => H.point z ⟨mem_univ _, hz.2⟩
  refine ⟨fun z hz => (hp z hz).1.trans hz.1, fun z hz z' hz' e => Prod.ext ?_ ?_, fun w hw => ?_⟩
  · rw [← (hp z hz).1, e, (hp z' hz').1]
  · rw [← (hp z hz).2, e, (hp z' hz').2]
  · obtain rfl : w φ = T := hw
    obtain ⟨hz, e⟩ := H.linear_recurrence_mem_of_separable_lem hT
    exact ⟨(w φ, w f), ⟨rfl, hz.2⟩, e⟩

theorem IsChart.polynomial_rings_eq_zero_lem_8 (H : IsChart φ f b u x) {y : B} (h : ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, x z y = 0) : y = 0 := by
  obtain ⟨q, hq, -⟩ := H.basis y
  have h₀ : ∀ᶠ T in Filter.cofinite, ∀ a, (q a).IsRoot T := H.cofinite.mono fun T hT a => by
    refine congrFun (H.basis.matrix_linear_eq_zero_of_ncard_sum_lem (c := fun a => (q a).eval T) H.pos (H.card_ncard_eq_lem_10 hT) fun w hw => ?_) a
    obtain ⟨z, hz, rfl⟩ := (H.linear_recurrence_prop_of_separable_lem_14 hT).surjOn hw
    rw [← sum_eq_lem_2240 hw, ← hq]
    exact h z ⟨mem_univ _, hz.2⟩
  have h₁ : ∀ a, q a = 0 := fun a =>
    eq_zero_of_infinite_isRoot _ (infinite_of_finite_compl (h₀.mono fun _ hT => hT a))
  simp [hq, h₁]

theorem IsChart.mvpoly_poly_ne_zero_lem_194 (H : IsChart φ f b u x) : ∃ N : ℂ[X], (∀ T, (u.F T).Separable → N.eval T ≠ 0) ∧
    ∀ y, ∃ P : Fin k → ℂ[X], ∀ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, N.eval z.1 * x z y = ∑ i, (P i).eval z.1 * z.2 ^ (i : ℕ) := by
  obtain ⟨N, hN⟩ := H.basis.matrix_exists_lem_84 fun i => f ^ (i : ℕ)
  refine ⟨N.det, fun T hT e => ?_, fun y => ?_⟩
  · obtain ⟨w, hw, hr⟩ := inj_eq_of_ncard_lem H.pos (H.card_ncard_eq_lem_10 hT)
    have hm : ∀ i, w i ∈ matrix_linear_nonempty_lem_12 φ T := fun i => hr ▸ mem_range_self i
    have hd := matrix_det_eq_of_sum_lem hm hN
    rw [e, zero_mul] at hd
    refine Matrix.det_vandermonde_ne_zero_iff.2
      (fun i j hij => hw ((H.bijOn T hT).injOn (hm i) (hm j) hij) : Function.Injective fun i => w i f) ?_
    rw [← hd]
    congr 1
    ext i a
    simp [Matrix.vandermonde_apply]
  · obtain ⟨q, hq, -⟩ := H.basis y
    refine ⟨fun i => (N.updateRow i q).det, fun z hz => ?_⟩
    obtain ⟨h₁, h₂⟩ := H.point z hz
    have e := congrArg (x z) (matrix_det_prod_eq_lem_72 hN hq)
    rw [sum_eq_lem_2240 h₁, map_mul, core_arithmetic_eq_lem_20908, h₁] at e
    simpa only [map_pow, h₂] using e

theorem IsChart.cont_eq_lem_6 (H : IsChart φ f b u x) (y : B) : ContinuousOn (fun z => x z y) (u.polynomial_rings_mem_of_has_deriv_deriv_lem univ) := by
  obtain ⟨N, hN, hP⟩ := H.mvpoly_poly_ne_zero_lem_194
  obtain ⟨P, hP⟩ := hP y
  have hc : ContinuousOn (fun z : ℂ × ℂ => (∑ i, (P i).eval z.1 * z.2 ^ (i : ℕ)) / N.eval z.1) (u.polynomial_rings_mem_of_has_deriv_deriv_lem univ) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => hN _ hz.2.1
  exact hc.congr fun z hz => (eq_div_iff (hN _ hz.2.1)).2 ((mul_comm _ _).trans (hP z hz))

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
