import Proofs.PolynomialRings.LinearRecurrenceNs130LinearRecurrenceNs38
import Proofs.LinearRecurrence.LinearRecurrenceNs130MvpolyPolyIff

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : Plane k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}


theorem mvpoly_poly_exists_lem_22 (hL : CoreArithmeticNs134) (hF : IsSeparableNatDegEventuallyPred) (hG : IsCoeffNeZeroPred) {γ : ℕ} (hB : CoreArithmeticEchelonNs B γ) (hk : 0 < k)
    (hφ : CoreArithmeticEchelonNs2 k φ.1) (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) (he : coeff_tot_deg_le_of_abs_lem u.1 φ f = 0) (hN : IsIntegrallyClosed B)
    (hb : LinearRecurrenceNs4 φ b) : ∃ (Δ : MvPolynomial (Fin 1) ℂ) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), LinearRecurrenceNs38 φ f b u Δ x := by
  obtain ⟨Δ, x, hs, IsPolyCoeffNatDegLePred6, hx, -, hreg⟩ := hG B γ k d φ f u hB hk hφ hf he hN
  have H := linear_recurrence_prop_lem_104 hF hB hk hφ hf he hb hx
  refine ⟨Δ, x, H, hs, fun ξ => ⟨fun h => ?_, fun h => ?_⟩, hreg⟩
  · have hn := (hL.deriv_sum_eq_of_analytic_lem 1 _ _ hs).2.1 ξ h
    rw [linear_recurrence_eq_of_mvpoly_poly_lem_10, IsPolyCoeffNatDegLePred6] at hn
    obtain ⟨z, hz⟩ := nonempty_of_ncard_ne_zero (hn.trans_gt hk).ne'
    exact hz.1 ▸ hz.2.1
  · obtain ⟨w, hw⟩ := nonempty_of_ncard_ne_zero ((H.card_ncard_eq_lem_10 h).trans_gt hk).ne'
    obtain ⟨z, hz, -⟩ := (H.linear_recurrence_prop_of_separable_lem_14 h).surjOn hw
    have hz' : z ∈ (tensorLiouvilleDef_92 u Δ).abs_le_lem_6 ξ := linear_recurrence_eq_of_mvpoly_poly_lem_10 u Δ ξ ▸ hz
    exact hz'.2 ▸ hs.2.1 z hz'.1

theorem LinearRecurrenceNs38.deg_ne_lem (H : LinearRecurrenceNs38 φ f b u Δ x) (hL : CoreArithmeticNs134) : (tensorLiouvilleDef_92 u Δ).deg_ne_lem = k := by
  obtain ⟨T, hT⟩ := H.cofinite.exists
  rw [← (hL.deriv_sum_eq_of_analytic_lem 1 _ _ H.MatrixLinearNs2798).2.1 (fun _ => T) ((H.abelianHeightsDef_224 _).2 hT), linear_recurrence_eq_of_mvpoly_poly_lem_10, (H.linear_recurrence_prop_of_separable_lem_14 hT).ncard_eq,
    H.card_ncard_eq_lem_10 hT]

private theorem LinearRecurrenceNs38.mvpoly_poly_card_eq_zero_lem (H : LinearRecurrenceNs38 φ f b u Δ x) (hE : IsMvpolyPolyContEventuallyPred2) {l : ℕ}
    {β' : Fin l → Option ℂ} {e : Fin l → ℕ} {σ : Fin l → ℂ → ℂ × ℂ} {r : ℝ} (h : (tensorLiouvilleDef_92 u Δ).IsConvexMeasurePropPred2 β' e σ r) (β : ℂ) :
    u.IsCardEventuallyPred2 β (if MvPolynomial.eval (fun _ => β) Δ = 0 then Finset.card {i | β' i = some β} else k) := by
  refine hE k d u _ (tensorLiouvilleDef_92 u Δ) Prod.snd l β' e σ r H.pos H.MatrixLinearNs2798 h continuousOn_snd
    (H.cofinite.mono fun T hT => ?_) β
  rw [linear_recurrence_eq_of_mvpoly_poly_lem_10]
  exact ((H.bijOn T hT).comp (H.linear_recurrence_prop_of_separable_lem_14 hT)).congr fun z hz => (H.point z ⟨mem_univ _, hz.2⟩).2

private theorem linear_recurrence_eq_of_mvpoly_poly_lem_12 {X ι : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {β' : ι → Option ℂ} {e : ι → ℕ}
    {σ : ι → ℂ → X} {r : ℝ} (h : C.IsConvexMeasurePropPred2 β' e σ r) {β : ℂ} (hβ : MvPolynomial.eval (fun _ => β) C.Δ = 0) {i : ι}
    {s : ℂ} (hs : s ∈ IsNormAbsNeZeroPred2 (e i) r) (hz : C.p (σ i s) 0 ∈ ball β r) : β' i = some β := by
  obtain ⟨-, hb, -, hp⟩ := h.2.2.1 i
  rw [(hp s hs).2, mem_ball_iff_norm] at hz
  obtain ⟨h₁, h₂⟩ := h.2.1 β hβ
  cases hi : β' i with
  | none =>
    rw [hi] at hz
    have h₃ : r⁻¹ < ‖(s ^ e i)⁻¹‖ := by
      rw [norm_inv, norm_pow]
      exact inv_strictAnti₀ (pow_pos (norm_pos_iff.2 hs.1) _) hs.2
    simp only [convexMeasureDef_864, Option.elim] at hz
    linarith [norm_le_norm_add_norm_sub' (s ^ e i)⁻¹ β]
  | some c =>
    rw [hi] at hz
    by_contra coeff_ne_zero_of_val_lem
    have h₃ := h₂ c (hb c hi) fun h => coeff_ne_zero_of_val_lem (congrArg some h)
    have h₄ := norm_sub_le (c + s ^ e i - β) (s ^ e i)
    rw [add_sub_right_comm, add_sub_cancel_right, ← add_sub_right_comm, norm_pow] at h₄
    simp only [convexMeasureDef_864, Option.elim] at hz
    linarith [hs.2]

theorem LinearRecurrenceNs38.linear_recurrence_prop_of_separable_lem_6 (H : LinearRecurrenceNs38 φ f b u Δ x) (hL : CoreArithmeticNs134) (hE : IsMvpolyPolyContEventuallyPred2) {β : ℂ}
    (hβ : (u.F β).Separable) : u.IsCardEventuallyPred2 β k := by
  obtain ⟨l, β', e, σ, r, h⟩ := hL.coreArithmeticDef_324 _ _ H.MatrixLinearNs2798
  simpa only [ite_eq_right ((H.abelianHeightsDef_224 fun _ => β).2 hβ)] using H.mvpoly_poly_card_eq_zero_lem hE h β

private theorem LinearRecurrenceNs38.linear_recurrence_eq_of_mvpoly_poly_lem (H : LinearRecurrenceNs38 φ f b u Δ x) (hL : CoreArithmeticNs134) {l : ℕ} {β' : Fin l → Option ℂ}
    {e : Fin l → ℕ} {σ : Fin l → ℂ → ℂ × ℂ} {r : ℝ} (h : (tensorLiouvilleDef_92 u Δ).IsConvexMeasurePropPred2 β' e σ r) {β : ℂ}
    (h0 : MvPolynomial.eval (fun _ => β) Δ = 0) :
    ComplexAnalyticNs56 u Δ β (fun i : {i // β' i = some β} => e i) (fun i => σ i) r where
  pos := h.1
  index_pos i := (h.2.2.1 i).1
  sum := by
    rw [← H.deg_ne_lem hL, ← (hL.val_fld_3106 _ _ l β' e σ r H.MatrixLinearNs2798 h).2.2.2.2.2.1 (some β) fun c hc => Option.some.inj hc ▸ h0]
    exact (Finset.sum_subtype _ (by simp) e).symm
  mem i s hs := by
    have := (h.2.2.1 i).2.2.2 s hs
    rwa [i.2] at this
  unique z hz := by
    obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, hu⟩ := h.2.2.2 z ⟨mem_univ _, hz.2⟩ (Or.inr ⟨β, h0, mem_ball_iff_norm.1 hz.1⟩)
    refine ⟨(⟨i, linear_recurrence_eq_of_mvpoly_poly_lem_12 h h0 hs hz.1⟩, s), ⟨hs, rfl⟩, fun p hp => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hu (p.1.1, p.2) hp)
    exact Prod.ext (Subtype.ext h₁) h₂
  artin_galois_prop_lem_1672 F hF i := (hL.val_fld_3106 _ _ l β' e σ r H.MatrixLinearNs2798 h).1 F i hF

theorem LinearRecurrenceNs38.CardSeparableStruct (H : LinearRecurrenceNs38 φ f b u Δ x) (hL : CoreArithmeticNs134) (hE : IsMvpolyPolyContEventuallyPred2) {β : ℂ}
    (hβ : ¬ (u.F β).Separable) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (σ : ι → ℂ → ℂ × ℂ) (r : ℝ),
      ComplexAnalyticNs56 u Δ β e σ r ∧ u.IsCardEventuallyPred2 β (Fintype.card ι) := by
  obtain ⟨l, β', e, σ, r, h⟩ := hL.coreArithmeticDef_324 _ _ H.MatrixLinearNs2798
  have h0 : MvPolynomial.eval (fun _ => β) Δ = 0 := by_contra fun h0 => hβ ((H.abelianHeightsDef_224 fun _ => β).1 h0)
  refine ⟨_, _, _, _, r, H.linear_recurrence_eq_of_mvpoly_poly_lem hL h h0, ?_⟩
  have := H.mvpoly_poly_card_eq_zero_lem hE h β
  rwa [ite_eq_left h0, ← Fintype.card_subtype] at this

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
