import Proofs.MatrixLinear.HeightDiffDerivSum
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Height

open Module
open scoped NNReal Classical

namespace MatrixLinearNs1386

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]

theorem matrix_linear_eq_lem_6382 (hc : LinearRecurrenceNs64) (X : Frame Ω F) (c n : ℤ) {s : F} (hs0 : s ≠ 0) :
    (X.R n 0).map (LinearMap.mul Ω F s) = X.R (c + n) (-(core_arithmetic_eq_lem_300 Ω s + c • X.K)) := by
  have hM := hc.val_eq_lem_308
  have hI := hc.val_fld_2362
  have hds : ∀ P : Place Ω F, (core_arithmetic_eq_lem_300 Ω s + c • X.K) P = P.nat_deg_exists_lem s + c * X.K P := fun P => by
    simp [supp_eq_lem hc.val_fld_6160 hs0]
  ext p
  simp only [Submodule.mem_map, LinearMap.mul_apply']
  unfold Frame.R
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [hI] at hq ⊢
    intro P
    have h1 := P.matrix_linear_le_lem_176 hM ((P.matrix_linear_iff_lem_570 hs0).2 le_rfl) (hq P)
    refine P.sum_mem_lem_1812 ?_ h1
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hds,
      add_zero, add_mul]
    omega
  · intro hp
    refine ⟨p / s, ?_, mul_div_cancel₀ p hs0⟩
    rw [hI] at hp ⊢
    intro P
    by_cases hp0 : p = 0
    · simp [hp0, Place.matrix_linear_le_lem_2294]
    have h1 := (P.matrix_linear_iff_lem_570 hp0).1 (hp P)
    refine (P.matrix_linear_iff_lem_570 (div_ne_zero hp0 hs0)).2 ?_
    rw [P.sum_prod_ne_zero_lem_10 hM hp0 hs0]
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hds,
      add_zero, add_mul] at h1 ⊢
    omega

end MatrixLinearNs1386

open MatrixLinearNs1386

theorem matrix_linear_eq_lem_12796 : IsMatrixLinearEqPred616 := by
  intro hc ha hb hn L Ω F _ _ _ _ _ _ t ht hg C c norm_le_lem_26 s hs hs0
  have hdl := ha.degree L Ω t ht F F F
  have hI := hc.val_fld_2362
  obtain ⟨E, hE⟩ : ∃ E : SchemesCurvesNs8 Ω F, E = core_arithmetic_eq_lem_300 Ω s + c • C.X.K := ⟨_, rfl⟩
  have h_step_hyp_4904 : (0 : SchemesCurvesNs8 Ω F) ≤ E := Finsupp.le_def.2 fun P => by
    have h1 := (hI Ω F _ s).1 hs P
    rw [P.matrix_linear_iff_lem_570 hs0] at h1
    simp only [hE, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, supp_eq_lem hc.val_fld_6160 hs0,
      Finsupp.coe_zero, Pi.zero_apply, add_zero] at h1 ⊢
    omega
  have h_deg_hyp_8 := hc.val_fld_2456 Ω F C.X
  have IsPolyCoeffNatDegLePred6 : E.deg_ne_lem = c * (2 * genus Ω F - 2) := by
    rw [hE, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, hc.val_fld_6542 Ω F s hs0, h_deg_hyp_8, zero_add]
  refine ⟨E, h_step_hyp_4904, IsPolyCoeffNatDegLePred6, fun n hn2 => ?_⟩
  obtain ⟨h_step_hyp_40354, -, -, -, mulC⟩ := hb L Ω F t ht hg C c norm_le_lem_26
  obtain ⟨polynomial_rings_eq_lem_4384, -, -, -, -⟩ := hb L Ω F t ht hg C n hn2
  obtain ⟨core_arithmetic_eq_lem_9348, -, -, -, -⟩ := hb L Ω F t ht hg C (c + n) (by omega)
  have mvpoly_poly_coeff_eq_lem_106 := matrix_linear_eq_lem_6382 hc C.X c n hs0
  rw [← hE] at mvpoly_poly_coeff_eq_lem_106
  have hle : C.X.R (c + n) (-E) ≤ C.X.R (c + n) 0 :=
    artin_galois_le_lem_3462 hI (Finsupp.le_def.2 fun P => by
      have := Finsupp.le_def.1 h_step_hyp_4904 P
      simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      omega)
  have matrix_linear_eq_lem_7684 : MatrixLinearLocalNs (C.ν (c + n)) ((C.X.R n 0).map (LinearMap.mul Ω F s)) := by
    rw [mvpoly_poly_coeff_eq_lem_106]; exact hdl.sub _ _ _ core_arithmetic_eq_lem_9348 hle
  have bound : ∀ b : ArtinGaloisDefsNs6 L t, ∀ v ∈ C.X.R c 0, ∀ q ∈ C.X.R n 0,
      C.ν (c + n) b (v * q) ≤ C.ν c b v * C.ν n b q := fun b v core_arithmetic_eq_lem_15176 q hq => (mulC n hn2 b v core_arithmetic_eq_lem_15176 q hq).1
  have pos : ∀ b : ArtinGaloisDefsNs6 L t, 0 < C.ν c b s := fun b => by
    obtain ⟨r, e, h_mem_hyp_2074, h_step_hyp_2712⟩ := h_step_hyp_40354.1 b
    rw [← h_mem_hyp_2074] at hs
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hs
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact hs0 (by simp [h])
    rw [h_step_hyp_2712 a]
    exact lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hi) (Finset.le_sup (Finset.mem_univ i))
  have hml := hdl.map_le (C.ν n) (C.ν (c + n)) (LinearMap.mul Ω F s) (C.X.R n 0) (fun b => C.ν c b s)
    polynomial_rings_eq_lem_4384 matrix_linear_eq_lem_7684 pos (hdl.line (C.ν c) (C.X.R c 0) s h_step_hyp_40354 hs hs0).1
    (fun b q hq => by rw [LinearMap.mul_apply']; exact bound b s hs q hq)
  have det_exists_lem_30 : C.X.R n 0 ⊓ LinearMap.ker (LinearMap.mul Ω F s) = ⊥ := by
    rw [LinearMap.ker_eq_bot.2 (mul_right_injective₀ hs0), inf_bot_eq]
  rw [det_exists_lem_30, (hn L Ω t ht F (C.ν n) (C.X.R n 0) 0 polynomial_rings_eq_lem_4384).1, mvpoly_poly_coeff_eq_lem_106] at hml
  have hrk := hc.val_fld_3828 Ω F ((c + n) • C.X.K + -E) (by
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, SchemesCurvesNs8.matrix_linear_eq_lem_5160, IsPolyCoeffNatDegLePred6, h_deg_hyp_8]; nlinarith)
  rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, SchemesCurvesNs8.matrix_linear_eq_lem_5160, IsPolyCoeffNatDegLePred6, h_deg_hyp_8] at hrk
  have h_finrank_eq_hyp_18 : (finrank Ω (C.X.R (c + n) (-E)) : ℝ) = (2 * n - 1) * (genus Ω F - 1) := by
    have h2 : ((finrank Ω (C.X.R (c + n) (-E)) : ℤ) : ℝ) = ((2 * n - 1) * (genus Ω F - 1) : ℤ) := by
      unfold Frame.R; rw [hrk]; ring_nf
    push_cast at h2
    exact h2
  refine ⟨?_, fun a hna => ?_⟩
  · unfold matrix_linear_le_lem_12 submoduleDef_186
    rw [neg_zero, ← h_finrank_eq_hyp_18]
    linarith
  · have h_eq_hyp_9572 := (hn L Ω t ht F (C.ν c) (C.X.R c 0) 0 h_step_hyp_40354).2.2.2 s hs hs0
    have hsub : (Ω ∙ s) ≤ C.X.R c 0 := (Submodule.span_singleton_le_iff_mem _ _).2 hs
    have h_step_hyp_10072 : MatrixLinearLocalNs (C.ν (c + n)) (Submodule.map₂ (LinearMap.mul Ω F) (Ω ∙ s) (C.X.R n 0)) := by
      rw [Submodule.map₂_span_singleton_eq_map]; exact matrix_linear_eq_lem_7684
    have polynomial_rings_eq_lem_2624 := hdl.tensor (C.ν c) (C.ν n) (C.ν (c + n)) (LinearMap.mul Ω F) (Ω ∙ s) (C.X.R n 0) _ _
      (hdl.sub _ _ _ h_step_hyp_40354 hsub) polynomial_rings_eq_lem_4384 h_step_hyp_10072
      (fun b v core_arithmetic_eq_lem_15176 q hq => by rw [LinearMap.mul_apply']; exact bound b v (hsub core_arithmetic_eq_lem_15176) q hq) h_eq_hyp_9572 hna
    rwa [Submodule.map₂_span_singleton_eq_map, mvpoly_poly_coeff_eq_lem_106, neg_add_eq_sub] at polynomial_rings_eq_lem_2624

end Arithmetic2.CoreArithmeticNs3662.Height
