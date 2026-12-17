import Proofs.Valuation.ValuationFinrankSubmodule4
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291.Height

open Module
open scoped NNReal Classical

namespace FinrankSubmoduleNs8

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

theorem linear_map_eq_lem_29 (hc : AuxNs2638) (X : Frame Ω F) (c n : ℤ) {s : F} (hs0 : s ≠ 0) :
    (X.R n 0).map (LinearMap.mul Ω F s) = X.R (c + n) (-(aux_decl_448 Ω s + c • X.K)) := by
  have hM := hc.aux_sym_7194
  have hI := hc.aux_sym_3971
  have hds : ∀ P : aux_sym_9762 Ω F, (aux_decl_448 Ω s + c • X.K) P = P.aux_sym_61 s + c * X.K P := fun P => by
    simp [aux_sym_171 hc.fld_2726 hs0]
  ext p
  simp only [Submodule.mem_map, LinearMap.mul_apply']
  unfold Frame.R
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [hI] at hq ⊢
    intro P
    have h1 := P.aux_sym_1014 hM ((P.aux_iff_lem_967 hs0).2 le_rfl) (hq P)
    refine P.aux_lem_27824 ?_ h1
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hds,
      add_zero, add_mul]
    omega
  · intro hp
    refine ⟨p / s, ?_, mul_div_cancel₀ p hs0⟩
    rw [hI] at hp ⊢
    intro P
    by_cases hp0 : p = 0
    · simp [hp0, aux_sym_9762.aux_sym_10205]
    have h1 := (P.aux_iff_lem_967 hp0).1 (hp P)
    refine (P.aux_iff_lem_967 (div_ne_zero hp0 hs0)).2 ?_
    rw [P.aux_eq_lem_10546 hM hp0 hs0]
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hds,
      add_zero, add_mul] at h1 ⊢
    omega

end FinrankSubmoduleNs8

open FinrankSubmoduleNs8

theorem aux_lem_30342 : auxDef_4791 := by
  intro hc ha hb hn L Ω F _ _ _ _ _ _ t ht hg C c aux_sym_514 s hs hs0
  have hdl := ha.degree L Ω t ht F F F
  have hI := hc.aux_sym_3971
  obtain ⟨E, hE⟩ : ∃ E : AuxNs84 Ω F, E = aux_decl_448 Ω s + c • C.X.K := ⟨_, rfl⟩
  have h_step_4308 : (0 : AuxNs84 Ω F) ≤ E := Finsupp.le_def.2 fun P => by
    have h1 := (hI Ω F _ s).1 hs P
    rw [P.aux_iff_lem_967 hs0] at h1
    simp only [hE, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, aux_sym_171 hc.fld_2726 hs0,
      Finsupp.coe_zero, Pi.zero_apply, add_zero] at h1 ⊢
    omega
  have h_step_10512 := hc.fld_1093 Ω F C.X
  have aux_sym_8921 : E.aux_sym_377 = c * (2 * aux_sym_2928 Ω F - 2) := by
    rw [hE, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, hc.fld_2902 Ω F s hs0, h_step_10512, zero_add]
  refine ⟨E, h_step_4308, aux_sym_8921, fun n hn2 => ?_⟩
  obtain ⟨h_step_35619, -, -, -, mulC⟩ := hb L Ω F t ht hg C c aux_sym_514
  obtain ⟨aux_sym_6656, -, -, -, -⟩ := hb L Ω F t ht hg C n hn2
  obtain ⟨aux_sym_4105, -, -, -, -⟩ := hb L Ω F t ht hg C (c + n) (by omega)
  have aux_sym_5060 := linear_map_eq_lem_29 hc C.X c n hs0
  rw [← hE] at aux_sym_5060
  have hle : C.X.R (c + n) (-E) ≤ C.X.R (c + n) 0 :=
    aux_le_lem_9854 hI (Finsupp.le_def.2 fun P => by
      have := Finsupp.le_def.1 h_step_4308 P
      simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      omega)
  have aux_sym_6107 : AuxNs1126 (C.ν (c + n)) ((C.X.R n 0).map (LinearMap.mul Ω F s)) := by
    rw [aux_sym_5060]; exact hdl.sub _ _ _ aux_sym_4105 hle
  have bound : ∀ b : aux_sym_3292 L t, ∀ v ∈ C.X.R c 0, ∀ q ∈ C.X.R n 0,
      C.ν (c + n) b (v * q) ≤ C.ν c b v * C.ν n b q := fun b v aux_sym_6589 q hq => (mulC n hn2 b v aux_sym_6589 q hq).1
  have pos : ∀ b : aux_sym_3292 L t, 0 < C.ν c b s := fun b => by
    obtain ⟨r, e, h_step_26873, h_step_2341⟩ := h_step_35619.1 b
    rw [← h_step_26873] at hs
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hs
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact hs0 (by simp [h])
    rw [h_step_2341 a]
    exact lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hi) (Finset.le_sup (Finset.mem_univ i))
  have hml := hdl.map_le (C.ν n) (C.ν (c + n)) (LinearMap.mul Ω F s) (C.X.R n 0) (fun b => C.ν c b s)
    aux_sym_6656 aux_sym_6107 pos (hdl.line (C.ν c) (C.X.R c 0) s h_step_35619 hs hs0).1
    (fun b q hq => by rw [LinearMap.mul_apply']; exact bound b s hs q hq)
  have aux_sym_5181 : C.X.R n 0 ⊓ LinearMap.ker (LinearMap.mul Ω F s) = ⊥ := by
    rw [LinearMap.ker_eq_bot.2 (mul_right_injective₀ hs0), inf_bot_eq]
  rw [aux_sym_5181, (hn L Ω t ht F (C.ν n) (C.X.R n 0) 0 aux_sym_6656).1, aux_sym_5060] at hml
  have hrk := hc.fld_1690 Ω F ((c + n) • C.X.K + -E) (by
    rw [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, AuxNs84.aux_eq_lem_6122, aux_sym_8921, h_step_10512]; nlinarith)
  rw [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, AuxNs84.aux_eq_lem_6122, aux_sym_8921, h_step_10512] at hrk
  have h_step_23646 : (finrank Ω (C.X.R (c + n) (-E)) : ℝ) = (2 * n - 1) * (aux_sym_2928 Ω F - 1) := by
    have h2 : ((finrank Ω (C.X.R (c + n) (-E)) : ℤ) : ℝ) = ((2 * n - 1) * (aux_sym_2928 Ω F - 1) : ℤ) := by
      unfold Frame.R; rw [hrk]; ring_nf
    push_cast at h2
    exact h2
  refine ⟨?_, fun a hna => ?_⟩
  · unfold aux_sym_92 aux_sym_6081
    rw [neg_zero, ← h_step_23646]
    linarith
  · have h_step_54636 := (hn L Ω t ht F (C.ν c) (C.X.R c 0) 0 h_step_35619).2.2.2 s hs hs0
    have hsub : (Ω ∙ s) ≤ C.X.R c 0 := (Submodule.span_singleton_le_iff_mem _ _).2 hs
    have h_step_8861 : AuxNs1126 (C.ν (c + n)) (Submodule.map₂ (LinearMap.mul Ω F) (Ω ∙ s) (C.X.R n 0)) := by
      rw [Submodule.map₂_span_singleton_eq_map]; exact aux_sym_6107
    have aux_sym_4050 := hdl.tensor (C.ν c) (C.ν n) (C.ν (c + n)) (LinearMap.mul Ω F) (Ω ∙ s) (C.X.R n 0) _ _
      (hdl.sub _ _ _ h_step_35619 hsub) aux_sym_6656 h_step_8861
      (fun b v aux_sym_6589 q hq => by rw [LinearMap.mul_apply']; exact bound b v (hsub aux_sym_6589) q hq) h_step_54636 hna
    rwa [Submodule.map₂_span_singleton_eq_map, aux_sym_5060, neg_add_eq_sub] at aux_sym_4050

end aux_sym_5167.AuxNs6291.Height
