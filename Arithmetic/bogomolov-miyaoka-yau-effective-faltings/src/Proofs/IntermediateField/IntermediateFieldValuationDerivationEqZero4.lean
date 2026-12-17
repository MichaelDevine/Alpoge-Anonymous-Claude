import Proofs.Derivation.DerivationMatrixDet33

namespace aux_sym_5167.AuxNs6291.AuxNs253

open IntermediateField
open scoped NNReal Classical

namespace IntermediateFieldValuationNs49

theorem aux_eq_zero_lem_178 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [CharZero L] (b : aux_sym_3292 L t) (q : ℚ)
    (h : b.1 (q : Ω) < 1) : q = 0 := by
  by_contra hq
  have := b.2.1 (q : L) (Rat.cast_ne_zero.mpr hq)
  rw [map_ratCast] at this
  rw [this] at h
  exact lt_irrefl _ h

theorem aux_lem_269 {Ω : Type} [Field Ω] (v : Valuation Ω ℝ≥0) {x y : Ω} (hx : v x < 1) (hy : v y < 1) :
    v (x - y) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem aux_lem_361 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : AuxNs311 L t) (b : aux_sym_3292 L t)
    (τ : Ω) (ρ ρ' : ℚ) (h : algHomDef_189 b τ ρ) (h' : algHomDef_189 b τ ρ') : ρ = ρ' := by
  haveI := hB.char
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have key : ∀ x : Ω, b.1 (x - ρ) < 1 → b.1 (x - ρ') < 1 → ρ = ρ' := fun x h1 h2 => by
    have := aux_lem_269 b.1 h2 h1
    rw [show x - (ρ' : Ω) - (x - ρ) = ((ρ - ρ' : ℚ) : Ω) by push_cast; ring] at this
    exact sub_eq_zero.mp (aux_eq_zero_lem_178 b _ this)
  rcases b.2.2 with hi | ⟨c, hc⟩
  · exact key _ (h.1 hi) (h'.1 hi)
  · exact key _ (h.2 c hc) (h'.2 c hc)

end IntermediateFieldValuationNs49

set_option maxHeartbeats 2000000 in
open IntermediateFieldValuationNs49 in
theorem aux_lem_24781 : auxDef_11324 := by
  intro aux_sym_5538 aux_sym_3033 L Ω _ _ _ t hB τ φ hφ
  have aux_sym_9774 := aux_sym_3033.mean L Ω t hB
  haveI := hB.char
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  refine ⟨fun b ρ hρ => aux_lem_361 hB b τ ρ (φ b) hρ (hφ b), ?_⟩
  obtain ⟨N, -, hs, -⟩ := aux_sym_9774.level ⟨⊥, inferInstance⟩ {τ}
  have hτ : τ ∈ N.1 := hs _ (by simp)
  have ht : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  obtain ⟨h_step_25907, π, hsurj, -, hlg, aux_sym_4595, hK⟩ := aux_sym_9774.aux_sym_7738 N
  letI := h_step_25907
  set aux_sym_10779 : N.1 := ⟨t, ht⟩ with h_step_10498
  set h_step_33159 : N.1 := ⟨τ, hτ⟩ with h_step_42157
  have hnc : ∀ c : L, aux_sym_10779 ≠ algebraMap L N.1 c := fun c h => hB.trans (by
    have : t = algebraMap L Ω c := congrArg Subtype.val h
    rw [this]; exact isAlgebraic_algebraMap c)
  have aux_sym_9449 : aux_sym_10779 ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  obtain ⟨D, hD⟩ := aux_sym_5538.aux_sym_4124 L N.1 aux_sym_10779 hnc
  set X : Frame L N.1 := ⟨aux_sym_10779, D, hD⟩ with hX
  have hKX := hK X rfl
  have loc : ∀ b : aux_sym_3292 L t, ∃ m : ℤ, ((φ b * m : ℚ) : L) = X.aux_sym_81 (π b) h_step_33159 ∧ (m : ℝ) * b.aux_sym_303 N = 1 := by
    intro b
    have hu := (aux_sym_9774.aux_sym_4795 N b).1
    set P := π b with hP
    have bpos : ∀ x : N.1, x ≠ 0 → (0 : ℝ) < b.1 (x : Ω) := fun x hx => by
      have : b.1 (x : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hx (Subtype.ext h))
      exact_mod_cast pos_iff_ne_zero.mpr this
    have h_step_28012 : ∀ x : N.1, b.1 (x : Ω) < 1 → P.aux_decl_218 1 x := fun x h => by
      by_cases hx : x = 0
      · exact Or.inl hx
      · right
        have hl := Real.log_neg (bpos x hx) (by exact_mod_cast h)
        have e := hlg b x
        unfold aux_sym_6360 at e
        have : (0 : ℝ) < P.aux_sym_61 x := by
          by_contra hh; push_neg at hh; nlinarith
        exact_mod_cast (show (0 : ℤ) < P.aux_sym_61 x by exact_mod_cast this)
    have fin : ∀ (s h : N.1) (K0 : ℤ), s ≠ 0 → h_step_33159 = (algebraMap L N.1 (φ b : L) + h) * (D s / s) → P.aux_decl_218 1 h →
        P.aux_decl_218 (-K0 - 1) (D s / s) → X.K P = K0 → aux_sym_6360 (b.1 (s : Ω)) = 1 →
        ∃ m : ℤ, ((φ b * m : ℚ) : L) = X.aux_sym_81 P h_step_33159 ∧ (m : ℝ) * b.aux_sym_303 N = 1 := by
      intro s h K0 hs0 h_step_1097 hh hw hK0 hls
      refine ⟨P.aux_sym_61 s, ?_, ?_⟩
      · have hreg : X.aux_sym_81 P (h * (D s / s)) = 0 := by
          apply aux_sym_5538.fld_2770 L N.1 X P
          have := aux_sym_9762.aux_sym_1014 P aux_sym_5538.aux_sym_7194 hh hw
          rw [hK0]; convert this using 1; ring
        have aux_sym_5417 : X.aux_sym_81 P (X.D s / s) = (P.aux_sym_61 s : L) := aux_sym_5538.fld_1103 L N.1 X P s hs0
        rw [h_step_1097, add_mul, (aux_sym_5538.fld_2548 L N.1 X P _ _ 0).1, (aux_sym_5538.fld_2548 L N.1 X P (D s / s) 0 (φ b : L)).2,
          hreg, add_zero]
        rw [show X.D = D from rfl] at aux_sym_5417
        rw [aux_sym_5417]; push_cast; ring
      · rw [← hls, hlg b s]
    rcases b.2.2 with hi | ⟨c, hc⟩
    ·
      set s : N.1 := aux_sym_10779⁻¹ with h_step_2211
      have hs0 : s ≠ 0 := inv_ne_zero aux_sym_9449
      have hDs : D s / s = -s := by
        rw [h_step_2211, Derivation.leibniz_inv, hD, smul_eq_mul, mul_one]
        field_simp
      have hls : aux_sym_6360 (b.1 (s : Ω)) = 1 := by
        rw [h_step_2211, show ((aux_sym_10779⁻¹ : N.1) : Ω) = t⁻¹ from rfl, map_inv₀]
        unfold aux_sym_6360 at hi ⊢
        rw [NNReal.coe_inv, Real.log_inv]; linarith
      set m := P.aux_sym_61 s with hm
      have h_step_53620 : (m : ℝ) * b.aux_sym_303 N = 1 := by rw [← hls, hlg b s]
      have h_step_15930 := hKX b
      rw [hi] at h_step_15930
      have h_step_38958 : X.K P = -m - 1 := by
        have : ((X.K P : ℤ) : ℝ) * b.aux_sym_303 N = ((-m - 1 : ℤ) : ℝ) * b.aux_sym_303 N := by
          push_cast; rw [h_step_15930]; norm_num; nlinarith
        exact_mod_cast mul_right_cancel₀ (ne_of_gt hu) this
      refine fin s (-aux_sym_10779 * h_step_33159 - algebraMap L N.1 (φ b : L)) (-m - 1) hs0 ?_ ?_ ?_ h_step_38958 hls
      · rw [hDs, h_step_2211]; field_simp; ring
      · apply h_step_28012
        have := (hφ b).1 hi
        rw [← map_ratCast (algebraMap L Ω)] at this
        exact this
      · rw [hDs]
        refine (aux_sym_9762.aux_iff_lem_967 P (neg_ne_zero.mpr hs0)).mpr ?_
        rw [aux_sym_9762.aux_sym_285 P aux_sym_5538.aux_sym_7194]; omega
    ·
      set s : N.1 := aux_sym_10779 - algebraMap L N.1 c with h_step_2211
      have hs0 : s ≠ 0 := fun h => hnc c (sub_eq_zero.mp h)
      have hDs : D s / s = 1 / s := by
        rw [h_step_2211, map_sub, hD, Derivation.map_algebraMap, sub_zero]
      have hls : aux_sym_6360 (b.1 (s : Ω)) = 1 := hc
      set m := P.aux_sym_61 s with hm
      have h_step_53620 : (m : ℝ) * b.aux_sym_303 N = 1 := by rw [← hls, hlg b s]
      have hbt : 0 ≤ aux_sym_6360 (b.1 t) := by
        have h1 : b.1 (t - algebraMap L Ω c) < 1 := by
          have hp := bpos s hs0
          have : Real.log (b.1 (s : Ω)) = -1 := by unfold aux_sym_6360 at hls; linarith
          have h2 : (b.1 (s : Ω) : ℝ) < 1 := by
            rw [← Real.exp_log hp, this, ← Real.exp_zero, Real.exp_lt_exp]; norm_num
          exact_mod_cast h2
        have h2 : b.1 (algebraMap L Ω c) ≤ 1 := by
          by_cases hc0 : c = 0
          · rw [hc0, map_zero, map_zero]; exact zero_le_one
          · rw [b.2.1 c hc0]
        have h3 : b.1 t ≤ 1 := by
          have := Valuation.map_add b.1 (t - algebraMap L Ω c) (algebraMap L Ω c)
          rw [sub_add_cancel] at this
          exact le_trans this (max_le h1.le h2)
        unfold aux_sym_6360
        have : Real.log (b.1 t) ≤ 0 := Real.log_nonpos (by positivity) (by exact_mod_cast h3)
        linarith
      have h_step_15930 := hKX b
      rw [min_eq_left hbt] at h_step_15930
      have h_step_38958 : X.K P = m - 1 := by
        have : ((X.K P : ℤ) : ℝ) * b.aux_sym_303 N = ((m - 1 : ℤ) : ℝ) * b.aux_sym_303 N := by
          push_cast; rw [h_step_15930]; nlinarith
        exact_mod_cast mul_right_cancel₀ (ne_of_gt hu) this
      refine fin s (s * h_step_33159 - algebraMap L N.1 (φ b : L)) (m - 1) hs0 ?_ ?_ ?_ h_step_38958 hls
      · rw [hDs]; field_simp; ring
      · apply h_step_28012
        have := (hφ b).2 c hc
        rw [← map_ratCast (algebraMap L Ω)] at this
        exact this
      · rw [hDs]
        refine (aux_sym_9762.aux_iff_lem_967 P (one_div_ne_zero hs0)).mpr ?_
        rw [one_div, aux_sym_9762.aux_eq_lem_15486 P aux_sym_5538.aux_sym_7194 hs0]; omega
  choose m hm using loc
  set aux_sym_9583 := Function.surjInv hsurj with h_step_29513
  set r : aux_sym_9762 L N.1 → ℚ := fun P => φ (aux_sym_9583 P) * m (aux_sym_9583 P) with hr
  have hres : ∀ P, (r P : L) = X.aux_sym_81 P h_step_33159 := fun P => by
    have e := (hm (aux_sym_9583 P)).1
    rw [Function.surjInv_eq hsurj P] at e
    exact e
  have aux_sym_9763 : ∀ b, r (π b) = φ b * m b := fun b =>
    Rat.cast_injective ((hres (π b)).trans (hm b).1.symm)
  have h_step_16293 : ∀ b, (φ b : ℝ) = (r (π b) : ℝ) * b.aux_sym_303 N := fun b => by
    rw [aux_sym_9763 b]; push_cast; rw [mul_assoc, (hm b).2, mul_one]
  obtain ⟨S, hS0, h_step_53826⟩ := aux_sym_5538.fld_1305 L N.1 X h_step_33159
  have supp : ∀ P, (fun P => (r P : ℝ)) P ≠ 0 → P ∈ S := fun P hP => by
    by_contra h_step_32314
    apply hP
    have := hS0 P h_step_32314
    rw [← hres P] at this
    simp only [Rat.cast_eq_zero] at this ⊢
    exact this
  set ψ : aux_sym_9762 L N.1 →₀ ℝ := Finsupp.onFinset S (fun P => (r P : ℝ)) supp with hψ
  have h_step_1255 : (fun b => (φ b : ℝ)) = fun b => ψ (π b) * b.aux_sym_303 N := funext fun b => by
    rw [hψ, Finsupp.onFinset_apply, h_step_16293 b]
  rw [h_step_1255]
  refine ⟨(aux_sym_4595 ψ).1, ?_⟩
  rw [(aux_sym_4595 ψ).2, hψ, Finsupp.onFinset_sum _ (fun _ => rfl)]
  have h_step_9408 : ((∑ P ∈ S, r P : ℚ) : L) = 0 := by
    rw [Rat.cast_sum, Finset.sum_congr rfl (fun P _ => hres P)]
    exact h_step_53826
  have h0 : ∑ P ∈ S, r P = 0 := by exact_mod_cast h_step_9408
  rw [show ∑ P ∈ S, (r P : ℝ) = ((∑ P ∈ S, r P : ℚ) : ℝ) by push_cast; rfl, h0]
  simp

end aux_sym_5167.AuxNs6291.AuxNs253
