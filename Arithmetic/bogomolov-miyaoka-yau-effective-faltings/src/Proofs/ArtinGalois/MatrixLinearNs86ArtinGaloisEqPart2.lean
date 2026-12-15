import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open IntermediateField
open scoped NNReal Classical

namespace ArtinGaloisNs2202

theorem artin_galois_eq_zero_lem_52 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [CharZero L] (b : ArtinGaloisDefsNs6 L t) (q : ℚ)
    (h : b.1 (q : Ω) < 1) : q = 0 := by
  by_contra hq
  have := b.2.1 (q : L) (Rat.cast_ne_zero.mpr hq)
  rw [map_ratCast] at this
  rw [this] at h
  exact lt_irrefl _ h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_4 {Ω : Type} [Field Ω] (v : Valuation Ω ℝ≥0) {x y : Ω} (hx : v x < 1) (hy : v y < 1) :
    v (x - y) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem matrix_linear_eq_of_mvpoly_poly_lem_8 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : CoreArithmeticValuesNs L t) (b : ArtinGaloisDefsNs6 L t)
    (τ : Ω) (ρ ρ' : ℚ) (h : IsCoreArithmeticLtPred66 b τ ρ) (h' : IsCoreArithmeticLtPred66 b τ ρ') : ρ = ρ' := by
  haveI := hB.char
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have key : ∀ x : Ω, b.1 (x - ρ) < 1 → b.1 (x - ρ') < 1 → ρ = ρ' := fun x h1 h2 => by
    have := polynomial_rings_prop_of_mvpoly_poly_lem_4 b.1 h2 h1
    rw [show x - (ρ' : Ω) - (x - ρ) = ((ρ - ρ' : ℚ) : Ω) by push_cast; ring] at this
    exact sub_eq_zero.mp (artin_galois_eq_zero_lem_52 b _ this)
  rcases b.2.2 with hi | ⟨c, hc⟩
  · exact key _ (h.1 hi) (h'.1 hi)
  · exact key _ (h.2 c hc) (h'.2 c hc)

end ArtinGaloisNs2202

set_option maxHeartbeats 2000000 in
open ArtinGaloisNs2202 in
theorem artin_galois_eq_lem_7768 : IsMatrixLinearEqPred1594 := by
  intro CoreArithmeticNs2082 IsCoreArithmeticLePred128 L Ω _ _ _ t hB τ φ hφ
  have IsExpNormAbsExistsPred2 := IsCoreArithmeticLePred128.mean L Ω t hB
  haveI := hB.char
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  refine ⟨fun b ρ hρ => matrix_linear_eq_of_mvpoly_poly_lem_8 hB b τ ρ (φ b) hρ (hφ b), ?_⟩
  obtain ⟨N, -, hs, -⟩ := IsExpNormAbsExistsPred2.level ⟨⊥, inferInstance⟩ {τ}
  have hτ : τ ∈ N.1 := hs _ (by simp)
  have ht : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  obtain ⟨h_mem_hyp_2010, π, hsurj, -, hlg, polynomial_rings_eq_of_mvpoly_poly_lem_560, hK⟩ := IsExpNormAbsExistsPred2.card_le_lem_860 N
  letI := h_mem_hyp_2010
  set core_arithmetic_eq_lem_25240 : N.1 := ⟨t, ht⟩ with h_eq_hyp_1834
  set h_step_hyp_37566 : N.1 := ⟨τ, hτ⟩ with h_le_hyp_11726
  have hnc : ∀ c : L, core_arithmetic_eq_lem_25240 ≠ algebraMap L N.1 c := fun c h => hB.trans (by
    have : t = algebraMap L Ω c := congrArg Subtype.val h
    rw [this]; exact isAlgebraic_algebraMap c)
  have matrix_linear_exists_lem_1318 : core_arithmetic_eq_lem_25240 ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  obtain ⟨D, hD⟩ := CoreArithmeticNs2082.val_fld_2444 L N.1 core_arithmetic_eq_lem_25240 hnc
  set X : Frame L N.1 := ⟨core_arithmetic_eq_lem_25240, D, hD⟩ with hX
  have hKX := hK X rfl
  have loc : ∀ b : ArtinGaloisDefsNs6 L t, ∃ m : ℤ, ((φ b * m : ℚ) : L) = X.tensor_liouville_le_lem_2 (π b) h_step_hyp_37566 ∧ (m : ℝ) * b.tensor_liouville_prop_lem_2 N = 1 := by
    intro b
    have hu := (IsExpNormAbsExistsPred2.deriv_norm_eventually_lem N b).1
    set P := π b with hP
    have bpos : ∀ x : N.1, x ≠ 0 → (0 : ℝ) < b.1 (x : Ω) := fun x hx => by
      have : b.1 (x : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hx (Subtype.ext h))
      exact_mod_cast pos_iff_ne_zero.mpr this
    have h_step_hyp_31764 : ∀ x : N.1, b.1 (x : Ω) < 1 → P.suppSumProdDef 1 x := fun x h => by
      by_cases hx : x = 0
      · exact Or.inl hx
      · right
        have hl := Real.log_neg (bpos x hx) (by exact_mod_cast h)
        have e := hlg b x
        unfold matrixLinearDef_900 at e
        have : (0 : ℝ) < P.nat_deg_exists_lem x := by
          by_contra hh; push_neg at hh; nlinarith
        exact_mod_cast (show (0 : ℤ) < P.nat_deg_exists_lem x by exact_mod_cast this)
    have fin : ∀ (s h : N.1) (K0 : ℤ), s ≠ 0 → h_step_hyp_37566 = (algebraMap L N.1 (φ b : L) + h) * (D s / s) → P.suppSumProdDef 1 h →
        P.suppSumProdDef (-K0 - 1) (D s / s) → X.K P = K0 → matrixLinearDef_900 (b.1 (s : Ω)) = 1 →
        ∃ m : ℤ, ((φ b * m : ℚ) : L) = X.tensor_liouville_le_lem_2 P h_step_hyp_37566 ∧ (m : ℝ) * b.tensor_liouville_prop_lem_2 N = 1 := by
      intro s h K0 hs0 h_step_hyp_1286 hh hw hK0 hls
      refine ⟨P.nat_deg_exists_lem s, ?_, ?_⟩
      · have hreg : X.tensor_liouville_le_lem_2 P (h * (D s / s)) = 0 := by
          apply CoreArithmeticNs2082.val_fld_6264 L N.1 X P
          have := Place.matrix_linear_le_lem_176 P CoreArithmeticNs2082.val_eq_lem_308 hh hw
          rw [hK0]; convert this using 1; ring
        have diff_on_diff_exists_lem_8 : X.tensor_liouville_le_lem_2 P (X.D s / s) = (P.nat_deg_exists_lem s : L) := CoreArithmeticNs2082.val_fld_2478 L N.1 X P s hs0
        rw [h_step_hyp_1286, add_mul, (CoreArithmeticNs2082.val_fld_5768 L N.1 X P _ _ 0).1, (CoreArithmeticNs2082.val_fld_5768 L N.1 X P (D s / s) 0 (φ b : L)).2,
          hreg, add_zero]
        rw [show X.D = D from rfl] at diff_on_diff_exists_lem_8
        rw [diff_on_diff_exists_lem_8]; push_cast; ring
      · rw [← hls, hlg b s]
    rcases b.2.2 with hi | ⟨c, hc⟩
    ·
      set s : N.1 := core_arithmetic_eq_lem_25240⁻¹ with h_step_hyp_2560
      have hs0 : s ≠ 0 := inv_ne_zero matrix_linear_exists_lem_1318
      have hDs : D s / s = -s := by
        rw [h_step_hyp_2560, Derivation.leibniz_inv, hD, smul_eq_mul, mul_one]
        field_simp
      have hls : matrixLinearDef_900 (b.1 (s : Ω)) = 1 := by
        rw [h_step_hyp_2560, show ((core_arithmetic_eq_lem_25240⁻¹ : N.1) : Ω) = t⁻¹ from rfl, map_inv₀]
        unfold matrixLinearDef_900 at hi ⊢
        rw [NNReal.coe_inv, Real.log_inv]; linarith
      set m := P.nat_deg_exists_lem s with hm
      have h_eq_hyp_9392 : (m : ℝ) * b.tensor_liouville_prop_lem_2 N = 1 := by rw [← hls, hlg b s]
      have h_step_hyp_18030 := hKX b
      rw [hi] at h_step_hyp_18030
      have h_le_hyp_10896 : X.K P = -m - 1 := by
        have : ((X.K P : ℤ) : ℝ) * b.tensor_liouville_prop_lem_2 N = ((-m - 1 : ℤ) : ℝ) * b.tensor_liouville_prop_lem_2 N := by
          push_cast; rw [h_step_hyp_18030]; norm_num; nlinarith
        exact_mod_cast mul_right_cancel₀ (ne_of_gt hu) this
      refine fin s (-core_arithmetic_eq_lem_25240 * h_step_hyp_37566 - algebraMap L N.1 (φ b : L)) (-m - 1) hs0 ?_ ?_ ?_ h_le_hyp_10896 hls
      · rw [hDs, h_step_hyp_2560]; field_simp; ring
      · apply h_step_hyp_31764
        have := (hφ b).1 hi
        rw [← map_ratCast (algebraMap L Ω)] at this
        exact this
      · rw [hDs]
        refine (Place.matrix_linear_iff_lem_570 P (neg_ne_zero.mpr hs0)).mpr ?_
        rw [Place.artin_galois_eq_lem_102 P CoreArithmeticNs2082.val_eq_lem_308]; omega
    ·
      set s : N.1 := core_arithmetic_eq_lem_25240 - algebraMap L N.1 c with h_step_hyp_2560
      have hs0 : s ≠ 0 := fun h => hnc c (sub_eq_zero.mp h)
      have hDs : D s / s = 1 / s := by
        rw [h_step_hyp_2560, map_sub, hD, Derivation.map_algebraMap, sub_zero]
      have hls : matrixLinearDef_900 (b.1 (s : Ω)) = 1 := hc
      set m := P.nat_deg_exists_lem s with hm
      have h_eq_hyp_9392 : (m : ℝ) * b.tensor_liouville_prop_lem_2 N = 1 := by rw [← hls, hlg b s]
      have hbt : 0 ≤ matrixLinearDef_900 (b.1 t) := by
        have h1 : b.1 (t - algebraMap L Ω c) < 1 := by
          have hp := bpos s hs0
          have : Real.log (b.1 (s : Ω)) = -1 := by unfold matrixLinearDef_900 at hls; linarith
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
        unfold matrixLinearDef_900
        have : Real.log (b.1 t) ≤ 0 := Real.log_nonpos (by positivity) (by exact_mod_cast h3)
        linarith
      have h_step_hyp_18030 := hKX b
      rw [min_eq_left hbt] at h_step_hyp_18030
      have h_le_hyp_10896 : X.K P = m - 1 := by
        have : ((X.K P : ℤ) : ℝ) * b.tensor_liouville_prop_lem_2 N = ((m - 1 : ℤ) : ℝ) * b.tensor_liouville_prop_lem_2 N := by
          push_cast; rw [h_step_hyp_18030]; nlinarith
        exact_mod_cast mul_right_cancel₀ (ne_of_gt hu) this
      refine fin s (s * h_step_hyp_37566 - algebraMap L N.1 (φ b : L)) (m - 1) hs0 ?_ ?_ ?_ h_le_hyp_10896 hls
      · rw [hDs]; field_simp; ring
      · apply h_step_hyp_31764
        have := (hφ b).2 c hc
        rw [← map_ratCast (algebraMap L Ω)] at this
        exact this
      · rw [hDs]
        refine (Place.matrix_linear_iff_lem_570 P (one_div_ne_zero hs0)).mpr ?_
        rw [one_div, Place.artin_galois_eq_lem_9850 P CoreArithmeticNs2082.val_eq_lem_308 hs0]; omega
  choose m hm using loc
  set IsConvexMeasureLtPred50 := Function.surjInv hsurj with h_le_hyp_8214
  set r : Place L N.1 → ℚ := fun P => φ (IsConvexMeasureLtPred50 P) * m (IsConvexMeasureLtPred50 P) with hr
  have hres : ∀ P, (r P : L) = X.tensor_liouville_le_lem_2 P h_step_hyp_37566 := fun P => by
    have e := (hm (IsConvexMeasureLtPred50 P)).1
    rw [Function.surjInv_eq hsurj P] at e
    exact e
  have core_arithmetic_eq_lem_22782 : ∀ b, r (π b) = φ b * m b := fun b =>
    Rat.cast_injective ((hres (π b)).trans (hm b).1.symm)
  have h_step_hyp_18436 : ∀ b, (φ b : ℝ) = (r (π b) : ℝ) * b.tensor_liouville_prop_lem_2 N := fun b => by
    rw [core_arithmetic_eq_lem_22782 b]; push_cast; rw [mul_assoc, (hm b).2, mul_one]
  obtain ⟨S, hS0, h_log_sum_mem_hyp_26⟩ := CoreArithmeticNs2082.val_fld_2920 L N.1 X h_step_hyp_37566
  have supp : ∀ P, (fun P => (r P : ℝ)) P ≠ 0 → P ∈ S := fun P hP => by
    by_contra h_step_hyp_36616
    apply hP
    have := hS0 P h_step_hyp_36616
    rw [← hres P] at this
    simp only [Rat.cast_eq_zero] at this ⊢
    exact this
  set ψ : Place L N.1 →₀ ℝ := Finsupp.onFinset S (fun P => (r P : ℝ)) supp with hψ
  have h_eq_hyp_188 : (fun b => (φ b : ℝ)) = fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 N := funext fun b => by
    rw [hψ, Finsupp.onFinset_apply, h_step_hyp_18436 b]
  rw [h_eq_hyp_188]
  refine ⟨(polynomial_rings_eq_of_mvpoly_poly_lem_560 ψ).1, ?_⟩
  rw [(polynomial_rings_eq_of_mvpoly_poly_lem_560 ψ).2, hψ, Finsupp.onFinset_sum _ (fun _ => rfl)]
  have h_eq_hyp_1612 : ((∑ P ∈ S, r P : ℚ) : L) = 0 := by
    rw [Rat.cast_sum, Finset.sum_congr rfl (fun P _ => hres P)]
    exact h_log_sum_mem_hyp_26
  have h0 : ∑ P ∈ S, r P = 0 := by exact_mod_cast h_eq_hyp_1612
  rw [show ∑ P ∈ S, (r P : ℝ) = ((∑ P ∈ S, r P : ℚ) : ℝ) by push_cast; rfl, h0]
  simp

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
