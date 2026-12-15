module

public import Proofs.CoreArithmetic.CoreArithmeticNs3632ChangeCoreArithmeticDvd

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

section Char
variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496]
  (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

theorem core_arithmetic_dvd_lem_50 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) (wi : ℤ)
    (X' : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) :
    ((a : ℤ) * q (e.up π)) ∣ (a : ℤ) * (((e.ex a wi X' (e.up π)).val : ℤ) + wi * ((e.ex a wi X' (e.lo π)).val : ℤ)) +
      ((e.ex a wi X' (e.lo π)).val : ℤ) - ((X' (e.up π)).val : ℤ) := by
  have hX : (e.ex a wi X' (e.lo π)).val = e.convexMeasureDef_160 a X' π := by
    rw [combinatorics_graph_eq_lem_158, ZMod.val_natCast_of_lt (core_arithmetic_lt_lem_450 e ha X' π)]
  have hY : ((e.ex a wi X' (e.up π)).val : ZMod (q (e.up π))) = ((e.convexMeasureDef_702 a wi X' π : ℤ) : ZMod (q (e.up π))) := by
    rw [exp_eq_zero_lem, ZMod.natCast_val, ZMod.cast_id]
  have hY' : (q (e.up π) : ℤ) ∣ ((e.ex a wi X' (e.up π)).val : ℤ) - e.convexMeasureDef_702 a wi X' π := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simpa using hY.symm
  obtain ⟨k, hk⟩ := hY'
  refine ⟨k, ?_⟩
  rw [hX]
  have hL := Nat.div_add_mod (X' (e.up π)).val a
  unfold CombinatoricsGraphPairNs.convexMeasureDef_702 at hk
  unfold CombinatoricsGraphPairNs.convexMeasureDef_160 at hk ⊢
  generalize (X' (e.up π)).val / a = u at hk hL
  generalize (X' (e.up π)).val % a = r at hk hL ⊢
  rw [← hL]
  push_cast at hk ⊢
  linear_combination (a : ℤ) * hk

end Char

section h_step_hyp_24500
variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496]
  (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

theorem core_arithmetic_eq_of_zmod_lem_70 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) (wi : ℤ)
    (x : Box (e.matrix_linear_prop_lem_860 a q)) (y : Box q)
    (mvpoly_poly_ideal_exists_lem_42 : ∀ π, x (e.up π) = (((a : ℤ) * (((y (e.up π)).val : ℤ) + wi * ((y (e.lo π)).val : ℤ)) +
      ((y (e.lo π)).val : ℤ) : ℤ) : ZMod (e.matrix_linear_prop_lem_860 a q (e.up π))))
    (hlo : ∀ π, (x (e.lo π)).val = (y (e.lo π)).val / a)
    (coreArithmeticDef_2274 : ∀ j, (x (e (Sum.inr j))).val = (y (e (Sum.inr j))).val) : e.ex a wi x = y := by
  obtain ⟨x₀, rfl⟩ := (bij_prop_lem_34 e ha wi).2 y
  congr 1
  have polynomial_rings_lt_lem_106 : 0 < a := ha.1
  have zmodDef_48 : ∀ α, (x α).val = (x₀ α).val := by
    intro α
    obtain ⟨s, rfl⟩ := e.surjective α
    rcases s with ⟨π, j⟩ | j
    · fin_cases j
      · show (x (e.up π)).val = (x₀ (e.up π)).val
        congr 1
        rw [mvpoly_poly_ideal_exists_lem_42 π]
        obtain ⟨k, hk⟩ := core_arithmetic_dvd_lem_50 e ha wi x₀ π
        have hN : ((e.matrix_linear_prop_lem_860 a q (e.up π) : ℕ) : ℤ) = (a : ℤ) * q (e.up π) := by rw [core_arithmetic_dvd_lem_128]; push_cast; ring
        rw [← ZMod.natCast_zmod_val (x₀ (e.up π)),
          show (((x₀ (e.up π)).val : ℕ) : ZMod (e.matrix_linear_prop_lem_860 a q (e.up π))) =
            ((((x₀ (e.up π)).val : ℕ) : ℤ) : ZMod (e.matrix_linear_prop_lem_860 a q (e.up π))) by simp,
          ZMod.intCast_eq_intCast_iff_dvd_sub, hN]
        exact ⟨-k, by linarith⟩
      · show (x (e.lo π)).val = (x₀ (e.lo π)).val
        rw [hlo π, combinatorics_graph_eq_lem_158, ZMod.val_natCast_of_lt (core_arithmetic_lt_lem_450 e ha x₀ π)]
        unfold CombinatoricsGraphPairNs.convexMeasureDef_160
        rw [Nat.mul_add_div polynomial_rings_lt_lem_106, Nat.div_eq_of_lt (Nat.mod_lt _ polynomial_rings_lt_lem_106), add_zero]
    · show (x (e (Sum.inr j))).val = (x₀ (e (Sum.inr j))).val
      rw [coreArithmeticDef_2274 j, zmod_eq_lem_848]
      exact ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans_eq (combinatorics_graph_eq_lem_2910 e a q j))
  funext α
  exact ZMod.val_injective _ (zmodDef_48 α)

end h_step_hyp_24500

section Sum
variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496]
  (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

theorem core_arithmetic_eq_lem_15474 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) (wi : ℤ)
    (c : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) :
    (a : ℤ) * q (e.up π) * e.convexMeasureDef_838 a wi c π = (a : ℤ) * (((e.ex a wi c (e.up π)).val : ℤ) +
      wi * ((e.ex a wi c (e.lo π)).val : ℤ)) + ((e.ex a wi c (e.lo π)).val : ℤ) - ((c (e.up π)).val : ℤ) := by
  unfold CombinatoricsGraphPairNs.convexMeasureDef_838
  rw [mul_comm]
  exact Int.ediv_mul_cancel (core_arithmetic_dvd_lem_50 e ha wi c π)

theorem core_arithmetic_prop_lem_1376 {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)]
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a q) (h_le_hyp_7376 : e.MatrixLinearNs364 a Q) (h_step_hyp_4534 : ∀ α, q α ≤ Q α) (wi : ℤ)
    (b : Box (e.matrix_linear_prop_lem_860 a Q)) (c : Box (e.matrix_linear_prop_lem_860 a q)) (hno : ∀ π, e.convexMeasureDef_160 a b π + e.convexMeasureDef_160 a c π < Q (e.lo π)) :
    e.ex (q := Q) a wi (mvpolyPolyDef_248 e 0 (fun π => (a : ℤ) * q (e.up π) * e.convexMeasureDef_838 a wi c π)
      (mvpolyPolyDef_248 e 1 (coreArithmeticDef_598 e a b c) (IsZmodZmodEqPred20 b c))) = IsZmodZmodEqPred20 (e.ex a wi b) (e.ex a wi c) := by
  have polynomial_rings_lt_lem_106 : 0 < a := ha.1
  have h_le_hyp_11880 : ∀ π, (e.ex (q := Q) a wi b (e.lo π)).val = e.convexMeasureDef_160 a b π := fun π => by
    rw [combinatorics_graph_eq_lem_158, ZMod.val_natCast_of_lt (core_arithmetic_lt_lem_450 e h_le_hyp_7376 b π)]
  have h_card_eq_hyp_30 : ∀ π, (e.ex (q := q) a wi c (e.lo π)).val = e.convexMeasureDef_160 a c π := fun π => by
    rw [combinatorics_graph_eq_lem_158, ZMod.val_natCast_of_lt (core_arithmetic_lt_lem_450 e ha c π)]
  have h_step_hyp_58654 : ∀ π, (IsZmodZmodEqPred20 (e.ex (q := Q) a wi b) (e.ex (q := q) a wi c) (e.lo π)).val =
      e.convexMeasureDef_160 a b π + e.convexMeasureDef_160 a c π := fun π => by
    unfold IsZmodZmodEqPred20
    rw [ZMod.val_add, ZMod.val_natCast, h_le_hyp_11880, h_card_eq_hyp_30, Nat.mod_eq_of_lt ((core_arithmetic_lt_lem_450 e ha c π).trans_le (h_step_hyp_4534 _)),
      Nat.mod_eq_of_lt (hno π)]
  apply core_arithmetic_eq_of_zmod_lem_70 e h_le_hyp_7376 wi
  · intro π
    set N := e.matrix_linear_prop_lem_860 a Q (e.up π) with h_step_hyp_57466
    have hN : (N : ℤ) = (a : ℤ) * Q (e.up π) := by rw [h_step_hyp_57466, core_arithmetic_dvd_lem_128]; push_cast; ring
    rw [zmod_eq_lem_154, zmod_eq_lem_154, if_pos rfl, if_neg (by decide), h_step_hyp_58654 π]
    unfold IsZmodZmodEqPred20
    have hvc : ((c (e.up π)).val : ZMod N) = ((((c (e.up π)).val : ℕ) : ℤ) : ZMod N) := by simp
    rw [← ZMod.natCast_zmod_val (b (e.up π)), hvc,
      show (((b (e.up π)).val : ℕ) : ZMod N) = ((((b (e.up π)).val : ℕ) : ℤ) : ZMod N) by simp,
      ← Int.cast_add, ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub, hN]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt
      ((ZMod.val_lt (e.ex (q := q) a wi c (e.up π))).trans_le (h_step_hyp_4534 _))]
    have norm_le_lem_26 := core_arithmetic_eq_lem_15474 e ha wi c π
    obtain ⟨k₁, hk₁⟩ := core_arithmetic_dvd_lem_50 e h_le_hyp_7376 wi b π
    rw [h_le_hyp_11880] at hk₁
    rw [h_card_eq_hyp_30] at norm_le_lem_26
    rw [norm_le_lem_26]
    set ArtinGaloisNs2720 := Q (e.up π)
    set h_step_hyp_51228 := (e.ex (q := Q) a wi b (e.up π)).val
    set h_step_hyp_48782 := (e.ex (q := q) a wi c (e.up π)).val
    have hm : (((h_step_hyp_51228 + h_step_hyp_48782) % ArtinGaloisNs2720 : ℕ) : ℤ) = (h_step_hyp_51228 : ℤ) + h_step_hyp_48782 - ArtinGaloisNs2720 * (((h_step_hyp_51228 + h_step_hyp_48782) / ArtinGaloisNs2720 : ℕ) : ℤ) := by
      have := Nat.mod_add_div (h_step_hyp_51228 + h_step_hyp_48782) ArtinGaloisNs2720
      push_cast
      linarith [show ((h_step_hyp_51228 + h_step_hyp_48782 : ℕ) : ℤ) = ((h_step_hyp_51228 + h_step_hyp_48782) % ArtinGaloisNs2720 : ℕ) + ArtinGaloisNs2720 * (((h_step_hyp_51228 + h_step_hyp_48782) / ArtinGaloisNs2720 : ℕ) : ℤ) by
        exact_mod_cast this.symm]
    rw [hm]
    refine ⟨k₁ - (((h_step_hyp_51228 + h_step_hyp_48782) / ArtinGaloisNs2720 : ℕ) : ℤ), ?_⟩
    push_cast at hk₁ ⊢
    linear_combination hk₁
  · intro π
    have h1 := hno π
    unfold CombinatoricsGraphPairNs.convexMeasureDef_160 at h1
    rw [h_step_hyp_58654 π, core_arithmetic_eq_lem_7076, core_arithmetic_eq_lem_7076, if_neg (by decide), if_pos rfl]
    unfold IsZmodZmodEqPred20 coreArithmeticDef_598 CombinatoricsGraphPairNs.convexMeasureDef_160
    set M := e.matrix_linear_prop_lem_860 a Q (e.lo π) with h_step_hyp_22732
    have hM : Q (e.lo π) = a * M := by
      obtain ⟨m, hm⟩ := h_le_hyp_7376.2 π
      rw [h_step_hyp_22732, core_arithmetic_eq_lem_3734, hm, Nat.mul_div_cancel_left _ polynomial_rings_lt_lem_106]
    have h_dvd_hyp_212 : e.matrix_linear_prop_lem_860 a q (e.lo π) ≤ M := by
      rw [h_step_hyp_22732, core_arithmetic_eq_lem_3734, core_arithmetic_eq_lem_3734]
      exact Nat.div_le_div_right (h_step_hyp_4534 _)
    set core_arithmetic_le_lem_4344 := (b (e.lo π)).val
    set coreArithmeticDef_2404 := (c (e.lo π)).val
    set polynomialRingsDef_984 := (b (e.up π)).val % a
    set matrix_linear_eq_lem_5424 := (c (e.up π)).val % a
    have h_step_hyp_25646 : coreArithmeticDef_2404 < M := (ZMod.val_lt _).trans_le h_dvd_hyp_212
    have hsum := Nat.div_add_mod (polynomialRingsDef_984 + matrix_linear_eq_lem_5424) a
    have hlt : core_arithmetic_le_lem_4344 + coreArithmeticDef_2404 + (polynomialRingsDef_984 + matrix_linear_eq_lem_5424) / a < M := by
      rw [hM] at h1
      by_contra hcon
      push_neg at hcon
      have h2 : a * M ≤ a * (core_arithmetic_le_lem_4344 + coreArithmeticDef_2404 + (polynomialRingsDef_984 + matrix_linear_eq_lem_5424) / a) := Nat.mul_le_mul_left _ hcon
      have e1 : a * (core_arithmetic_le_lem_4344 + coreArithmeticDef_2404 + (polynomialRingsDef_984 + matrix_linear_eq_lem_5424) / a) + (polynomialRingsDef_984 + matrix_linear_eq_lem_5424) % a = a * core_arithmetic_le_lem_4344 + polynomialRingsDef_984 + (a * coreArithmeticDef_2404 + matrix_linear_eq_lem_5424) := by
        rw [Nat.mul_add, Nat.mul_add, add_assoc, hsum]
        ring
      omega
    rw [Int.cast_natCast]
    rw [ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h_step_hyp_25646,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hlt),
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hlt),
      Nat.mod_eq_of_lt hlt]
    have hr : a * core_arithmetic_le_lem_4344 + polynomialRingsDef_984 + (a * coreArithmeticDef_2404 + matrix_linear_eq_lem_5424) = a * (core_arithmetic_le_lem_4344 + coreArithmeticDef_2404 + (polynomialRingsDef_984 + matrix_linear_eq_lem_5424) / a) + (polynomialRingsDef_984 + matrix_linear_eq_lem_5424) % a := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    rw [hr, Nat.mul_add_div polynomial_rings_lt_lem_106, Nat.div_eq_of_lt (Nat.mod_lt _ polynomial_rings_lt_lem_106), add_zero]
  · intro j
    rw [core_arithmetic_eq_lem_22846, core_arithmetic_eq_lem_22846]
    unfold IsZmodZmodEqPred20
    rw [zmod_eq_lem_848, zmod_eq_lem_848, ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast,
      ZMod.val_natCast]
    have hb := (ZMod.val_lt (b (e (Sum.inr j)))).trans_eq (combinatorics_graph_eq_lem_2910 e a Q j)
    have hc := (ZMod.val_lt (c (e (Sum.inr j)))).trans_eq (combinatorics_graph_eq_lem_2910 e a q j)
    generalize (b (e (Sum.inr j))).val = vb at hb ⊢
    generalize (c (e (Sum.inr j))).val = polynomialRingsDef_562 at hc ⊢
    rw [combinatorics_graph_eq_lem_2910 e a Q j, Nat.mod_eq_of_lt (hc.trans_le (h_step_hyp_4534 _)), Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt (hc.trans_le (h_step_hyp_4534 _))]

end Sum

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632
