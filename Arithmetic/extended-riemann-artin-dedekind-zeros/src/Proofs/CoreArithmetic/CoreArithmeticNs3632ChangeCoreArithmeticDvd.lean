module

public import Proofs.CoreArithmetic.CoreArithmeticNs3632GenCoreArithmetic936

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

section Change
variable {σ Pl h_step_hyp_49496 : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

theorem core_arithmetic_dvd_lem_128 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.matrix_linear_prop_lem_860 a q (e.up π) = a * q (e.up π) := by
  simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, CombinatoricsGraphPairNs.up]

theorem core_arithmetic_eq_lem_3734 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.matrix_linear_prop_lem_860 a q (e.lo π) = q (e.lo π) / a := by
  simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, CombinatoricsGraphPairNs.lo]

theorem combinatorics_graph_eq_lem_2910 (a : ℕ) (q : σ → ℕ) (i : h_step_hyp_49496) : e.matrix_linear_prop_lem_860 a q (e (Sum.inr i)) = q (e (Sum.inr i)) := by
  simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860]

theorem exp_eq_zero_lem {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) :
    e.ex a w X' (e.up π) = ((e.convexMeasureDef_702 a w X' π : ℤ) : ZMod (q (e.up π))) := by
  simp [CombinatoricsGraphPairNs.ex, CombinatoricsGraphPairNs.up]

theorem combinatorics_graph_eq_lem_158 {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) :
    e.ex a w X' (e.lo π) = ((e.convexMeasureDef_160 a X' π : ℕ) : ZMod (q (e.lo π))) := by
  simp [CombinatoricsGraphPairNs.ex, CombinatoricsGraphPairNs.lo]

theorem zmod_eq_lem_848 {q : σ → ℕ} (a : ℕ) (w : ℤ) (X' : Box (e.matrix_linear_prop_lem_860 a q)) (i : h_step_hyp_49496) :
    e.ex a w X' (e (Sum.inr i)) = ((X' (e (Sum.inr i))).val : ZMod (q (e (Sum.inr i)))) := by
  simp [CombinatoricsGraphPairNs.ex]

end Change

section h_step_hyp_59246
variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496]
  (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

theorem core_arithmetic_lt_lem_450 {q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) (X' : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) :
    e.convexMeasureDef_160 a X' π < q (e.lo π) := by
  obtain ⟨polynomial_rings_lt_lem_106, log_height_le_lem_26⟩ := ha
  obtain ⟨m, hm⟩ := log_height_le_lem_26 π
  have h1 := (ZMod.val_lt (X' (e.lo π))).trans_eq (core_arithmetic_eq_lem_3734 e a q π)
  rw [hm, Nat.mul_div_cancel_left _ (by omega)] at h1
  have h2 : (X' (e.up π)).val % a < a := Nat.mod_lt _ (by omega)
  unfold CombinatoricsGraphPairNs.convexMeasureDef_160
  rw [hm]
  nlinarith

theorem inj_prop_lem_132 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q)
    (wi : ℤ) : Function.Injective (e.ex (q := q) a wi) := by
  intro X' X'' h
  have hlo : ∀ π, e.convexMeasureDef_160 a X' π = e.convexMeasureDef_160 a X'' π := by
    intro π
    have h1 := congrFun h (e.lo π)
    rw [combinatorics_graph_eq_lem_158, combinatorics_graph_eq_lem_158] at h1
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (core_arithmetic_lt_lem_450 e ha X' π), ZMod.val_natCast_of_lt (core_arithmetic_lt_lem_450 e ha X'' π)] at h2
  have polynomial_rings_lt_lem_106 : 0 < a := ha.1
  have hsplit : ∀ π, (X' (e.lo π)).val = (X'' (e.lo π)).val ∧
      (X' (e.up π)).val % a = (X'' (e.up π)).val % a := by
    intro π
    have h1 := hlo π
    unfold CombinatoricsGraphPairNs.convexMeasureDef_160 at h1
    have r1 : (X' (e.up π)).val % a < a := Nat.mod_lt _ polynomial_rings_lt_lem_106
    have r2 : (X'' (e.up π)).val % a < a := Nat.mod_lt _ polynomial_rings_lt_lem_106
    have d1 := congrArg (· / a) h1
    have m1 := congrArg (· % a) h1
    rw [Nat.mul_add_div polynomial_rings_lt_lem_106, Nat.mul_add_div polynomial_rings_lt_lem_106, Nat.div_eq_of_lt r1, Nat.div_eq_of_lt r2] at d1
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_mod, Nat.mod_mod] at m1
    exact ⟨by simpa using d1, m1⟩
  have zmodDef_48 : ∀ α, (X' α).val = (X'' α).val := by
    intro α
    obtain ⟨s, rfl⟩ := e.surjective α
    rcases s with ⟨π, i⟩ | i
    · fin_cases i
      ·
        have hu : e (Sum.inl (π, 0)) = e.up π := rfl
        have h1 := congrFun h (e.up π)
        rw [exp_eq_zero_lem, exp_eq_zero_lem] at h1
        have h2 := (ZMod.intCast_eq_intCast_iff' _ _ _).mp h1
        have hlt : ∀ X : Box (e.matrix_linear_prop_lem_860 a q), (X (e.up π)).val / a < q (e.up π) := by
          intro X
          have := (ZMod.val_lt (X (e.up π))).trans_eq (core_arithmetic_dvd_lem_128 e a q π)
          exact Nat.div_lt_of_lt_mul this
        have hq : (0 : ℤ) < q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        unfold CombinatoricsGraphPairNs.convexMeasureDef_702 at h2
        rw [(hsplit π).1, hlo π] at h2
        have h3 : (((X' (e.up π)).val / a : ℕ) : ℤ) = (((X'' (e.up π)).val / a : ℕ) : ℤ) := by
          rw [sub_sub, sub_sub] at h2
          have h5 := (show Int.ModEq _ _ _ from h2).add_right (((X'' (e.lo π)).val : ℤ) + wi * ((e.convexMeasureDef_160 a X'' π : ℕ) : ℤ))
          rw [sub_add_cancel, sub_add_cancel] at h5
          unfold Int.ModEq at h5
          have l1 := hlt X'
          have sqrtNormIntegralDef := hlt X''
          rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l1),
            Int.emod_eq_of_lt (by positivity) (by exact_mod_cast sqrtNormIntegralDef)] at h5
        have h4 : (X' (e.up π)).val / a = (X'' (e.up π)).val / a := by exact_mod_cast h3
        show (X' (e.up π)).val = (X'' (e.up π)).val
        rw [← Nat.div_add_mod (X' (e.up π)).val a, ← Nat.div_add_mod (X'' (e.up π)).val a, h4, (hsplit π).2]
      · exact (hsplit π).1
    · have h1 := congrFun h (e (Sum.inr i))
      rw [zmod_eq_lem_848, zmod_eq_lem_848] at h1
      have h2 := congrArg ZMod.val h1
      have l1 := (ZMod.val_lt (X' (e (Sum.inr i)))).trans_eq (combinatorics_graph_eq_lem_2910 e a q i)
      have sqrtNormIntegralDef := (ZMod.val_lt (X'' (e (Sum.inr i)))).trans_eq (combinatorics_graph_eq_lem_2910 e a q i)
      rwa [ZMod.val_natCast_of_lt l1, ZMod.val_natCast_of_lt sqrtNormIntegralDef] at h2
  funext α
  exact ZMod.val_injective _ (zmodDef_48 α)

end h_step_hyp_59246

section h_step_hyp_32524
variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496]
  (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

theorem prod_eq_lem_100 {q : σ → ℕ} {a : ℕ} (ha : e.MatrixLinearNs364 a q) : ∏ α, e.matrix_linear_prop_lem_860 a q α = ∏ α, q α := by
  rw [← e.prod_comp (e.matrix_linear_prop_lem_860 a q), ← e.prod_comp q]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun π _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    have h0 : e (Sum.inl (π, 0)) = e.up π := rfl
    have h1 : e (Sum.inl (π, 1)) = e.lo π := rfl
    rw [h0, h1, core_arithmetic_dvd_lem_128, core_arithmetic_eq_lem_3734]
    obtain ⟨m, hm⟩ := ha.2 π
    rw [hm, Nat.mul_div_cancel_left _ (by have := ha.1; omega)]
    ring
  · exact Finset.prod_congr rfl fun i _ => combinatorics_graph_eq_lem_2910 e a q i

theorem bij_prop_lem_34 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q)
    (wi : ℤ) : Function.Bijective (e.ex (q := q) a wi) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨inj_prop_lem_132 e ha wi, ?_⟩
  simp only [Fintype.card_pi, ZMod.card]
  exact prod_eq_lem_100 e ha

end h_step_hyp_32524

section h_step_hyp_5456
variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496]
  (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

theorem zmod_eq_lem_154 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    mvpolyPolyDef_248 e i c b (e.up π) = if (0 : Fin 2) = i then b (e.up π) + ((c π : ℤ) : ZMod (Q' (e.up π))) else b (e.up π) := by
  simp [mvpolyPolyDef_248, CombinatoricsGraphPairNs.up]

theorem core_arithmetic_eq_lem_7076 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    mvpolyPolyDef_248 e i c b (e.lo π) = if (1 : Fin 2) = i then b (e.lo π) + ((c π : ℤ) : ZMod (Q' (e.lo π))) else b (e.lo π) := by
  simp [mvpolyPolyDef_248, CombinatoricsGraphPairNs.lo]

theorem core_arithmetic_eq_lem_22846 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') (j : h_step_hyp_49496) :
    mvpolyPolyDef_248 e i c b (e (Sum.inr j)) = b (e (Sum.inr j)) := by
  simp [mvpolyPolyDef_248]

theorem core_arithmetic_eq_lem_11986 {Q' : σ → ℕ} (i : Fin 2) (c c' : Pl → ℤ) (b : Box Q') :
    mvpolyPolyDef_248 e i c' (mvpolyPolyDef_248 e i c b) = mvpolyPolyDef_248 e i (c + c') b := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · simp only [mvpolyPolyDef_248, Equiv.symm_apply_apply]
    split_ifs <;> simp [add_assoc]
  · simp [mvpolyPolyDef_248]

theorem bij_lt_lem {Q' : σ → ℕ} (i : Fin 2) (b : Box Q') : mvpolyPolyDef_248 e i 0 b = b := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · simp only [mvpolyPolyDef_248, Equiv.symm_apply_apply]
    split_ifs <;> simp
  · simp [mvpolyPolyDef_248]

theorem inj_le_lem_18 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) : Function.Injective (mvpolyPolyDef_248 e (Q' := Q') i c) := by
  intro b b' h
  have := congrArg (mvpolyPolyDef_248 e i (-c)) h
  rwa [core_arithmetic_eq_lem_11986, core_arithmetic_eq_lem_11986, add_neg_cancel, bij_lt_lem, bij_lt_lem] at this

theorem core_arithmetic_eq_lem_23462 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : 0 < a)
    (hq : ∀ π, q (e.up π) ≤ Q (e.up π)) (b : Box (e.matrix_linear_prop_lem_860 a Q)) (c : Box (e.matrix_linear_prop_lem_860 a q)) (π : Pl) :
    coreArithmeticDef_1734 e a (mvpolyPolyDef_248 e 1 (coreArithmeticDef_598 e a b c) (IsZmodZmodEqPred20 b c)) c π = coreArithmeticDef_598 e a b c π := by
  unfold coreArithmeticDef_1734 coreArithmeticDef_598
  rw [zmod_eq_lem_154]
  simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, if_false]
  unfold IsZmodZmodEqPred20
  have hN : e.matrix_linear_prop_lem_860 a Q (e.up π) = a * Q (e.up π) := core_arithmetic_dvd_lem_128 e a Q π
  have hc : (c (e.up π)).val < e.matrix_linear_prop_lem_860 a Q (e.up π) := by
    have := (ZMod.val_lt (c (e.up π))).trans_eq (core_arithmetic_dvd_lem_128 e a q π)
    rw [hN]
    exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ (hq π))
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hc]
  have hdvd : (a : ℤ) ∣ (e.matrix_linear_prop_lem_860 a Q (e.up π) : ℤ) := by rw [hN]; exact_mod_cast Dvd.intro _ rfl
  have key : ((((((b (e.up π)).val + (c (e.up π)).val) % e.matrix_linear_prop_lem_860 a Q (e.up π) : ℕ) : ℤ) -
      ((c (e.up π)).val : ℤ)) % (a : ℤ)) = (((b (e.up π)).val % a : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Int.sub_emod, Int.emod_emod_of_dvd _ hdvd, ← Int.sub_emod]
    push_cast
    ring_nf
  rw [key, ← Nat.cast_add, ← Int.natCast_div]

end h_step_hyp_5456

section h_step_hyp_48256
variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496]
  (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

theorem core_arithmetic_eq_lem_6524 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : 0 < a)
    (hq : ∀ π, q (e.up π) ≤ Q (e.up π)) (b : Box (e.matrix_linear_prop_lem_860 a Q)) (c : Box (e.matrix_linear_prop_lem_860 a q)) :
    mvpolyPolyDef_248 e 1 (fun π => -coreArithmeticDef_1734 e a (mvpolyPolyDef_248 e 1 (coreArithmeticDef_598 e a b c) (IsZmodZmodEqPred20 b c)) c π)
      (mvpolyPolyDef_248 e 1 (coreArithmeticDef_598 e a b c) (IsZmodZmodEqPred20 b c)) = IsZmodZmodEqPred20 b c := by
  have h : (fun π => -coreArithmeticDef_1734 e a (mvpolyPolyDef_248 e 1 (coreArithmeticDef_598 e a b c) (IsZmodZmodEqPred20 b c)) c π) = -coreArithmeticDef_598 e a b c := by
    funext π
    rw [core_arithmetic_eq_lem_23462 e ha hq]
    rfl
  rw [h, core_arithmetic_eq_lem_11986, add_neg_cancel, bij_lt_lem]

theorem zmod_eq_of_bij_lem_2 {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (c : Box q) :
    Function.Bijective fun b : Box Q => IsZmodZmodEqPred20 b c := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b b' h => ?_, rfl⟩
  funext α
  have := congrFun h α
  simpa [IsZmodZmodEqPred20] using this

theorem core_arithmetic_eq_of_bij_lem_4 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (c : Box (e.matrix_linear_prop_lem_860 a q)) :
    Function.Bijective fun b : Box (e.matrix_linear_prop_lem_860 a Q) => mvpolyPolyDef_248 e 1 (coreArithmeticDef_598 e a b c) (IsZmodZmodEqPred20 b c) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b b' h => ?_, rfl⟩
  dsimp only at h
  have mvpoly_poly_ideal_exists_lem_42 : ∀ π, b (e.up π) = b' (e.up π) := by
    intro π
    have := congrFun h (e.up π)
    rw [zmod_eq_lem_154, zmod_eq_lem_154] at this
    simpa [IsZmodZmodEqPred20] using this
  have hκ : coreArithmeticDef_598 e a b c = coreArithmeticDef_598 e a b' c := by
    funext π
    simp [coreArithmeticDef_598, mvpoly_poly_ideal_exists_lem_42 π]
  rw [hκ] at h
  exact (zmod_eq_of_bij_lem_2 c).1 (inj_le_lem_18 e 1 _ h)

theorem core_arithmetic_eq_lem_3628 {Q q : σ → ℕ} {a : ℕ} (b : Box (e.matrix_linear_prop_lem_860 a Q)) (c : Box (e.matrix_linear_prop_lem_860 a q)) :
    e.convexMeasureDef_64 (mvpolyPolyDef_248 e 1 (coreArithmeticDef_598 e a b c) (IsZmodZmodEqPred20 b c)) = IsZmodZmodEqPred20 (e.convexMeasureDef_64 b) (e.convexMeasureDef_64 c) := by
  funext α
  obtain ⟨s, rfl⟩ := e.surjective α
  rcases s with ⟨π, j⟩ | j
  · fin_cases j
    · have hn : ¬ e.IsCoreArithmeticExistsPred238 (e.up π) := by
        rintro ⟨π', h'⟩
        have := e.injective h'
        simp at this
      show e.convexMeasureDef_64 (mvpolyPolyDef_248 e 1 (coreArithmeticDef_598 e a b c) (IsZmodZmodEqPred20 b c)) (e.up π) =
        IsZmodZmodEqPred20 (e.convexMeasureDef_64 b) (e.convexMeasureDef_64 c) (e.up π)
      simp only [CombinatoricsGraphPairNs.convexMeasureDef_64, hn, if_false, zmod_eq_lem_154, IsZmodZmodEqPred20]
      simp
    · have hl : e.IsCoreArithmeticExistsPred238 (e.lo π) := ⟨π, rfl⟩
      show e.convexMeasureDef_64 (mvpolyPolyDef_248 e 1 (coreArithmeticDef_598 e a b c) (IsZmodZmodEqPred20 b c)) (e.lo π) =
        IsZmodZmodEqPred20 (e.convexMeasureDef_64 b) (e.convexMeasureDef_64 c) (e.lo π)
      simp [CombinatoricsGraphPairNs.convexMeasureDef_64, hl, IsZmodZmodEqPred20]
  · have hn : ¬ e.IsCoreArithmeticExistsPred238 (e (Sum.inr j)) := by
      rintro ⟨π', h'⟩
      have := e.injective h'
      simp at this
    simp [CombinatoricsGraphPairNs.convexMeasureDef_64, hn, core_arithmetic_eq_lem_22846, IsZmodZmodEqPred20]

theorem core_arithmetic_eq_lem_1458 {Q q : σ → ℕ} (b : Box Q) (c : Box q) :
    e.polynomialRingsDef_204 (IsZmodZmodEqPred20 b c) = IsZmodZmodEqPred20 (e.polynomialRingsDef_204 b) (e.polynomialRingsDef_204 c) := by
  funext α
  by_cases h : e.IsCoreArithmeticExistsPred238 α <;> simp [CombinatoricsGraphPairNs.polynomialRingsDef_204, h, IsZmodZmodEqPred20]

end h_step_hyp_48256

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632
