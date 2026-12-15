module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmodLt

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 AnalyticZeroFree.ConvexMeasureNs1740

theorem zmod_ne_lem_82 {q b k q₀ q' : ℕ} [NeZero q] [NeZero q₀] [NeZero q'] (hb : 2 ≤ b) (hbq : b ^ 4 ≤ q)
    (hq₀ : q₀ = Nat.sqrt q * b) (hq' : q' = q / Nat.sqrt q) {L : towerBound → ZMod q} (hL : MatrixLinearNs1134 L) :
    ∃ (X : towerBound → ZMod q₀) (Y : towerBound → ZMod q'), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ b → ∃ E E₀ : towerBound → ZMod m,
        MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₀) ∧ Indep E₀ (mvpoly_poly_eq_lem_28 (core_arithmetic_iff_lem_206 L) E) ∧
        card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 L) ω) ≤ (m : ℝ) / q ∧
        card_abs_prod_le_lem (fun ω => E₀ ω ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y) ω) ≤ 3 * (m : ℝ) / b ∧
        ∀ v : ℕ, v ≤ k → card_abs_prod_le_lem (fun ω => E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω' => -(v : ℤ) * core_arithmetic_iff_lem_206 Y ω')) ω) ≤ (6 * (m : ℝ) + 2 * k) / b := by
  classical
  set Q := Nat.sqrt q with h_step_hyp_55996
  have h_step_hyp_38566 : b ^ 2 * b ^ 2 ≤ q := by
    calc b ^ 2 * b ^ 2 = b ^ 4 := by ring
      _ ≤ q := hbq
  have h_le_hyp_12618 : b ^ 2 ≤ Q := Nat.le_sqrt.2 h_step_hyp_38566
  have h_ne_zero_hyp_1932 : b ≤ b ^ 2 := by nlinarith
  have h_eq_hyp_9456 : b ≤ Q := le_trans h_ne_zero_hyp_1932 h_le_hyp_12618
  have h_step_hyp_2524 : Q * Q ≤ q := Nat.sqrt_le q
  have h_le_hyp_14684 : 4 ≤ Q := by nlinarith
  have h_le_hyp_12938 : Q ≤ q' := by rw [hq']; exact (Nat.le_div_iff_mul_le (by omega)).2 h_step_hyp_2524
  have h_step_hyp_44270 : Q * q' ≤ q := by rw [hq']; exact Nat.mul_div_le q Q
  have h_le_hyp_4950 : q' ≤ 2 * Q := by
    rw [hq']
    apply Nat.div_le_of_le_mul
    have := Nat.lt_succ_sqrt q
    rw [← h_step_hyp_55996, Nat.succ_eq_add_one] at this
    nlinarith
  haveI : NeZero b := ⟨by omega⟩
  haveI : NeZero Q := ⟨by omega⟩
  obtain ⟨I, hI⟩ := hL.1
  obtain ⟨C, IsCoreArithmeticMemPred14, h_mvpoly_poly_hyp_58, h_eq_hyp_7768, h_step_hyp_44556⟩ := disjoint_exists_lem_62 (ZMod b) I
  have h_eq_hyp_7304 := card_eq_lem_652 h_step_hyp_44556
  obtain ⟨PolynomialRingsNs1186, ConvexMeasureNs1344, core_arithmetic_eq_lem_3242, h_step_hyp_47192, h_step_hyp_58328⟩ := disjoint_exists_lem_62 (ZMod Q × ZMod q') (I ∪ IsCoreArithmeticMemPred14)
  have h_eq_hyp_1746 := card_eq_lem_652 h_step_hyp_58328
  have h_le_hyp_13298 := Finset.disjoint_union_left.1 core_arithmetic_eq_lem_3242
  let h_zmod_hyp_20 : ℕ → ZMod Q × ZMod q' := fun v => (((v % Q : ℕ) : ZMod Q), ((v / Q : ℕ) : ZMod q'))
  have h_exists_hyp_188 : ∀ c, ∃ v, v < Q * q' ∧ h_zmod_hyp_20 v = c ∧ ∀ v', v' < Q * q' → h_zmod_hyp_20 v' = c → v' = v := by
    rintro ⟨a, matrix_det_ne_zero_of_lin_indep_lem_4⟩
    have ha := ZMod.val_lt a
    have hbb' := ZMod.val_lt matrix_det_ne_zero_of_lin_indep_lem_4
    refine ⟨a.val + Q * matrix_det_ne_zero_of_lin_indep_lem_4.val, by nlinarith [Nat.mul_le_mul_left Q hbb'], ?_, ?_⟩
    · simp only [h_zmod_hyp_20, Prod.mk.injEq]
      constructor
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, ZMod.natCast_zmod_val]
      · rw [Nat.add_mul_div_left _ _ (by omega : 0 < Q), Nat.div_eq_of_lt ha, zero_add, ZMod.natCast_zmod_val]
    · intro v' hv' e
      simp only [h_zmod_hyp_20, Prod.mk.injEq] at e
      have e1 : v' % Q = a.val := by rw [← e.1, ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega))]
      have e2 : v' / Q = matrix_det_ne_zero_of_lin_indep_lem_4.val := by rw [← e.2, ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul hv')]
      rw [← e1, ← e2, Nat.mod_add_div]
  let AB := IsZmodZmodLtPred16 (Q * q') 1 h_zmod_hyp_20 L PolynomialRingsNs1186
  have h_step_hyp_54866 : MatrixLinearNs1134 AB := convex_measure_prop_of_card_zmod_lem_50 (u := 1) (by simp [ZMod.card]) (by simpa using h_step_hyp_44270) h_exists_hyp_188 hL h_step_hyp_47192
    (convex_measure_prop_of_disjoint_lem_2 hI h_eq_hyp_1746 h_le_hyp_13298.1)
  have h_step_hyp_40644 : DependsOn AB ((I ∪ ConvexMeasureNs1344 : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := convex_measure_prop_of_zmod_lem_118 _ _ _ hI h_eq_hyp_1746
  let A : towerBound → ZMod Q := fun ω => (AB ω).1
  let B : towerBound → ZMod q' := fun ω => (AB ω).2
  have h_step_hyp_61148 : ∀ ω, (L ω).val < Q * q' → (L ω).val = (A ω).val + Q * (B ω).val := by
    intro ω h
    have h' : (L ω).val < Q * q' * 1 := by simpa using h
    simp only [A, B, AB, convex_measure_eq_of_zmod_lem_516 h', Nat.mod_eq_of_lt h, h_zmod_hyp_20]
    rw [ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul h)]
    exact (Nat.mod_add_div _ _).symm
  let X : towerBound → ZMod q₀ := fun ω => (((A ω).val + Q * (C ω).val : ℕ) : ZMod q₀)
  let Y : towerBound → ZMod q' := fun ω => B ω - (((C ω).val : ℕ) : ZMod q')
  have h_supp_eq_hyp_22 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 AB C) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_54866, h_eq_hyp_7768, convex_measure_prop_of_disjoint_lem_2 h_step_hyp_40644 h_eq_hyp_7304 (by
    rw [Finset.disjoint_union_left]; exact ⟨h_mvpoly_poly_hyp_58, h_le_hyp_13298.2.symm⟩)⟩
  have hlt : ∀ (a : ZMod Q) (c : ZMod b), a.val + Q * c.val < q₀ := by
    intro a c
    rw [hq₀]
    have h1 := ZMod.val_lt a
    have h2 := ZMod.val_lt c
    nlinarith [Nat.mul_le_mul_left Q h2]
  let G : (ZMod Q × ZMod q') × ZMod b → ZMod q₀ × ZMod q' := fun x =>
    (((x.1.1.val + Q * x.2.val : ℕ) : ZMod q₀), x.1.2 - ((x.2.val : ℕ) : ZMod q'))
  have hG : Function.Injective G := by
    rintro ⟨⟨a, matrix_det_ne_zero_of_lin_indep_lem_4⟩, c⟩ ⟨⟨a', prop_fld_1236⟩, c'⟩ h
    simp only [G, Prod.mk.injEq] at h
    have e := congrArg ZMod.val h.1
    rw [ZMod.val_cast_of_lt (hlt a c), ZMod.val_cast_of_lt (hlt a' c')] at e
    have h_ne_zero_hyp_604 : 0 < Q := by omega
    have matrix_linear_eq_lem_13958 : a.val = a'.val := by
      have := congrArg (· % Q) e
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a),
        Nat.mod_eq_of_lt (ZMod.val_lt a')] using this
    have mvpoly_poly_eq_lem_1066 : c.val = c'.val := by
      have := congrArg (· / Q) e
      simpa [Nat.add_mul_div_left _ _ h_ne_zero_hyp_604, Nat.div_eq_of_lt (ZMod.val_lt a),
        Nat.div_eq_of_lt (ZMod.val_lt a')] using this
    have ha : a = a' := ZMod.val_injective _ matrix_linear_eq_lem_13958
    have hc : c = c' := ZMod.val_injective _ mvpoly_poly_eq_lem_1066
    subst ha hc
    have hb' : matrix_det_ne_zero_of_lin_indep_lem_4 = prop_fld_1236 := by simpa using h.2
    rw [hb']
  have hcard : Fintype.card ((ZMod Q × ZMod q') × ZMod b) = Fintype.card (ZMod q₀ × ZMod q') := by
    simp only [Fintype.card_prod, ZMod.card, hq₀]
    ring
  let h_le_hyp_10430 := Equiv.ofBijective G ((Fintype.bijective_iff_injective_and_card G).2 ⟨hG, hcard⟩)
  refine ⟨X, Y, convex_measure_eq_lem_4042 h_supp_eq_hyp_22 h_le_hyp_10430, ?_⟩
  intro m _ hmb
  have hm0 : 0 < m := NeZero.pos m
  obtain ⟨CoreArithmeticNs3316, h_eq_hyp_4720, h_finrank_lt_hyp_2, h_step_hyp_5418, h_step_hyp_760⟩ := disjoint_exists_lem_62 (ZMod m) (I ∪ IsCoreArithmeticMemPred14 ∪ ConvexMeasureNs1344)
  have h_eq_hyp_8092 := card_eq_lem_652 h_step_hyp_760
  obtain ⟨FC, JD, h_le_hyp_12744, h_step_hyp_22108, h_step_hyp_49864⟩ := disjoint_exists_lem_62 (ZMod m) (I ∪ IsCoreArithmeticMemPred14 ∪ ConvexMeasureNs1344 ∪ h_eq_hyp_4720)
  have h_eq_hyp_1378 := card_eq_lem_652 h_step_hyp_49864
  let h_zmod_hyp_6 : ℕ → ZMod m := fun v => (v : ZMod m)
  have h_measurable_hyp_84 : ∀ c : ZMod m, ∃ v, v < m ∧ h_zmod_hyp_6 v = c ∧ ∀ v', v' < m → h_zmod_hyp_6 v' = c → v' = v := by
    intro c
    refine ⟨c.val, ZMod.val_lt c, ZMod.natCast_zmod_val c, fun v' hv' e => ?_⟩
    have h := ZMod.val_cast_of_lt hv'
    rw [← e]
    exact h.symm
  let E := IsZmodZmodLtPred16 m (q / m) h_zmod_hyp_6 L CoreArithmeticNs3316
  let CoreArithmeticNs812 := IsZmodZmodLtPred16 m (b / m) h_zmod_hyp_6 C FC
  let E₀ : towerBound → ZMod m := fun ω => (((B ω).val : ℕ) : ZMod m) - CoreArithmeticNs812 ω
  have hIE : Disjoint I h_eq_hyp_4720 := Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) h_finrank_lt_hyp_2
  have hCD : Disjoint IsCoreArithmeticMemPred14 JD := Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) h_le_hyp_12744
  have h_step_hyp_57612 : MatrixLinearNs1134 E := convex_measure_prop_of_card_zmod_lem_50 (ZMod.card m) (Nat.mul_div_le q m) h_measurable_hyp_84 hL h_step_hyp_5418
    (convex_measure_prop_of_disjoint_lem_2 hI h_eq_hyp_8092 hIE)
  have h_step_hyp_26986 : MatrixLinearNs1134 CoreArithmeticNs812 := convex_measure_prop_of_card_zmod_lem_50 (ZMod.card m) (Nat.mul_div_le b m) h_measurable_hyp_84 h_eq_hyp_7768 h_step_hyp_22108
    (convex_measure_prop_of_disjoint_lem_2 h_eq_hyp_7304 h_eq_hyp_1378 hCD)
  have h_tot_deg_le_hyp_34 : DependsOn E ((I ∪ h_eq_hyp_4720 : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := convex_measure_prop_of_zmod_lem_118 _ _ _ hI h_eq_hyp_8092
  have h_step_hyp_11404 : DependsOn CoreArithmeticNs812 ((IsCoreArithmeticMemPred14 ∪ JD : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := convex_measure_prop_of_zmod_lem_118 _ _ _ h_eq_hyp_7304 h_eq_hyp_1378
  let Z : towerBound → (ℤ × ZMod m) × ZMod q' := fun ω => ((core_arithmetic_iff_lem_206 L ω, E ω), B ω)
  have h_diff_on_diff_hyp_30 : DependsOn Z ((I ∪ h_eq_hyp_4720 ∪ ConvexMeasureNs1344 : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
    intro x y h
    have h1 : L x = L y := hI fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    have h2 : E x = E y := h_tot_deg_le_hyp_34 fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    have h3 : AB x = AB y := h_step_hyp_40644 fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    simp only [Z, core_arithmetic_iff_lem_206, B, h1, h2, h3]
  have h_step_hyp_33460 : Disjoint (I ∪ h_eq_hyp_4720 ∪ ConvexMeasureNs1344) (IsCoreArithmeticMemPred14 ∪ JD) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_union] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> rcases h2 with h2 | h2
    · exact Finset.disjoint_left.1 h_mvpoly_poly_hyp_58 h1 h2
    · exact Finset.disjoint_left.1 h_le_hyp_12744 (by simp [h1]) h2
    · exact Finset.disjoint_left.1 h_finrank_lt_hyp_2 (by simp [h2]) h1
    · exact Finset.disjoint_left.1 h_le_hyp_12744 (by simp [h1]) h2
    · exact Finset.disjoint_left.1 core_arithmetic_eq_lem_3242 (by simp [h2]) h1
    · exact Finset.disjoint_left.1 h_le_hyp_12744 (by simp [h1]) h2
  have h_step_hyp_16774 : Indep CoreArithmeticNs812 Z := convex_measure_prop_of_disjoint_lem_2 h_step_hyp_11404 h_diff_on_diff_hyp_30 h_step_hyp_33460.symm
  have h_coeff_eq_hyp_48 := Indep.wittSubspaceDef_454 h_step_hyp_26986 h_step_hyp_16774 fun z => Equiv.subLeft ((((z.2).val : ℕ) : ZMod m))
  have h_step_hyp_6476 : MatrixLinearNs1134 E₀ := h_coeff_eq_hyp_48.1
  have h_step_hyp_32182 : Indep E₀ Z := h_coeff_eq_hyp_48.2
  have h_step_hyp_55308 : Indep E₀ (mvpoly_poly_eq_lem_28 (core_arithmetic_iff_lem_206 L) E) :=
    Indep.mono h_step_hyp_32182 (core_arithmetic_eq_lem_17244 E₀) fun ω ω' h => congrArg Prod.fst h
  have h_step_hyp_62180 : Indep E E₀ :=
    (Indep.mono h_step_hyp_32182 (core_arithmetic_eq_lem_17244 E₀) fun ω ω' h => congrArg (fun z => z.1.2) h).symm
  refine ⟨E, E₀, convex_measure_iff_lem_102.2 ⟨h_step_hyp_57612, h_step_hyp_6476, h_step_hyp_62180⟩, h_step_hyp_55308, ?_⟩
  have hLE : ∀ ω, (L ω).val < m * (q / m) → E ω = ((L ω).val : ZMod m) := by
    intro ω h
    simp only [E, convex_measure_eq_of_zmod_lem_516 h, h_zmod_hyp_6, ZMod.natCast_mod]
  have h_step_hyp_59174 : ∀ ω, (C ω).val < m * (b / m) → CoreArithmeticNs812 ω = ((C ω).val : ZMod m) := by
    intro ω h
    simp only [CoreArithmeticNs812, convex_measure_eq_of_zmod_lem_516 h, h_zmod_hyp_6, ZMod.natCast_mod]
  have hY : ∀ ω, (C ω).val ≤ (B ω).val → core_arithmetic_iff_lem_206 Y ω = (((B ω).val - (C ω).val : ℕ) : ℤ) := by
    intro ω h
    have e : Y ω = (((B ω).val - (C ω).val : ℕ) : ZMod q') := by
      simp only [Y]
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    simp only [core_arithmetic_iff_lem_206]
    rw [e, ZMod.val_cast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _))]
  have h_ne_zero_hyp_2002 : MatrixLinearNs1134 B := convex_measure_eq_lem_7358 (E := A) (E' := B) h_step_hyp_54866
  have h_mem_hyp_2086 : 0 < q := NeZero.pos q
  have h_lt_hyp_1746 : 0 < b := by omega
  have h_le_hyp_7746 : 0 < q' := by omega
  have h_step_hyp_40028 : card_abs_prod_le_lem (fun ω => Q * q' ≤ (L ω).val) ≤ (m : ℝ) / b := by
    rw [convex_measure_le_of_zmod_lem_120 hL h_step_hyp_44270]
    apply convex_measure_le_lem_2868 h_mem_hyp_2086 h_lt_hyp_1746
    have h1 : q - Q * q' < Q := by
      rw [hq', ← Nat.mod_eq_sub_mul_div]
      exact Nat.mod_lt _ (by omega)
    calc (q - Q * q') * b ≤ Q * b := Nat.mul_le_mul_right _ h1.le
      _ ≤ Q * Q := Nat.mul_le_mul_left _ h_eq_hyp_9456
      _ ≤ q := h_step_hyp_2524
      _ ≤ m * q := Nat.le_mul_of_pos_left q hm0
  have absDef_164 : ∀ n, n - m * (n / m) ≤ m := fun n => by
    rw [← Nat.mod_eq_sub_mul_div]
    exact (Nat.mod_lt _ hm0).le
  have h_step_hyp_39438 : card_abs_prod_le_lem (fun ω => m * (q / m) ≤ (L ω).val) ≤ (m : ℝ) / q := by
    rw [convex_measure_le_of_zmod_lem_120 hL (Nat.mul_div_le q m)]
    exact convex_measure_le_lem_2868 h_mem_hyp_2086 h_mem_hyp_2086 (Nat.mul_le_mul_right _ (absDef_164 q))
  have h_le_hyp_38 : b ≤ q := by nlinarith
  have h_le_hyp_4460 : (m : ℝ) / q ≤ (m : ℝ) / b :=
    convex_measure_le_lem_2868 h_mem_hyp_2086 h_lt_hyp_1746 (Nat.mul_le_mul_left _ h_le_hyp_38)
  have h_step_hyp_21384 : card_abs_prod_le_lem (fun ω => m * (b / m) ≤ (C ω).val) ≤ (m : ℝ) / b := by
    rw [convex_measure_le_of_zmod_lem_120 h_eq_hyp_7768 (Nat.mul_div_le b m)]
    exact convex_measure_le_lem_2868 h_lt_hyp_1746 h_lt_hyp_1746 (Nat.mul_le_mul_right _ (absDef_164 b))
  have h_step_hyp_17386 : card_abs_prod_le_lem (fun ω => (B ω).val < (C ω).val) ≤ (m : ℝ) / b := by
    refine (log_card_sum_le_lem_26 fun ω h => lt_trans h (ZMod.val_lt (C ω))).trans ?_
    rw [convex_measure_lt_of_zmod_lem_6 h_ne_zero_hyp_2002 (le_trans h_eq_hyp_9456 h_le_hyp_12938)]
    apply convex_measure_le_lem_2868 h_le_hyp_7746 h_lt_hyp_1746
    calc b * b = b ^ 2 := by ring
      _ ≤ q' := le_trans h_le_hyp_12618 h_le_hyp_12938
      _ ≤ m * q' := Nat.le_mul_of_pos_left q' hm0
  have h_step_hyp_42010 : card_abs_prod_le_lem (fun ω => (C ω).val < 2 * k) ≤ 2 * (k : ℝ) / b := by
    by_cases h : 2 * k ≤ b
    · rw [convex_measure_lt_of_zmod_lem_6 h_eq_hyp_7768 h]
      push_cast
      rfl
    · refine (convex_measure_le_lem_142 _).trans ?_
      rw [le_div_iff₀ (by exact_mod_cast h_lt_hyp_1746)]
      have : (b : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : b ≤ 2 * k)
      linarith
  have h_step_hyp_9784 : 0 ≤ (m : ℝ) / b := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine (log_card_sum_le_lem_26 fun ω h => ?_).trans h_step_hyp_39438
    by_contra hc
    push_neg at hc
    exact h (by rw [hLE ω hc]; simp [matrixLinearDef_666, core_arithmetic_iff_lem_206])
  · have h_step_hyp_20698 : ∀ ω, (C ω).val ≤ (B ω).val → (C ω).val < m * (b / m) → E₀ ω = matrixLinearDef_666 m (core_arithmetic_iff_lem_206 Y) ω := by
      intro ω h1 h2
      show (((B ω).val : ℕ) : ZMod m) - CoreArithmeticNs812 ω = ((core_arithmetic_iff_lem_206 Y ω : ℤ) : ZMod m)
      rw [h_step_hyp_59174 ω h2, hY ω h1, Int.cast_natCast, Nat.cast_sub h1]
    refine (log_card_sum_le_lem_26 (B := fun ω => (B ω).val < (C ω).val ∨ m * (b / m) ≤ (C ω).val)
      fun ω h => ?_).trans ?_
    · by_contra hc
      push_neg at hc
      exact h (h_step_hyp_20698 ω hc.1 hc.2)
    · have h := abs_le_lem_1824 (fun ω => (B ω).val < (C ω).val) (fun ω => m * (b / m) ≤ (C ω).val)
      have e : 3 * (m : ℝ) / b = 3 * ((m : ℝ) / b) := by ring
      rw [e]
      linarith
  · intro v core_arithmetic_eq_lem_15176
    have h_step_hyp_47664 : ∀ ω, (L ω).val < Q * q' → (L ω).val < m * (q / m) → (C ω).val < m * (b / m) →
        (C ω).val ≤ (B ω).val → 2 * k ≤ (C ω).val →
        E ω - ((Q + v : ℕ) : ZMod m) * E₀ ω = matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω' => -(v : ℤ) * core_arithmetic_iff_lem_206 Y ω')) ω := by
      intro ω h1 h2 h3 h4 h5
      have hl := h_step_hyp_61148 ω h1
      have h_zmod_lt_hyp_2 : (B ω).val < q' := ZMod.val_lt _
      have h_eq_hyp_636 : v * ((B ω).val - (C ω).val) ≤ (A ω).val + Q * (C ω).val := by
        have hs : (B ω).val - (C ω).val ≤ q' := by omega
        have core_arithmetic_le_lem_4728 : v * ((B ω).val - (C ω).val) ≤ k * q' := Nat.mul_le_mul core_arithmetic_eq_lem_15176 hs
        have core_arithmetic_le_lem_2850 : k * q' ≤ k * (2 * Q) := Nat.mul_le_mul_left k h_le_hyp_4950
        have core_arithmetic_le_lem_3670 : k * (2 * Q) ≤ Q * (C ω).val := by nlinarith
        omega
      have hN : (A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) < q₀ :=
        lt_of_le_of_lt (Nat.sub_le _ _) (hlt (A ω) (C ω))
      have h_coeff_eq_hyp_48 : mvpolyPolyDef_12 X (fun ω' => -(v : ℤ) * core_arithmetic_iff_lem_206 Y ω') ω =
          (((A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) : ℕ) : ZMod q₀) := by
        show X ω + ((-(v : ℤ) * core_arithmetic_iff_lem_206 Y ω : ℤ) : ZMod q₀) = _
        rw [hY ω h4, Nat.cast_sub h_eq_hyp_636]
        simp only [X]
        push_cast
        ring
      have hR : matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω' => -(v : ℤ) * core_arithmetic_iff_lem_206 Y ω')) ω =
          (((A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) : ℕ) : ZMod m) := by
        show ((((mvpolyPolyDef_12 X (fun ω' => -(v : ℤ) * core_arithmetic_iff_lem_206 Y ω') ω).val : ℕ) : ℤ) : ZMod m) = _
        rw [h_coeff_eq_hyp_48, ZMod.val_cast_of_lt hN, Int.cast_natCast]
      rw [hR, hLE ω h2]
      show ((L ω).val : ZMod m) - ((Q + v : ℕ) : ZMod m) * ((((B ω).val : ℕ) : ZMod m) - CoreArithmeticNs812 ω) = _
      rw [h_step_hyp_59174 ω h3, hl, Nat.cast_sub h_eq_hyp_636, Nat.cast_mul, Nat.cast_sub h4]
      push_cast
      ring
    refine (log_card_sum_le_lem_26 (B := fun ω => (((Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) ∨ (B ω).val < (C ω).val) ∨ (C ω).val < 2 * k) fun ω h => ?_).trans ?_
    · by_contra hc
      push_neg at hc
      exact h (h_step_hyp_47664 ω hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2)
    · have h1 := abs_le_lem_1824 (fun ω => ((Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) ∨ (B ω).val < (C ω).val) (fun ω => (C ω).val < 2 * k)
      have h2 := abs_le_lem_1824 (fun ω => (Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) (fun ω => (B ω).val < (C ω).val)
      have h3 := abs_le_lem_1824 (fun ω => Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val)
        (fun ω => m * (b / m) ≤ (C ω).val)
      have h4 := abs_le_lem_1824 (fun ω => Q * q' ≤ (L ω).val) (fun ω => m * (q / m) ≤ (L ω).val)
      beta_reduce at h1 h2 h3 h4
      have e : (6 * (m : ℝ) + 2 * k) / b = 6 * ((m : ℝ) / b) + 2 * (k : ℝ) / b := by ring
      rw [e]
      linarith


end AnalyticZeroFree
