module

public import Proofs.CoreArithmetic.CoreArithmeticNs3632CharCoreArithmeticDvd
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3
public import Proofs.CoreArithmetic.CoreArithmeticNs3632CoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CombinatoricsGraphNs524

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632

section h_step_hyp_44480

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

theorem log_prop_lem_8 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {M : ℕ} [NeZero M] (h_step_hyp_29554 : Real.log M ≤ sc.T ^ (1 / 1000 : ℝ))
    {b : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc M b) : TensorLiouvilleNs16 J.toArtinGaloisNs814.toConvexMeasureNs1988 sc.T 8 (ConvexMeasureNs1482.tendstoDef sc 1) := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_le_hyp_14072 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_step_hyp_26376 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T :=
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpi := ConvexMeasureNs1482.card_eq_of_log_lem_6 (σ := Unit) hT (by simpa using h_le_hyp_14072) (Q := fun _ => M) (fun _ => h_step_hyp_29554)
    (a := fun _ => b) (fun _ => J) (S := sc.T) (by simpa using h_step_hyp_29554.trans h_step_hyp_26376)
  intro X X' hX hX' τ h0 h1 hpr
  let f := (Equiv.funUnique Unit (ZMod M)).symm
  have hu : ∀ Z : towerBound → ZMod M, MatrixLinearNs1134 Z → MatrixLinearNs1134 (f ∘ Z) := fun Z IsConvexMeasureExistsPred82 => IsConvexMeasureExistsPred82.comp (PolynomialRingsNs52.convex_measure_eq_lem_4216 f)
  have h_not_hyp_156 : card_abs_prod_le_lem (fun o => (f ∘ X) o ≠ (f ∘ X') o) ≤ τ := by
    have he : (fun o => (f ∘ X) o ≠ (f ∘ X') o) = fun o => X o ≠ X' o := by
      funext o; simp only [Function.comp, ne_eq, f.injective.eq_iff]
    rw [he]; exact hpr
  have h := hpi (f ∘ X) (f ∘ X') (hu X hX) (hu X' hX') τ h0 h1 h_not_hyp_156
  have hY : ∀ Z : towerBound → ZMod M,
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit => J.toArtinGaloisNs814.toConvexMeasureNs1988).Y (f ∘ Z) = J.toArtinGaloisNs814.toConvexMeasureNs1988.Y Z := by
    intro Z
    show core_arithmetic_prop_lem_1546 Finset.univ (fun α : Unit => J.toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => (f ∘ Z) o α) = _
    rw [ConvexMeasureNs878.convex_measure_eq_lem_1656 (Finset.mem_univ ()) (fun i _ hi => absurd (Subsingleton.elim i ()) hi)]
    congr 1
  rw [hY, hY] at h
  simpa using h

theorem combinatorics_graph_mem_lem_100 {Γ : Type} [Fintype Γ] (S : ℝ) : TensorLiouvilleNs16 (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ) S 0 0 := by
  intro X X' _ _ τ _ _ _
  simp [mvpoly_poly_eq_lem_20]

theorem combinatorics_graph_prop_lem_392 {Γ : Type} [Fintype Γ] {S Λ e : ℝ} (l : List (ConvexMeasureNs1988 w Γ)) (h : ∀ y ∈ l, TensorLiouvilleNs16 y S Λ e) :
    TensorLiouvilleNs16 (l.foldr add mvpoly_poly_eq_lem_20) S (l.length * Λ) (l.length * e) := by
  induction l with
  | nil => simpa using combinatorics_graph_mem_lem_100 (w := w) (Γ := Γ) S
  | cons y l ih =>
    have h' := convex_measure_prop_lem_1346 (h y (by simp)) (ih fun z hz => h z (by simp [hz]))
    simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
    convert h' using 1 <;> ring

theorem card_prop_lem {Γ ι : Type} [Fintype Γ] [Fintype ι] {S Λ e : ℝ} (F : ι → ConvexMeasureNs1988 w Γ)
    (h : ∀ i, TensorLiouvilleNs16 (F i) S Λ e) : TensorLiouvilleNs16 (sum_le_of_fin_place_lem_28 F) S (Fintype.card ι * Λ) (Fintype.card ι * e) := by
  have := combinatorics_graph_prop_lem_392 (Finset.univ.toList.map F) (fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact h i)
  simpa [sum_le_of_fin_place_lem_28, Finset.length_toList] using this

end h_step_hyp_44480

theorem combinatorics_graph_prop_of_log_card_lem_6 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] [Fintype h_step_hyp_49496] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)]
    {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a q) (h_le_hyp_7376 : e.MatrixLinearNs364 a Q)
    (matrix_linear_eq_lem_2406 : a ≤ 2) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_log_hyp_150 : ∀ α, Real.log (e.matrix_linear_prop_lem_860 a Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (wi : ℤ)
    {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 a Q α) (st' α))
    (h_step_hyp_48312 : ∀ π, w.ConvexMeasureNs1206 sc (Q (e.lo π)) (st' (e.lo π))) {y : ConvexMeasureNs1988 w (Box (e.matrix_linear_prop_lem_860 a q))} {δ : ℝ}
    (h : Le (fun b c => mvpolyPolyDef_248 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.convexMeasureDef_838 a wi c π))
        ((Equiv.ofBijective _ (bij_prop_lem_34 e h_le_hyp_7376 wi)).symm (IsZmodZmodEqPred20 (e.ex a wi b) (e.ex a wi c))))
      (zmodDef_262 e h_le_hyp_7376 (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)) y δ) :
    Le (fun b c => mvpolyPolyDef_248 e 1 (coreArithmeticDef_598 e a b c) (IsZmodZmodEqPred20 b c))
      (zmodDef_262 e h_le_hyp_7376 (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)) y
      (δ + ConvexMeasureNs1482.tendstoDef sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  obtain ⟨y, hy0, h_step_hyp_41520, h_le_hyp_13756, h_step_hyp_56996, h_lt_hyp_302⟩ := core_arithmetic_le_lem_2720 sc hT
  have polynomial_rings_eq_lem_774 : ∀ α, q α ≤ Q α := fun α => by
    have h1 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (le_trans (one_le_pow₀ (by norm_num)) hT.1)
    have : (q α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) (hQ α)
    exact_mod_cast this
  have ha0 : 0 < a := ha.1
  have hcard : (Fintype.card σ : ℝ) = 2 * Fintype.card Pl + Fintype.card h_step_hyp_49496 := by
    have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    rw [← this]; push_cast; ring
  have hM : TensorLiouvilleNs16 (zmodDef_262 e h_le_hyp_7376 (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)) sc.T
      (Fintype.card Pl * (8 + 8) + Fintype.card h_step_hyp_49496 * 8)
      (Fintype.card Pl * (ConvexMeasureNs1482.tendstoDef sc 1 + ConvexMeasureNs1482.tendstoDef sc 1) + Fintype.card h_step_hyp_49496 * ConvexMeasureNs1482.tendstoDef sc 1) :=
    convex_measure_prop_lem_1346 (card_prop_lem _ fun π => convex_measure_prop_lem_1346 (convex_measure_prop_lem_1650 _ (log_prop_lem_8 hT (h_log_hyp_150 _) (J' (e.up π))))
        (convex_measure_prop_lem_1650 _ (log_prop_lem_8 hT (h_step_hyp_55370 _) (h_step_hyp_48312 π))))
      (card_prop_lem _ fun i => convex_measure_prop_lem_1650 _ (log_prop_lem_8 hT (h_log_hyp_150 _) (J' (e (Sum.inr i)))))
  have h_step_hyp_48690 : ∀ (b : Box (e.matrix_linear_prop_lem_860 a Q)) (c : Box (e.matrix_linear_prop_lem_860 a q)), (∀ π, e.convexMeasureDef_160 a b π + e.convexMeasureDef_160 a c π < Q (e.lo π)) →
      mvpolyPolyDef_248 e 1 (coreArithmeticDef_598 e a b c) (IsZmodZmodEqPred20 b c) =
        mvpolyPolyDef_248 e 0 (fun π => -((a : ℤ) * q (e.up π) * e.convexMeasureDef_838 a wi c π))
          ((Equiv.ofBijective _ (bij_prop_lem_34 e h_le_hyp_7376 wi)).symm (IsZmodZmodEqPred20 (e.ex a wi b) (e.ex a wi c))) := by
    intro b c hno
    have hs := core_arithmetic_prop_lem_1376 e ha h_le_hyp_7376 polynomial_rings_eq_lem_774 wi b c hno
    rw [(Equiv.symm_apply_eq (Equiv.ofBijective _ (bij_prop_lem_34 e h_le_hyp_7376 wi))).2 hs.symm, core_arithmetic_eq_lem_11986]
    have h0 : ((fun π => (a : ℤ) * q (e.up π) * e.convexMeasureDef_838 a wi c π) +
        fun π => -((a : ℤ) * q (e.up π) * e.convexMeasureDef_838 a wi c π)) = 0 := by
      funext π; simp
    rw [h0, bij_lt_lem]
  have h_step_hyp_23802 : ∀ π, ((Finset.univ.filter fun b : Box (e.matrix_linear_prop_lem_860 a Q) =>
      Q (e.lo π) < e.convexMeasureDef_160 a b π + q (e.lo π)).card : ℝ) ≤ (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q)) := by
    intro π
    obtain ⟨M', hM'⟩ := h_le_hyp_7376.2 π
    obtain ⟨n', hn'⟩ := ha.2 π
    have hmM : e.matrix_linear_prop_lem_860 a Q (e.lo π) = M' := by rw [core_arithmetic_eq_lem_3734 e a Q π, hM', Nat.mul_div_cancel_left _ ha0]
    have h_le_hyp_11278 : n' ≤ M' := by
      have := polynomial_rings_eq_lem_774 (e.lo π); rw [hM', hn'] at this; exact Nat.le_of_mul_le_mul_left this ha0
    set V := (Finset.univ.filter fun v : ZMod (e.matrix_linear_prop_lem_860 a Q (e.lo π)) => M' - n' ≤ v.val) with hV
    have hsub : (Finset.univ.filter fun b : Box (e.matrix_linear_prop_lem_860 a Q) => Q (e.lo π) < e.convexMeasureDef_160 a b π + q (e.lo π)) ⊆
        Finset.univ.filter fun b : Box (e.matrix_linear_prop_lem_860 a Q) => b (e.lo π) ∈ V := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hV] at hb ⊢
      unfold CombinatoricsGraphPairNs.convexMeasureDef_160 at hb
      rw [hM', hn'] at hb
      have hr : (b (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have hlt : a * M' < a * ((b (e.lo π)).val + 1 + n') := by nlinarith
      have := Nat.lt_of_mul_lt_mul_left hlt
      omega
    have h_step_hyp_26934 : ∀ v : ZMod (e.matrix_linear_prop_lem_860 a Q (e.lo π)),
        (Finset.univ.filter fun b : Box (e.matrix_linear_prop_lem_860 a Q) => b (e.lo π) = v).card * e.matrix_linear_prop_lem_860 a Q (e.lo π) =
          Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q)) := by
      intro v
      have := core_arithmetic_prop_lem_1512 (Q := e.matrix_linear_prop_lem_860 a Q) (e.lo π) v
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ZMod.card] at this
      exact this
    have h_step_hyp_24332 : (Finset.univ.filter fun b : Box (e.matrix_linear_prop_lem_860 a Q) => b (e.lo π) ∈ V).card * e.matrix_linear_prop_lem_860 a Q (e.lo π) =
        V.card * Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q)) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun b : Box (e.matrix_linear_prop_lem_860 a Q) => b (e.lo π)) (t := V)
        (s := Finset.univ.filter fun b : Box (e.matrix_linear_prop_lem_860 a Q) => b (e.lo π) ∈ V)
        (by intro b hb; simpa using hb), Finset.sum_mul]
      rw [Finset.sum_congr rfl (g := fun _ => Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q))) (fun v core_arithmetic_eq_lem_15176 => by
        rw [← h_step_hyp_26934 v]
        congr 2
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact core_arithmetic_eq_lem_15176, h⟩⟩)]
      simp
    have hVc : V.card ≤ n' := by
      have := Finset.card_le_card_of_injOn (fun v : ZMod (e.matrix_linear_prop_lem_860 a Q (e.lo π)) => v.val) (s := V)
        (t := Finset.Ico (M' - n') M')
        (by
          intro v core_arithmetic_eq_lem_15176
          simp only [hV, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
            Finset.mem_coe] at core_arithmetic_eq_lem_15176
          simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_coe, Finset.mem_Ico]
          exact ⟨core_arithmetic_eq_lem_15176, by rw [← hmM]; exact ZMod.val_lt v⟩)
        (by intro v _ v' _ h; exact ZMod.val_injective _ h)
      simpa [Nat.card_Ico, Nat.sub_sub_self h_le_hyp_11278] using this
    have h_lt_hyp_1838 : (0 : ℝ) < M' := by rw [← hmM]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_ne_zero_hyp_2010 : (0 : ℝ) < sc.T ^ 10 := by rw [← h_le_hyp_13756]; positivity
    have h_step_hyp_20778 := hQ (e.lo π)
    rw [hn', hM'] at h_step_hyp_20778
    push_cast at h_step_hyp_20778
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
    have h_le_hyp_8126 : (n' : ℝ) * sc.T ^ 10 ≤ M' := le_of_mul_le_mul_left (by linarith [h_step_hyp_20778]) ha'
    calc ((Finset.univ.filter fun b : Box (e.matrix_linear_prop_lem_860 a Q) => Q (e.lo π) < e.convexMeasureDef_160 a b π + q (e.lo π)).card : ℝ)
        ≤ (Finset.univ.filter fun b : Box (e.matrix_linear_prop_lem_860 a Q) => b (e.lo π) ∈ V).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ = V.card * Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q)) / M' := by
          rw [eq_div_iff h_lt_hyp_1838.ne', ← hmM]; exact_mod_cast h_step_hyp_24332
      _ ≤ n' * Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q)) / M' := by gcongr
      _ ≤ (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q)) := by
          rw [div_le_iff₀ h_lt_hyp_1838]
          calc (n' : ℝ) * Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q))
              = ((n' : ℝ) * sc.T ^ 10) * (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q)) := by
                rw [mul_assoc (n' : ℝ) (sc.T ^ 10), mul_inv_cancel₀ h_ne_zero_hyp_2010.ne', mul_one]
            _ ≤ M' * (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q)) := by gcongr
            _ = (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q)) * M' := by ring
  have hPl : (Fintype.card Pl : ℝ) ≤ y := by
    have h1 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
      rw [hcard]; linarith [(Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (Fintype.card h_step_hyp_49496) : (0 : ℝ) ≤ _)]
    linarith [hσ, h_step_hyp_56996]
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have h_card_le_hyp_230 : (Fintype.card Pl : ℝ) * (sc.T ^ 10)⁻¹ ≤ (y⁻¹) ^ 88 := by
    rw [← h_le_hyp_13756, ← pow_mul, inv_pow]
    calc (Fintype.card Pl : ℝ) * (y ^ (9 * 10))⁻¹ ≤ y * (y ^ (9 * 10))⁻¹ := by gcongr
      _ = (y ^ 88)⁻¹ * y⁻¹ := by field_simp
      _ ≤ (y ^ 88)⁻¹ * 1 := by gcongr; exact inv_le_one_of_one_le₀ hy1
      _ = (y ^ 88)⁻¹ := mul_one _
  have hτ1 : (y⁻¹) ^ 88 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hy0.le) (inv_le_one_of_one_le₀ hy1)
  refine polynomial_rings_prop_lem_1776 (convex_measure_prop_of_bij_card_lem_4 (act' := fun b c => mvpolyPolyDef_248 e 1 (coreArithmeticDef_598 e a b c) (IsZmodZmodEqPred20 b c)) (τ := (y⁻¹) ^ 88)
    h (fun c => core_arithmetic_eq_of_bij_lem_4 e c) (by positivity) hτ1 ?_ hM) ?_
  · calc _ ≤ ((Finset.univ.biUnion fun π : Pl => (Finset.univ.filter fun b : Box (e.matrix_linear_prop_lem_860 a Q) =>
            Q (e.lo π) < e.convexMeasureDef_160 a b π + q (e.lo π)) ×ˢ (Finset.univ : Finset (Box (e.matrix_linear_prop_lem_860 a q)))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (by
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter,
              and_true]
            by_contra hcon
            push_neg at hcon
            apply hp
            rw [h_step_hyp_48690 p.1 p.2 fun π => by
              have h1 := hcon π
              have h2 := core_arithmetic_lt_lem_450 e ha p.2 π
              omega]
            simp only [Nat.cast_mul])
      _ ≤ ∑ π : Pl, (((Finset.univ.filter fun b : Box (e.matrix_linear_prop_lem_860 a Q) =>
            Q (e.lo π) < e.convexMeasureDef_160 a b π + q (e.lo π)).card : ℝ) * Fintype.card (Box (e.matrix_linear_prop_lem_860 a q))) := by
          have h := Finset.card_biUnion_le (s := Finset.univ) (t := fun π : Pl =>
            (Finset.univ.filter fun b : Box (e.matrix_linear_prop_lem_860 a Q) => Q (e.lo π) < e.convexMeasureDef_160 a b π + q (e.lo π)) ×ˢ
              (Finset.univ : Finset (Box (e.matrix_linear_prop_lem_860 a q))))
          simp only [Finset.card_product, Finset.card_univ] at h
          exact_mod_cast h
      _ ≤ ∑ h_step_hyp_26946 : Pl, (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q)) * Fintype.card (Box (e.matrix_linear_prop_lem_860 a q)) := by
          gcongr with π
          exact h_step_hyp_23802 π
      _ = Fintype.card Pl * (sc.T ^ 10)⁻¹ *
            (Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q)) * Fintype.card (Box (e.matrix_linear_prop_lem_860 a q))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (y⁻¹) ^ 88 * (Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q)) * Fintype.card (Box (e.matrix_linear_prop_lem_860 a q))) := by
          gcongr
  · set m : ℝ := ((Fintype.card σ : ℕ) : ℝ) with h_step_hyp_22828
    set z : ℝ := y⁻¹ with h_step_hyp_5108
    have h_step_hyp_21172 : 0 ≤ z := inv_nonneg.2 hy0.le
    have hzy : z * y = 1 := inv_mul_cancel₀ hy0.ne'
    have matrix_linear_eq_lem_13028 : z ≤ 1 / 51 := by rw [h_step_hyp_5108, one_div]; exact inv_anti₀ (by norm_num) h_step_hyp_41520
    have h_step_hyp_2420 : ConvexMeasureNs1482.tendstoDef sc 1 = z ^ 3 := by
      unfold ConvexMeasureNs1482.tendstoDef
      rw [← h_le_hyp_13756, ← Real.rpow_natCast y 9, ← Real.rpow_mul hy0.le,
        show ((9 : ℕ) : ℝ) * -((1 / 3 : ℝ) ^ 1) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hy0.le, Real.rpow_natCast, h_step_hyp_5108, inv_pow]
    have hκ : artinGaloisDef_72 (z ^ 88) sc.T ≤ 2 * z ^ 33 := by
      have complex_analytic_lt_lem_12 : (z ^ 88) ^ ((3 : ℝ) / 4) = z ^ 66 := by
        rw [← Real.rpow_natCast z 88, ← Real.rpow_mul h_step_hyp_21172,
          show ((88 : ℕ) : ℝ) * ((3 : ℝ) / 4) = ((66 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h_eq_hyp_6356 : z ^ 88 * sc.T ≤ z ^ 66 := by
        rw [← h_le_hyp_13756]
        have h_step_hyp_47332 : z ^ 88 * y ^ 9 = z ^ 79 := by
          rw [show z ^ 88 = z ^ 79 * z ^ 9 by ring, mul_assoc, ← mul_pow, hzy, one_pow, mul_one]
        rw [h_step_hyp_47332]
        exact pow_le_pow_of_le_one h_step_hyp_21172 (by linarith) (by norm_num)
      unfold artinGaloisDef_72
      rw [complex_analytic_lt_lem_12]
      calc Real.sqrt (3 * z ^ 66 + z ^ 88 * sc.T) ≤ Real.sqrt ((2 * z ^ 33) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [h_eq_hyp_6356, pow_nonneg h_step_hyp_21172 66])
        _ = 2 * z ^ 33 := Real.sqrt_sq (by positivity)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have h_step_hyp_32508 : m ≤ y := hσ.trans h_step_hyp_56996
    have hs0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    have det_eq_lem_132 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
    have hsy : Real.sqrt m ≤ y :=
      calc Real.sqrt m ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = y := Real.sqrt_sq hy0.le
    have h_le_hyp_5022 : z ^ 33 ≤ z ^ 3 / 51 := by
      have h_le_hyp_10858 : z ^ 30 ≤ z := by
        simpa using pow_le_pow_of_le_one h_step_hyp_21172 (by linarith) (by norm_num : 1 ≤ 30)
      calc z ^ 33 = z ^ 30 * z ^ 3 := by ring
        _ ≤ z * z ^ 3 := by gcongr
        _ ≤ (1 / 51) * z ^ 3 := by gcongr
        _ = z ^ 3 / 51 := by ring
    have h_card_le_hyp_188 : 8 * m * artinGaloisDef_72 (z ^ 88) sc.T ≤ m * z ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ 8 * m)
      have h2 : m * z ^ 33 ≤ m * (z ^ 3 / 51) := mul_le_mul_of_nonneg_left h_le_hyp_5022 hm0
      have h3 : 0 ≤ m * z ^ 3 := by positivity
      nlinarith [h1, h2, h3]
    have hfin : 2 * (m * z ^ 3) ≤ z * Real.sqrt m := by
      have h_norm_le_hyp_160 : m * z ^ 3 = Real.sqrt m ^ 2 * z ^ 3 := by rw [det_eq_lem_132]
      have h1 : Real.sqrt m ^ 2 * z ^ 3 ≤ Real.sqrt m * y * z ^ 3 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsy hs0) (pow_nonneg h_step_hyp_21172 3)
        nlinarith [this]
      have h2 : Real.sqrt m * y * z ^ 3 = Real.sqrt m * z ^ 2 := by
        rw [show Real.sqrt m * y * z ^ 3 = Real.sqrt m * z ^ 2 * (z * y) by ring, hzy, mul_one]
      have h3 : 2 * (Real.sqrt m * z ^ 2) ≤ z * Real.sqrt m := by
        nlinarith [mul_nonneg (mul_nonneg hs0 h_step_hyp_21172) (by linarith : (0 : ℝ) ≤ 1 - 2 * z)]
      linarith [h_norm_le_hyp_160, h1, h2, h3]
    have h_mem_hyp_2276 : (Fintype.card Pl : ℝ) * (ConvexMeasureNs1482.tendstoDef sc 1 + ConvexMeasureNs1482.tendstoDef sc 1) + Fintype.card h_step_hyp_49496 * ConvexMeasureNs1482.tendstoDef sc 1 =
        m * z ^ 3 := by rw [h_step_hyp_2420, hcard]; ring
    have h_step_hyp_23652 : ((Fintype.card Pl : ℝ) * (8 + 8) + Fintype.card h_step_hyp_49496 * 8) * artinGaloisDef_72 (z ^ 88) sc.T =
        8 * m * artinGaloisDef_72 (z ^ 88) sc.T := by rw [hcard]; ring
    have matrix_linear_eq_lem_6442 : ConvexMeasureNs1482.tendstoDef sc 2 * Real.sqrt m = z * Real.sqrt m := by rw [h_lt_hyp_302]
    linarith [h_mem_hyp_2276, h_step_hyp_23652, h_card_le_hyp_188, hfin, matrix_linear_eq_lem_6442]

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CombinatoricsGraphNs524
