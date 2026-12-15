module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart108
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasure214
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1482CardZmodEq
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeArtinGaloisLePart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyAbsLe1040
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart10
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs2118.ConvexMeasureNs620

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable (w : AnalyticZeroFree.CombinatoricsGraphNs232)

private theorem convex_measure_prop_of_exp_card_lem_8 {sc : CoreArithmeticNs3364} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc q a) (J' : w.ConvexMeasureNs1206 sc q' a) {Δ : Type} [Fintype Δ] {c : towerBound → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : towerBound → ZMod q'} (hX' : MatrixLinearNs1134 X')
    (h_cont_hyp_172 : Indep X' c) (κ : Δ → ℤ) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) {τ₀ : ℝ} (h_step_hyp_15398 : τ₀ + sc.τ ≤ 1 / 2)
    (hpr : card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 X o ≠ κ (c o) + core_arithmetic_iff_lem_206 X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 c) (J'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 c) ≤
      50 * sc.e + 4 * coreArithmeticDef_620 (τ₀ + sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have h_step_hyp_23164 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_step_hyp_56812 : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.A.primeDef_126 P (J.Y X) ⊞₂ w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 c))
        (w.A.primeDef_126 P (J'.Y X') ⊞₂ w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 c)) ≤ 2 * sc.e + 4 * coreArithmeticDef_620 (τ₀ + sc.τ) sc.T := by
    have n₁ : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
    have n₂ : sc.ω.ConvexMeasureNs2124 sc.e _ := J'.names X' hX'
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω n₁ n₂)
      (by linarith [le_trans sc.tot_deg_le_lem_36 (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_le_hyp_10786 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_step_hyp_49020) (Nat.cast_nonneg _)).trans sc.log_le_fld_60
    obtain ⟨E', h_step_hyp_49948, h_exists_hyp_118, h_exp_le_hyp_114, -⟩ := zmod_le_of_abs_lem hX' h_cont_hyp_172 (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have h_le_hyp_1382 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_step_hyp_23164]
      push_cast
      have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
      linarith only [h_mem_hyp_3346, J'.hat]
    obtain ⟨E, h_step_hyp_46612⟩ : ∃ E : towerBound → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have h_coeff_eq_hyp_48 := Indep.wittSubspaceDef_454 h_step_hyp_49948 h_exists_hyp_118 (fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
    have h_step_hyp_57612 : MatrixLinearNs1134 E := by rw [h_step_hyp_46612]; exact h_coeff_eq_hyp_48.1
    have h_ideal_hyp_78 : ConvexMeasureNs634 (sc.τ / 10) E (fun o => κ (c o) + core_arithmetic_iff_lem_206 X' o) := by
      refine ⟨h_step_hyp_57612, ?_⟩
      refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 (A := fun ω => E ω ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (fun o => κ (c o) + core_arithmetic_iff_lem_206 X' o) ω)
        (B := fun ω => E' ω ≠ matrixLinearDef_666 ((P : ℕ) ^ sc.n) (core_arithmetic_iff_lem_206 X') ω) fun ω hA hB => hA ?_) (by linarith)
      simp only [matrixLinearDef_666] at hB ⊢
      rw [h_step_hyp_46612]
      beta_reduce
      rw [hB]
      push_cast
      ring
    obtain ⟨E₀, h_step_hyp_40588⟩ := J.zmod_prop_of_prime_lem_20 w hX P hP
    have h_det_hyp_4 : ConvexMeasureNs634 (sc.τ / 10 + τ₀) E₀ (fun o => κ (c o) + core_arithmetic_iff_lem_206 X' o) := ConvexMeasureNs634.convex_measure_prop_of_zmod_lem_18 h_step_hyp_40588 hpr
    have coeff_ne_zero_of_val_lem : card_abs_prod_le_lem (fun ω => E₀ ω ≠ E ω) ≤ τ₀ + sc.τ := (ConvexMeasureNs634.convex_measure_eq_zero_lem_774 h_det_hyp_4 h_ideal_hyp_78).trans (by linarith)
    have hcf := w.convex_measure_le_of_log_prime_lem P J.convex_measure_eq_lem_2594 J.le_one (ConvexMeasureNs634.deriv_norm_eventually_lem h_step_hyp_40588) h_step_hyp_57612 coeff_ne_zero_of_val_lem h_step_hyp_15398 h_le_hyp_10786
    have h_step_hyp_4754 : ConvexMeasureNs634 sc.τ E' (core_arithmetic_iff_lem_206 X') := ⟨h_step_hyp_49948, by linarith⟩
    have d₁ := h₁ E₀ (ConvexMeasureNs634.mono h_step_hyp_40588 (by linarith))
    have d₂ := h₂ E' h_step_hyp_4754
    have hcone : w.cone_2 P sc.n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c = w.cone_2 P sc.n a E' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c := by
      simp only [CombinatoricsGraphNs232.cone_2, h7, ↓reduceDIte]
      rw [← (w.core P).convex_measure_iff_lem_276 hc, ← (w.core P).convex_measure_eq_lem_510, ← (w.core P).convex_measure_eq_lem_510]
      congr 1
      have hs := AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_312 (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.convex_measure_eq_lem_2594
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_step_hyp_49948 h_exists_hyp_118
      simp only [one_smul] at hs
      rw [h_step_hyp_46612]
      exact hs
    rw [convex_measure_eq_lem_3152 P hc]
    calc dist (w.A.primeDef_126 P (J.Y X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) (w.A.primeDef_126 P (J'.Y X') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c)
        ≤ dist (w.A.primeDef_126 P (J.Y X) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) (w.cone_2 P sc.n a E₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) +
          dist (w.cone_2 P sc.n a E₀ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) (w.cone_2 P sc.n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) +
          dist (w.cone_2 P sc.n a E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) (w.A.primeDef_126 P (J'.Y X') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) c) :=
          dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * coreArithmeticDef_620 (τ₀ + sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
            rw [dist_self]; exact add_le_add d₁ le_rfl
          · refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
            rw [dist_self]; exact add_le_add hcf le_rfl
          · rw [hcone]
            refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * coreArithmeticDef_620 (τ₀ + sc.τ) sc.T := by ring
  have hH : H c ≤ sc.G := by
    have h1 := log_card_sum_le_lem_20 hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.artin_galois_le_lem_1846]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.polynomial_rings_le_lem_1844]
  have hG : 100 ≤ sc.G := le_trans sc.artin_galois_le_lem_1846 sc.polynomial_rings_le_lem_1844
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 := le_trans sc.tot_deg_le_lem_36 (by rw [div_le_one (by linarith [sc.artin_galois_le_lem_1846])]; linarith [sc.artin_galois_le_lem_1846])
  have hF0 : (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 c).integrable_integral_eq_of_tendsto_lem = 0 := (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_eq_hyp_9090 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := artin_galois_prop_lem_1498 w hc hsq he he1 (by rw [h_eq_hyp_9090]; exact hH)
  rw [h_eq_hyp_9090] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.core_arithmetic_prop_lem_2284 sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_step_hyp_56812
  linarith


end ArtinDedekindLSeries.ConvexMeasureNs2118.ConvexMeasureNs620

namespace ArtinDedekindLSeries.ConvexMeasureNs2118

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem convex_measure_le_lem_2194 {A : MatrixLinearNs110} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem sum_le_lem_24 {A : MatrixLinearNs110} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  exact convex_measure_le_lem_2194 _ _ _

theorem zmod_eq_lem_842 {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] :
    CoreArithmeticNs118 (fun z : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) => IsZmodZmodEqPred20 z.1 z.2) := by
  intro c
  have e : {z : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) // IsZmodZmodEqPred20 z.1 z.2 = c} ≃ (∀ α, ZMod (Q α)) :=
    { toFun := fun z => z.1.2
      invFun := fun b => ⟨(fun α => c α - ((b α).val : ZMod (Q₀ α)), b), by
        funext α; simp [IsZmodZmodEqPred20]⟩
      left_inv := by
        rintro ⟨⟨W, b⟩, h⟩
        subst h
        ext α <;> simp [IsZmodZmodEqPred20]
      right_inv := fun b => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private theorem zmod_eq_lem_40 (M m : ℕ) [NeZero M] [NeZero m] :
    CoreArithmeticNs118 (fun z : ZMod M × ZMod m => z.1 + ((z.2.val : ℕ) : ZMod M)) := by
  intro c
  have e : {z : ZMod M × ZMod m // z.1 + ((z.2.val : ℕ) : ZMod M) = c} ≃ ZMod m :=
    { toFun := fun z => z.1.2
      invFun := fun d => ⟨(c - ((d.val : ℕ) : ZMod M), d), by simp⟩
      left_inv := by
        rintro ⟨⟨x, d⟩, h⟩
        subst h
        simp
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private def IsZmodPropPred28 (Q₀ Q : σ → ℕ) : (∀ α, ZMod (Q₀ α) × ZMod (Q α)) ≃ (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) where
  toFun f := (fun α => (f α).1, fun α => (f α).2)
  invFun p := fun α => (p.1 α, p.2 α)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem convex_measure_le_of_zmod_lem_82 {M m : ℕ} [NeZero M] (hmM : m ≤ M) {W : towerBound → ZMod M} (hW : MatrixLinearNs1134 W) :
    card_abs_prod_le_lem (fun o => M - m ≤ (W o).val) ≤ (m : ℝ) / M := by
  classical
  have h := PlacedTensorLiouville.Heights.ConvexMeasureNs320.card_le_lem_1070 hW (Finset.univ.filter fun c : ZMod M => M - m ≤ c.val)
  have hc : (Finset.univ.filter fun c : ZMod M => M - m ≤ c.val).card ≤ m := by
    have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun c : ZMod M => M - m ≤ c.val)
      (t := Finset.Ico (M - m) M) ZMod.val (fun c hc => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hc, ZMod.val_lt c⟩) (ZMod.val_injective M).injOn
    simpa [Nat.card_Ico, Nat.sub_sub_self hmM] using this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.card] at h
  refine h.trans ?_
  gcongr

theorem convex_measure_prop_of_log_card_lem_22 (_hT : IsTendstoEqPred20 sc) (h_step_hyp_7854 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q₀ Q : σ → ℕ}
    [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (h_log_hyp : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (a α))
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (a α)) :
    MatrixLinearExpansionNs (convex_measure_prop_lem_130 1 Prod.fst (tensorLiouvilleDef_10 _ (zmod_eq_lem_842 (Q₀ := Q₀) (Q := Q)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (convex_measure_prop_lem_130 1 Prod.fst (tensorLiouvilleDef_10 Prod.snd matrix_linear_eq_lem_9380 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (Fintype.card σ * (50 * sc.e + 4 * coreArithmeticDef_620 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T)) := by
  intro Z IsConvexMeasureExistsPred82
  have one : ∀ x : w.A.M.F, (1 : ℝ≥0) • x = x := fun x => by simp
  have h_step_hyp_26376 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_1524 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hU : MatrixLinearNs1134 fun ω α => ((Z ω).1 α, (Z ω).2 α) :=
    MatrixLinearNs1134.comp IsConvexMeasureExistsPred82 (MatrixLinearNs370.convex_measure_eq_lem_4216 (IsZmodPropPred28 Q₀ Q).symm)
  obtain ⟨hV1, h_step_hyp_58730⟩ := convex_measure_iff_lem_316.1 hU
  have h_le_hyp_8298 : ∀ α, MatrixLinearNs1134 fun ω => (Z ω).1 α := fun α => (convex_measure_iff_lem_102.1 (hV1 α)).1
  have hbu : ∀ α, MatrixLinearNs1134 fun ω => (Z ω).2 α := fun α => (convex_measure_iff_lem_102.1 (hV1 α)).2.1
  have h_step_hyp_44912 : ∀ α, Indep (fun ω => (Z ω).1 α) (fun ω => (Z ω).2 α) := fun α => (convex_measure_iff_lem_102.1 (hV1 α)).2.2
  have h_det_hyp_82 : ∀ α, MatrixLinearNs1134 fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)) := fun α =>
    MatrixLinearNs1134.comp (hV1 α) (zmod_eq_lem_40 (Q₀ α) (Q α))
  have h_step_hyp_2524 : ∀ α, Q α ≤ Q₀ α := fun α => by
    have h1 : (Q α : ℝ) ≤ Q α * sc.T ^ 4 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith))
    exact_mod_cast h1.trans (hQ α)
  have h_step_hyp_49442 : ∀ α, dist ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (Z ω).1 α))
      ((J α).Y (fun ω => (Z ω).2 α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (Z ω).1 α)) ≤
      50 * sc.e + 4 * coreArithmeticDef_620 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := fun α => by
    have hcard : (Fintype.card (ZMod (Q₀ α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]
      have h_ne_zero_hyp_604 : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      rw [← Real.exp_log h_ne_zero_hyp_604]
      refine Real.exp_le_exp.2 ((h_log_hyp α).trans ?_)
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h_step_hyp_15398 : 2 * (sc.T ^ 4)⁻¹ + sc.τ ≤ 1 / 2 := by
      have he := sc.polynomial_rings_lt_lem_40
      have he1 := sc.zmod_ne_lem_36
      have hτ := sc.prop_fld_2020
      have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h2 : (sc.e / sc.T) ^ 4 ≤ 1 / 100 := by
        have h3 : sc.e / sc.T ≤ 1 / 100 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        calc (sc.e / sc.T) ^ 4 ≤ (sc.e / sc.T) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) h1 (by norm_num)
          _ ≤ 1 / 100 := by rw [pow_one]; exact h3
      have h4 : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
        rw [inv_le_comm₀ val_fld_1524 (by norm_num)]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_step_hyp_26376 4]
      linarith
    have hpr : card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) o ≠
        (fun c : ZMod (Q₀ α) => (c.val : ℤ)) ((Z o).1 α) + core_arithmetic_iff_lem_206 (fun ω => (Z ω).2 α) o) ≤ 2 * (sc.T ^ 4)⁻¹ := by
      refine (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 (B := fun o => Q₀ α - Q α ≤ ((Z o).1 α).val) fun o h => ?_).trans
        ((convex_measure_le_of_zmod_lem_82 (h_step_hyp_2524 α) (h_le_hyp_8298 α)).trans ?_)
      · by_contra hlt
        push Not at hlt
        apply h
        have hb : (((Z o).2 α).val : ℕ) < Q α := ZMod.val_lt _
        have hb' : ((((((Z o).2 α).val : ℕ) : ZMod (Q₀ α))).val) = ((Z o).2 α).val :=
          ZMod.val_cast_of_lt (lt_of_lt_of_le hb (h_step_hyp_2524 α))
        simp only [core_arithmetic_iff_lem_206]
        rw [ZMod.val_add_of_lt (by rw [hb']; omega), hb']
        push_cast
        ring
      · have h_ne_zero_hyp_604 : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        rw [div_le_iff₀ h_ne_zero_hyp_604]
        have h5 : (Q α : ℝ) ≤ (sc.T ^ 4)⁻¹   * Q₀ α := by
          rw [inv_mul_eq_div, le_div_iff₀    val_fld_1524]; exact hQ α
        nlinarith [inv_nonneg.2 val_fld_1524.le]
    exact ConvexMeasureNs620.convex_measure_prop_of_exp_card_lem_8 w (J₀ α) (J α) (h_le_hyp_8298 α).1 hcard (hbu α) (h_step_hyp_44912 α).symm
      (fun c : ZMod (Q₀ α) => (c.val : ℤ)) (h_det_hyp_82 α) h_step_hyp_15398 hpr
  have h_step_hyp_44304 : CombinatoricsGraphNs454 fun α ω => (Z ω).1 α := core_arithmetic_eq_lem_23552 h_step_hyp_58730 fun α => Prod.fst
  have h_le_hyp_1532 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (Z ω).1) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (Z ω).1 α) := by
    have h := sum_eq_of_inj_lem_16 w.A.toConvexMeasureNs210 ⟨(2 : ℚ), by norm_num, by norm_num⟩ h_step_hyp_44304 (fun α => (h_le_hyp_8298 α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold AnalyticZeroFree.coreArithmeticDef_1216
    refine convex_measure_eq_lem_5068 fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (Z ω).1 α)).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (fun ω => ((Z ω).1 α, (Z ω).2 α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (Z ω).1 α)) := fun α =>
    ⟨combinatorics_graph_eq_zero_lem_344 _ (h_le_hyp_8298 α).1, (convex_measure_eq_lem_6708 (h_le_hyp_8298 α).1).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hJ₀ : ∀ α, ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (fun ω => ((Z ω).1 α, (Z ω).2 α))
        ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))) := fun α =>
    ⟨(J₀ α).toArtinGaloisNs814.mean _ (h_det_hyp_82 α), ((J₀ α).toArtinGaloisNs814.fix _ (h_det_hyp_82 α)).mono fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]⟩
  have matrix_eq_zero_lem_168 : ∀ α, ((J α).Y (fun ω => (Z ω).2 α)).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (fun ω => ((Z ω).1 α, (Z ω).2 α)) ((J α).Y (fun ω => (Z ω).2 α)) := fun α =>
    ⟨(J α).toArtinGaloisNs814.mean _ (hbu α), ((J α).toArtinGaloisNs814.fix _ (hbu α)).mono fun ω ω' h => congrArg Prod.snd h⟩
  have abelianHeightsDef_526 := IsMvpolyPolyEqPred34 h_step_hyp_58730 hJ₀ hF
  have r1 := IsMvpolyPolyEqPred34 h_step_hyp_58730 matrix_eq_zero_lem_168 hF
  change dist (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))) ⊞₂
      (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (Z ω).1))
    (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J α).Y (fun ω => (Z ω).2 α)) ⊞₂
      (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (Z ω).1)) ≤ _
  rw [one, h_le_hyp_1532, abelianHeightsDef_526.1, r1.1]
  refine (sum_le_lem_24 _ _ _).trans ?_
  calc ∑ α ∈ Finset.univ, dist ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (Z ω).1 α))
        ((J α).Y (fun ω => (Z ω).2 α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (Z ω).1 α))
      ≤ ∑ _α : σ, (50 * sc.e + 4 * coreArithmeticDef_620 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) :=
        Finset.sum_le_sum fun α _ => h_step_hyp_49442 α
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ArtinDedekindLSeries.ConvexMeasureNs2118
