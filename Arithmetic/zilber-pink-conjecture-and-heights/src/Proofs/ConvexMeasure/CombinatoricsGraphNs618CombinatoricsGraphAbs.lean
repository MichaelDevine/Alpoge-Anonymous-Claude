module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ArtinGaloisPred10

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.ConvexMeasureNs2150
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3052

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem combinatorics_graph_prop_of_abs_sum_lem_8 {D a b x y : ℕ} (hD : 0 < D) (hx : x < D) (hy : y < D)
    (h : a * D + x = b * D + y) : a = b ∧ x = y := by
  have h1 : (a * D + x) / D = (b * D + y) / D := by rw [h]
  have h2 : (a * D + x) % D = (b * D + y) % D := by rw [h]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hx, zero_add] at h1
  rw [Nat.add_comm (b * D), Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hy, zero_add] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] at h2
  rw [Nat.add_comm (b * D), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at h2
  exact ⟨h1, h2⟩

theorem combinatorics_graph_lt_lem_484 {D m a x : ℕ} (ha : a < m) (hx : x < D) : a * D + x < D * m := by
  have h1 : (a + 1) * D ≤ m * D := Nat.mul_le_mul_right D ha
  nlinarith

theorem convex_measure_eq_of_zmod_lem_24 {n a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem zmod_eq_lem_598 {h : ℕ} {D val_fld_1148 : σ → ℕ} [NeZero h] [∀ α, NeZero (D α)] [∀ α, NeZero (val_fld_1148 α)]
    [∀ α, NeZero (D α * h ^ 2)] {U : towerBound → ∀ α, ZMod (val_fld_1148 α)} {V₀ : towerBound → ∀ _ : σ, ZMod (h ^ 2)}
    {MatrixLinearNs1188 : towerBound → ∀ _ : σ, ZMod h} {L : towerBound → ∀ α, ZMod (D α)} (hG : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 MatrixLinearNs1188 L)))) :
    MatrixLinearNs1134 fun ω α => (((V₀ ω α + (((MatrixLinearNs1188 ω α).val : ℕ) : ZMod (h ^ 2))).val * D α + (L ω α).val : ℕ) :
      ZMod (D α * h ^ 2)) := by
  let f : ((∀ α, ZMod (val_fld_1148 α)) × ((∀ _ : σ, ZMod (h ^ 2)) × ((∀ _ : σ, ZMod h) × (∀ α, ZMod (D α))))) →
      (∀ α, ZMod (D α * h ^ 2)) × ((∀ α, ZMod (val_fld_1148 α)) × (∀ _ : σ, ZMod h)) := fun p =>
    (fun α => (((p.2.1 α + (((p.2.2.1 α).val : ℕ) : ZMod (h ^ 2))).val * D α + (p.2.2.2 α).val : ℕ) :
      ZMod (D α * h ^ 2)), (p.1, p.2.2.1))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hy, hu, h_step_hyp_32114⟩ := he
      subst hu h_step_hyp_32114
      have key : ∀ α, v α = v' α ∧ l α = l' α := by
        intro α
        have e1 := congrFun hy α
        have hD : 0 < D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have := convex_measure_eq_of_zmod_lem_24 (combinatorics_graph_lt_lem_484 (ZMod.val_lt _) (l α).val_lt)
          (combinatorics_graph_lt_lem_484 (ZMod.val_lt _) (l' α).val_lt) e1
        obtain ⟨h1, h2⟩ := combinatorics_graph_prop_of_abs_sum_lem_8 hD (l α).val_lt (l' α).val_lt this
        exact ⟨add_right_cancel (ZMod.val_injective _ h1), ZMod.val_injective _ h2⟩
      simp only [Prod.mk.injEq]
      exact ⟨trivial, funext fun α => (key α).1, trivial, funext fun α => (key α).2⟩
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  have := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hG (Equiv.ofBijective f hf))
  exact this

theorem convex_measure_le_of_zmod_lem_30 {n : ℕ} [NeZero n] {E : towerBound → ZMod n} (hE : MatrixLinearNs1134 E) (c : ℕ) :
    card_abs_prod_le_lem (fun ω => (E ω).val < c) ≤ (c : ℝ) / n := by
  classical
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hE (fun u => u.val < c), ComplexAnalyticNs196.card_abs_prod_le_lem, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (Finset.univ.filter fun u : ZMod n => u.val < c).card ≤ (Finset.range c).card := by
    apply Finset.card_le_card_of_injOn (fun u : ZMod n => u.val)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simpa using hu
    · intro a _ b _ hab
      exact ZMod.val_injective n hab
  rw [Finset.card_range] at hcard
  have h' : ((Finset.univ.filter fun u : ZMod n => u.val < c).card : ℝ) ≤ c := by exact_mod_cast hcard
  convert h'

theorem convex_measure_le_of_zmod_lem_14 {n : ℕ} [NeZero n] {E : towerBound → ZMod n} (hE : MatrixLinearNs1134 E) (c : ℕ) :
    card_abs_prod_le_lem (fun ω => n ≤ (E ω).val + c) ≤ (c : ℝ) / n := by
  classical
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hE (fun u => n ≤ u.val + c), ComplexAnalyticNs196.card_abs_prod_le_lem, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (Finset.univ.filter fun u : ZMod n => n ≤ u.val + c).card ≤ (Finset.Ico (n - c) n).card := by
    apply Finset.card_le_card_of_injOn (fun u : ZMod n => u.val)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨by omega, u.val_lt⟩
    · intro a _ b _ hab
      exact ZMod.val_injective n hab
  rw [Nat.card_Ico] at hcard
  have : n - (n - c) ≤ c := by omega
  have h' : ((Finset.univ.filter fun u : ZMod n => n ≤ u.val + c).card : ℝ) ≤ c := by
    exact_mod_cast hcard.trans this
  convert h'

theorem zmod_ne_lem_40 {q val_fld_1148 N : ℕ} [NeZero q] [NeZero val_fld_1148] [NeZero N] {P : ℕ} {τ₁ τ₂ : ℝ}
    {Z X : towerBound → ZMod q} {U : towerBound → ZMod val_fld_1148} {Y : towerBound → ZMod N} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (hU : MatrixLinearNs1134 U)
    (hX : ∀ ω, X ω = Z ω + (((U ω).val : ℕ) : ZMod q) - ((P * (Y ω).val : ℕ) : ZMod q))
    (h1 : (P : ℝ) * N ≤ τ₁ * val_fld_1148) (h2 : (val_fld_1148 : ℝ) ≤ τ₂ * q) :
    card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 X ω ≠ core_arithmetic_iff_lem_206 Z ω + core_arithmetic_iff_lem_206 (fun ω => U ω - ((P * (Y ω).val : ℕ) : ZMod val_fld_1148)) ω) ≤ τ₁ + τ₂ := by
  classical
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have h_mem_hyp_3974 : (0 : ℝ) < val_fld_1148 := Nat.cast_pos.mpr (NeZero.pos val_fld_1148)
  have hA := convex_measure_le_of_zmod_lem_30 hU (P * N)
  have hB := convex_measure_le_of_zmod_lem_14 IsConvexMeasureExistsPred82 val_fld_1148
  have hmono : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 X ω ≠ core_arithmetic_iff_lem_206 Z ω + core_arithmetic_iff_lem_206 (fun ω => U ω - ((P * (Y ω).val : ℕ) : ZMod val_fld_1148)) ω) ≤
      card_abs_prod_le_lem (fun ω => (U ω).val < P * N ∨ q ≤ (Z ω).val + val_fld_1148) := by
    unfold card_abs_prod_le_lem
    refine MeasureTheory.measureReal_mono (fun ω h_step_hyp_23802 => ?_) (MeasureTheory.measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at h_step_hyp_23802 ⊢
    by_contra hc
    push Not at hc
    obtain ⟨hc1, norm_le_lem_26⟩ := hc
    apply h_step_hyp_23802
    have hy : P * (Y ω).val ≤ (U ω).val := le_trans (Nat.mul_le_mul_left P (Y ω).val_lt.le) hc1
    have h_le_hyp_6554 : U ω - ((P * (Y ω).val : ℕ) : ZMod val_fld_1148) = (((U ω).val - P * (Y ω).val : ℕ) : ZMod val_fld_1148) := by
      rw [Nat.cast_sub hy, ZMod.natCast_zmod_val]
    have h_val_hyp_70 : (U ω).val - P * (Y ω).val < val_fld_1148 := lt_of_le_of_lt (Nat.sub_le _ _) (U ω).val_lt
    have h_step_hyp_8582 : (U ω - ((P * (Y ω).val : ℕ) : ZMod val_fld_1148)).val = (U ω).val - P * (Y ω).val := by
      rw [h_le_hyp_6554, ZMod.val_natCast, Nat.mod_eq_of_lt h_val_hyp_70]
    have hX' : X ω = (((Z ω).val + ((U ω).val - P * (Y ω).val) : ℕ) : ZMod q) := by
      rw [hX ω, Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_zmod_val]
      ring
    have hlt : (Z ω).val + ((U ω).val - P * (Y ω).val) < q := by omega
    show ((X ω).val : ℤ) = ((Z ω).val : ℤ) + ((U ω - ((P * (Y ω).val : ℕ) : ZMod val_fld_1148)).val : ℤ)
    rw [h_step_hyp_8582, hX', ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  have matrix_eq_of_mvpoly_poly_lem_14 : card_abs_prod_le_lem (fun ω => (U ω).val < P * N ∨ q ≤ (Z ω).val + val_fld_1148) ≤
      card_abs_prod_le_lem (fun ω => (U ω).val < P * N) + card_abs_prod_le_lem (fun ω => q ≤ (Z ω).val + val_fld_1148) := by
    unfold card_abs_prod_le_lem
    rw [Set.ofPred_or]
    exact MeasureTheory.measureReal_union_le _ _
  have e1 : (((P * N : ℕ) : ℝ)) / val_fld_1148 ≤ τ₁ := by
    rw [div_le_iff₀ h_mem_hyp_3974]
    push_cast
    linarith
  have e2 : (val_fld_1148 : ℝ) / q ≤ τ₂ := by
    rw [div_le_iff₀ hq]
    linarith
  linarith

theorem zmod_le_lem_32 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

theorem convex_measure_le_of_zmod_lem_82 {N : ℕ} [NeZero N] {Y : towerBound → ZMod N} (hY : MatrixLinearNs1134 Y) (t : ℕ) :
    card_abs_prod_le_lem (fun ω => t ≤ (Y ω).val) ≤ ((N - t : ℕ) : ℝ) / N := by
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hY (fun y => t ≤ y.val)]
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter (fun y : ZMod N => t ≤ y.val)).card ≤ (Finset.Ico t N).card := by
    apply Finset.card_le_card_of_injOn (fun y : ZMod N => y.val)
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨hy, ZMod.val_lt y⟩
    · intro a _ b _ hab
      exact ZMod.val_injective N hab
  rw [Nat.card_Ico] at hc
  have hc' : ((Finset.univ.filter (fun y : ZMod N => t ≤ y.val)).card : ℝ) ≤ ((N - t : ℕ) : ℝ) := by
    exact_mod_cast hc
  convert hc'

theorem convex_measure_eq_zero_of_zmod_lem_34 {h : ℕ} [NeZero h] {Y : towerBound → ZMod h} (hY : MatrixLinearNs1134 Y) :
    card_abs_prod_le_lem (fun ω => Y ω = 0) ≤ 1 / h := by
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hY (fun y => y = 0)]
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter (fun y : ZMod h => y = 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha, hb]
  have hc' : ((Finset.univ.filter (fun y : ZMod h => y = 0)).card : ℝ) ≤ 1 := by exact_mod_cast hc
  convert hc'

theorem convex_measure_ne_of_abs_lem {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] {P : ℕ} {τ : ℝ}
    {X X' : towerBound → ZMod q} {Y : towerBound → ZMod N} {W : towerBound → ZMod M} (hY : MatrixLinearNs1134 Y)
    (hX' : ∀ ω, X' ω = X ω + ((P * (Y ω).val : ℕ) : ZMod q) -
      ((P * (Y ω + (((W ω).val : ℕ) : ZMod N)).val : ℕ) : ZMod q))
    (hM : (M : ℝ) ≤ τ * N) :
    card_abs_prod_le_lem (fun ω => X' ω ≠ mvpolyPolyDef_12 X (fun ω => -((P * (W ω).val : ℕ) : ℤ)) ω) ≤ τ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ ω, X' ω ≠ mvpolyPolyDef_12 X (fun ω => -((P * (W ω).val : ℕ) : ℤ)) ω → N - M ≤ (Y ω).val := by
    intro ω coeff_ne_zero_of_val_lem
    by_contra hlt'
    have hlt := not_le.mp hlt'
    apply coeff_ne_zero_of_val_lem
    have hW : (W ω).val < M := ZMod.val_lt _
    have hsum : (Y ω).val + (W ω).val < N := by omega
    have h_le_hyp_8788 : (W ω).val < N := by omega
    have core_arithmetic_eq_lem_15176 : (Y ω + (((W ω).val : ℕ) : ZMod N)).val = (Y ω).val + (W ω).val := by
      rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt h_le_hyp_8788]
      exact hsum
    rw [hX' ω, core_arithmetic_eq_lem_15176]
    simp only [mvpolyPolyDef_12]
    push_cast
    ring
  have hMN : N - (N - M) ≤ M := by omega
  calc card_abs_prod_le_lem _ ≤ card_abs_prod_le_lem (fun ω => N - M ≤ (Y ω).val) := zmod_le_lem_32 key
    _ ≤ ((N - (N - M) : ℕ) : ℝ) / N := convex_measure_le_of_zmod_lem_82 hY _
    _ ≤ (M : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ hN.le
        exact_mod_cast hMN
    _ ≤ τ := by rw [div_le_iff₀ hN]; exact hM

theorem zmod_ne_lem_92 {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] [NeZero (h * D)]
    {V₀ : towerBound → ZMod (h ^ 2)} {MatrixLinearNs1188 : towerBound → ZMod h} {L Y₀ : towerBound → ZMod D} (hH : MatrixLinearNs1134 MatrixLinearNs1188) :
    card_abs_prod_le_lem (fun ω => (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
             (((((((MatrixLinearNs1188 ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
               ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((MatrixLinearNs1188 ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2))) ≤ 1 / h := by
  have key : ∀ ω, (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
        (((((((MatrixLinearNs1188 ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
          ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((MatrixLinearNs1188 ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2)) → MatrixLinearNs1188 ω = 0 := by
    intro ω coeff_ne_zero_of_val_lem
    by_contra h0
    apply coeff_ne_zero_of_val_lem
    have h_step_hyp_26740 : 1 ≤ (MatrixLinearNs1188 ω).val := Nat.one_le_iff_ne_zero.mpr fun e => h0 ((ZMod.val_eq_zero _).mp e)
    have h_step_hyp_32114 : (MatrixLinearNs1188 ω).val < h := ZMod.val_lt _
    have hy : (Y₀ ω).val < D := ZMod.val_lt _
    have hl : (L ω).val < D := ZMod.val_lt _
    have hD1 : D ≤ (MatrixLinearNs1188 ω).val * D := Nat.le_mul_of_pos_left D h_step_hyp_26740
    have hle : (Y₀ ω).val ≤ (MatrixLinearNs1188 ω).val * D + (L ω).val := by omega
    have h_diff_hyp_40 : ((MatrixLinearNs1188 ω).val + 1) * D ≤ h * D := Nat.mul_le_mul_right D h_step_hyp_32114
    have hlt : (MatrixLinearNs1188 ω).val * D + (L ω).val - (Y₀ ω).val < h * D := by
      have : (MatrixLinearNs1188 ω).val * D + (L ω).val < ((MatrixLinearNs1188 ω).val + 1) * D := by rw [add_mul, one_mul]; omega
      omega
    have hW : ((((MatrixLinearNs1188 ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val =
        (MatrixLinearNs1188 ω).val * D + (L ω).val - (Y₀ ω).val := by
      rw [← Nat.cast_sub hle, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have h_log_height_hyp : (MatrixLinearNs1188 ω).val < h ^ 2 := lt_of_lt_of_le h_step_hyp_32114 (Nat.le_self_pow two_ne_zero h)
    have hV : (V₀ ω + (((MatrixLinearNs1188 ω).val : ℕ) : ZMod (h ^ 2))).val = ((V₀ ω).val + (MatrixLinearNs1188 ω).val) % h ^ 2 := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt h_log_height_hyp]
    have absDef_164 : ((((V₀ ω).val + (MatrixLinearNs1188 ω).val) % h ^ 2 * D : ℕ) : ZMod (D * h ^ 2)) =
        ((((V₀ ω).val + (MatrixLinearNs1188 ω).val) * D : ℕ) : ZMod (D * h ^ 2)) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mul_comm D (h ^ 2), Nat.mul_mod_mul_right, Nat.mul_mod_mul_right,
        Nat.mod_mod]
    have hsum : (V₀ ω).val * D + (Y₀ ω).val + ((MatrixLinearNs1188 ω).val * D + (L ω).val - (Y₀ ω).val) =
        ((V₀ ω).val + (MatrixLinearNs1188 ω).val) * D + (L ω).val := by
      rw [add_assoc, Nat.add_sub_cancel' hle]
      ring
    rw [hW, hV, ← Nat.cast_add, hsum, Nat.cast_add, Nat.cast_add, absDef_164]
  calc card_abs_prod_le_lem _ ≤ card_abs_prod_le_lem (fun ω => MatrixLinearNs1188 ω = 0) := zmod_le_lem_32 key
    _ ≤ 1 / h := convex_measure_eq_zero_of_zmod_lem_34 hH

end AnalyticZeroFree.ConvexMeasureNs2150
