module
public import Proofs.CoreArithmetic.FieldZmod370

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville MatrixLinearNs370

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def zmodDef_366 (s : ℕ) {N N₁ : ℕ} (x : convexMeasureDef_696 D N) (r : convexMeasureDef_696 D (N₁ / s)) : convexMeasureDef_696 D N₁ :=
  fun j => (((x j).val % s + s * (r j).val : ℕ) : ZMod N₁)

def IsZmodLtPred10 (s : ℕ) {N N₁ : ℕ} (x : convexMeasureDef_696 D N) (r : convexMeasureDef_696 D (N₁ / s)) : convexMeasureDef_696 D (N / s) :=
  fun j => (((x j).val / s : ℕ) : ZMod (N / s)) - (((r j).val : ℕ) : ZMod (N / s))

private theorem convex_measure_ne_zero_lem_12 {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne N₁ (Nat.eq_zero_of_zero_dvd (h ▸ hs₁))

private theorem convex_measure_ne_zero_lem_156 {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : N₁ / s ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N₁)) hs₁) (convex_measure_ne_zero_lem_12 hs₁)).ne'

private theorem convex_measure_eq_lem_6840 {s N N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) (x : convexMeasureDef_696 D N) (r : convexMeasureDef_696 D (N₁ / s))
    (j : D) : (zmodDef_366 s x r j).val = (x j).val % s + s * (r j).val := by
  haveI : NeZero (N₁ / s) := ⟨convex_measure_ne_zero_lem_156 hs₁⟩
  have hs0 : 0 < s := convex_measure_ne_zero_lem_12 hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by linarith)

private theorem convex_measure_eq_lem_538 {s N N₁ : ℕ} [NeZero N] (hs : s ∣ N) {x : convexMeasureDef_696 D N} {r : convexMeasureDef_696 D (N₁ / s)} {j : D}
    (h : (r j).val ≤ (x j).val / s) : (IsZmodLtPred10 s x r j).val = (x j).val / s - (r j).val := by
  have hs0 : 0 < s := convex_measure_ne_zero_lem_12 hs
  have hb : (x j).val / s < N / s :=
    (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (x j).val_lt)
  unfold IsZmodLtPred10
  rw [← Nat.cast_sub h]
  exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hb)

private theorem convex_measure_eq_of_bij_lem_22 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : convexMeasureDef_696 D N × convexMeasureDef_696 D (N₁ / s) => (zmodDef_366 s p.1 p.2, IsZmodLtPred10 s p.1 p.2) := by
  have hs0 : 0 < s := convex_measure_ne_zero_lem_12 hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [convex_measure_eq_lem_6840 hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      simp only [convex_measure_eq_lem_6840 hs₁, em] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have h_eq_hyp_2206 : r = r' := funext hr
    subst h_eq_hyp_2206
    have hx : ∀ j, x j = x' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [convex_measure_eq_lem_6840 hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      have e2 := congrFun h2 j
      simp only [IsZmodLtPred10, sub_left_inj] at e2
      have hb : ∀ y : convexMeasureDef_696 D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have core_arithmetic_exists_lem_920 := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at core_arithmetic_exists_lem_920
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em, core_arithmetic_exists_lem_920]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [convexMeasureDef_696, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem zmod_le_lem_30 {N : ℕ} [NeZero N] (N₁ : ℕ) :
    ComplexAnalyticNs196.card_abs_prod_le_lem (fun a : ZMod N => a.val < N₁) ≤ (N₁ : ℝ) / N := by
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [ZMod.card]
  gcongr
  norm_cast
  calc _ ≤ (Finset.range N₁).card := by
        refine Finset.card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective N).injOn
        intro a ha
        simpa using ha
    _ = N₁ := Finset.card_range N₁

theorem convex_measure_eq_lem_5228 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] (hs : s ∣ N) (hs₁ : s ∣ N₁)
    (x : convexMeasureDef_696 D N) (r : convexMeasureDef_696 D (N₁ / s)) (j : D) :
    (zmodDef_366 s x r j).val % s = (x j).val % s := by
  rw [convex_measure_eq_lem_6840 hs₁]
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem convex_measure_eq_lem_506 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : towerBound → convexMeasureDef_696 D N} {R₁ : towerBound → convexMeasureDef_696 D (N₁ / s)} (hL : MatrixLinearNs1134 L)
    (hR : MatrixLinearNs1134 R₁) (h_le_hyp_10214 : Indep L R₁) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => zmodDef_366 s (L ω) (R₁ ω)) fun ω => IsZmodLtPred10 s (L ω) (R₁ ω)) := by
  have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L R₁) := convex_measure_iff_lem_102.mpr ⟨hL, hR, h_le_hyp_10214⟩
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hp (Equiv.ofBijective _ (convex_measure_eq_of_bij_lem_22 (D := D) hs hs₁))

theorem convex_measure_eq_lem_2756 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : towerBound → convexMeasureDef_696 D N} {R₁ : towerBound → convexMeasureDef_696 D (N₁ / s)} (hL : MatrixLinearNs1134 L)
    (hR : MatrixLinearNs1134 R₁) (h_le_hyp_10214 : Indep L R₁) {Θ : Type} {W : towerBound → Θ} (hW : Indep (mvpoly_poly_eq_lem_28 L R₁) W) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => zmodDef_366 s (L ω) (R₁ ω)) fun ω => IsZmodLtPred10 s (L ω) (R₁ ω)) ∧
      Indep (mvpoly_poly_eq_lem_28 (fun ω => zmodDef_366 s (L ω) (R₁ ω)) fun ω => IsZmodLtPred10 s (L ω) (R₁ ω)) W := by
  refine ⟨convex_measure_eq_lem_506 hs hs₁ hL hR h_le_hyp_10214, Indep.mono hW (fun ω ω' h => ?_) (fun _ _ h => h)⟩
  simp only [Prod.mk.injEq] at h
  show (zmodDef_366 s (L ω) (R₁ ω), IsZmodLtPred10 s (L ω) (R₁ ω)) = (zmodDef_366 s (L ω') (R₁ ω'), IsZmodLtPred10 s (L ω') (R₁ ω'))
  rw [h.1, h.2]

theorem card_ne_lem_24 (b : Module.Basis D ℤ O) {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : towerBound → convexMeasureDef_696 D N} {R₁ : towerBound → convexMeasureDef_696 D (N₁ / s)}
    (hL : MatrixLinearNs1134 L) (hR : MatrixLinearNs1134 R₁) (h_le_hyp_10214 : Indep L R₁) :
    card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 b (L ω) ≠ core_arithmetic_iff_lem_206 b (zmodDef_366 s (L ω) (R₁ ω)) + (s : O) * core_arithmetic_iff_lem_206 b (IsZmodLtPred10 s (L ω) (R₁ ω))) ≤
      Fintype.card D * (N₁ : ℝ) / N := by
  have hsub : ∀ ω, core_arithmetic_iff_lem_206 b (L ω) ≠ core_arithmetic_iff_lem_206 b (zmodDef_366 s (L ω) (R₁ ω)) + (s : O) * core_arithmetic_iff_lem_206 b (IsZmodLtPred10 s (L ω) (R₁ ω)) →
      ∃ j, (L ω j).val < N₁ := by
    intro ω coeff_ne_zero_of_val_lem
    by_contra hcon
    push_neg at hcon
    refine coeff_ne_zero_of_val_lem ?_
    have hle : ∀ c, (R₁ ω c).val ≤ (L ω c).val / s := fun c =>
      ((R₁ ω c).val_lt.le.trans (Nat.div_le_div_right (hcon c)))
    simp only [core_arithmetic_iff_lem_206, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [convex_measure_eq_lem_6840 hs₁, convex_measure_eq_lem_538 hs (hle c)]
    have key : ((L ω c).val : O) = (((L ω c).val % s : ℕ) : O) + (s : O) * (((L ω c).val / s : ℕ) : O) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    simp only [zsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hle c), Int.cast_add, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast]
    linear_combination (b c) * key
  refine (ConvexMeasureNs72.convex_measure_iff_lem_124 hsub).trans ?_
  have hU : MatrixLinearNs370.card_abs_prod_le_lem (fun ω => ∃ j, (L ω j).val < N₁) ≤ ∑ j, MatrixLinearNs370.card_abs_prod_le_lem (fun ω => (L ω j).val < N₁) := by
    unfold MatrixLinearNs370.card_abs_prod_le_lem
    have : {ω | ∃ j, (L ω j).val < N₁} = ⋃ j, {ω | (L ω j).val < N₁} := by ext; simp
    rw [this]
    exact MeasureTheory.measureReal_iUnion_fintype_le _
  refine hU.trans ?_
  have hL' : MatrixLinearNs1134 (fun ω j => (fun j ω => L ω j) j ω) := hL
  have h_step_hyp_46074 : ∀ j, MatrixLinearNs370.card_abs_prod_le_lem (fun ω => (L ω j).val < N₁) ≤ (N₁ : ℝ) / N := by
    intro j
    rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 ((convex_measure_iff_lem_316.mp hL').1 j) (fun a : ZMod N => a.val < N₁)]
    exact zmod_le_lem_30 N₁
  calc ∑ j, MatrixLinearNs370.card_abs_prod_le_lem (fun ω => (L ω j).val < N₁) ≤ ∑ _j : D, (N₁ : ℝ) / N :=
        Finset.sum_le_sum fun j _ => h_step_hyp_46074 j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end AnalyticZeroFree.Field
