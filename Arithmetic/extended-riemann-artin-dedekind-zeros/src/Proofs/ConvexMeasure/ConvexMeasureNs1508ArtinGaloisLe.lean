module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.MatrixLinear.AnalyticZeroFreeArtinGaloisMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem artin_galois_le_lem_270 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem convex_measure_eq_of_zmod_lem_326 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : towerBound → ∀ α, ZMod (q α)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (α : τ) : MatrixLinearNs1134 fun o => Z o α := by
  have hb : CoreArithmeticNs118 (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    convex_measure_prop_of_surj_lem_8 _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact IsConvexMeasureExistsPred82.comp hb

private theorem card_le_of_zmod_lem_4 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : ComplexAnalyticNs196.card_abs_prod_le_lem P ≤ (s.card : ℝ) / n := by
  classical
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem convex_measure_eq_lem_5282 (e : CombinatoricsGraphPairNs Unit Empty σ) {Γ : σ → Type} [∀ α, Fintype (Γ α)] (F : ∀ α, ConvexMeasureNs1988 w (Γ α))
    (Z : towerBound → ∀ α, Γ α) :
    (ConvexMeasureNs1988.coreArithmeticDef_34 F).Y Z = (F (e.up ())).Y (fun o => Z o (e.up ())) ⊞₂ (F (e.lo ())).Y (fun o => Z o (e.lo ())) := by
  have coeff_ne_zero_of_val_lem : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have huniv : (Finset.univ : Finset σ) = {e.up (), e.lo ()} := by
    ext α
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨⟨⟩, i⟩ | x
    · fin_cases i
      · left; rfl
      · right; rfl
    · exact x.elim
  show ConvexMeasureNs1988.IsConvexMeasureEqPred134 F Z = _
  unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134
  rw [huniv, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878.convex_measure_eq_lem_6586 coeff_ne_zero_of_val_lem]

theorem convex_measure_eq_lem_7050 (e : CombinatoricsGraphPairNs Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a Q) (matrix_linear_eq_lem_2406 : a ≤ 2) {wi : ℤ} (hw0 : 0 ≤ wi) {Hn T : ℝ}
    (h_le_hyp_1782 : 1 ≤ Hn) (hwH : (wi : ℝ) ≤ Hn) (hT : 1 ≤ T) (hQ : Hn * T ^ 4 * Q (e.lo ()) ≤ Q (e.up ()))
    {X' : towerBound → Box (e.matrix_linear_prop_lem_860 a Q)} (hX' : MatrixLinearNs1134 X') :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => e.ex a wi (X' o) (e.up ())) (fun o => e.ex a wi (X' o) (e.lo ()))) ∧
      (∀ o, ((e.convexMeasureDef_160 a (X' o) () : ℕ) : ZMod (Q (e.lo ()))) = e.ex a wi (X' o) (e.lo ())) ∧
      card_abs_prod_le_lem (fun o => ((X' o (e.up ())).val : ℤ) ≠
        (a : ℤ) * (((e.ex a wi (X' o) (e.up ())).val : ℤ) + wi * ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) +
          ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) ≤ 2 * (T ^ 4)⁻¹ ∧
      ∀ s : ℤ, 0 ≤ s → (s : ℝ) ≤ Hn →
        card_abs_prod_le_lem (fun o => ((e.wittSubspaceDef_454 s (e.ex a wi (X' o)) (e.up ())).val : ℤ) ≠
          ((e.ex a wi (X' o) (e.up ())).val : ℤ) + s * ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) ≤ (T ^ 4)⁻¹ := by
  classical
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hw0
  have coeff_ne_zero_of_val_lem : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have artin_galois_eq_lem_9628 : e.symm (e.up ()) = Sum.inl ((), 0) := e.symm_apply_apply _
  have polynomial_rings_eq_lem_5442 : e.symm (e.lo ()) = Sum.inl ((), 1) := e.symm_apply_apply _
  have h_step_hyp_22764 : e.matrix_linear_prop_lem_860 a Q (e.up ()) = a * Q (e.up ()) := by simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, artin_galois_eq_lem_9628]
  have h_step_hyp_8514 : e.matrix_linear_prop_lem_860 a Q (e.lo ()) = Q (e.lo ()) / a := by simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, polynomial_rings_eq_lem_5442]
  have h_step_hyp_18148 : ∀ X : Box (e.matrix_linear_prop_lem_860 a Q),
      e.ex a (n : ℤ) X (e.up ()) = ((e.convexMeasureDef_702 a n X () : ℤ) : ZMod (Q (e.up ()))) := by
    intro X; simp [CombinatoricsGraphPairNs.ex, artin_galois_eq_lem_9628]
  have h_step_hyp_41184 : ∀ X : Box (e.matrix_linear_prop_lem_860 a Q),
      e.ex a (n : ℤ) X (e.lo ()) = ((e.convexMeasureDef_160 a X () : ℕ) : ZMod (Q (e.lo ()))) := by
    intro X; simp [CombinatoricsGraphPairNs.ex, polynomial_rings_eq_lem_5442]
  have h_val_lt_hyp_24 : ∀ X : Box (e.matrix_linear_prop_lem_860 a Q), (X (e.lo ())).val < Q (e.lo ()) / a := by
    intro X; exact lt_of_lt_of_eq (ZMod.val_lt (X (e.lo ()))) h_step_hyp_8514
  have h_step_hyp_21668 : ∀ X : Box (e.matrix_linear_prop_lem_860 a Q), (X (e.up ())).val < a * Q (e.up ()) := by
    intro X; exact lt_of_lt_of_eq (ZMod.val_lt (X (e.up ()))) h_step_hyp_22764
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ X : Box (e.matrix_linear_prop_lem_860 a Q), e.convexMeasureDef_160 a X () < Q (e.lo ()) := by
    intro X
    have hr : (X (e.up ())).val % a < a := Nat.mod_lt _ ha.1
    have hd : a * (Q (e.lo ()) / a) = Q (e.lo ()) := Nat.mul_div_cancel' (ha.2 ())
    have h1 : a * ((X (e.lo ())).val + 1) ≤ a * (Q (e.lo ()) / a) := Nat.mul_le_mul_left _ (h_val_lt_hyp_24 X)
    rw [hd, Nat.mul_add, Nat.mul_one] at h1
    unfold CombinatoricsGraphPairNs.convexMeasureDef_160
    linarith
  have h_step_hyp_62436 : ∀ X : Box (e.matrix_linear_prop_lem_860 a Q), (e.ex a (n : ℤ) X (e.lo ())).val = e.convexMeasureDef_160 a X () := by
    intro X; rw [h_step_hyp_41184, ZMod.val_natCast, Nat.mod_eq_of_lt (polynomial_rings_le_of_mvpoly_poly_lem_152 X)]
  have hE : MatrixLinearNs1134 fun o => e.ex a (n : ℤ) (X' o) := hX'.comp (e.convex_measure_prop_lem_310 ha _)
  refine ⟨?_, fun o => (h_step_hyp_41184 (X' o)).symm, ?_, ?_⟩
  · let g : Box Q →+ ZMod (Q (e.up ())) × ZMod (Q (e.lo ())) :=
      (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e.up ())).prod
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e.lo ()))
    have hg : CoreArithmeticNs118 g := convex_measure_prop_of_surj_lem_8 g (by
      rintro ⟨y₁, y₂⟩
      refine ⟨Function.update (Function.update 0 (e.up ()) y₁) (e.lo ()) y₂, ?_⟩
      simp [g, coeff_ne_zero_of_val_lem])
    exact hE.comp hg
  · have key : ∀ X : Box (e.matrix_linear_prop_lem_860 a Q), ¬ ((X (e.up ())).val / a < (1 + n) * Q (e.lo ())) →
        ((X (e.up ())).val : ℤ) = (a : ℤ) * (((e.ex a (n : ℤ) X (e.up ())).val : ℤ) +
          (n : ℤ) * ((e.ex a (n : ℤ) X (e.lo ())).val : ℤ)) + ((e.ex a (n : ℤ) X (e.lo ())).val : ℤ) := by
      intro X hX
      rw [not_lt] at hX
      have hx := h_val_lt_hyp_24 X
      have hxl : (X (e.lo ())).val < Q (e.lo ()) := lt_of_lt_of_le hx (Nat.div_le_self _ _)
      have log_height_le_lem_26 : (X (e.up ())).val / a < Q (e.up ()) := by
        rw [Nat.div_lt_iff_lt_mul ha.1, mul_comm]; exact h_step_hyp_21668 X
      have h_log_height_eq_hyp_10 := polynomial_rings_le_of_mvpoly_poly_lem_152 X
      have h_step_hyp_41738 : n * e.convexMeasureDef_160 a X () ≤ n * Q (e.lo ()) := Nat.mul_le_mul_left _ h_log_height_eq_hyp_10.le
      have hsum : (X (e.lo ())).val + n * e.convexMeasureDef_160 a X () < (X (e.up ())).val / a := by
        rw [Nat.add_mul, Nat.one_mul] at hX; linarith
      have h_mem_hyp_2608 : 0 ≤ e.convexMeasureDef_702 a n X () := by
        unfold CombinatoricsGraphPairNs.convexMeasureDef_702
        have : (((X (e.lo ())).val + n * e.convexMeasureDef_160 a X () : ℕ) : ℤ) < (((X (e.up ())).val / a : ℕ) : ℤ) := by
          exact_mod_cast hsum
        simp only [Nat.cast_add, Nat.cast_mul] at this
        linarith
      have h_det_lt_hyp_4 : e.convexMeasureDef_702 a n X () < Q (e.up ()) := by
        unfold CombinatoricsGraphPairNs.convexMeasureDef_702
        have : (((X (e.up ())).val / a : ℕ) : ℤ) < (Q (e.up ()) : ℤ) := by exact_mod_cast log_height_le_lem_26
        have h2 : (0 : ℤ) ≤ (n : ℤ) * (e.convexMeasureDef_160 a X () : ℤ) := by positivity
        have h3 : (0 : ℤ) ≤ ((X (e.lo ())).val : ℤ) := by positivity
        linarith
      have h_step_hyp_27842 : ((e.ex a (n : ℤ) X (e.up ())).val : ℤ) = e.convexMeasureDef_702 a n X () := by
        rw [h_step_hyp_18148, ZMod.val_intCast, Int.emod_eq_of_lt h_mem_hyp_2608 (by exact_mod_cast h_det_lt_hyp_4)]
      rw [h_step_hyp_27842, h_step_hyp_62436 X]
      have log_height_abs_le_lem := Nat.div_add_mod (X (e.up ())).val a
      have hz : (a : ℤ) * (((X (e.up ())).val / a : ℕ) : ℤ) + (((X (e.up ())).val % a : ℕ) : ℤ) =
          ((X (e.up ())).val : ℤ) := by exact_mod_cast log_height_abs_le_lem
      unfold CombinatoricsGraphPairNs.convexMeasureDef_702 CombinatoricsGraphPairNs.convexMeasureDef_160
      simp only [Nat.cast_add, Nat.cast_mul]
      linear_combination -hz
    have val_fld_1524 : (0 : ℝ) < T ^ 4 := by positivity
    have h_eq_hyp_3954 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.1
    have hn : (n : ℝ) ≤ Hn := by exact_mod_cast hwH
    have h_step_hyp_20832 : (0 : ℝ) ≤ Q (e.lo ()) := by positivity
    calc _ ≤ card_abs_prod_le_lem (fun o => (X' o (e.up ())).val / a < (1 + n) * Q (e.lo ())) :=
          artin_galois_le_lem_270 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = ComplexAnalyticNs196.card_abs_prod_le_lem (fun y : ZMod (e.matrix_linear_prop_lem_860 a Q (e.up ())) => y.val / a < (1 + n) * Q (e.lo ())) :=
          CombinatoricsGraphNs104.convex_measure_eq_lem_1192 (convex_measure_eq_of_zmod_lem_326 hX' _) (fun y => y.val / a < (1 + n) * Q (e.lo ()))
      _ ≤ ((Finset.range ((1 + n) * Q (e.lo ()) * a)).card : ℝ) / (e.matrix_linear_prop_lem_860 a Q (e.up ()) : ℕ) :=
          card_le_of_zmod_lem_4 _ (fun y hy => Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul ha.1).mp hy))
      _ ≤ 2 * (T ^ 4)⁻¹ := by
          rw [Finset.card_range, h_step_hyp_22764]
          push_cast
          have h_eq_hyp_1326 : (1 + n) * (Q (e.lo ()) : ℝ) * T ^ 4 ≤ 2 * Q (e.up ()) := by
            have h1 : (1 + n : ℝ) ≤ 2 * Hn := by linarith
            calc (1 + n) * (Q (e.lo ()) : ℝ) * T ^ 4 ≤ 2 * Hn * Q (e.lo ()) * T ^ 4 := by
                  gcongr
              _ = 2 * (Hn * T ^ 4 * Q (e.lo ())) := by ring
              _ ≤ 2 * Q (e.up ()) := by linarith
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right h_eq_hyp_1326 (inv_nonneg.mpr val_fld_1524.le)
          rw [mul_assoc, mul_inv_cancel₀ val_fld_1524.ne', mul_one] at this
          nlinarith
  · intro s hs0 h_exp_le_hyp_142
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    have h_mem_hyp_1758 : MatrixLinearNs1134 fun o => e.ex a (n : ℤ) (X' o) (e.up ()) := convex_measure_eq_of_zmod_lem_326 hE _
    have key : ∀ Z : Box Q, ¬ (Q (e.up ()) ≤ (Z (e.up ())).val + m * Q (e.lo ())) →
        ((e.wittSubspaceDef_454 (m : ℤ) Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by
      intro Z IsConvexMeasureExistsPred82
      rw [not_le] at IsConvexMeasureExistsPred82
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have h_step_hyp_62116 : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up ())).val + m * (Z (e.lo ())).val < Q (e.up ()) := by linarith
      rw [e.zmod_eq_lem_522]
      have hc : Z (e.up ()) + ((((m : ℤ) * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val + m * (Z (e.lo ())).val : ℕ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    have val_fld_1524 : (0 : ℝ) < T ^ 4 := by positivity
    have h_eq_hyp_3954 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hm : (m : ℝ) ≤ Hn := by exact_mod_cast h_exp_le_hyp_142
    calc _ ≤ card_abs_prod_le_lem (fun o => Q (e.up ()) ≤ (e.ex a (n : ℤ) (X' o) (e.up ())).val + m * Q (e.lo ())) :=
          artin_galois_le_lem_270 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = ComplexAnalyticNs196.card_abs_prod_le_lem (fun y : ZMod (Q (e.up ())) => Q (e.up ()) ≤ y.val + m * Q (e.lo ())) :=
          CombinatoricsGraphNs104.convex_measure_eq_lem_1192 h_mem_hyp_1758 (fun y => Q (e.up ()) ≤ y.val + m * Q (e.lo ()))
      _ ≤ ((Finset.Ico (Q (e.up ()) - m * Q (e.lo ())) (Q (e.up ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          card_le_of_zmod_lem_4 _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ (T ^ 4)⁻¹ := by
          rw [Nat.card_Ico]
          have hc : ((Q (e.up ()) - (Q (e.up ()) - m * Q (e.lo ())) : ℕ) : ℝ) ≤ m * Q (e.lo ()) := by
            exact_mod_cast tsub_tsub_le
          have h_eq_hyp_1326 : (m : ℝ) * Q (e.lo ()) * T ^ 4 ≤ Q (e.up ()) := by
            calc (m : ℝ) * Q (e.lo ()) * T ^ 4 ≤ Hn * Q (e.lo ()) * T ^ 4 := by gcongr
              _ = Hn * T ^ 4 * Q (e.lo ()) := by ring
              _ ≤ Q (e.up ()) := hQ
          rw [div_le_iff₀ h_eq_hyp_3954]
          have := mul_le_mul_of_nonneg_right h_eq_hyp_1326 (inv_nonneg.mpr val_fld_1524.le)
          rw [mul_assoc, mul_inv_cancel₀ val_fld_1524.ne', mul_one] at this
          nlinarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508
