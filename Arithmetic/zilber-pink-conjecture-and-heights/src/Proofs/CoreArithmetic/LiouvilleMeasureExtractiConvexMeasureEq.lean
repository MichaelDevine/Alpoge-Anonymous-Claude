module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs2054Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart13

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def convex_measure_eq_lem_4730 (ξ e : E) (y : ℝ) : E := ξ + y • e

abbrev CoreArithmeticNs1212.poly_tot_deg_mem_of_mvpoly_lem {r : PolynomialRingsNs2058 E E} (ρ : CoreArithmeticNs1212 r) (e : E) (b : ℝ) (a : Tag E) : ρ.Sub Unit :=
  ρ.core_arithmetic_prop_lem_2 ⟨0, 0⟩ (convex_measure_eq_lem_4730 a.c e) a.h b

namespace CoreArithmeticNs1212
variable {r : PolynomialRingsNs2058 E E} (ρ : CoreArithmeticNs1212 r)

private theorem core_arithmetic_le_lem_1838 (e : E) (b : ℝ) (a : Tag E) {y : ℝ} (hy : 0 ≤ y) :
    ρ.poly_tot_deg_mem_of_mvpoly_lem e b a ≤ ρ.U ⟨a.c + y • e, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
  (ρ.abs_exists_lem_32 _ _ _ _).1 ⟨y, hy, rfl⟩

private theorem core_arithmetic_le_lem_322 {e : E} {b : ℝ} {a : Tag E} {X : ρ.Sub Unit}
    (hX : ∀ y, 0 ≤ y → X ≤ ρ.U ⟨a.c + y • e, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩) : X ≤ ρ.poly_tot_deg_mem_of_mvpoly_lem e b a :=
  (ρ.abs_exists_lem_32 _ _ _ _).2 fun _ ⟨y, hy, hA⟩ => hA ▸ hX y hy

private theorem core_arithmetic_le_lem_3224 (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.poly_tot_deg_mem_of_mvpoly_lem e b a :=
  ρ.core_arithmetic_le_lem_322 fun _ _ => le_sup_right

private theorem core_arithmetic_le_lem_3104 (e : E) (b : ℝ) (a : Tag E) : ρ.poly_tot_deg_mem_of_mvpoly_lem e b a ≤ ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.core_arithmetic_le_lem_1838 e b a le_rfl

private theorem core_arithmetic_le_lem_4832 (e : E) (b : ℝ) (a : Tag E) :
    ρ.poly_tot_deg_mem_of_mvpoly_lem e b a ≤ ρ.U ⟨a.c + e, a.h - b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.core_arithmetic_le_lem_1838 e b a zero_le_one

private theorem core_arithmetic_ne_lem_12 (e : E) (a : Tag E) : Antitone fun b => ρ.poly_tot_deg_mem_of_mvpoly_lem e b a :=
  fun _ _ hb => ρ.tensor_liouville_le_lem_94 _ _ le_rfl hb

private theorem core_arithmetic_ne_lem_28 (e : E) (a : Tag E) (b b' : ℝ) : ρ.M.rel (ρ.poly_tot_deg_mem_of_mvpoly_lem e b a) (ρ.poly_tot_deg_mem_of_mvpoly_lem e b' a) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ρ.M.core_arithmetic_le_lem_42 (ρ.core_arithmetic_le_lem_3104 e b a) (ρ.core_arithmetic_le_lem_3224 e b' a))
  rw [ρ.M.matrix_linear_eq_lem_12718, ρ.matrix_eq_lem_2910]
  exact ENNReal.ofReal_ne_top

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem matrix_eq_lem_2284 (k : Tag E) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [low]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem core_arithmetic_le_lem_2230 {ι : Type} [Fintype ι] (a : ι → Tag E) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  le_sup (f := ρ.U ∘ a) (mem_univ i)
end CoreArithmeticNs1212

namespace CoreArithmeticNs2054
variable {r : PolynomialRingsNs2058 E E} (h : CoreArithmeticNs2054 r) (ρ : CoreArithmeticNs1212 r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

private theorem exp_norm_eq_lem_60 (ξ ζ : E) (c d : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩) (ρ.K ⟨ζ, d⟩) = ENNReal.ofReal (Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2)) := by
  rw [ρ.matrix_eq_lem_2910, h.exp_norm_eq_lem]

private theorem core_arithmetic_eq_of_tendsto_norm_lem {α : Type} {l : Filter α} {ξ ζ : α → E} {c d : α → ℝ}
    (hl : Tendsto (fun x => c x - d x + ‖ξ x - ζ x‖ ^ 2 / 2) l atBot) :
    ρ.M.MatrixLinearExpansionNs l (fun x => ρ.U ⟨ξ x, c x⟩) fun x => ρ.K ⟨ζ x, d x⟩ := by
  simpa only [CoreArithmeticNs3730.MatrixLinearExpansionNs, h.exp_norm_eq_lem_60 ρ, ENNReal.ofReal_zero, Function.comp_apply] using
    ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hl)

private theorem core_arithmetic_eq_lem_23028 (e : E) (b : ℝ) (a : Tag E) {x : ℝ} (hx : 0 < x) {Y : Finset ℝ}
    (hY : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ x) :
    ρ.M.MatrixLinearExpansionNs atTop
      (fun R : ℝ => (ρ.U a ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨a.c + x • e, a.h - x * b⟩ ⊔ ρ.K ⟨0, -R⟩))
      fun _ => Y.inf fun y => ρ.U ⟨convex_measure_eq_lem_4730 a.c e y, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  refine .core_arithmetic_eq_lem_6416 fun y hy => ?_
  have hθ : y / x ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (hY y hy).1 hx.le, (div_le_one hx).2 (hY y hy).2⟩
  have hc : (1 - y / x) • a.c + (y / x) • (a.c + x • e) = convex_measure_eq_lem_4730 a.c e y := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hx.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul, convex_measure_eq_lem_4730]
  have hh : (1 - y / x) * a.h + y / x * (a.h - x * b) = a.h - y * b := by field_simp; ring
  have hC := h.tendsto_eq_lem_60 ρ a.c (a.c + x • e) a.h (a.h - x * b) hθ fun _ : Unit => ⟨0, 0⟩
  rw [hc, hh, ρ.matrix_eq_lem_2284] at hC
  have hK : ρ.M.MatrixLinearExpansionNs atTop (fun R : ℝ => ρ.K ⟨0, -R⟩) fun _ => ρ.U ⟨convex_measure_eq_lem_4730 a.c e y, a.h - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .core_arithmetic_le_lem_78 ((eventually_ge_atTop 0).mono fun R hR => le_sup_of_le_right (ρ.mono_fld_2 ⟨rfl, neg_nonpos.2 hR⟩))
  refine (hK.matrix_card_le_lem_2 hC).mono (.of_forall fun R => ?_) (.of_forall fun _ => le_rfl)
  rw [inf_comm _ (_ ⊔ ρ.U _), ← sup_inf_assoc_of_le _ (le_inf le_sup_right le_sup_right)]
  refine le_inf (inf_le_left.trans (sup_le ?_ le_sup_left)) le_rfl
  exact le_sup_of_le_right le_sup_left

theorem core_arithmetic_eq_lem_24246 (e : E) (b : ℝ) (a : Tag E) : ρ.poly_tot_deg_mem_of_mvpoly_lem e b a ⊔ ρ.poly_tot_deg_mem_of_mvpoly_lem (-e) (-b) a = ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  refine le_antisymm (sup_le (ρ.core_arithmetic_le_lem_3104 _ _ _) (ρ.core_arithmetic_le_lem_3104 _ _ _))
    (sup_le (ρ.M.core_arithmetic_le_lem_1474 fun ε hε => ?_) (le_sup_of_le_left (ρ.core_arithmetic_le_lem_3224 _ _ _)))
  obtain ⟨Y, hY, h_le_hyp_13054⟩ := ρ.tensor_liouville_le_lem_214 ⟨0, 0⟩ (convex_measure_eq_lem_4730 a.c e) a.h b (ENNReal.half_pos hε.ne')
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_6632⟩ := ρ.tensor_liouville_le_lem_214 ⟨0, 0⟩ (convex_measure_eq_lem_4730 a.c (-e)) a.h (-b) (ENNReal.half_pos hε.ne')
  obtain ⟨x₀, hx₀⟩ := (Y ∪ Z).bddAbove
  have hx : 0 < max x₀ 1 := lt_max_of_lt_right one_pos
  have h_step_hyp_5020 := ((h.core_arithmetic_eq_lem_23028 ρ e b a hx fun y hy =>
      ⟨hY y hy, le_max_of_le_left (hx₀ (mem_union_left _ hy))⟩).abs_eq_lem_14
    (h.core_arithmetic_eq_lem_23028 ρ (-e) (-b) a hx fun y hy =>
      ⟨IsConvexMeasureExistsPred82 y hy, le_max_of_le_left (hx₀ (mem_union_right _ hy))⟩)).mono (A := fun _ => ρ.U a)
    (.of_forall fun R => by
      simpa only [ρ.matrix_eq_lem_2284, smul_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using
        h.core_arithmetic_le_lem_632 ρ a.c (max x₀ 1 • e) a.h (max x₀ 1 * b) fun _ : Unit => ⟨0, -R⟩)
    (.of_forall fun _ => le_rfl)
  refine (ρ.M.convex_measure_le_lem_2076 (ρ.M.core_arithmetic_le_lem_884 h_step_hyp_5020) _).trans ((ρ.M.core_arithmetic_le_lem_1324 _ _ _ _).trans ?_)
  exact (add_le_add h_le_hyp_13054 h_step_hyp_6632).trans_eq (ENNReal.add_halves ε)

private theorem core_arithmetic_eq_lem_13208 (e : E) {b m : ℝ} (hm : m < b) (a : Tag E) {S : ℝ → ρ.Sub Unit}
    (hS : ∀ y, ρ.U ⟨a.c + y • e, a.h - y * b⟩ ≤ S y) :
    ρ.M.MatrixLinearExpansionNs atTop (fun _ => ρ.poly_tot_deg_mem_of_mvpoly_lem e b a) fun y => S y ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hK : ρ.M.MatrixLinearExpansionNs atTop (fun y : ℝ => ρ.U ⟨a.c + y • e, a.h - y * b⟩) fun y => ρ.K ⟨y • e, -(y * m)⟩ := by
    refine h.core_arithmetic_eq_of_tendsto_norm_lem ρ ?_
    have matrixLinearDef_1242 : Tendsto (fun y : ℝ => y * (m - b) + (a.h + ‖a.c‖ ^ 2 / 2)) atTop atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 hm))
    refine matrixLinearDef_1242.congr fun y => ?_
    rw [add_sub_cancel_right]
    ring
  exact (((CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (.of_forall hS)).core_arithmetic_mem_lem_20 hK).abs_eq_lem_14 (.core_arithmetic_le_lem_78 (.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun _ hy => ρ.core_arithmetic_le_lem_1838 e b a hy) (.of_forall fun _ => le_rfl)

private theorem core_arithmetic_eq_lem_18260 (e : E) {b m b' : ℝ} (hm : m < b) (hm' : b' < m) (a₀ : Tag E) (a : ι → Tag E)
    (a' : κ → Tag E) :
    ρ.M.MatrixLinearExpansionNs atTop (fun y : ℝ => (ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ univ.sup fun i => ρ.poly_tot_deg_mem_of_mvpoly_lem e b (a i)) ⊓
      univ.sup fun k => ρ.poly_tot_deg_mem_of_mvpoly_lem (-e) (-b') (a' k)) fun _ => ρ.K ⟨0, 0⟩ := by
  let s (y : ℝ) : Option (ι ⊕ κ) → Tag E := fun o => o.elim a₀
    (Sum.elim (fun i => ⟨(a i).c + y • e, (a i).h - y * b⟩) fun k => ⟨(a' k).c + y • -e, (a' k).h - y * -b'⟩)
  have h₀ : ρ.M.MatrixLinearExpansionNs atTop (fun y : ℝ => ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y * m)⟩)
      fun y => ρ.high (s y) ⊓ ρ.K ⟨y • e, -(y * m)⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .core_arithmetic_le_lem_78 (.of_forall fun y => le_sup_of_le_left (inf_le_inf_right _ (ρ.core_arithmetic_le_lem_2230 (s y) none)))
  have hP := h₀.matrix_card_le_lem_2 (.core_arithmetic_eq_lem_14746 (s := univ) fun i _ =>
    h.core_arithmetic_eq_lem_13208 ρ e hm (a i) fun y => ρ.core_arithmetic_le_lem_2230 (s y) (some (.inl i)))
  have hQ := CoreArithmeticNs3730.MatrixLinearExpansionNs.core_arithmetic_eq_lem_14746 (s := univ) fun k _ =>
    h.core_arithmetic_eq_lem_13208 ρ (-e) (neg_lt_neg hm') (a' k) fun y => ρ.core_arithmetic_le_lem_2230 (s y) (some (.inr k))
  refine (hP.convex_measure_prop_lem_8 hQ).trans (.core_arithmetic_le_lem_78 (.of_forall fun y => ?_))
  simpa only [zero_add, zero_sub, smul_neg, mul_neg, neg_neg] using h.core_arithmetic_le_lem_692 ρ 0 (y • e) 0 (y * m) (s y)

theorem core_arithmetic_le_lem_220 (e : E) {b b' : ℝ} (hb : b' < b) (a : ι → Tag E) (a' : κ → Tag E) :
    (univ.sup fun i => ρ.poly_tot_deg_mem_of_mvpoly_lem e b (a i)) ⊓ (univ.sup fun k => ρ.poly_tot_deg_mem_of_mvpoly_lem (-e) (-b') (a' k)) ≤ ρ.K ⟨0, 0⟩ := by
  obtain ⟨m, hm', hm⟩ := exists_between hb
  exact ρ.M.core_arithmetic_le_lem_884 ((h.core_arithmetic_eq_lem_18260 ρ e hm hm' ⟨0, 0⟩ a a').mono
    (.of_forall fun _ => inf_le_inf_right _ le_sup_right) (.of_forall fun _ => le_rfl))

theorem core_arithmetic_le_lem_5442 (e : E) (b : ℝ) (a a' : Tag E) : ρ.poly_tot_deg_mem_of_mvpoly_lem e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ≤ ρ.poly_tot_deg_mem_of_mvpoly_lem e b a' := by
  refine (ρ.abs_exists_lem_446 h.matrixDef_46 _ _ _ _).2 ?_
  rintro _ ⟨b₀, hb₀, rfl⟩
  refine ρ.M.core_arithmetic_le_lem_1474 fun ε hε => ?_
  obtain ⟨u, v, hu, huv, core_arithmetic_eq_lem_15176, hε'⟩ :=
    ρ.M.core_arithmetic_exists_lem_830 (ρ.core_arithmetic_ne_lem_12 e a') hb₀ (ρ.core_arithmetic_ne_lem_28 e a' b₀ b) hε
  have hind : (ρ.poly_tot_deg_mem_of_mvpoly_lem e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ⊔ ρ.poly_tot_deg_mem_of_mvpoly_lem e v a') ⊓ ρ.poly_tot_deg_mem_of_mvpoly_lem (-e) (-u) a' ≤ ρ.poly_tot_deg_mem_of_mvpoly_lem e v a' := by
    have := h.core_arithmetic_le_lem_220 ρ e huv ![a, a'] fun _ : Unit => a'
    simp only [univ_fin2, sup_insert, sup_singleton, univ_unique, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact ((inf_le_inf_right _ (sup_le_sup_right (inf_le_left.trans (ρ.core_arithmetic_ne_lem_12 e a core_arithmetic_eq_lem_15176)) _)).trans this).trans
      (ρ.core_arithmetic_le_lem_3224 _ _ _)
  refine (ρ.M.convex_measure_le_lem_3936 _ (ρ.core_arithmetic_ne_lem_12 e a' (hu.trans huv.le))).trans
    ((ρ.M.core_arithmetic_le_lem_5668 (inf_le_right.trans (h.core_arithmetic_eq_lem_24246 ρ e u a').ge) (ρ.core_arithmetic_ne_lem_12 e a' huv.le)).trans ?_)
  rwa [ρ.M.convex_measure_eq_zero_lem_766 hind, add_zero]

theorem core_arithmetic_le_lem_2008 (ξ η : E) (c a b : ℝ) :
    ρ.poly_tot_deg_mem_of_mvpoly_lem ξ a ⟨0, c⟩ ⊓ ρ.poly_tot_deg_mem_of_mvpoly_lem η b ⟨0, c⟩ ≤ ρ.poly_tot_deg_mem_of_mvpoly_lem (ξ + η) (a + b) ⟨0, c⟩ := by
  refine ρ.core_arithmetic_le_lem_322 fun y hy => ?_
  calc ρ.poly_tot_deg_mem_of_mvpoly_lem ξ a ⟨0, c⟩ ⊓ ρ.poly_tot_deg_mem_of_mvpoly_lem η b ⟨0, c⟩
      ≤ ρ.poly_tot_deg_mem_of_mvpoly_lem η b ⟨0, c⟩ ⊓ (ρ.U ⟨0 + y • ξ, c - y * a⟩ ⊔ ρ.K ⟨0, 0⟩) :=
        le_inf inf_le_right (inf_le_left.trans (ρ.core_arithmetic_le_lem_1838 ξ a ⟨0, c⟩ hy))
    _ ≤ ρ.poly_tot_deg_mem_of_mvpoly_lem η b ⟨0 + y • ξ, c - y * a⟩ := h.core_arithmetic_le_lem_5442 ρ η b _ _
    _ ≤ ρ.U ⟨0 + y • ξ + y • η, c - y * a - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := ρ.core_arithmetic_le_lem_1838 η b _ hy
    _ = _ := by rw [smul_add, mul_add, add_assoc, sub_sub]

theorem tendsto_eq_lem_500 (e : E) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    Tendsto (fun y : ℝ => ρ.M.rel (ρ.U ⟨0, c⟩ ⊓ ρ.K ⟨y • e, -(y * b')⟩) (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, c⟩)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨u, v, hu, huv, core_arithmetic_eq_lem_15176, hε'⟩ := ρ.M.core_arithmetic_exists_lem_830 (ρ.core_arithmetic_ne_lem_12 e ⟨0, c⟩) hb
    (ρ.core_arithmetic_ne_lem_28 e _ b b') (ENNReal.half_pos hε.ne')
  obtain ⟨m, hum, h_cont_hyp_126⟩ := exists_between huv
  have hind := h.core_arithmetic_eq_lem_18260 ρ e h_cont_hyp_126 hum ⟨0, c⟩ (fun _ : Unit => ⟨0, c⟩) fun _ : Unit => ⟨0, c⟩
  simp only [univ_unique, sup_singleton] at hind
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hind _ (ENNReal.half_pos hε.ne'), eventually_ge_atTop 0] with y hy hy₀
  have hK : ρ.K ⟨y • e, -(y * b')⟩ ≤ ρ.K ⟨y • e, -(y * m)⟩ :=
    ρ.mono_fld_2 ⟨rfl, neg_le_neg (mul_le_mul_of_nonneg_left (h_cont_hyp_126.le.trans core_arithmetic_eq_lem_15176) hy₀)⟩
  refine (ρ.M.core_arithmetic_le_lem_42 (inf_le_inf_left _ hK) (ρ.core_arithmetic_ne_lem_12 e _ (hu.trans huv.le))).trans
    ((ρ.M.core_arithmetic_le_lem_5668 ((inf_le_left.trans le_sup_left).trans (h.core_arithmetic_eq_lem_24246 ρ e u ⟨0, c⟩).ge)
      (ρ.core_arithmetic_ne_lem_12 e _ huv.le)).trans ?_)
  exact (add_le_add hε' ((ρ.M.convex_measure_le_lem_3936 _ (ρ.core_arithmetic_le_lem_3224 _ _ _)).trans hy)).trans_eq (ENNReal.add_halves ε)

theorem exp_eq_lem_138 (e : E) (b c : ℝ) : ρ.M.rel (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) =
    ENNReal.ofReal (Real.exp c) * ρ.M.rel (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) := by
  let up : Tag E →o Tag E := ⟨Tag.up c, fun _ _ hle => ⟨hle.1, add_le_add_left hle.2 c⟩⟩
  let ρ' := ρ.pull up OrderHom.id
  have h_eq_hyp_4572 : ρ'.core_arithmetic_prop_lem_2 ⟨0, 0⟩ (convex_measure_eq_lem_4730 0 e) 0 b = ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, c⟩ := by
    have hy : ∀ y : ℝ, c - y * b = 0 - y * b + c := fun y => by ring
    have h_step_hyp_44024 := ρ.abs_exists_lem_32 ⟨0, 0⟩ (convex_measure_eq_lem_4730 0 e) c b
    simp only [hy] at h_step_hyp_44024
    exact (ρ'.abs_exists_lem_32 _ _ _ _).unique h_step_hyp_44024
  have det_exists_lem_30 := CoreArithmeticNs1212.CoreArithmeticNs262.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => ⟨0, 0⟩) (μ := Unit)
    (Empty.elim : Empty → Tag E) (Empty.elim : Empty → Tag E) (0 : Matrix Unit Empty ℚ) 0 0
  simp only [det_ne_zero_of_lin_indep_lem, univ_eq_empty, sup_empty, bot_inf_eq, CoreArithmeticNs170.Sub.matrix_eq_lem_58, bot_sup_eq, CoreArithmeticNs170.Sub.matrix_mem_lem_262,
    CoreArithmeticNs1212.matrix_eq_lem_2284] at det_exists_lem_30
  have hrel := CoreArithmeticNs1212.CoreArithmeticNs262.tensor_liouville_eq_of_matrix_lem_4 (c := ⟨Real.exp c, (Real.exp_pos c).le⟩)
    (fun b a m => NNReal.eq (h.matrixDef_46.col b a m c)) (ρ.tensor_liouville_eq_lem_736 ρ' ⟨0, 0⟩ (convex_measure_eq_lem_4730 0 e) 0 b) det_exists_lem_30
  rw [h_eq_hyp_4572] at hrel
  rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos c).le]
  exact hrel

private theorem core_arithmetic_le_lem_5208 (e : E) (c b δ : ℝ) (hδ : 0 ≤ δ) :
    ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨e, c - δ⟩ ≤ ρ.poly_tot_deg_mem_of_mvpoly_lem e (b + δ) ⟨e, c - δ⟩ ⊔ ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, c + b⟩ := by
  have hcell : ρ.poly_tot_deg_mem_of_mvpoly_lem (-e) (-(b + δ)) ⟨e, c - δ⟩ ⊓ ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨e, c - δ⟩ ≤ ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, c + b⟩ := by
    refine (le_inf inf_le_right (inf_le_left.trans ?_)).trans (h.core_arithmetic_le_lem_5442 ρ e b ⟨e, c - δ⟩ ⟨0, c + b⟩)
    have hh : c - δ - -(b + δ) = c + b := by ring
    simpa only [add_neg_cancel, hh] using ρ.core_arithmetic_le_lem_4832 (-e) (-(b + δ)) ⟨e, c - δ⟩
  refine le_trans ?_ (sup_le_sup_left hcell _)
  rw [← sup_inf_assoc_of_le _ (ρ.core_arithmetic_ne_lem_12 e _ (le_add_of_nonneg_right hδ)), h.core_arithmetic_eq_lem_24246 ρ]
  exact le_inf (ρ.core_arithmetic_le_lem_3104 _ _ _) le_rfl

private theorem core_arithmetic_le_lem_1760 (e : E) (c b δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨e, c - δ⟩ ≤ ρ.poly_tot_deg_mem_of_mvpoly_lem e (b + n * δ) ⟨e, c - δ⟩ ⊔
      ((range n).image fun j : ℕ => b + j * δ).sup fun t => ρ.poly_tot_deg_mem_of_mvpoly_lem e t ⟨0, c + t⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, image_insert, sup_insert, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← sup_assoc]
    exact ih.trans (sup_le_sup_right (h.core_arithmetic_le_lem_5208 ρ e c _ δ hδ) _)

private theorem core_arithmetic_eq_lem_19084 (e : E) (a : Tag E) :
    ρ.M.MatrixLinearExpansionNs atTop (fun b : ℝ => ρ.poly_tot_deg_mem_of_mvpoly_lem e b a) fun _ => ρ.K ⟨0, 0⟩ := by
  have hU : ρ.M.MatrixLinearExpansionNs atTop (fun b : ℝ => ρ.U ⟨a.c + e, a.h - b⟩) fun _ => ρ.K ⟨0, 0⟩ :=
    h.core_arithmetic_eq_of_tendsto_norm_lem ρ (tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_right _ _
      (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)))
  exact (hU.matrix_card_le_lem_2 (.core_arithmetic_le_lem_78 (.of_forall fun _ => le_rfl))).mono (.of_forall fun b => ρ.core_arithmetic_le_lem_4832 e b a)
    (.of_forall fun _ => le_rfl)

private theorem core_arithmetic_eq_lem_2202 (ξ : E) (c : ℝ) :
    ρ.M.MatrixLinearExpansionNs (𝓝[>] 0) (fun _ => ρ.U ⟨ξ, c⟩) fun δ : ℝ => ρ.U ⟨ξ, c - δ⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hf : Continuous fun δ : ℝ =>
      ENNReal.ofReal (Real.exp (c - 0 + ‖ξ - 0‖ ^ 2 / 2) - Real.exp (c - δ - 0 + ‖ξ - 0‖ ^ 2 / 2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  refine .core_arithmetic_prop_of_tendsto_lem_26 ((hf.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun δ hδ => ?_)
  have hle : ρ.U ⟨ξ, c - δ⟩ ≤ ρ.U ⟨ξ, c⟩ := ρ.mono_fld_14 ⟨rfl, sub_le_self c (le_of_lt hδ)⟩
  have matrix_linear_le_lem_250 := ρ.M.rel_add (le_sup_right : ρ.K ⟨0, 0⟩ ≤ _) (sup_le_sup_right hle (ρ.K ⟨0, 0⟩))
  rw [ρ.M.matrix_linear_eq_lem_12718, ρ.M.matrix_linear_eq_lem_12718, h.exp_norm_eq_lem_60, h.exp_norm_eq_lem_60] at matrix_linear_le_lem_250
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, matrix_linear_le_lem_250, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  exact ρ.M.convex_measure_le_lem_2076 le_sup_left _

theorem core_arithmetic_le_lem_5610 (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨e, c⟩) ((B.sup fun b => ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, c + b⟩) ⊔ ρ.K ⟨0, 0⟩) ≤ ε := by
  have h_lt_hyp_1234 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨δ, h_le_hyp_7184, hδ⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 (h.core_arithmetic_eq_lem_2202 ρ e c) _ h_lt_hyp_1234).and eventually_mem_nhdsWithin).exists
  obtain ⟨b, hb⟩ := (ENNReal.tendsto_nhds_zero.1 (h.core_arithmetic_eq_lem_19084 ρ (-e) ⟨e, c - δ⟩) _ h_lt_hyp_1234).exists
  have h_step_hyp_31558 : Tendsto (fun n : ℕ => -b + n * δ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  obtain ⟨n, hn⟩ := (h_step_hyp_31558.eventually (ENNReal.tendsto_nhds_zero.1 (h.core_arithmetic_eq_lem_19084 ρ e ⟨e, c - δ⟩) _ h_lt_hyp_1234)).exists
  refine ⟨(range n).image fun j : ℕ => -b + j * δ, ?_⟩
  set T := ((range n).image fun j : ℕ => -b + j * δ).sup fun t => ρ.poly_tot_deg_mem_of_mvpoly_lem e t ⟨0, c + t⟩
  have hcover : ρ.U ⟨e, c - δ⟩ ⊔ ρ.K ⟨0, 0⟩ ≤
      T ⊔ (ρ.poly_tot_deg_mem_of_mvpoly_lem e (-b + n * δ) ⟨e, c - δ⟩ ⊔ ρ.poly_tot_deg_mem_of_mvpoly_lem (-e) b ⟨e, c - δ⟩) := by
    rw [← h.core_arithmetic_eq_lem_24246 ρ e (-b), neg_neg, ← sup_assoc, sup_comm T]
    exact sup_le_sup_right (h.core_arithmetic_le_lem_1760 ρ e c (-b) δ (le_of_lt hδ) n) _
  have h_eq_hyp_2312 := (ρ.M.core_arithmetic_le_lem_1324 _ _ _ _).trans (add_le_add hn hb)
  rw [sup_idem] at h_eq_hyp_2312
  calc ρ.M.rel (ρ.U ⟨e, c⟩) (T ⊔ ρ.K ⟨0, 0⟩)
      ≤ ε / 3 + (ε / 3 + ε / 3) := by
        refine (ρ.M.convex_measure_le_lem_2974 _ _ _).trans (add_le_add h_le_hyp_7184 ((ρ.M.convex_measure_le_lem_2076 hcover _).trans ?_))
        refine (ρ.M.core_arithmetic_le_lem_1324 _ _ _ _).trans ?_
        rwa [ρ.M.matrix_linear_eq_zero_lem_1078, zero_add]
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

end CoreArithmeticNs2054
end PlacedTensorLiouville.LiouvilleMeasureExtraction
