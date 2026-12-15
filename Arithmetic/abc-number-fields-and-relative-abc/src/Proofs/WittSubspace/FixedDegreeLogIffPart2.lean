import Proofs.WittSubspace.FixedDegreeDefsIndexPart2
import Proofs.WittSubspace.RelativeFormIdealNormIdealPart3
import Proofs.WittSubspace.WittSubspaceNs60FrobeniusWittSubspaceMem

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612 Arithmetic2.RelativeForm
open AbcStatement (ht)
open Fintype (card)

namespace WittSubspaceNs880

variable {F : Type} [Field F]

theorem log_iff_lem (v : AbsoluteValue F ℝ) {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) :
    v (x * u ^ (-k)) ≤ 1 ↔ k * -Real.log (v u) ≤ -Real.log (v x) := by
  have hxp : 0 < v x := v.pos hx
  have mvpoly_poly_ideal_exists_lem_42 : 0 < v u := v.pos hu
  have hpos : 0 < v (x * u ^ (-k)) := by rw [map_mul, map_zpow₀]; positivity
  rw [← Real.log_nonpos_iff hpos.le, map_mul, map_zpow₀, Real.log_mul hxp.ne' (zpow_pos mvpoly_poly_ideal_exists_lem_42 _).ne',
    Real.log_zpow]
  push_cast
  constructor <;> intro h <;> linarith

theorem log_iff_lem_12 (v : AbsoluteValue F ℝ) {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) :
    v (u ^ k / x) ≤ 1 ↔ -Real.log (v x) ≤ k * -Real.log (v u) := by
  have hxp : 0 < v x := v.pos hx
  have mvpoly_poly_ideal_exists_lem_42 : 0 < v u := v.pos hu
  have hpos : 0 < v (u ^ k / x) := by rw [map_div₀, map_zpow₀]; positivity
  rw [← Real.log_nonpos_iff hpos.le, map_div₀, map_zpow₀, Real.log_div (zpow_pos mvpoly_poly_ideal_exists_lem_42 _).ne' hxp.ne',
    Real.log_zpow]
  constructor <;> intro h <;> linarith

theorem witt_subspace_le_of_abs_lem_10 {a t : ℝ} {W : ℕ} (ht : 0 < t) (ha : |a| ≤ W * t) :
    (⌊a / t⌋).natAbs ≤ W ∧ (⌊a / t⌋ : ℝ) * t ≤ a ∧ a ≤ ((⌊a / t⌋ + 1 : ℤ) : ℝ) * t := by
  have hq : |a / t| ≤ W := by rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]; exact ha
  have h1 := Int.floor_le (a / t)
  have h2 := Int.lt_floor_add_one (a / t)
  have hlo : -(W : ℝ) ≤ a / t := (abs_le.1 hq).1
  have hhi : a / t ≤ W := (abs_le.1 hq).2
  refine ⟨?_, ?_, ?_⟩
  · have e1 : -(W : ℤ) ≤ ⌊a / t⌋ := Int.le_floor.2 (by push_cast; linarith)
    have e2 : ⌊a / t⌋ ≤ (W : ℤ) := Int.floor_le_iff.2 (by push_cast; linarith)
    omega
  · have := mul_le_mul_of_nonneg_right h1 ht.le
    rwa [div_mul_cancel₀ _ ht.ne'] at this
  · have := mul_le_mul_of_nonneg_right h2.le ht.le
    rw [div_mul_cancel₀ _ ht.ne'] at this
    push_cast
    linarith

theorem fin_place_log_height_eq_of_inf_place_lem_4 [NumberField F] {x : F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * |Real.log (w x)| + ∑ᶠ w :
        FinitePlace F, |Real.log (w x)| =
      2 * Height.logHeight₁ x := by
  have hsupp : ∀ y : F, y ≠ 0 → (Function.support fun w : FinitePlace F =>
      Real.posLog (w y)).Finite := by
    intro y hy
    refine (FinitePlace.hasFiniteMulSupport hy).subset fun w hw => ?_
    intro h
    apply hw
    simp only at h ⊢
    rw [h, Real.posLog_one]
  have hinv : ∀ w : FinitePlace F, (w x)⁻¹ = w x⁻¹ := fun w => (map_inv₀ w x).symm
  have hinv' : ∀ w : InfinitePlace F, (w x)⁻¹ = w x⁻¹ := fun w => (map_inv₀ w x).symm
  simp_rw [Real.abs_log_eq_posLog_add_posLog_inv, hinv, hinv']
  rw [finsum_add_distrib (hsupp x hx) (hsupp _ (inv_ne_zero hx))]
  simp only [mul_add, Finset.sum_add_distrib]
  have e1 := NumberField.logHeight₁_eq x
  have e2 := NumberField.logHeight₁_eq x⁻¹
  rw [Height.logHeight₁_inv] at e2
  linarith

theorem witt_subspace_eq_of_fin_place_lem_16 [NumberField F] (w : FinitePlace F) {W : ℕ}
    (hw : w (primorial W : F) = 1) {e : ℤ}
    (he : e ≠ 0) (hW : e.natAbs ≤ W) : w (e : F) = 1 := by
  have habs : w (e : F) = w (e.natAbs : F) := by
    rcases Int.natAbs_eq e with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  rw [habs]
  by_contra coeff_ne_zero_of_val_lem
  have hlt : w (e.natAbs : F) < 1 := lt_of_le_of_ne (WittSubspaceNs476.fin_place_ideal_prime_exists_lem w _) coeff_ne_zero_of_val_lem
  obtain ⟨q, hq, h_step_hyp_9328, h_val_hyp_308⟩ := WittSubspaceNs476.prime_lt_of_fin_place_lem w (Int.natAbs_ne_zero.2 he) hlt
  have hqW : q ≤ W := (Nat.le_of_dvd (Int.natAbs_pos.2 he) h_step_hyp_9328).trans hW
  obtain ⟨c, hc⟩ := (hq.dvd_primorial_iff).2 hqW
  have h1 : w (primorial W : F) = w (q : F) * w (c : F) := by
    rw [hc]; push_cast; exact map_mul w _ _
  have h2 := WittSubspaceNs476.fin_place_ideal_prime_exists_lem w c
  have h3 : 0 ≤ w (q : F) := by positivity
  nlinarith

theorem witt_subspace_le_of_log_abs_lem {ι : Type} (v : AbsoluteValue F ℝ) {x : ι → F} (hx : ∀ l, x l ≠ 0) {u : F}
    (hu : u ≠ 0)
    {W : ℕ} (ht : 0 < -Real.log (v u)) (hW : ∀ l, |Real.log (v (x l))| ≤ W * -Real.log (v u)) :
    ∃ e : ι → ℤ, (∀ l, (e l).natAbs ≤ W) ∧ ∀ l, v (x l * u ^ (-e l)) ≤ 1 ∧
        v (u ^ (e l + 1) / x l) ≤ 1 := by
  refine ⟨fun l => ⌊-Real.log (v (x l)) / -Real.log (v u)⌋, fun l => ?_, fun l => ?_⟩
  · exact (witt_subspace_le_of_abs_lem_10 ht (by rw [abs_neg]; exact hW l)).1
  · obtain ⟨-, h1, h2⟩ := witt_subspace_le_of_abs_lem_10 (a := -Real.log (v (x l))) ht (by rw [abs_neg]; exact hW l)
    exact ⟨(log_iff_lem v (hx l) hu _).2 h1, (log_iff_lem_12 v (hx l) hu _).2 h2⟩

theorem witt_subspace_le_lem_1094 {ι : Type} [Fintype ι] {κ : WittSubspaceNs8 ι} {W : ℕ} (D : ℕ) (hL : κ.IsLinearRecurrenceEqZeroPred W)
    (hk : κ.kind = 2) : (κ.artin_galois_exists_lem_16 D W : ℝ) ≤ (card ι + 1) * W := by
  have hs : ∑ l, (κ.e l).natAbs ≤ card ι * W := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ W fun l _ => hL.1 l
  have hp : κ.artin_galois_exists_lem_16 D W = W + ∑ l, (κ.e l).natAbs := by simp [WittSubspaceNs8.artin_galois_exists_lem_16, hk]
  have : κ.artin_galois_exists_lem_16 D W ≤ (card ι + 1) * W := by rw [hp]; nlinarith
  exact_mod_cast this

theorem log_abs_le_of_inf_place_lem {ι : Type} [Fintype ι] [Nonempty ι] [NumberField F]
    (w : InfinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (hW : 0 < W) (D : ℕ)
    (hlo : (∑ l, |Real.log (w (x l))|) / W + 1 ≤ -Real.log (w u))
    (hhi : -Real.log (w u) ≤ (∑ l, |Real.log (w (x l))|) / W + 3) :
    ∃ κ : WittSubspaceNs8 ι, κ.IsLinearRecurrenceEqZeroPred W ∧ κ.real = true ∧ κ.kind = 2 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + 1) / x l) ≤ 1) ∧
      (κ.artin_galois_exists_lem_16 D W : ℝ) * -Real.log (w u) ≤
          (card ι + 1) * ∑ l, |Real.log (w (x l))| + 3 * (card ι + 1) * W := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have polynomial_rings_eq_lem_1442 : 0 ≤ (∑ l, |Real.log (w (x l))|) / W := div_nonneg hs0 hW'.le
  have ht : 0 < -Real.log (w u) := by linarith
  have h_step_hyp_13802 : ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u) := by
    rw [mul_comm, ← div_le_iff₀ hW']
    linarith
  obtain ⟨e, he, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := witt_subspace_le_of_log_abs_lem w.1 hx hu (W := W) ht fun l =>
    (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans h_step_hyp_13802
  let κ : WittSubspaceNs8 ι := ⟨2, true, e, Classical.arbitrary ι⟩
  have hL : κ.IsLinearRecurrenceEqZeroPred W := ⟨he, by simp [κ], by simp [κ]⟩
  refine ⟨κ, hL, rfl, rfl, matrix_linear_eq_of_mvpoly_poly_lem_12, ?_⟩
  have hp := witt_subspace_le_lem_1094 D hL rfl
  calc (κ.artin_galois_exists_lem_16 D W : ℝ) * -Real.log (w u) ≤
        ((card ι + 1) * W) * ((∑ l, |Real.log (w (x l))|) / W + 3) :=
        mul_le_mul hp hhi ht.le (by positivity)
    _ = _ := by field_simp

theorem log_le_of_fin_place_lem_12 [NumberField F] (w : FinitePlace F) (W : ℕ) :
    0 ≤ -Real.log (w (primorial W : F)) :=
  neg_nonneg.2 (Real.log_nonpos (by positivity) (WittSubspaceNs476.fin_place_ideal_prime_exists_lem w _))

theorem ideal_norm_ideal_le_of_fin_place_lem_44 [NumberField F] (w : FinitePlace F) {W : ℕ} (hw : w (primorial W : F) ≠ 1) :
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (primorial W : F)) := by
  have h0 : (primorial W : F) ≠ 0 := Nat.cast_ne_zero.2 (primorial_ne_zero W)
  have hlt : w (primorial W : F) < 1 := lt_of_le_of_ne (WittSubspaceNs476.fin_place_ideal_prime_exists_lem w _) hw
  have h1 := WittSubspaceNs476.witt_subspace_le_of_fin_place_lem_34 w h0 hlt
  have h2 : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) > 0 :=
      Real.log_pos (WittSubspaceNs476.ideal_norm_ideal_ne_of_fin_place_lem w)
  have h_eq_hyp_8490 : (1 : ℝ) ≤ order w (primorial W : F) := by exact_mod_cast h1
  rw [WittSubspaceNs476.ideal_norm_ideal_eq_of_fin_place_lem_6 w h0]
  nlinarith

theorem witt_subspace_ne_zero_of_fin_place_ideal_norm_lem {ι : Type} [Fintype ι] [NumberField F] (w : FinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (D : ℕ)
    (hwu : w u = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) (core_arithmetic_le_lem_1142 : ∑ l, |Real.log (w (x l))| ≠ 0)
    (hn : ∑ l, |Real.log (w (x l))| ≤ W * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :
    ∃ κ : WittSubspaceNs8 ι, κ.IsLinearRecurrenceEqZeroPred W ∧ κ.real = false ∧ κ.kind ≠ 0 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.kind = 1 → order w u = 1 ∧ w (κ.e κ.i₀ : F) = 1) ∧
      (κ.artin_galois_exists_lem_16 D W : ℝ) * -Real.log (w u) ≤ (if κ.kind = 1 then (D + 1) * -Real.log (w u) else 0) +
        2 * ∑ l, |Real.log (w (x l))| + W * -Real.log (w (primorial W : F)) := by
  set L := Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) with hL
  have h_le_hyp_4022 : 0 < L := Real.log_pos (WittSubspaceNs476.ideal_norm_ideal_ne_of_fin_place_lem w)
  have ht : -Real.log (w u) = L := by rw [hwu, Real.log_inv, neg_neg]
  have finrank_le_lem_38 : order w u = 1 := by
    have h := WittSubspaceNs476.ideal_norm_ideal_eq_of_fin_place_lem_6 w hu
    rw [ht] at h
    have : (order w u : ℝ) = 1 := by
      have := mul_right_cancel₀ h_le_hyp_4022.ne' (h.symm.trans (one_mul L).symm)
      exact this
    exact_mod_cast this
  set e : ι → ℤ := fun l => order w (x l) with he
  have ha : ∀ l, -Real.log (w (x l)) = e l * L := fun l => WittSubspaceNs476.ideal_norm_ideal_eq_of_fin_place_lem_6 w (hx l)
  have habs : ∀ l, |Real.log (w (x l))| = (e l).natAbs * L := by
    intro l
    rw [← abs_neg, ha l, abs_mul, abs_of_pos h_le_hyp_4022, Nat.cast_natAbs, Int.cast_abs]
  have hsum : ∑ l, |Real.log (w (x l))| = (∑ l, (e l).natAbs : ℕ) * L := by
    rw [Finset.sum_congr rfl fun l _ => habs l, ← Finset.sum_mul]
    push_cast
    rfl
  have hsn : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_step_hyp_45142 : ∀ l, (e l).natAbs ≤ W := by
    intro l
    have h1 : |Real.log (w (x l))| ≤ W * L :=
      (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)).trans hn
    rw [habs l] at h1
    have : ((e l).natAbs : ℝ) ≤ W := le_of_mul_le_mul_right h1 h_le_hyp_4022
    exact_mod_cast this
  obtain ⟨i₀, hi₀⟩ : ∃ i, e i ≠ 0 := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero core_arithmetic_le_lem_1142
    refine ⟨i, fun h0 => hi ?_⟩
    rw [habs i, h0]
    simp
  have h_diff_on_diff_eventually_hyp : ∀ (δ : ℤ), 0 ≤ δ → ∀ l, w (x l * u ^ (-e l)) ≤ 1 ∧ w (u ^ (e l + δ) / x l) ≤ 1 := by
    intro δ hδ l
    refine ⟨(log_iff_lem w.1 (hx l) hu _).2 ?_,
        (log_iff_lem_12 w.1 (hx l) hu _).2 ?_⟩
    · change (e l : ℝ) * -Real.log (w u) ≤ -Real.log (w (x l))
      rw [ht, ha l]
    · change -Real.log (w (x l)) ≤ ((e l + δ : ℤ) : ℝ) * -Real.log (w u)
      rw [ht, ha l]
      push_cast
      have : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
      nlinarith
  have hprim := log_le_of_fin_place_lem_12 w W
  by_cases hp : w (primorial W : F) = 1
  · let κ : WittSubspaceNs8 ι := ⟨1, false, e, i₀⟩
    refine ⟨κ, ⟨h_step_hyp_45142, by simp [κ], fun _ => hi₀⟩, rfl, by simp [κ], fun l => ?_, fun _ =>
        ⟨finrank_le_lem_38, ?_⟩, ?_⟩
    · simpa [κ] using h_diff_on_diff_eventually_hyp 0 le_rfl l
    · exact witt_subspace_eq_of_fin_place_lem_16 w hp hi₀ (h_step_hyp_45142 i₀)
    · have h_step_hyp_59630 : (κ.artin_galois_exists_lem_16 D W : ℝ) = D + 2 * (∑ l, (e l).natAbs : ℕ) + 1 := by
        simp [κ, WittSubspaceNs8.artin_galois_exists_lem_16]
      rw [h_step_hyp_59630, ite_eq_left rfl, hsum, ht]
      nlinarith
  · let κ : WittSubspaceNs8 ι := ⟨2, false, e, i₀⟩
    refine ⟨κ, ⟨h_step_hyp_45142, by simp [κ], by simp [κ]⟩, rfl, by simp [κ], fun l => ?_, fun h =>
        absurd h (by simp [κ]), ?_⟩
    · simpa [κ] using h_diff_on_diff_eventually_hyp 1 zero_le_one l
    · have h_step_hyp_59630 : (κ.artin_galois_exists_lem_16 D W : ℝ) = W + (∑ l, (e l).natAbs : ℕ) := by
        simp [κ, WittSubspaceNs8.artin_galois_exists_lem_16]
      have h_eq_hyp_2344 := ideal_norm_ideal_le_of_fin_place_lem_44 w hp
      rw [h_step_hyp_59630, ite_eq_right (by simp [κ]), hsum, ht]
      have h_prod_ne_zero_hyp_6 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
      have hs0 : (0 : ℝ) ≤ (∑ l, (e l).natAbs : ℕ) := Nat.cast_nonneg _
      nlinarith

theorem witt_subspace_eq_zero_of_fin_place_log_lem {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) (u : F) (W D : ℕ) (core_arithmetic_le_lem_1142 : ∑ l, |Real.log (w (x l))| = 0) :
    ∃ κ : WittSubspaceNs8 ι, κ.IsLinearRecurrenceEqZeroPred W ∧ κ.real = false ∧ κ.kind = 0 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      κ.artin_galois_exists_lem_16 D W = 0 := by
  have h1 : ∀ l, w (x l) = 1 := by
    intro l
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).1 core_arithmetic_le_lem_1142 l
        (Finset.mem_univ l)
    exact Real.eq_one_of_pos_of_log_eq_zero (FinitePlace.pos_iff.2 (hx l)) (abs_eq_zero.1 h)
  refine ⟨⟨0, false, 0, Classical.arbitrary ι⟩,
      ⟨fun l => by simp, fun _ => rfl, fun h => by simp at h⟩,
    rfl, rfl, fun l => ?_, by simp [WittSubspaceNs8.artin_galois_exists_lem_16]⟩
  simp [h1 l]

theorem log_le_of_fin_place_lem_10 {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (D : ℕ) (hlt : w u < 1)
    (hn : ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u)) :
    ∃ κ : WittSubspaceNs8 ι, κ.IsLinearRecurrenceEqZeroPred W ∧ κ.real = false ∧ κ.kind = 2 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.artin_galois_exists_lem_16 D W : ℝ) * -Real.log (w u) ≤ (card ι + 1) * W * -Real.log (w u) := by
  have ht : 0 < -Real.log (w u) := neg_pos.2 (Real.log_neg (FinitePlace.pos_iff.2 hu) hlt)
  obtain ⟨e, he, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := witt_subspace_le_of_log_abs_lem w.1 hx hu (W := W) ht fun l =>
    (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans hn
  let κ : WittSubspaceNs8 ι := ⟨2, false, e, Classical.arbitrary ι⟩
  have hL : κ.IsLinearRecurrenceEqZeroPred W := ⟨he, by simp [κ], by simp [κ]⟩
  refine ⟨κ, hL, rfl, rfl, fun l => by rw [ite_eq_left (rfl : κ.kind = 2)]; exact matrix_linear_eq_of_mvpoly_poly_lem_12 l, ?_⟩
  exact mul_le_mul_of_nonneg_right (witt_subspace_le_lem_1094 D hL rfl) ht.le

theorem witt_subspace_eq_of_fin_place_ideal_norm_lem {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) (hu1 : w u ≤ 1) {W : ℕ} (D : ℕ) (P : Prop)
        [Decidable P]
    (core_arithmetic_prop_lem_2620 : P → w u < 1 ∧ ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u))
    (hout : ¬P → ∑ l, |Real.log (w (x l))| = 0 ∨ w u =
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      ∑ l, |Real.log (w (x l))| ≤ W * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :
    ∃ κ : WittSubspaceNs8 ι, κ.IsLinearRecurrenceEqZeroPred W ∧ κ.real = false ∧ (¬P → ∑ l, |Real.log (w (x l))| = 0 → κ.kind = 0) ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.kind = 1 → order w u = 1 ∧ w (κ.e κ.i₀ : F) = 1) ∧
      (κ.artin_galois_exists_lem_16 D W : ℝ) * -Real.log (w u) ≤ (if κ.kind = 1 then (D + 1) * -Real.log (w u) else 0) +
        (if P then (card ι + 1) * W * -Real.log (w u) else 0) + 2 * ∑ l, |Real.log (w (x l))| +
          W * -Real.log (w (primorial W : F)) := by
  have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpr := mul_nonneg (Nat.cast_nonneg W : (0 : ℝ) ≤ W) (log_le_of_fin_place_lem_12 w W)
  by_cases hP : P
  · obtain ⟨hlt, hn⟩ := core_arithmetic_prop_lem_2620 hP
    obtain ⟨κ, hL, hr, hk, hc, hp⟩ := log_le_of_fin_place_lem_10 w hx hu D hlt hn
    refine ⟨κ, hL, hr, fun h => absurd hP h, hc, fun h => absurd (hk ▸ h) (by decide), ?_⟩
    rw [ite_eq_left hP, ite_eq_right (by rw [hk]; decide)]
    linarith
  · have hu1 : 0 ≤ -Real.log (w u) := neg_nonneg.2 (Real.log_nonpos (apply_nonneg w u) hu1)
    by_cases core_arithmetic_le_lem_1142 : ∑ l, |Real.log (w (x l))| = 0
    · obtain ⟨κ, hL, hr, hk, hc, hp⟩ := witt_subspace_eq_zero_of_fin_place_log_lem w hx u W D core_arithmetic_le_lem_1142
      refine ⟨κ, hL, hr, fun _ _ => hk, hc, fun h => absurd (hk ▸ h) (by decide), ?_⟩
      rw [hp, ite_eq_right (by rw [hk]; decide), ite_eq_right hP]
      simp only [Nat.cast_zero, zero_mul]
      linarith
    · rcases hout hP with h | ⟨hwu, hn⟩
      · exact absurd h core_arithmetic_le_lem_1142
      obtain ⟨κ, hL, hr, -, hc, h1, hp⟩ := witt_subspace_ne_zero_of_fin_place_ideal_norm_lem w hx hu D hwu core_arithmetic_le_lem_1142 hn
      refine ⟨κ, hL, hr, fun _ h => absurd h core_arithmetic_le_lem_1142, hc, h1, ?_⟩
      rw [ite_eq_right hP]
      linarith

theorem ideal_norm_ideal_eq_of_fin_place_lem_22 [NumberField F] (w : FinitePlace F) {z : F} (hz : z ≠ 0) :
    |Real.log (w z)| = (order w z).natAbs * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
  rw [← abs_neg, WittSubspaceNs476.ideal_norm_ideal_eq_of_fin_place_lem_6 w hz, abs_mul,
    abs_of_pos (Real.log_pos (WittSubspaceNs476.ideal_norm_ideal_ne_of_fin_place_lem w)), Nat.cast_natAbs, Int.cast_abs]

theorem ideal_norm_ideal_eq_zero_of_fin_place_lem [NumberField F] {ι : Type} [Fintype ι] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) : ∑ l, |Real.log (w (x l))| = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ∑ l, |Real.log (w (x l))| := by
  have hL := Real.log_pos (WittSubspaceNs476.ideal_norm_ideal_ne_of_fin_place_lem w)
  have hsum : ∑ l, |Real.log (w (x l))| =
      (∑ l, (order w (x l)).natAbs : ℕ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    rw [Finset.sum_congr rfl fun l _ => ideal_norm_ideal_eq_of_fin_place_lem_22 w (hx l), ← Finset.sum_mul]
    push_cast
    rfl
  rw [hsum]
  rcases Nat.eq_zero_or_pos (∑ l, (order w (x l)).natAbs) with h | h
  · left
    rw [h]
    simp
  · right
    have : (1 : ℝ) ≤ (∑ l, (order w (x l)).natAbs : ℕ) := by exact_mod_cast h
    nlinarith

theorem fin_place_log_supp_eq_lem_4 [NumberField F] {ι : Type} [Fintype ι] {x : ι → F}
    (hx : ∀ l, x l ≠ 0) :
    (Function.support fun w : FinitePlace F => ∑ l, |Real.log (w (x l))|).Finite := by
  refine (Set.finite_iUnion fun l => FinitePlace.hasFiniteMulSupport (hx l)).subset fun w hw => ?_
  by_contra h
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at h
  exact hw (by simp [h])

theorem fin_place_log_height_eq_of_inf_place_lem [NumberField F] {ι : Type} [Fintype ι] {x : ι → F} (hx : ∀ l, x l ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * ∑ l, |Real.log (w (x l))| +
      ∑ᶠ w : FinitePlace F, ∑ l, |Real.log (w (x l))| = 2 * ∑ l, Height.logHeight₁ (x l) := by
  have matrix_eq_lem_1888 : ∀ l ∈ (Finset.univ : Finset ι),
      Function.HasFiniteSupport fun w : FinitePlace F => |Real.log (w (x l))| := by
    intro l _
    refine (FinitePlace.hasFiniteMulSupport (hx l)).subset fun w hw => ?_
    intro h
    apply hw
    simp only at h ⊢
    rw [h, Real.log_one, abs_zero]
  rw [finsum_sum_comm _ _ matrix_eq_lem_1888]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => fin_place_log_height_eq_of_inf_place_lem_4 (hx l)

theorem finrank_le_lem_206 (F : Type) [Field F] [NumberField F] : 1 ≤ finrankLogDef_14 F := by
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg core_arithmetic_eq_lem_3242
  have h2 : 0 ≤ discrFinrankLogDef_4 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold finrankLogDef_14
  nlinarith

theorem witt_subspace_le_lem_186 {K W : ℕ} {E J : ℝ} (hE : 1 ≤ E)
    (matrix_eq_zero_lem_168 : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * E ≤ J) :
    (100 : ℝ) * (K + 1) * (W + 1) ^ 2 ≤ J ∧ 100 * E ≤ J := by
  have h1 : (100 : ℝ) ≤ ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) := by
    have : 1 ≤ (K + 1) * (W + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast (by nlinarith : 100 ≤ 100 * (K + 1) * (W + 1) ^ 2)
  have h0 : (0 : ℝ) ≤ ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · have := mul_le_mul_of_nonneg_left hE h0
    push_cast at this matrix_eq_zero_lem_168 ⊢
    linarith
  · nlinarith

theorem witt_subspace_le_lem_546 {h B d E K J : ℝ} {c : ℝ} (hd : 0 < d) (hB : B ≤ 3 * (2 * (d * (K * J))))
    (hh : h ≤ B / d + c * E) (h_step_hyp_39136 : c * E ≤ J) : h ≤ (6 * K + 1) * J := by
  have h1 : B / d ≤ 6 * (K * J) := by
    rw [div_le_iff₀ hd]
    linarith
  nlinarith

theorem witt_subspace_le_lem_572 {d K W J h_inf_place_log_eq_hyp_2 h_fin_place_log_eq_hyp_12 IsMvpolyPolyAnalyticExistsPred4 ArtinGaloisNs1484 X Y : ℝ} (core_arithmetic_exists_lem_828 : 0 ≤ d) (hK0 : 0 ≤ K) (h_prod_ne_zero_hyp_6 : 0 ≤ W)
    (matrix_eq_zero_lem_168 : 100 * (K + 1) * (W + 1) ^ 2 ≤ J) (hI0 : 0 ≤ h_inf_place_log_eq_hyp_2) (h_le_hyp_7034 : h_inf_place_log_eq_hyp_2 + h_fin_place_log_eq_hyp_12 ≤ 2 * (d * (K * J)))
    (hA : IsMvpolyPolyAnalyticExistsPred4 ≤ (K + 1) * h_inf_place_log_eq_hyp_2 + 3 * (K + 1) * W * d)
    (hB : ArtinGaloisNs1484 ≤ X + (K + 1) * W * Y + 2 * h_fin_place_log_eq_hyp_12 + W * (d * (3 * W)))
    (hY : W * Y ≤ 2 * h_fin_place_log_eq_hyp_12) : IsMvpolyPolyAnalyticExistsPred4 + ArtinGaloisNs1484 ≤ X + d * (10 * (K + 1) ^ 2 * J) := by
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (by positivity) matrix_eq_zero_lem_168
  have h_le_hyp_7660 := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ K + 1)
  have ha : (K + 1) * h_inf_place_log_eq_hyp_2 + (2 * K + 4) * h_fin_place_log_eq_hyp_12 ≤ (2 * K + 4) * (h_inf_place_log_eq_hyp_2 + h_fin_place_log_eq_hyp_12) := by nlinarith
  have hb : (2 * K + 4) * (h_inf_place_log_eq_hyp_2 + h_fin_place_log_eq_hyp_12) ≤ (2 * K + 4) * (2 * (d * (K * J))) :=
    mul_le_mul_of_nonneg_left h_le_hyp_7034 (by positivity)
  have hc : d * (3 * (K + 1) * W + 3 * W ^ 2) ≤ d * J :=
      mul_le_mul_of_nonneg_left (by nlinarith) core_arithmetic_exists_lem_828
  have h_diff_on_diff_hyp_6 := mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 h_lt_hyp_1466) (by positivity : (0 : ℝ) ≤ 6 * K ^ 2 + 12 * K + 9)
  nlinarith

end WittSubspaceNs880

open WittSubspaceNs880 in
theorem finrank_le_lem_22 : WittSubspaceNs880 := by
  intro h_step_hyp_20638 h_step_hyp_21286 F ι _ _ _ _ K D W x J hK h_step_hyp_6494 hW hx matrix_eq_zero_lem_168 h_eq_hyp_7622
  classical
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfE := finrank_le_lem_206 F
  have hK' : (card ι : ℝ) ≤ K := by exact_mod_cast hK
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  obtain ⟨hJ1, h_step_hyp_58200⟩ := witt_subspace_le_lem_186 hfE matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (by positivity) hJ1
  have diff_on_diff_exists_lem_8 : ∑ l, Height.logHeight₁ (x l) ≤ finrank ℚ F * (K * J) := by
    have h : ∑ l, ht (x l) = (∑ l, Height.logHeight₁ (x l)) / finrank ℚ F := by
      rw [Finset.sum_div]; rfl
    rw [h, div_le_iff₀ (by positivity)] at h_eq_hyp_7622
    linarith
  have h_le_hyp_7034 := fin_place_log_height_eq_of_inf_place_lem hx (F := F)
  set h_inf_place_log_eq_hyp_2 := ∑ w : InfinitePlace F, (w.mult : ℝ) * ∑ l, |Real.log (w (x l))| with h_step_hyp_5370
  set h_fin_place_log_eq_hyp_12 := ∑ᶠ w : FinitePlace F, ∑ l, |Real.log (w (x l))| with h_step_hyp_26294
  have h_le_hyp_3552 : 0 ≤ h_inf_place_log_eq_hyp_2 := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h_le_hyp_9808 : 0 ≤ h_fin_place_log_eq_hyp_12 := finsum_nonneg fun w => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsupp := fin_place_log_supp_eq_lem_4 hx (F := F)
  obtain ⟨t, h_step_hyp_11214, primeSpectrumIdealPrimeDef⟩ := h_step_hyp_21286 F (fun w => (∑ l, |Real.log (w (x l))|) / W) fun w =>
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
  obtain ⟨m, S', hm0, h_step_hyp_5838, hS, hnS, h_log_sum_mem_hyp_26⟩ :=
      h_step_hyp_20638 F (fun w => ∑ l, |Real.log (w (x l))|) W hW hsupp
    fun w => ideal_norm_ideal_eq_zero_of_fin_place_lem w hx
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h := (primeSpectrumIdealPrimeDef w).1
    simp only [map_zero, Real.log_zero, neg_zero] at h
    have : 0 ≤ (∑ l, |Real.log (w (x l))|) / W :=
        div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
    linarith
  have polynomial_rings_exists_lem_126 : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  have hm1 : ∀ w : FinitePlace F, w (m : F) ≤ 1 := fun w => by
    have h := FinitePlace.norm_le_one F w.maximalIdeal m
    rwa [FinitePlace.norm_embedding_eq] at h
  have hinf : ∀ w : InfinitePlace F, ∃ κ : WittSubspaceNs8 ι, κ.IsLinearRecurrenceEqZeroPred W ∧ κ.real = true ∧ κ.kind = 2 ∧
      (∀ l, w (x l * t ^ (-κ.e l)) ≤ 1 ∧ w (t ^ (κ.e l + 1) / x l) ≤ 1) ∧
      (κ.artin_galois_exists_lem_16 D W : ℝ) * -Real.log (w t) ≤
          (card ι + 1) * ∑ l, |Real.log (w (x l))| + 3 * (card ι + 1) * W :=
    fun w => log_abs_le_of_inf_place_lem w hx matrix_linear_exists_lem_1318 hW D (primeSpectrumIdealPrimeDef w).1 (primeSpectrumIdealPrimeDef w).2
  choose inf_place_fld_8 h_le_hyp_8596 using hinf
  have hfin := fun w : FinitePlace F => witt_subspace_eq_of_fin_place_ideal_norm_lem w hx polynomial_rings_exists_lem_126 (hm1 w) D (w ∈ S')
      (hS w) (hnS w)
  choose κ₁ hκ₁ using hfin
  set S := S' ∪ hsupp.toFinset with h_step_hyp_43226
  refine ⟨fun b => if b then t else (m : F), inf_place_fld_8, κ₁, S, ?_, ?_, ?_, ?_⟩
  · intro a
    cases a
    · refine ⟨polynomial_rings_exists_lem_126, ?_⟩
      change ht (m : F) ≤ _
      have h_finrank_le_hyp_62 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 m ≤ 3 * h_fin_place_log_eq_hyp_12 / finrank ℚ F + 2 * finrankLogDef_14 F := h_step_hyp_5838
      exact witt_subspace_le_lem_546 (d := (finrank ℚ F : ℝ)) (B := 3 * h_fin_place_log_eq_hyp_12) (c := 2) (E := finrankLogDef_14 F)
          (by positivity)
        (by linarith) ((Arithmetic2.V.WittSubspaceNs60.witt_subspace_le_lem_990 m).trans h_finrank_le_hyp_62) (by linarith)
    · refine ⟨matrix_linear_exists_lem_1318, ?_⟩
      change ht t ≤ _
      have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((∑ l, |Real.log (w (x l))|) / W) =
          h_inf_place_log_eq_hyp_2 / W := by
        rw [h_step_hyp_5370, Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
      have h2 : h_inf_place_log_eq_hyp_2 / W ≤ h_inf_place_log_eq_hyp_2 := div_le_self h_le_hyp_3552 (by exact_mod_cast hW)
      have h4 : h_inf_place_log_eq_hyp_2 / W / finrank ℚ F ≤ h_inf_place_log_eq_hyp_2 / finrank ℚ F :=
          div_le_div_of_nonneg_right h2 (by positivity)
      have h_finrank_le_hyp_94 : ht t ≤ h_inf_place_log_eq_hyp_2 / W / finrank ℚ F + 4 * finrankLogDef_14 F := by rw [← h1]; exact h_step_hyp_11214
      exact witt_subspace_le_lem_546 (d := (finrank ℚ F : ℝ)) (B := h_inf_place_log_eq_hyp_2) (c := 4) (E := finrankLogDef_14 F)
          (by positivity)
        (by linarith) (h_finrank_le_hyp_94.trans (by linarith)) (by linarith)
  · intro w
    obtain ⟨hL, hr, hk, hc, -⟩ := h_le_hyp_8596 w
    refine ⟨hL, hr, hk, ?_, hc⟩
    change w t ≤ 1
    have h := (primeSpectrumIdealPrimeDef w).1
    have h0 : 0 ≤ (∑ l, |Real.log (w (x l))|) / W :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
    by_contra hc'
    push Not at hc'
    have := Real.log_pos hc'
    linarith
  · intro w
    obtain ⟨hL, hr, h0, hc, h1, -⟩ := hκ₁ w
    refine ⟨hL, hr, fun hw => h0 (fun h => hw (Finset.mem_union_left _ h))
      (Classical.byContradiction fun coeff_ne_zero_of_val_lem =>
          hw (Finset.mem_union_right _ (hsupp.mem_toFinset.2 coeff_ne_zero_of_val_lem))),
      hm1 w, hc, h1⟩
  · have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg   K
    have hI : ∀ w : InfinitePlace F, (w.mult : ℝ) * ((inf_place_fld_8 w).artin_galois_exists_lem_16 D W : ℝ) * -Real.log (w t) ≤
        (w.mult : ℝ) * ((K + 1) * ∑ l, |Real.log (w (x l))| + 3 * (K + 1) * W) := by
      intro w
      obtain ⟨-, -, -, -, hp⟩ := h_le_hyp_8596 w
      have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (hp.trans ?_) (Nat.cast_nonneg _)
      have : (card ι : ℝ) + 1 ≤ K + 1 := by linarith
      nlinarith
    have h_sum_hyp_322 : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((inf_place_fld_8 w).artin_galois_exists_lem_16 D W : ℝ) * -Real.log (w t) ≤
        (K + 1) * h_inf_place_log_eq_hyp_2 + 3 * (K + 1) * W * finrank ℚ F := by
      refine (Finset.sum_le_sum fun w _ => hI w).trans (le_of_eq ?_)
      have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      rw [h_step_hyp_5370, Finset.mul_sum, ← hm, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have hF : ∀ w ∈ S, ((κ₁ w).artin_galois_exists_lem_16 D W : ℝ) * -Real.log (w (m : F)) ≤
        (if (κ₁ w).kind = 1 then (D + 1) * -Real.log (w (m : F)) else 0) +
        (K + 1) * W * (if w ∈ S' then -Real.log (w (m : F)) else 0) + 2 * ∑ l, |Real.log
            (w (x l))| +
          W * -Real.log (w (primorial W : F)) := by
      intro w _
      obtain ⟨-, -, -, -, -, hp⟩ := hκ₁ w
      refine hp.trans ?_
      have hT : 0 ≤ -Real.log (w (m : F)) :=
          neg_nonneg.2 (Real.log_nonpos (apply_nonneg w _) (hm1 w))
      have h1 : ((card ι : ℝ) + 1) * W ≤ (K + 1) * W :=
          mul_le_mul_of_nonneg_right (by linarith) hW'.le
      have h2 : (if w ∈ S' then ((card ι : ℝ) + 1) * W * -Real.log (w (m : F)) else 0) ≤
          (K + 1) * W * (if w ∈ S' then -Real.log (w (m : F)) else 0) := by
        by_cases hP : w ∈ S'
        · rw [ite_eq_left hP, ite_eq_left hP]
          exact mul_le_mul_of_nonneg_right h1 hT
        · rw [ite_eq_right hP, ite_eq_right hP, mul_zero]
      linarith
    have e1 : ∑ w ∈ S, (if (κ₁ w).kind = 1 then (D + 1) * -Real.log (w (m : F)) else 0) =
        (D + 1) * ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (m : F)) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    have e2 : ∑ w ∈ S, (if w ∈ S' then -Real.log (w (m : F)) else 0) = ∑ w ∈ S',
        -Real.log (w (m : F)) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left]
    have matrix_linear_eq_lem_9940 : ∑ w ∈ S, ∑ l, |Real.log (w (x l))| = h_fin_place_log_eq_hyp_12 :=
      (finsum_eq_sum_of_support_subset _ fun w hw =>
        Finset.mem_coe.2 (Finset.mem_union_right _ (hsupp.mem_toFinset.2 hw))).symm
    have matrix_linear_eq_lem_662 : ∑ w ∈ S, -Real.log (w (primorial W : F)) ≤ finrank ℚ F * (3 * W) := by
      refine (WittSubspaceNs476.finrank_log_le_of_fin_place_lem_4 S (primorial_ne_zero W)).trans
          (mul_le_mul_of_nonneg_left ?_ core_arithmetic_exists_lem_828)
      have h4 : ((primorial W : ℕ) : ℝ) ≤ (4 : ℝ) ^ W := by exact_mod_cast primorial_le_four_pow W
      have hp0 : (0 : ℝ) < (primorial W : ℕ) := by exact_mod_cast primorial_pos W
      have h5 := Real.log_le_log hp0 h4
      rw [Real.log_pow] at h5
      have core_arithmetic_eq_lem_23628 : Real.log 4 ≤ 3 := by linarith
                                                                 [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc Real.log (primorial W : ℕ) ≤ W * Real.log 4 := h5
        _ ≤ W * 3 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 hW'.le
        _ = 3 * W := by ring
    have h_sum_mem_hyp_122 : ∑ w ∈ S, ((κ₁ w).artin_galois_exists_lem_16 D W : ℝ) * -Real.log (w (m : F)) ≤
        (D + 1) * ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (m : F)) +
          (K + 1) * W * ∑ w ∈ S', -Real.log (w (m : F)) + 2 * h_fin_place_log_eq_hyp_12 + W *
              (finrank ℚ F * (3 * W)) := by
      refine (Finset.sum_le_sum hF).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, e1, e2, matrix_linear_eq_lem_9940]
      have := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_662 hW'.le
      linarith
    have h_log_sum_mem_hyp_10 : ∑ w ∈ S', -Real.log (w (m : F)) ≤ 2 * h_fin_place_log_eq_hyp_12 / W := h_log_sum_mem_hyp_26
    have hWY : W * ∑ w ∈ S', -Real.log (w (m : F)) ≤ 2 * h_fin_place_log_eq_hyp_12 := by
      rw [le_div_iff₀ hW'] at h_log_sum_mem_hyp_10
      linarith
    have key : -(∑ w : InfinitePlace F, (w.mult : ℝ) * ((inf_place_fld_8 w).artin_galois_exists_lem_16 D W : ℝ) * Real.log (w t) +
        ∑ w ∈ S, ((κ₁ w).artin_galois_exists_lem_16 D W : ℝ) * Real.log (w (m : F))) ≤
        ((D : ℝ) + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (m : F))) +
          (finrank ℚ F : ℝ) * (10 * ((K : ℝ) + 1) ^ 2 * J) := by
      have eL : -(∑ w : InfinitePlace F, (w.mult : ℝ) * ((inf_place_fld_8 w).artin_galois_exists_lem_16 D W : ℝ) * Real.log (w t) +
          ∑ w ∈ S, ((κ₁ w).artin_galois_exists_lem_16 D W : ℝ) * Real.log (w (m : F))) =
          ∑ w : InfinitePlace F, (w.mult : ℝ) * ((inf_place_fld_8 w).artin_galois_exists_lem_16 D W : ℝ) * -Real.log (w t) +
            ∑ w ∈ S, ((κ₁ w).artin_galois_exists_lem_16 D W : ℝ) * -Real.log (w (m : F)) := by
        simp only [mul_neg, Finset.sum_neg_distrib]
        ring
      rw [eL, ← Finset.sum_neg_distrib]
      exact witt_subspace_le_lem_572 core_arithmetic_exists_lem_828 hK0 hW'.le hJ1 h_le_hyp_3552 (by linarith) h_sum_hyp_322 h_sum_mem_hyp_122 hWY
    exact key

end Arithmetic2.FixedDegree
