import Proofs.WittVector.WittNumberFieldPlace27
import Proofs.NumberField.NumberFieldPlaceFinrankEq44
import Proofs.WittVector.WittNumberFieldPlaceMem

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht)
open Fintype (card)

namespace AuxNs5062

variable {F : Type} [Field F]

theorem log_iff_lem (v : AbsoluteValue F ℝ) {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) :
    v (x * u ^ (-k)) ≤ 1 ↔ k * -Real.log (v u) ≤ -Real.log (v x) := by
  have hxp : 0 < v x := v.pos hx
  have aux_sym_10764 : 0 < v u := v.pos hu
  have hpos : 0 < v (x * u ^ (-k)) := by rw [map_mul, map_zpow₀]; positivity
  rw [← Real.log_nonpos_iff hpos.le, map_mul, map_zpow₀, Real.log_mul hxp.ne' (zpow_pos aux_sym_10764 _).ne',
    Real.log_zpow]
  push_cast
  constructor <;> intro h <;> linarith

theorem log_iff_lem_6 (v : AbsoluteValue F ℝ) {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) :
    v (u ^ k / x) ≤ 1 ↔ -Real.log (v x) ≤ k * -Real.log (v u) := by
  have hxp : 0 < v x := v.pos hx
  have aux_sym_10764 : 0 < v u := v.pos hu
  have hpos : 0 < v (u ^ k / x) := by rw [map_div₀, map_zpow₀]; positivity
  rw [← Real.log_nonpos_iff hpos.le, map_div₀, map_zpow₀, Real.log_div (zpow_pos aux_sym_10764 _).ne' hxp.ne',
    Real.log_zpow]
  constructor <;> intro h <;> linarith

theorem aux_le_lem_7900 {a t : ℝ} {W : ℕ} (ht : 0 < t) (ha : |a| ≤ W * t) :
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

theorem place_log_of_number_field_lem_10 [NumberField F] {x : F} (hx : x ≠ 0) :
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

theorem eq_of_number_field_place_lem_2 [NumberField F] (w : FinitePlace F) {W : ℕ}
    (hw : w (primorial W : F) = 1) {e : ℤ}
    (he : e ≠ 0) (hW : e.natAbs ≤ W) : w (e : F) = 1 := by
  have habs : w (e : F) = w (e.natAbs : F) := by
    rcases Int.natAbs_eq e with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  rw [habs]
  by_contra aux_sym_8036
  have hlt : w (e.natAbs : F) < 1 := lt_of_le_of_ne (AuxNs2907.aux_le_lem_86 w _) aux_sym_8036
  obtain ⟨q, hq, h_step_8192, h_step_49774⟩ := AuxNs2907.aux_lem_476 w (Int.natAbs_ne_zero.2 he) hlt
  have hqW : q ≤ W := (Nat.le_of_dvd (Int.natAbs_pos.2 he) h_step_8192).trans hW
  obtain ⟨c, hc⟩ := (hq.dvd_primorial_iff).2 hqW
  have h1 : w (primorial W : F) = w (q : F) * w (c : F) := by
    rw [hc]; push_cast; exact map_mul w _ _
  have h2 := AuxNs2907.aux_le_lem_86 w c
  have h3 : 0 ≤ w (q : F) := by positivity
  nlinarith

theorem aux_lem_6227 {ι : Type} (v : AbsoluteValue F ℝ) {x : ι → F} (hx : ∀ l, x l ≠ 0) {u : F}
    (hu : u ≠ 0)
    {W : ℕ} (ht : 0 < -Real.log (v u)) (hW : ∀ l, |Real.log (v (x l))| ≤ W * -Real.log (v u)) :
    ∃ e : ι → ℤ, (∀ l, (e l).natAbs ≤ W) ∧ ∀ l, v (x l * u ^ (-e l)) ≤ 1 ∧
        v (u ^ (e l + 1) / x l) ≤ 1 := by
  refine ⟨fun l => ⌊-Real.log (v (x l)) / -Real.log (v u)⌋, fun l => ?_, fun l => ?_⟩
  · exact (aux_le_lem_7900 ht (by rw [abs_neg]; exact hW l)).1
  · obtain ⟨-, h1, h2⟩ := aux_le_lem_7900 (a := -Real.log (v (x l))) ht (by rw [abs_neg]; exact hW l)
    exact ⟨(log_iff_lem v (hx l) hu _).2 h1, (log_iff_lem_6 v (hx l) hu _).2 h2⟩

theorem card_le_lem_347 {ι : Type} [Fintype ι] {κ : AuxNs38 ι} {W : ℕ} (D : ℕ) (hL : κ.auxDef_3529 W)
    (hk : κ.kind = 2) : (κ.aux_sym_308 D W : ℝ) ≤ (card ι + 1) * W := by
  have hs : ∑ l, (κ.e l).natAbs ≤ card ι * W := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ W fun l _ => hL.1 l
  have hp : κ.aux_sym_308 D W = W + ∑ l, (κ.e l).natAbs := by simp [AuxNs38.aux_sym_308, hk]
  have : κ.aux_sym_308 D W ≤ (card ι + 1) * W := by rw [hp]; nlinarith
  exact_mod_cast this

theorem log_card_le_of_number_field_lem {ι : Type} [Fintype ι] [Nonempty ι] [NumberField F]
    (w : InfinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (hW : 0 < W) (D : ℕ)
    (hlo : (∑ l, |Real.log (w (x l))|) / W + 1 ≤ -Real.log (w u))
    (hhi : -Real.log (w u) ≤ (∑ l, |Real.log (w (x l))|) / W + 3) :
    ∃ κ : AuxNs38 ι, κ.auxDef_3529 W ∧ κ.real = true ∧ κ.kind = 2 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + 1) / x l) ≤ 1) ∧
      (κ.aux_sym_308 D W : ℝ) * -Real.log (w u) ≤
          (card ι + 1) * ∑ l, |Real.log (w (x l))| + 3 * (card ι + 1) * W := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have aux_sym_2439 : 0 ≤ (∑ l, |Real.log (w (x l))|) / W := div_nonneg hs0 hW'.le
  have ht : 0 < -Real.log (w u) := by linarith
  have h_step_12165 : ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u) := by
    rw [mul_comm, ← div_le_iff₀ hW']
    linarith
  obtain ⟨e, he, aux_sym_398⟩ := aux_lem_6227 w.1 hx hu (W := W) ht fun l =>
    (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans h_step_12165
  let κ : AuxNs38 ι := ⟨2, true, e, Classical.arbitrary ι⟩
  have hL : κ.auxDef_3529 W := ⟨he, by simp [κ], by simp [κ]⟩
  refine ⟨κ, hL, rfl, rfl, aux_sym_398, ?_⟩
  have hp := card_le_lem_347 D hL rfl
  calc (κ.aux_sym_308 D W : ℝ) * -Real.log (w u) ≤
        ((card ι + 1) * W) * ((∑ l, |Real.log (w (x l))|) / W + 3) :=
        mul_le_mul hp hhi ht.le (by positivity)
    _ = _ := by field_simp

theorem log_le_of_number_field_place_lem_5 [NumberField F] (w : FinitePlace F) (W : ℕ) :
    0 ≤ -Real.log (w (primorial W : F)) :=
  neg_nonneg.2 (Real.log_nonpos (by positivity) (AuxNs2907.aux_le_lem_86 w _))

theorem ideal_log_le_lem_10 [NumberField F] (w : FinitePlace F) {W : ℕ} (hw : w (primorial W : F) ≠ 1) :
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (primorial W : F)) := by
  have h0 : (primorial W : F) ≠ 0 := Nat.cast_ne_zero.2 (primorial_ne_zero W)
  have hlt : w (primorial W : F) < 1 := lt_of_le_of_ne (AuxNs2907.aux_le_lem_86 w _) hw
  have h1 := AuxNs2907.aux_lem_7793 w h0 hlt
  have h2 : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) > 0 :=
      Real.log_pos (AuxNs2907.ideal_lt_lem w)
  have h_step_48525 : (1 : ℝ) ≤ order w (primorial W : F) := by exact_mod_cast h1
  rw [AuxNs2907.ideal_log_eq_of_place_lem w h0]
  nlinarith

theorem log_sum_ne_zero_of_number_field_lem {ι : Type} [Fintype ι] [NumberField F] (w : FinitePlace F) {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (D : ℕ)
    (hwu : w u = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) (aux_sym_1930 : ∑ l, |Real.log (w (x l))| ≠ 0)
    (hn : ∑ l, |Real.log (w (x l))| ≤ W * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :
    ∃ κ : AuxNs38 ι, κ.auxDef_3529 W ∧ κ.real = false ∧ κ.kind ≠ 0 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.kind = 1 → order w u = 1 ∧ w (κ.e κ.i₀ : F) = 1) ∧
      (κ.aux_sym_308 D W : ℝ) * -Real.log (w u) ≤ (if κ.kind = 1 then (D + 1) * -Real.log (w u) else 0) +
        2 * ∑ l, |Real.log (w (x l))| + W * -Real.log (w (primorial W : F)) := by
  set L := Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) with hL
  have h_step_14704 : 0 < L := Real.log_pos (AuxNs2907.ideal_lt_lem w)
  have ht : -Real.log (w u) = L := by rw [hwu, Real.log_inv, neg_neg]
  have aux_sym_1189 : order w u = 1 := by
    have h := AuxNs2907.ideal_log_eq_of_place_lem w hu
    rw [ht] at h
    have : (order w u : ℝ) = 1 := by
      have := mul_right_cancel₀ h_step_14704.ne' (h.symm.trans (one_mul L).symm)
      exact this
    exact_mod_cast this
  set e : ι → ℤ := fun l => order w (x l) with he
  have ha : ∀ l, -Real.log (w (x l)) = e l * L := fun l => AuxNs2907.ideal_log_eq_of_place_lem w (hx l)
  have habs : ∀ l, |Real.log (w (x l))| = (e l).natAbs * L := by
    intro l
    rw [← abs_neg, ha l, abs_mul, abs_of_pos h_step_14704, Nat.cast_natAbs, Int.cast_abs]
  have hsum : ∑ l, |Real.log (w (x l))| = (∑ l, (e l).natAbs : ℕ) * L := by
    rw [Finset.sum_congr rfl fun l _ => habs l, ← Finset.sum_mul]
    push_cast
    rfl
  have hsn : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_step_39866 : ∀ l, (e l).natAbs ≤ W := by
    intro l
    have h1 : |Real.log (w (x l))| ≤ W * L :=
      (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)).trans hn
    rw [habs l] at h1
    have : ((e l).natAbs : ℝ) ≤ W := le_of_mul_le_mul_right h1 h_step_14704
    exact_mod_cast this
  obtain ⟨i₀, hi₀⟩ : ∃ i, e i ≠ 0 := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_1930
    refine ⟨i, fun h0 => hi ?_⟩
    rw [habs i, h0]
    simp
  have h_step_28198 : ∀ (δ : ℤ), 0 ≤ δ → ∀ l, w (x l * u ^ (-e l)) ≤ 1 ∧ w (u ^ (e l + δ) / x l) ≤ 1 := by
    intro δ hδ l
    refine ⟨(log_iff_lem w.1 (hx l) hu _).2 ?_,
        (log_iff_lem_6 w.1 (hx l) hu _).2 ?_⟩
    · change (e l : ℝ) * -Real.log (w u) ≤ -Real.log (w (x l))
      rw [ht, ha l]
    · change -Real.log (w (x l)) ≤ ((e l + δ : ℤ) : ℝ) * -Real.log (w u)
      rw [ht, ha l]
      push_cast
      have : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
      nlinarith
  have hprim := log_le_of_number_field_place_lem_5 w W
  by_cases hp : w (primorial W : F) = 1
  · let κ : AuxNs38 ι := ⟨1, false, e, i₀⟩
    refine ⟨κ, ⟨h_step_39866, by simp [κ], fun _ => hi₀⟩, rfl, by simp [κ], fun l => ?_, fun _ =>
        ⟨aux_sym_1189, ?_⟩, ?_⟩
    · simpa [κ] using h_step_28198 0 le_rfl l
    · exact eq_of_number_field_place_lem_2 w hp hi₀ (h_step_39866 i₀)
    · have h_step_52772 : (κ.aux_sym_308 D W : ℝ) = D + 2 * (∑ l, (e l).natAbs : ℕ) + 1 := by
        simp [κ, AuxNs38.aux_sym_308]
      rw [h_step_52772, ite_eq_left rfl, hsum, ht]
      nlinarith
  · let κ : AuxNs38 ι := ⟨2, false, e, i₀⟩
    refine ⟨κ, ⟨h_step_39866, by simp [κ], by simp [κ]⟩, rfl, by simp [κ], fun l => ?_, fun h =>
        absurd h (by simp [κ]), ?_⟩
    · simpa [κ] using h_step_28198 1 zero_le_one l
    · have h_step_52772 : (κ.aux_sym_308 D W : ℝ) = W + (∑ l, (e l).natAbs : ℕ) := by
        simp [κ, AuxNs38.aux_sym_308]
      have h_step_13391 := ideal_log_le_lem_10 w hp
      rw [h_step_52772, ite_eq_right (by simp [κ]), hsum, ht]
      have h_step_30850 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
      have hs0 : (0 : ℝ) ≤ (∑ l, (e l).natAbs : ℕ) := Nat.cast_nonneg _
      nlinarith

theorem eq_zero_of_number_field_place_lem_3 {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) (u : F) (W D : ℕ) (aux_sym_1930 : ∑ l, |Real.log (w (x l))| = 0) :
    ∃ κ : AuxNs38 ι, κ.auxDef_3529 W ∧ κ.real = false ∧ κ.kind = 0 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      κ.aux_sym_308 D W = 0 := by
  have h1 : ∀ l, w (x l) = 1 := by
    intro l
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).1 aux_sym_1930 l
        (Finset.mem_univ l)
    exact Real.eq_one_of_pos_of_log_eq_zero (FinitePlace.pos_iff.2 (hx l)) (abs_eq_zero.1 h)
  refine ⟨⟨0, false, 0, Classical.arbitrary ι⟩,
      ⟨fun l => by simp, fun _ => rfl, fun h => by simp at h⟩,
    rfl, rfl, fun l => ?_, by simp [AuxNs38.aux_sym_308]⟩
  simp [h1 l]

theorem log_card_le_of_number_field_lem_3 {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) {W : ℕ} (D : ℕ) (hlt : w u < 1)
    (hn : ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u)) :
    ∃ κ : AuxNs38 ι, κ.auxDef_3529 W ∧ κ.real = false ∧ κ.kind = 2 ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.aux_sym_308 D W : ℝ) * -Real.log (w u) ≤ (card ι + 1) * W * -Real.log (w u) := by
  have ht : 0 < -Real.log (w u) := neg_pos.2 (Real.log_neg (FinitePlace.pos_iff.2 hu) hlt)
  obtain ⟨e, he, aux_sym_398⟩ := aux_lem_6227 w.1 hx hu (W := W) ht fun l =>
    (Finset.single_le_sum (f := fun l => |Real.log (w (x l))|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans hn
  let κ : AuxNs38 ι := ⟨2, false, e, Classical.arbitrary ι⟩
  have hL : κ.auxDef_3529 W := ⟨he, by simp [κ], by simp [κ]⟩
  refine ⟨κ, hL, rfl, rfl, fun l => by rw [ite_eq_left (rfl : κ.kind = 2)]; exact aux_sym_398 l, ?_⟩
  exact mul_le_mul_of_nonneg_right (card_le_lem_347 D hL rfl) ht.le

theorem log_card_eq_zero_of_number_field_lem {ι : Type} [Nonempty ι] [Fintype ι] [NumberField F] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) {u : F} (hu : u ≠ 0) (hu1 : w u ≤ 1) {W : ℕ} (D : ℕ) (P : Prop)
        [Decidable P]
    (aux_sym_7472 : P → w u < 1 ∧ ∑ l, |Real.log (w (x l))| ≤ W * -Real.log (w u))
    (hout : ¬P → ∑ l, |Real.log (w (x l))| = 0 ∨ w u =
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      ∑ l, |Real.log (w (x l))| ≤ W * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :
    ∃ κ : AuxNs38 ι, κ.auxDef_3529 W ∧ κ.real = false ∧ (¬P → ∑ l, |Real.log (w (x l))| = 0 → κ.kind = 0) ∧
      (∀ l, w (x l * u ^ (-κ.e l)) ≤ 1 ∧ w (u ^ (κ.e l + if κ.kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      (κ.kind = 1 → order w u = 1 ∧ w (κ.e κ.i₀ : F) = 1) ∧
      (κ.aux_sym_308 D W : ℝ) * -Real.log (w u) ≤ (if κ.kind = 1 then (D + 1) * -Real.log (w u) else 0) +
        (if P then (card ι + 1) * W * -Real.log (w u) else 0) + 2 * ∑ l, |Real.log (w (x l))| +
          W * -Real.log (w (primorial W : F)) := by
  have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpr := mul_nonneg (Nat.cast_nonneg W : (0 : ℝ) ≤ W) (log_le_of_number_field_place_lem_5 w W)
  by_cases hP : P
  · obtain ⟨hlt, hn⟩ := aux_sym_7472 hP
    obtain ⟨κ, hL, hr, hk, hc, hp⟩ := log_card_le_of_number_field_lem_3 w hx hu D hlt hn
    refine ⟨κ, hL, hr, fun h => absurd hP h, hc, fun h => absurd (hk ▸ h) (by decide), ?_⟩
    rw [ite_eq_left hP, ite_eq_right (by rw [hk]; decide)]
    linarith
  · have hu1 : 0 ≤ -Real.log (w u) := neg_nonneg.2 (Real.log_nonpos (apply_nonneg w u) hu1)
    by_cases aux_sym_1930 : ∑ l, |Real.log (w (x l))| = 0
    · obtain ⟨κ, hL, hr, hk, hc, hp⟩ := eq_zero_of_number_field_place_lem_3 w hx u W D aux_sym_1930
      refine ⟨κ, hL, hr, fun _ _ => hk, hc, fun h => absurd (hk ▸ h) (by decide), ?_⟩
      rw [hp, ite_eq_right (by rw [hk]; decide), ite_eq_right hP]
      simp only [Nat.cast_zero, zero_mul]
      linarith
    · rcases hout hP with h | ⟨hwu, hn⟩
      · exact absurd h aux_sym_1930
      obtain ⟨κ, hL, hr, -, hc, h1, hp⟩ := log_sum_ne_zero_of_number_field_lem w hx hu D hwu aux_sym_1930 hn
      refine ⟨κ, hL, hr, fun _ h => absurd h aux_sym_1930, hc, h1, ?_⟩
      rw [ite_eq_right hP]
      linarith

theorem ideal_log_eq_of_number_field_lem_3 [NumberField F] (w : FinitePlace F) {z : F} (hz : z ≠ 0) :
    |Real.log (w z)| = (order w z).natAbs * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
  rw [← abs_neg, AuxNs2907.ideal_log_eq_of_place_lem w hz, abs_mul,
    abs_of_pos (Real.log_pos (AuxNs2907.ideal_lt_lem w)), Nat.cast_natAbs, Int.cast_abs]

theorem ideal_log_eq_zero_of_number_field_lem [NumberField F] {ι : Type} [Fintype ι] (w : FinitePlace F)
    {x : ι → F}
    (hx : ∀ l, x l ≠ 0) : ∑ l, |Real.log (w (x l))| = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ∑ l, |Real.log (w (x l))| := by
  have hL := Real.log_pos (AuxNs2907.ideal_lt_lem w)
  have hsum : ∑ l, |Real.log (w (x l))| =
      (∑ l, (order w (x l)).natAbs : ℕ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    rw [Finset.sum_congr rfl fun l _ => ideal_log_eq_of_number_field_lem_3 w (hx l), ← Finset.sum_mul]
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

theorem place_log_of_number_field_lem_5 [NumberField F] {ι : Type} [Fintype ι] {x : ι → F}
    (hx : ∀ l, x l ≠ 0) :
    (Function.support fun w : FinitePlace F => ∑ l, |Real.log (w (x l))|).Finite := by
  refine (Set.finite_iUnion fun l => FinitePlace.hasFiniteMulSupport (hx l)).subset fun w hw => ?_
  by_contra h
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at h
  exact hw (by simp [h])

theorem place_log_eq_of_number_field_lem_2 [NumberField F] {ι : Type} [Fintype ι] {x : ι → F} (hx : ∀ l, x l ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * ∑ l, |Real.log (w (x l))| +
      ∑ᶠ w : FinitePlace F, ∑ l, |Real.log (w (x l))| = 2 * ∑ l, Height.logHeight₁ (x l) := by
  have aux_sym_6822 : ∀ l ∈ (Finset.univ : Finset ι),
      Function.HasFiniteSupport fun w : FinitePlace F => |Real.log (w (x l))| := by
    intro l _
    refine (FinitePlace.hasFiniteMulSupport (hx l)).subset fun w hw => ?_
    intro h
    apply hw
    simp only at h ⊢
    rw [h, Real.log_one, abs_zero]
  rw [finsum_sum_comm _ _ aux_sym_6822]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => place_log_of_number_field_lem_10 (hx l)

theorem aux_le_lem_6563 (F : Type) [Field F] [NumberField F] : 1 ≤ aux_sym_7889 F := by
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg aux_sym_1538
  have h2 : 0 ≤ numberFieldFinrankLogDef_102 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold aux_sym_7889
  nlinarith

theorem aux_le_lem_1559 {K W : ℕ} {E J : ℝ} (hE : 1 ≤ E)
    (aux_sym_5952 : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * E ≤ J) :
    (100 : ℝ) * (K + 1) * (W + 1) ^ 2 ≤ J ∧ 100 * E ≤ J := by
  have h1 : (100 : ℝ) ≤ ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) := by
    have : 1 ≤ (K + 1) * (W + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast (by nlinarith : 100 ≤ 100 * (K + 1) * (W + 1) ^ 2)
  have h0 : (0 : ℝ) ≤ ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · have := mul_le_mul_of_nonneg_left hE h0
    push_cast at this aux_sym_5952 ⊢
    linarith
  · nlinarith

theorem aux_le_lem_4290 {h B d E K J : ℝ} {c : ℝ} (hd : 0 < d) (hB : B ≤ 3 * (2 * (d * (K * J))))
    (hh : h ≤ B / d + c * E) (h_step_34580 : c * E ≤ J) : h ≤ (6 * K + 1) * J := by
  have h1 : B / d ≤ 6 * (K * J) := by
    rw [div_le_iff₀ hd]
    linarith
  nlinarith

theorem aux_le_lem_4615 {d K W J h_step_21321 h_step_29794 aux_sym_9484 aux_sym_5171 X Y : ℝ} (aux_sym_6653 : 0 ≤ d) (hK0 : 0 ≤ K) (h_step_30850 : 0 ≤ W)
    (aux_sym_5952 : 100 * (K + 1) * (W + 1) ^ 2 ≤ J) (hI0 : 0 ≤ h_step_21321) (h_step_25190 : h_step_21321 + h_step_29794 ≤ 2 * (d * (K * J)))
    (hA : aux_sym_9484 ≤ (K + 1) * h_step_21321 + 3 * (K + 1) * W * d)
    (hB : aux_sym_5171 ≤ X + (K + 1) * W * Y + 2 * h_step_29794 + W * (d * (3 * W)))
    (hY : W * Y ≤ 2 * h_step_29794) : aux_sym_9484 + aux_sym_5171 ≤ X + d * (10 * (K + 1) ^ 2 * J) := by
  have h_step_35628 : 0 ≤ J := le_trans (by positivity) aux_sym_5952
  have h_step_27415 := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ K + 1)
  have ha : (K + 1) * h_step_21321 + (2 * K + 4) * h_step_29794 ≤ (2 * K + 4) * (h_step_21321 + h_step_29794) := by nlinarith
  have hb : (2 * K + 4) * (h_step_21321 + h_step_29794) ≤ (2 * K + 4) * (2 * (d * (K * J))) :=
    mul_le_mul_of_nonneg_left h_step_25190 (by positivity)
  have hc : d * (3 * (K + 1) * W + 3 * W ^ 2) ≤ d * J :=
      mul_le_mul_of_nonneg_left (by nlinarith) aux_sym_6653
  have h_step_12493 := mul_nonneg (mul_nonneg aux_sym_6653 h_step_35628) (by positivity : (0 : ℝ) ≤ 6 * K ^ 2 + 12 * K + 9)
  nlinarith

end AuxNs5062

open AuxNs5062 in
theorem aux_lem_1803 : AuxNs5062 := by
  intro h_step_18257 h_step_18817 F ι _ _ _ _ K D W x J hK h_step_5674 hW hx aux_sym_5952 h_step_43670
  classical
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfE := aux_le_lem_6563 F
  have hK' : (card ι : ℝ) ≤ K := by exact_mod_cast hK
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  obtain ⟨hJ1, h_step_51507⟩ := aux_le_lem_1559 hfE aux_sym_5952
  have h_step_35628 : 0 ≤ J := le_trans (by positivity) hJ1
  have aux_sym_5417 : ∑ l, Height.logHeight₁ (x l) ≤ finrank ℚ F * (K * J) := by
    have h : ∑ l, ht (x l) = (∑ l, Height.logHeight₁ (x l)) / finrank ℚ F := by
      rw [Finset.sum_div]; rfl
    rw [h, div_le_iff₀ (by positivity)] at h_step_43670
    linarith
  have h_step_25190 := place_log_eq_of_number_field_lem_2 hx (F := F)
  set h_step_21321 := ∑ w : InfinitePlace F, (w.mult : ℝ) * ∑ l, |Real.log (w (x l))| with h_step_4723
  set h_step_29794 := ∑ᶠ w : FinitePlace F, ∑ l, |Real.log (w (x l))| with h_step_23236
  have h_step_12952 : 0 ≤ h_step_21321 := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h_step_34951 : 0 ≤ h_step_29794 := finsum_nonneg fun w => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsupp := place_log_of_number_field_lem_5 hx (F := F)
  obtain ⟨t, h_step_9845, aux_sym_1270⟩ := h_step_18817 F (fun w => (∑ l, |Real.log (w (x l))|) / W) fun w =>
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
  obtain ⟨m, S', hm0, h_step_5121, hS, hnS, h_step_53826⟩ :=
      h_step_18257 F (fun w => ∑ l, |Real.log (w (x l))|) W hW hsupp
    fun w => ideal_log_eq_zero_of_number_field_lem w hx
  have aux_sym_9449 : t ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h := (aux_sym_1270 w).1
    simp only [map_zero, Real.log_zero, neg_zero] at h
    have : 0 ≤ (∑ l, |Real.log (w (x l))|) / W :=
        div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
    linarith
  have aux_sym_1617 : (m : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hm0
  have hm1 : ∀ w : FinitePlace F, w (m : F) ≤ 1 := fun w => by
    have h := FinitePlace.norm_le_one F w.maximalIdeal m
    rwa [FinitePlace.norm_embedding_eq] at h
  have hinf : ∀ w : InfinitePlace F, ∃ κ : AuxNs38 ι, κ.auxDef_3529 W ∧ κ.real = true ∧ κ.kind = 2 ∧
      (∀ l, w (x l * t ^ (-κ.e l)) ≤ 1 ∧ w (t ^ (κ.e l + 1) / x l) ≤ 1) ∧
      (κ.aux_sym_308 D W : ℝ) * -Real.log (w t) ≤
          (card ι + 1) * ∑ l, |Real.log (w (x l))| + 3 * (card ι + 1) * W :=
    fun w => log_card_le_of_number_field_lem w hx aux_sym_9449 hW D (aux_sym_1270 w).1 (aux_sym_1270 w).2
  choose aux_sym_6518 h_step_30784 using hinf
  have hfin := fun w : FinitePlace F => log_card_eq_zero_of_number_field_lem w hx aux_sym_1617 (hm1 w) D (w ∈ S')
      (hS w) (hnS w)
  choose κ₁ hκ₁ using hfin
  set S := S' ∪ hsupp.toFinset with h_step_38171
  refine ⟨fun b => if b then t else (m : F), aux_sym_6518, κ₁, S, ?_, ?_, ?_, ?_⟩
  · intro a
    cases a
    · refine ⟨aux_sym_1617, ?_⟩
      change ht (m : F) ≤ _
      have h_step_19970 : aux_sym_5167.aux_sym_349.aux_sym_2211 m ≤ 3 * h_step_29794 / finrank ℚ F + 2 * aux_sym_7889 F := h_step_5121
      exact aux_le_lem_4290 (d := (finrank ℚ F : ℝ)) (B := 3 * h_step_29794) (c := 2) (E := aux_sym_7889 F)
          (by positivity)
        (by linarith) ((aux_sym_5167.V.aux_sym_309.aux_le_lem_7866 m).trans h_step_19970) (by linarith)
    · refine ⟨aux_sym_9449, ?_⟩
      change ht t ≤ _
      have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((∑ l, |Real.log (w (x l))|) / W) =
          h_step_21321 / W := by
        rw [h_step_4723, Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => by ring
      have h2 : h_step_21321 / W ≤ h_step_21321 := div_le_self h_step_12952 (by exact_mod_cast hW)
      have h4 : h_step_21321 / W / finrank ℚ F ≤ h_step_21321 / finrank ℚ F :=
          div_le_div_of_nonneg_right h2 (by positivity)
      have h_step_29857 : ht t ≤ h_step_21321 / W / finrank ℚ F + 4 * aux_sym_7889 F := by rw [← h1]; exact h_step_9845
      exact aux_le_lem_4290 (d := (finrank ℚ F : ℝ)) (B := h_step_21321) (c := 4) (E := aux_sym_7889 F)
          (by positivity)
        (by linarith) (h_step_29857.trans (by linarith)) (by linarith)
  · intro w
    obtain ⟨hL, hr, hk, hc, -⟩ := h_step_30784 w
    refine ⟨hL, hr, hk, ?_, hc⟩
    change w t ≤ 1
    have h := (aux_sym_1270 w).1
    have h0 : 0 ≤ (∑ l, |Real.log (w (x l))|) / W :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW'.le
    by_contra hc'
    push Not at hc'
    have := Real.log_pos hc'
    linarith
  · intro w
    obtain ⟨hL, hr, h0, hc, h1, -⟩ := hκ₁ w
    refine ⟨hL, hr, fun hw => h0 (fun h => hw (Finset.mem_union_left _ h))
      (Classical.byContradiction fun aux_sym_8036 =>
          hw (Finset.mem_union_right _ (hsupp.mem_toFinset.2 aux_sym_8036))),
      hm1 w, hc, h1⟩
  · have aux_sym_6653 : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg   K
    have hI : ∀ w : InfinitePlace F, (w.mult : ℝ) * ((aux_sym_6518 w).aux_sym_308 D W : ℝ) * -Real.log (w t) ≤
        (w.mult : ℝ) * ((K + 1) * ∑ l, |Real.log (w (x l))| + 3 * (K + 1) * W) := by
      intro w
      obtain ⟨-, -, -, -, hp⟩ := h_step_30784 w
      have hs0 : 0 ≤ ∑ l, |Real.log (w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (hp.trans ?_) (Nat.cast_nonneg _)
      have : (card ι : ℝ) + 1 ≤ K + 1 := by linarith
      nlinarith
    have h_step_49266 : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((aux_sym_6518 w).aux_sym_308 D W : ℝ) * -Real.log (w t) ≤
        (K + 1) * h_step_21321 + 3 * (K + 1) * W * finrank ℚ F := by
      refine (Finset.sum_le_sum fun w _ => hI w).trans (le_of_eq ?_)
      have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      rw [h_step_4723, Finset.mul_sum, ← hm, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have hF : ∀ w ∈ S, ((κ₁ w).aux_sym_308 D W : ℝ) * -Real.log (w (m : F)) ≤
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
    have aux_sym_7858 : ∑ w ∈ S, ∑ l, |Real.log (w (x l))| = h_step_29794 :=
      (finsum_eq_sum_of_support_subset _ fun w hw =>
        Finset.mem_coe.2 (Finset.mem_union_right _ (hsupp.mem_toFinset.2 hw))).symm
    have aux_sym_755 : ∑ w ∈ S, -Real.log (w (primorial W : F)) ≤ finrank ℚ F * (3 * W) := by
      refine (AuxNs2907.finrank_log_le_of_place_lem_5 S (primorial_ne_zero W)).trans
          (mul_le_mul_of_nonneg_left ?_ aux_sym_6653)
      have h4 : ((primorial W : ℕ) : ℝ) ≤ (4 : ℝ) ^ W := by exact_mod_cast primorial_le_four_pow W
      have hp0 : (0 : ℝ) < (primorial W : ℕ) := by exact_mod_cast primorial_pos W
      have h5 := Real.log_le_log hp0 h4
      rw [Real.log_pow] at h5
      have aux_sym_10106 : Real.log 4 ≤ 3 := by linarith
                                                  [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc Real.log (primorial W : ℕ) ≤ W * Real.log 4 := h5
        _ ≤ W * 3 := mul_le_mul_of_nonneg_left aux_sym_10106 hW'.le
        _ = 3 * W := by ring
    have h_step_40372 : ∑ w ∈ S, ((κ₁ w).aux_sym_308 D W : ℝ) * -Real.log (w (m : F)) ≤
        (D + 1) * ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (m : F)) +
          (K + 1) * W * ∑ w ∈ S', -Real.log (w (m : F)) + 2 * h_step_29794 + W *
              (finrank ℚ F * (3 * W)) := by
      refine (Finset.sum_le_sum hF).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, e1, e2, aux_sym_7858]
      have := mul_le_mul_of_nonneg_left aux_sym_755 hW'.le
      linarith
    have h_step_21958 : ∑ w ∈ S', -Real.log (w (m : F)) ≤ 2 * h_step_29794 / W := h_step_53826
    have hWY : W * ∑ w ∈ S', -Real.log (w (m : F)) ≤ 2 * h_step_29794 := by
      rw [le_div_iff₀ hW'] at h_step_21958
      linarith
    have key : -(∑ w : InfinitePlace F, (w.mult : ℝ) * ((aux_sym_6518 w).aux_sym_308 D W : ℝ) * Real.log (w t) +
        ∑ w ∈ S, ((κ₁ w).aux_sym_308 D W : ℝ) * Real.log (w (m : F))) ≤
        ((D : ℝ) + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (m : F))) +
          (finrank ℚ F : ℝ) * (10 * ((K : ℝ) + 1) ^ 2 * J) := by
      have eL : -(∑ w : InfinitePlace F, (w.mult : ℝ) * ((aux_sym_6518 w).aux_sym_308 D W : ℝ) * Real.log (w t) +
          ∑ w ∈ S, ((κ₁ w).aux_sym_308 D W : ℝ) * Real.log (w (m : F))) =
          ∑ w : InfinitePlace F, (w.mult : ℝ) * ((aux_sym_6518 w).aux_sym_308 D W : ℝ) * -Real.log (w t) +
            ∑ w ∈ S, ((κ₁ w).aux_sym_308 D W : ℝ) * -Real.log (w (m : F)) := by
        simp only [mul_neg, Finset.sum_neg_distrib]
        ring
      rw [eL, ← Finset.sum_neg_distrib]
      exact aux_le_lem_4615 aux_sym_6653 hK0 hW'.le hJ1 h_step_12952 (by linarith) h_step_49266 h_step_40372 hWY
    exact key

end aux_sym_5167.AuxNs1036
