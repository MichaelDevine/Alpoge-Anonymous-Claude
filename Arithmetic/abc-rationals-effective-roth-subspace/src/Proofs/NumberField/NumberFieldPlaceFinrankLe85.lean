import Proofs.WittVector.WittNumberFieldPlace18
import Proofs.NumberField.NumberFieldPlaceFinrankLe82
import Proofs.NumberField.NumberFieldPlaceFinrankLe73
import Proofs.NumberField.NumberFieldPlaceFinrankNeZero7

noncomputable section

namespace aux_sym_4781.aux_sym_5681.aux_sym_309

open NumberField Module _root_.aux_sym_4157

theorem aux_le_lem_8631 (n : ℤ) : 0 ≤ aux_sym_5167.aux_sym_17 n := Real.log_nonneg (le_max_left _ _)

theorem exp_le_lem_201 (n : ℤ) : |(n : ℝ)| ≤ Real.exp (aux_sym_5167.aux_sym_17 n) := by
  rw [aux_sym_5167.aux_sym_17, Real.exp_log (by positivity)]
  exact le_max_right _ _

theorem aux_le_lem_1073 {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : aux_sym_5167.aux_sym_17 m ≤ aux_sym_5167.aux_sym_17 n :=
  Real.log_le_log (by positivity) (max_le_max le_rfl h)

theorem log_le_lem_758 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : aux_sym_5167.aux_sym_17 n ≤ Real.log B :=
  Real.log_le_log (by positivity) (max_le hB h)

theorem le_of_exp_lem_43 {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) :
    aux_sym_5167.aux_sym_17 n ≤ E := by
  simpa using log_le_lem_758 (Real.one_le_exp hE) h

theorem aux_le_lem_3195 (m n : ℤ) : aux_sym_5167.aux_sym_17 (m * n) ≤ aux_sym_5167.aux_sym_17 m + aux_sym_5167.aux_sym_17 n := by
  have hm : (1 : ℝ) ≤ max 1 |(m : ℝ)| := le_max_left _ _
  have hn : (1 : ℝ) ≤ max 1 |(n : ℝ)| := le_max_left _ _
  rw [aux_sym_5167.aux_sym_17, aux_sym_5167.aux_sym_17, aux_sym_5167.aux_sym_17, ← Real.log_mul (by positivity) (by positivity), Int.cast_mul,
    abs_mul]
  refine Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le hm hn) ?_)
  gcongr <;> exact le_max_right _ _

theorem log_eq_lem_24 {w : ℕ} (hw : 1 ≤ w) : aux_sym_5167.aux_sym_17 (w : ℤ) = Real.log w := by
  rw [aux_sym_5167.aux_sym_17, Int.cast_natCast, Nat.abs_cast, max_eq_right (by exact_mod_cast hw)]

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_4573 : 1 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
  le_add_of_nonneg_right <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem aux_le_lem_8466 (x : 𝓞 F) : 0 ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 x := Real.log_nonneg (le_max_left _ _)

theorem aux_eq_zero_lem_513 : aux_sym_5167.aux_sym_349.aux_sym_2211 (0 : 𝓞 F) = 0 := by
  simpa [aux_sym_5167.aux_sym_17] using aux_sym_4781.AuxNs3872.aux_sym_3995 (F := F) 0

private theorem exp_le_of_place_lem_8 (x : 𝓞 F) (w : InfinitePlace F) :
    w (x : F) ≤ Real.exp (aux_sym_5167.aux_sym_349.aux_sym_2211 x) := by
  rw [aux_sym_5167.aux_sym_349.aux_sym_2211, Real.exp_log (by positivity), ← w.norm_embedding_eq]
  exact (norm_embedding_le_house _ _).trans (le_max_right _ _)

theorem aux_le_lem_7866 (x : 𝓞 F) : ht (x : F) ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 x := by
  have h := aux_sym_4781.AuxNs3872.place_finrank_of_number_field_lem_3 F x 1 one_ne_zero
  have h_step_26873 : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  simp only [h_step_26873, Ideal.absNorm_top, Nat.cast_one, Real.log_one, add_zero,
    aux_sym_4781.AuxNs3872.aux_sym_4393, map_one, Int.cast_one, abs_one, zero_add, div_one] at h
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_2211 x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact max_le (Real.one_le_exp (aux_le_lem_8466 x)) (exp_le_of_place_lem_8 x w)
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← h] at hle
  exact le_of_mul_le_mul_left hle (by exact_mod_cast Module.finrank_pos)

private theorem norm_eq_lem_63 {x : 𝓞 F} (hx : x ≠ 0) :
    aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) = aux_sym_4781.AuxNs3872.aux_sym_4393 x :=
  aux_sym_4781.AuxNs3872.log_eq_lem_35 _ (Algebra.norm_ne_zero_iff.mpr hx)

theorem finrank_norm_le_lem (x : 𝓞 F) : aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_2211 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_5167.aux_sym_17, aux_eq_zero_lem_513]
  · exact norm_eq_lem_63 hx ▸ (aux_sym_4781.AuxNs3872.finrank_le_lem_39 x hx).2

theorem place_norm_eq_lem_7 (x : 𝓞 F) (hx : x ≠ 0) :
    aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
  rw [norm_eq_lem_63 hx, aux_sym_4781.AuxNs3872.place_log_eq_lem_3 x hx]

theorem place_exp_iff_lem (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ⟨fun h w => (exp_le_of_place_lem_8 x w).trans (Real.exp_le_exp.2 h),
    aux_sym_4781.AuxNs3872.le_of_place_exp_lem_3 x hL⟩

theorem aux_le_lem_1212 (n : ℤ) (x : 𝓞 F) : aux_sym_5167.aux_sym_349.aux_sym_2211 (n • x) ≤ aux_sym_5167.aux_sym_17 n + aux_sym_5167.aux_sym_349.aux_sym_2211 x := by
  rw [zsmul_eq_mul, ← aux_sym_4781.AuxNs3872.aux_sym_3995 (F := F)]
  exact aux_sym_4781.AuxNs3872.aux_le_lem_1580 _ _

theorem aux_le_lem_6202 {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) :
    aux_sym_5167.aux_sym_349.aux_sym_2211 x ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 ((w : 𝓞 F) * x) := by
  rw [aux_sym_5167.aux_sym_349.aux_sym_2211, aux_sym_5167.aux_sym_349.aux_sym_2211]
  push_cast
  rw [house_nat_mul]
  gcongr
  exact le_mul_of_one_le_left (house_nonneg _) (by exact_mod_cast hw)

theorem card_sum_le_lem_12 {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, aux_sym_5167.aux_sym_349.aux_sym_2211 (g i) ≤ B) : aux_sym_5167.aux_sym_349.aux_sym_2211 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_513, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hga := h a (Finset.mem_insert_self a s)
    have hmax : max (aux_sym_5167.aux_sym_349.aux_sym_2211 (g a)) (aux_sym_5167.aux_sym_349.aux_sym_2211 (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (hga.trans (le_add_of_nonneg_right s.card.cast_nonneg)) hs
    linarith [aux_sym_4781.AuxNs3872.aux_le_lem_6634 (g a) (∑ i ∈ s, g i)]

theorem place_exp_ne_zero_of_ideal_lem (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (t : InfinitePlace F → ℝ)
    (ht : ∀ w, 0 < t w) (hN : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (aux_sym_5167.aux_sym_349.aux_sym_7133 F) * t w :=
  aux_sym_4781.AuxNs3872.place_exp_ne_zero_of_number_field_lem I hI t ht hN

def numberFieldPlaceDef_4 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  1 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧ ∀ x y : 𝓞 F,
  aux_sym_5167.aux_sym_349.aux_sym_2211 (x * y) ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 x + aux_sym_5167.aux_sym_349.aux_sym_2211 y ∧
  aux_sym_5167.aux_sym_349.aux_sym_2211 (x + y) ≤ max (aux_sym_5167.aux_sym_349.aux_sym_2211 x) (aux_sym_5167.aux_sym_349.aux_sym_2211 y) + 1 ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 (-x) = aux_sym_5167.aux_sym_349.aux_sym_2211 x ∧
  0 ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 x ∧
  (y ≠ 0 → aux_sym_5167.aux_sym_349.aux_sym_2211 x ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 (x * y) + ((finrank ℚ F : ℝ) - 1) * aux_sym_5167.aux_sym_349.aux_sym_2211 y) ∧
  ht (x : F) ≤ aux_sym_5167.aux_sym_349.aux_sym_2211 x ∧ aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) ≤ finrank ℚ F * aux_sym_5167.aux_sym_349.aux_sym_2211 x ∧
  (x ≠ 0 → aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (aux_sym_5167.aux_sym_349.aux_sym_2211 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧
  ∀ n : ℤ, aux_sym_5167.aux_sym_349.aux_sym_2211 (n : 𝓞 F) = aux_sym_5167.aux_sym_17 n

theorem aux_lem_23513 : numberFieldPlaceDef_4 := fun _ _ _ =>
  ⟨aux_le_lem_4573, fun x y => ⟨aux_sym_4781.AuxNs3872.aux_le_lem_1580 x y, aux_sym_4781.AuxNs3872.aux_le_lem_6634 x y,
    aux_sym_4781.AuxNs3872.aux_eq_lem_4033 x, aux_le_lem_8466 x, aux_sym_4781.AuxNs3872.finrank_le_lem_19 x y, aux_le_lem_7866 x,
    finrank_norm_le_lem x, place_norm_eq_lem_7 x, fun _ hL => place_exp_iff_lem x hL, aux_sym_4781.AuxNs3872.aux_sym_3995⟩⟩

end aux_sym_4781.aux_sym_5681.aux_sym_309
