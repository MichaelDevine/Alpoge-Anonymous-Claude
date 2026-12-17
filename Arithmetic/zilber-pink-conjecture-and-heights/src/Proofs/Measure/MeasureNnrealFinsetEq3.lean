module
public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Submodule.SubmoduleLinearMapTendstoIff2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs3471
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {z z' : M.F} {R : ℕ}

theorem aux_eq_lem_7361 (hz : AuxNs2652 z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_unique (by rw [← hz.2.1]; exact z.anti (by exact_mod_cast hm))

theorem aux_eq_lem_9820 (hz : AuxNs2652 z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  eq_bot_iff.2 (by rw [← hz.2.2]; exact z.anti (by exact_mod_cast Int.add_one_le_iff.2 hm))

theorem i_sup_eq_lem_57 (hz : AuxNs2652 z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    exact z.anti (Int.cast_le.2 (Int.le_ceil_iff.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])))
  · exact Set.mem_Ioi.2 (by push_cast; linarith [Int.ceil_lt_add_one a])

theorem aux_lem_4677 (hz : AuxNs2652 z R) (m : ℤ) : z.aux_decl_3 {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have hs : z.step (m - 1 / 2) = z.step m := by
    rw [hz.1]; congr 2; exact Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, hs⟩
  have h0 : z.aux_decl_3.real (Set.Ico ((m : ℝ) - 1 / 2) m) = 0 := by
    rw [← Set.Ici_sdiff_Ici, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      aux_sym_6440.aux_eq_lem_3850, aux_sym_6440.aux_eq_lem_3850, hs, sub_self]
  rw [measureReal_eq_zero_iff] at h0
  exact measure_mono_null (Set.singleton_subset_iff.2
    (show (m : ℝ) - 1 / 2 ∈ Set.Ico ((m : ℝ) - 1 / 2) m from ⟨le_rfl, by linarith⟩)) h0

private theorem aux_eq_lem_14992 {x y c : M.Sub Unit} (hxy : x ≤ y) (hx : IsCompl x c) (hy : IsCompl y c) : x = y := by
  have v := AuxStruct315.aux_sym_4634 x c
  have w := AuxStruct315.aux_sym_4634 y c
  rw [hx.sup_eq_top, hx.inf_eq_bot] at v
  rw [hy.sup_eq_top, hy.inf_eq_bot] at w
  exact hxy.eq_of_not_lt fun hlt => (AuxStruct315.strict hlt).ne (by linarith)

variable (h : aux_sym_6440.aux_sym_9799 z z') (hz : AuxNs2652 z R)
include h hz

theorem aux_lem_12063 (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) := by
  rw [← i_sup_eq_lem_57 hz a]; exact h.symm.i_sup_mem_lem_5 a

theorem aux_lem_23641 (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := aux_lem_12063 h hz ((1 - m : ℤ) : ℝ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

theorem aux_lem_12248 : AuxNs2652 z' R := by
  refine ⟨fun a => (aux_eq_lem_14992 (z'.anti (Int.le_ceil a))
    (by simpa using aux_lem_12063 h hz (⌈a⌉ : ℤ)) (aux_lem_12063 h hz a)).symm, ?_, ?_⟩
  · simpa [hz.2.2] using (aux_lem_23641 h hz (R + 1)).sup_eq_top
  · simpa [hz.2.1, add_comm] using (aux_lem_23641 h hz (-R)).inf_eq_bot

omit h hz in
structure AuxNs435 (z z' : M.F) (R : ℕ) (e : ℤ → M.toAuxStruct26.subalgebraDef_25) : Prop where
  aux_sym_2786 : aux_sym_6440.aux_sym_9799 z z'
  int : AuxNs2652 z R
  idem : ∀ m, e m * e m = e m
  aux_sym_4418 : ∀ m : ℤ, linearMapDef_4 (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, linearMapDef_4 (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem aux_exists_lem_226 : ∃ e, AuxNs435 z z' R e := by
  choose e he using fun m : ℤ => AuxStruct26.aux_eq_lem_443 (aux_lem_23641 h hz m)
  exact ⟨e, h, hz, fun m => (he m).1, fun m => (he m).2.1, fun m => (he m).2.2⟩

omit h hz
def aux_decl_164 (e : ℤ → M.toAuxStruct26.subalgebraDef_25) (m : ℤ) : M.toAuxStruct26.subalgebraDef_25 := e m - e (m + 1)

private theorem finset_sum_eq_lem_140 (e : ℤ → M.toAuxStruct26.subalgebraDef_25) (a : ℤ) :
    ∀ n : ℕ, ∑ m ∈ Finset.Icc a (a + n), aux_decl_164 e m = e a - e (a + n + 1)
  | 0 => by simp [aux_decl_164]
  | n + 1 => by
    rw [Nat.cast_succ, ← add_assoc, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.sum_insert (by simp), finset_sum_eq_lem_140 e a n, aux_decl_164]
    abel

namespace AuxNs435
variable {e : ℤ → M.toAuxStruct26.subalgebraDef_25} (c : AuxNs435 z z' R e)
include c

theorem aux_sym_6623 (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem aux_eq_lem_2530 (m : ℤ) : linearMapDef_4 (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem aux_eq_lem_464 {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (AuxStruct26.Sub.aux_iff_lem_1750 (c.idem l)).1 (by rw [c.aux_sym_4418, c.aux_sym_4418]; exact z.anti (Int.cast_le.2 hl))

theorem aux_eq_lem_5360 {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have H := (AuxStruct26.Sub.aux_iff_lem_1750 (f := 1 - e l) (c.aux_sym_6623 m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  calc _ = (1 - e m) * (1 - e l) - (1 - e m - e l) := by noncomm_ring
    _ = e m := by rw [H]; abel

theorem aux_eq_zero_lem_13 {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  AuxStruct26.Sub.aux_iff_lem_1954.1 (by rw [c.aux_sym_4418]; exact aux_eq_lem_9820 c.int hm)

theorem aux_eq_lem_43 {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (AuxStruct26.Sub.aux_iff_lem_1954.1
    (by rw [c.ker]; exact aux_eq_lem_9820 (aux_lem_12248 c.aux_sym_2786 c.int) (by omega)))).symm

theorem aux_eq_lem_3079 {l m : ℤ} (hl : l ≤ m) : e l * aux_decl_164 e m = aux_decl_164 e m := by
  rw [aux_decl_164, mul_sub, c.aux_eq_lem_464 hl, c.aux_eq_lem_464 (by omega : l ≤ m + 1)]

theorem aux_eq_zero_lem_2156 {l m : ℤ} (hl : m < l) : e l * aux_decl_164 e m = 0 := by
  rw [aux_decl_164, mul_sub, c.aux_eq_lem_5360 hl.le, c.aux_eq_lem_5360 (by omega : m + 1 ≤ l), sub_self]

theorem aux_eq_lem_14441 {l m : ℤ} (hl : l ≤ m) : aux_decl_164 e m * e l = aux_decl_164 e m := by
  rw [aux_decl_164, sub_mul, c.aux_eq_lem_5360 hl, c.aux_eq_lem_5360 (by omega : l ≤ m + 1)]

theorem aux_eq_zero_lem_1368 {l m : ℤ} (hl : m < l) : aux_decl_164 e m * e l = 0 := by
  rw [aux_decl_164, sub_mul, c.aux_eq_lem_464 hl.le, c.aux_eq_lem_464 (by omega : m + 1 ≤ l), sub_self]

theorem aux_eq_lem_8188 (m : ℤ) : aux_decl_164 e m * aux_decl_164 e m = aux_decl_164 e m := by
  nth_rw 1 [aux_decl_164]
  rw [sub_mul, c.aux_eq_lem_3079 le_rfl, c.aux_eq_zero_lem_2156 (lt_add_one m), sub_zero]

theorem aux_eq_zero_lem_2139 {l m : ℤ} (hl : l ≠ m) : aux_decl_164 e l * aux_decl_164 e m = 0 := by
  rw [aux_decl_164, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.aux_eq_lem_3079 hl.le, c.aux_eq_lem_3079 (by omega), sub_self]
  · rw [c.aux_eq_zero_lem_2156 hl, c.aux_eq_zero_lem_2156 (by omega), sub_zero]

theorem sum_eq_lem_422 : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, aux_decl_164 e m = 1 := by
  have := finset_sum_eq_lem_140 e (-R) (2 * R)
  rw [show -(R : ℤ) + ((2 * R : ℕ) : ℤ) = R by push_cast; ring] at this
  rw [this, c.aux_eq_lem_43 le_rfl, c.aux_eq_zero_lem_13 (by omega), sub_zero]

theorem aux_eq_lem_9402 (m : ℤ) : linearMapDef_4 (aux_decl_164 e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have h1 : aux_decl_164 e m = e m * (1 - e (m + 1)) := by
    rw [aux_decl_164, mul_sub, mul_one, c.aux_eq_lem_464 (by omega)]
  rw [← c.aux_sym_4418 m, ← c.aux_eq_lem_2530 m, AuxStruct26.Sub.aux_eq_lem_2237 (c.idem m) (c.aux_sym_6623 (m + 1)) ?_, ← h1]
  rw [mul_sub, sub_mul, mul_one, one_mul, c.aux_eq_lem_464 (by omega : m ≤ m + 1), c.aux_eq_lem_5360 (by omega : m ≤ m + 1)]

theorem i_sup_le_lem_28 {f : M.toAuxStruct26.subalgebraDef_25} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → aux_decl_164 e i * f = 0) :
    linearMapDef_4 f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (linearMapDef_4 (aux_decl_164 e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.sum_eq_lem_422, Finset.sum_mul]
  refine AuxStruct26.Sub.sum_le_of_finset_lem_125 fun i _ => ?_
  by_cases hp : p i
  · exact le_iSup₂_of_le i hp (AuxStruct26.Sub.aux_le_lem_6203 _ _)
  · rw [hf i hp, AuxStruct26.Sub.aux_sym_7480]; exact bot_le

theorem i_sup_eq_lem_62 (m : ℤ) : z.step m = ⨆ i ≥ m, (linearMapDef_4 (aux_decl_164 e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.aux_sym_4418 m]; exact c.i_sup_le_lem_28 fun i hi => c.aux_eq_zero_lem_1368 (not_le.1 hi)
  · rw [c.aux_eq_lem_9402]; exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem i_sup_le_lem_12 (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (linearMapDef_4 (aux_decl_164 e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.aux_eq_lem_2530 m]
    exact c.i_sup_le_lem_28 fun i hi => by rw [mul_sub, mul_one, c.aux_eq_lem_14441 (by omega), sub_self]
  · rw [c.aux_eq_lem_9402]; exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem aux_iff_lem_716 (S : M.Sub Unit) : aux_sym_6440.AuxNs6352 z z' S ↔ ∀ m, S.linearMapDef_4 (e m) ≤ S := by
  have h' := aux_lem_12248 c.aux_sym_2786 c.int
  have key : ∀ m : ℤ, S.linearMapDef_4 (e m) ≤ S ↔ S = S ⊓ z.step m ⊔ S ⊓ z'.step (1 - m : ℤ) := fun m => by
    rw [AuxStruct26.aux_iff_lem_872 (c.idem m), c.aux_sym_4418, c.ker]
  simp only [key, c.aux_sym_2786.aux_iff_lem_110]
  refine ⟨fun H m => ?_, fun H a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · obtain ⟨h0, hs⟩ := aux_lem_4677 c.int m
    have := H _ h0
    rwa [hs, h'.1, show ⌈-((m : ℝ) - 1 / 2)⌉ = 1 - m from
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩] at this
  · have := (H (1 - ⌈-a⌉)).le
    rw [sub_sub_cancel, ← h'.1] at this
    exact this.trans (sup_le_sup_right (inf_le_inf_left _
      (z.anti (by push_cast; linarith [Int.ceil_lt_add_one (-a)]))) _)

theorem aux_iff_lem_110 (S : M.Sub Unit) : aux_sym_6440.AuxNs6352 z z' S ↔ ∀ m, S.linearMapDef_4 (aux_decl_164 e m) ≤ S := by
  rw [c.aux_iff_lem_716]
  refine ⟨fun H m => (AuxStruct26.Sub.aux_le_lem_7720 (e m) (e (m + 1)) S).trans (sup_le (H m) (H (m + 1))), fun H m => ?_⟩
  rw [← mul_one (e m), ← c.sum_eq_lem_422, Finset.mul_sum]
  refine AuxStruct26.Sub.sum_le_of_finset_lem_125 fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.aux_eq_lem_3079 hi]; exact H i
  · rw [c.aux_eq_zero_lem_2156 hi, AuxStruct26.Sub.aux_sym_7480]; exact bot_le
end AuxNs435

end aux_sym_10033.AuxNs3471
end aux_sym_4249
