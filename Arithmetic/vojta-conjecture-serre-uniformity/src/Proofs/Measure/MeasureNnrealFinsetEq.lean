module

public import Proofs.Measure.MeasurePolyFilter
public import Proofs.LinearMap.LinearMapTendstoEventuallyIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs3471
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {z z' : M.F} {R : ℕ}

theorem aux_eq_lem_7361 (hz : AuxNs2652 z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_le_iff.1 (hz.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem aux_eq_lem_9820 (hz : AuxNs2652 z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans hz.2.2.le)

theorem i_sup_eq_lem_57 (hz : AuxNs2652 z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    refine z.anti (Int.cast_le.2 ?_)
    have : -⌈a⌉ < ⌈b⌉ := Int.lt_ceil.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])
    omega
  · rw [Set.mem_Ioi]
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem aux_lem_4677 (hz : AuxNs2652 z R) (m : ℤ) : z.aux_decl_3 {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have ceil : ⌈(m : ℝ) - 1 / 2⌉ = m := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  have step : z.step (m - 1 / 2) = z.step m := by rw [hz.1, ceil]
  refine ⟨measure_mono_null (t := Set.Ici ((m : ℝ) - 1 / 2) \ Set.Ici m) ?_ ?_, step⟩
  · rintro _ rfl
    exact ⟨le_rfl, by simp⟩
  · rw [← measureReal_eq_zero_iff, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      aux_sym_6440.aux_eq_lem_3850, aux_sym_6440.aux_eq_lem_3850, step, sub_self]

variable (h : aux_sym_6440.aux_sym_9799 z z') (hz : AuxNs2652 z R)
include h hz

theorem aux_lem_12063 (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) :=
  i_sup_eq_lem_57 hz a ▸ h.symm.i_sup_mem_lem_5 a

theorem aux_lem_12248 : AuxNs2652 z' R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h₁ := aux_sym_3844.aux_eq_lem_8074 (aux_lem_12063 h hz a)
    have h₂ := aux_sym_3844.aux_eq_lem_8074 (aux_lem_12063 h hz (⌈a⌉ : ℤ))
    rw [Int.ceil_intCast] at h₂
    exact (AuxStruct315.aux_eq_lem_1841 (z'.anti (Int.le_ceil a)) (by rw [aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150]; linarith)).symm
  · have := aux_lem_12063 h hz (-R : ℤ)
    rw [Int.ceil_intCast, aux_eq_lem_9820 hz (by omega)] at this
    simpa using eq_top_of_isCompl_bot this
  · have := aux_lem_12063 h hz (R + 1 : ℤ)
    rw [Int.ceil_intCast, aux_eq_lem_7361 hz (by omega)] at this
    simpa using eq_bot_of_isCompl_top this

theorem aux_lem_23641 (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := aux_lem_12063 h hz (1 - m : ℤ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

omit h hz in
structure AuxNs435 (z z' : M.F) (R : ℕ) (e : ℤ → M.toAuxStruct26.subalgebraDef_25) : Prop where
  aux_sym_2786 : aux_sym_6440.aux_sym_9799 z z'
  int : AuxNs2652 z R
  idem : ∀ m, e m * e m = e m
  aux_sym_4418 : ∀ m : ℤ, linearMapDef_4 (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, linearMapDef_4 (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem aux_exists_lem_226 : ∃ e, AuxNs435 z z' R e := by
  choose e idem aux_sym_4418 ker using fun m => aux_eq_lem_443 (aux_lem_23641 h hz m)
  exact ⟨e, h, hz, idem, aux_sym_4418, ker⟩

omit h hz
def aux_decl_164 (e : ℤ → M.toAuxStruct26.subalgebraDef_25) (m : ℤ) : M.toAuxStruct26.subalgebraDef_25 := e m - e (m + 1)

namespace AuxNs435
variable {e : ℤ → M.toAuxStruct26.subalgebraDef_25} (c : AuxNs435 z z' R e)
include c

theorem aux_sym_6623 (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem aux_eq_lem_2530 (m : ℤ) : linearMapDef_4 (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem aux_eq_lem_464 {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (aux_iff_lem_1750 (c.idem l)).1 (by rw [c.aux_sym_4418, c.aux_sym_4418]; exact z.anti (Int.cast_le.2 hl))

theorem aux_eq_lem_5360 {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have := (aux_iff_lem_1750 (f := 1 - e l) (c.aux_sym_6623 m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
  exact this.symm

theorem aux_eq_zero_lem_13 {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  aux_iff_lem_1954.1 ((c.aux_sym_4418 m).trans (aux_eq_lem_9820 c.int hm))

theorem aux_eq_lem_43 {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (aux_iff_lem_1954.1 ((c.ker m).trans (aux_eq_lem_9820 (aux_lem_12248 c.aux_sym_2786 c.int) (by omega))))).symm

theorem aux_eq_lem_3079 {l m : ℤ} (hl : l ≤ m) : e l * aux_decl_164 e m = aux_decl_164 e m := by
  rw [aux_decl_164, mul_sub, c.aux_eq_lem_464 hl, c.aux_eq_lem_464 (by omega)]

theorem aux_eq_zero_lem_2156 {l m : ℤ} (hl : m < l) : e l * aux_decl_164 e m = 0 := by
  rw [aux_decl_164, mul_sub, c.aux_eq_lem_5360 hl.le, c.aux_eq_lem_5360 (by omega), sub_self]

theorem aux_eq_lem_14441 {l m : ℤ} (hl : l ≤ m) : aux_decl_164 e m * e l = aux_decl_164 e m := by
  rw [aux_decl_164, sub_mul, c.aux_eq_lem_5360 hl, c.aux_eq_lem_5360 (by omega)]

theorem aux_eq_zero_lem_1368 {l m : ℤ} (hl : m < l) : aux_decl_164 e m * e l = 0 := by
  rw [aux_decl_164, sub_mul, c.aux_eq_lem_464 hl.le, c.aux_eq_lem_464 (by omega), sub_self]

theorem aux_eq_lem_8188 (m : ℤ) : aux_decl_164 e m * aux_decl_164 e m = aux_decl_164 e m := by
  rw [aux_decl_164.eq_1 e m, sub_mul, ← aux_decl_164, c.aux_eq_lem_3079 le_rfl, c.aux_eq_zero_lem_2156 (by omega), sub_zero]

theorem aux_eq_zero_lem_2139 {l m : ℤ} (hl : l ≠ m) : aux_decl_164 e l * aux_decl_164 e m = 0 := by
  rw [aux_decl_164.eq_1 e l, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.aux_eq_lem_3079 hl.le, c.aux_eq_lem_3079 (by omega), sub_self]
  · rw [c.aux_eq_zero_lem_2156 hl, c.aux_eq_zero_lem_2156 (by omega), sub_self]

theorem sum_eq_lem_422 : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, aux_decl_164 e m = 1 := by
  have aux_sym_749 : ∀ n : ℤ, -(R : ℤ) - 1 ≤ n → ∑ m ∈ Finset.Icc (-(R : ℤ)) n, aux_decl_164 e m = 1 - e (n + 1) := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, c.aux_eq_lem_43 (by omega), sub_self]
    | succ n hn ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih, aux_decl_164]
      abel
  rw [aux_sym_749 R (by omega), c.aux_eq_zero_lem_13 (by omega), sub_zero]

theorem aux_eq_lem_9402 (m : ℤ) : linearMapDef_4 (aux_decl_164 e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have aux_sym_7823 : e m * (1 - e (m + 1)) = aux_decl_164 e m := by rw [mul_sub, mul_one, c.aux_eq_lem_464 (by omega), aux_decl_164]
  rw [← c.aux_sym_4418, ← c.aux_eq_lem_2530, aux_eq_lem_2237 (c.idem m) (c.aux_sym_6623 _), aux_sym_7823]
  rw [aux_sym_7823, sub_mul, one_mul, c.aux_eq_lem_5360 (by omega), aux_decl_164]

theorem i_sup_le_lem_28 {f : M.toAuxStruct26.subalgebraDef_25} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → aux_decl_164 e i * f = 0) :
    linearMapDef_4 f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (linearMapDef_4 (aux_decl_164 e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.sum_eq_lem_422, Finset.sum_mul]
  refine sum_le_of_finset_lem_125 fun i _ => ?_
  by_cases hi : p i
  · exact (aux_le_lem_6203 _ _).trans (le_iSup₂_of_le i hi le_rfl)
  · rw [hf i hi, aux_sym_7480]
    exact bot_le

theorem i_sup_eq_lem_62 (m : ℤ) : z.step m = ⨆ i ≥ m, (linearMapDef_4 (aux_decl_164 e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.aux_sym_4418]
    exact c.i_sup_le_lem_28 fun i hi => c.aux_eq_zero_lem_1368 (not_le.1 hi)
  · rw [c.aux_eq_lem_9402]
    exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem i_sup_le_lem_12 (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (linearMapDef_4 (aux_decl_164 e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.aux_eq_lem_2530]
    exact c.i_sup_le_lem_28 fun i hi => by rw [mul_sub, mul_one, c.aux_eq_lem_14441 (by omega), sub_self]
  · rw [c.aux_eq_lem_9402]
    exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem aux_iff_lem_716 (S : M.Sub Unit) : aux_sym_6440.AuxNs6352 z z' S ↔ ∀ m, S.linearMapDef_4 (e m) ≤ S := by
  simp only [c.aux_sym_2786.aux_iff_lem_110, aux_iff_lem_872 (c.idem _), c.aux_sym_4418, c.ker]
  refine ⟨fun hS m => ?_, fun hS a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · have := hS _ (aux_lem_4677 c.int m).1
    have aux_sym_8482 := (aux_lem_4677 (aux_lem_12248 c.aux_sym_2786 c.int) (1 - m)).2
    rwa [(aux_lem_4677 c.int m).2, show -((m : ℝ) - 1 / 2) = (1 - m : ℤ) - 1 / 2 by push_cast; ring, aux_sym_8482] at this
  · refine (hS ⌈a⌉).le.trans (sup_le_sup (c.int.1 a ▸ le_rfl) (inf_le_inf_left S (z'.anti ?_)))
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem aux_iff_lem_110 (S : M.Sub Unit) : aux_sym_6440.AuxNs6352 z z' S ↔ ∀ m, S.linearMapDef_4 (aux_decl_164 e m) ≤ S := by
  rw [c.aux_iff_lem_716]
  refine ⟨fun hS m => (aux_le_lem_7720 _ _ S).trans (sup_le (hS _) (hS _)), fun hS m => ?_⟩
  rw [← mul_one (e m), ← c.sum_eq_lem_422, Finset.mul_sum]
  refine sum_le_of_finset_lem_125 fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.aux_eq_lem_3079 hi]
    exact hS i
  · rw [c.aux_eq_zero_lem_2156 hi, aux_sym_7480]
    exact bot_le
end AuxNs435

end aux_sym_10033.AuxNs3471
end aux_sym_4249
