module

public import Proofs.Topology.TendstoNhdsFilterEq
import Proofs.Convex.ConvexMeasureIntegralLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs227
open aux_sym_223
variable {T : aux_sym_223} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

def aux_sym_10853 (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.aux_sym_9569 (-a) (T.o.pow ι)) ((fun b => T.aux_sym_9569 (-b) (A b)) '' Set.Iic c)

theorem aux_iff_lem_1395 {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (aux_sym_10853 A a c) ↔ T.aux_sym_9569 (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.aux_sym_9569 (-b) (A b) ≤ U := by
  simp only [aux_sym_10853, mem_upperBounds, Set.forall_mem_insert, Set.forall_mem_image, Set.mem_Iic]

theorem aux_mem_lem_1892 (hA : ∀ b, T.AuxNs94 (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.aux_sym_9569 (-d) (T.o.pow ι) ∈ upperBounds (aux_sym_10853 A a c) :=
  aux_iff_lem_1395.2 ⟨aux_sym_9837 (neg_le_neg ha) aux_mem_lem_2553, fun b hb =>
    ((aux_sym_4375 _ (hA b).1 aux_mem_lem_2553).2 (hA b).2.1).trans (aux_sym_9837 (neg_le_neg (hb.trans hc)) aux_mem_lem_2553)⟩

theorem aux_mem_lem_2477 (hA : ∀ b, T.AuxNs94 (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (aux_sym_10853 A a c) N := by
  refine aux_lem_298 ?_ (Set.mem_insert _ _) (aux_mem_lem_1060 _ (T.aux_sym_2712 ι))
    (aux_mem_lem_1892 hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [aux_mem_lem_1114 _, T.aux_sym_7336 _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem aux_mono_lem (hN : ∀ c, IsLUB (aux_sym_10853 A a c) (N c)) : Monotone N := fun _ y h =>
  (hN _).mono (hN y) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem ennreal_le_lem_17 (hA : ∀ b, T.AuxNs94 (A b)) (hN : ∀ c, IsLUB (aux_sym_10853 A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.aux_sym_332 (A y)) ≤ T.rel (N y) (N x) := by
  rw [← ennreal_eq_lem_12 (hA y) (sub_nonneg.2 h), ← aux_eq_lem_2998 (hA y) (sub_nonneg.2 h),
    ← aux_eq_lem_9031 (-y) (hA y).1 (aux_mem_lem_1114 _), aux_eq_lem_722, show -y + (y - x) = -x by ring]
  exact (T.aux_le_lem_5168 ((aux_iff_lem_1395.1 (hN y).1).2 y le_rfl) _).trans
    (T.aux_le_lem_9646 _ ((hN x).2 (aux_mem_lem_1892 hA hx le_rfl)))

theorem ennreal_le_lem_3 (hA : ∀ b, T.AuxNs94 (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (aux_sym_10853 A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.aux_sym_332 (A x)) := by
  obtain ⟨h₁, h₂⟩ := aux_iff_lem_1395.1 (hN x).1
  have le : N y ≤ N x ⊔ T.aux_sym_9569 (-y) (A x) := by
    refine (hN y).2 (aux_iff_lem_1395.2 ⟨le_sup_of_le_left h₁, fun b hb => ?_⟩)
    rcases le_total b x with hbx | hbx
    · exact le_sup_of_le_left (h₂ b hbx)
    · exact le_sup_of_le_right
        (((aux_sym_4375 _ (hA b).1 (hA x).1).2 (anti hbx)).trans (aux_sym_9837 (neg_le_neg hb) (hA x).1))
  rw [← ennreal_eq_lem_12 (hA x) (sub_nonneg.2 h), ← aux_eq_lem_9031 (-y) (hA x).1 (T.aux_sym_7336 _ _ (hA x).1),
    ← aux_lem_19528 _ _ (hA x).1, show -y + (y - x) = -x by ring]
  exact (T.aux_le_lem_5168 le _).trans ((T.aux_eq_lem_3497 _ _).trans_le (T.aux_le_lem_9646 _ (h₂ x le_rfl)))

theorem aux_lem_30208 (hA : ∀ b, T.AuxNs94 (A b)) (anti : Antitone A) : Antitone fun b => T.aux_sym_332 (A b) :=
  fun x _ h => aux_le_lem_3613 (hA x).2.1 (anti h) zero_le_one

theorem integral_card_eq_lem (hA : ∀ b, T.AuxNs94 (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (aux_sym_10853 A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toAuxStruct262.aux_sym_10069 (N c) = a * Fintype.card ι + ∫ b in a..c, T.aux_sym_332 (A b) := by
  have start : N a = T.aux_sym_9569 (-a) (T.o.pow ι) :=
    le_antisymm ((hN a).2 (aux_mem_lem_1892 hA le_rfl le_rfl)) ((hN a).1 (Set.mem_insert _ _))
  have main := integral_eq_lem_77 (V := fun c => T.toAuxStruct262.aux_sym_10069 (N c)) (aux_lem_30208 hA anti) hc
    fun x y hx h => by
      have h₁ := ennreal_le_lem_17 hA hN hx h
      have h₂ := ennreal_le_lem_3 hA anti hN h
      rw [ennreal_eq_lem_20 (hL y) (hL x) (aux_mono_lem hN h)] at h₁ h₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (aux_sym_8681 (hL y) (hL x) (aux_mono_lem hN h)))).1 h₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 h₂⟩
  rw [start, card_eq_lem_172 _ (T.aux_sym_2712 ι), AuxStruct262.aux_eq_zero_lem_1065] at main
  linarith
end Window

theorem integral_lem_8 {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in a..0, (if b < 0 then m else 0) = ∫ _ in a..0, m :=
    intervalIntegral.integral_congr_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun b hb hb' => by
      rw [Set.uIoc_of_le ha] at hb'
      exact ite_eq_left (lt_of_le_of_ne hb'.2 hb))
  have h₂ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ _ in (0 : ℝ)..c, (0 : ℝ) :=
    intervalIntegral.integral_congr fun b hb => by
      rw [Set.uIcc_of_le hc] at hb
      exact ite_eq_right hb.1.not_gt
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) anti.intervalIntegrable anti.intervalIntegrable,
    h₁, h₂]
  simp

theorem integral_card_lt_of_integrable_lem_2 (hA : ∀ b, T.AuxNs94 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.aux_sym_332 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.aux_sym_9569 (-a) (T.o.pow ι)) (Set.range fun b => T.aux_sym_9569 (-b) (A b))) M ∧
      T.toAuxStruct262.aux_sym_10069 M = ∫ b in Set.Ioi a, (T.aux_sym_332 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using aux_mem_lem_2477 hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun x y h => by
    by_cases hy : y < 0
    · simp [hy, h.trans_lt hy]
    · simp only [hy, ite_false]
      positivity
  have lim := intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop
  obtain ⟨M, hM, lub, aux_sym_10069⟩ := eq_of_tendsto_nhds_lem_8 (a := fun j : ℕ => N j) (fun j => hL j)
    ((aux_mono_lem hN).comp Nat.mono_cast) (lim.congr fun j => by
      rw [integral_card_eq_lem hA anti hL hN (ha.trans j.cast_nonneg), intervalIntegral.integral_sub
        (aux_lem_30208 hA anti).intervalIntegrable step.intervalIntegrable, integral_lem_8 ha j.cast_nonneg step]
      ring)
  refine ⟨M, hM, ⟨?_, fun U hU => lub.2 (Set.forall_mem_range.2 fun j => (hN j).2
    (upperBounds_mono_set (Set.insert_subset_insert (Set.image_subset_range _ _)) hU))⟩, aux_sym_10069⟩
  rintro _ (rfl | ⟨b, rfl⟩)
  · exact ((hN (0 : ℕ)).1 (Set.mem_insert _ _)).trans (lub.1 ⟨0, rfl⟩)
  · exact ((aux_iff_lem_1395.1 (hN ⌈b⌉₊).1).2 b (Nat.le_ceil b)).trans (lub.1 ⟨_, rfl⟩)

theorem integral_card_lt_of_integrable_lem (hA : ∀ b, T.AuxNs94 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.aux_sym_332 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.AuxNs1647 (Set.range fun b => T.aux_sym_9569 (-b) (A b)) n ∧
      T.toAuxStruct262.aux_sym_10069 n = ∫ b, (T.aux_sym_332 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hL hM aux_sym_10069 using fun k : ℕ => integral_card_lt_of_integrable_lem_2 hA anti int (neg_nonpos.2 k.cast_nonneg)
  simp only [neg_neg] at hM
  have up : ∀ k b, T.aux_sym_9569 (-b) (A b) ≤ M k := fun k b => (hM k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  have h_step_29159 : Antitone M := fun k k' h => (hM k').2 <| by
    rintro _ (rfl | ⟨b, rfl⟩)
    exacts [(aux_sym_9837 (Nat.cast_le.2 h) aux_mem_lem_2553).trans ((hM k).1 (Set.mem_insert _ _)), up k b]
  have lim := (aecover_Ioi (μ := volume) (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).integral_tendsto_of_countably_generated int
  obtain ⟨n, hn, aux_sym_7911, h_step_8486⟩ := eq_of_tendsto_nhds_lem_6 hL h_step_29159 (lim.congr fun k => (aux_sym_10069 k).symm)
  refine ⟨n, hn, ⟨T.fld_1412 ι hn, Set.forall_mem_range.2 fun b => aux_sym_7911.2 (Set.forall_mem_range.2 fun k => up k b),
    fun B hB le => aux_le_lem_7928 (T.fld_1412 ι hn) hB fun k => (aux_sym_7911.1 ⟨k, rfl⟩).trans ((hM k).2 ?_)⟩, h_step_8486⟩
  rintro _ (rfl | hb)
  exacts [le_sup_right, le_sup_of_le_left (le _ hb)]

end aux_sym_4249.AuxNs227
