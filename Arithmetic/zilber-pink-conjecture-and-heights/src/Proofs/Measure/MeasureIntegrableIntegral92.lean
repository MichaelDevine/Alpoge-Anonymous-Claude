module
public import Proofs.Topology.TendstoNhdsFilterEq8
import Proofs.Convex.ConvexMeasureIntegralLe2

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
  simp [aux_sym_10853, upperBounds_insert, mem_upperBounds]

theorem aux_mem_lem_1892 (hA : ∀ b, T.AuxNs94 (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.aux_sym_9569 (-d) (T.o.pow ι) ∈ upperBounds (aux_sym_10853 A a c) :=
  aux_iff_lem_1395.2 ⟨aux_sym_9837 (neg_le_neg ha) aux_mem_lem_2553, fun b hb =>
    ((aux_sym_4375 _ (hA b).1 aux_mem_lem_2553).2 (hA b).2.1).trans (aux_sym_9837 (neg_le_neg (hb.trans hc)) aux_mem_lem_2553)⟩

theorem aux_mem_lem_2477 (hA : ∀ b, T.AuxNs94 (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (aux_sym_10853 A a c) N := by
  refine aux_lem_298 (φ := -a) ?_ (Set.mem_insert _ _) (aux_mem_lem_1060 _ (T.aux_sym_2712 ι))
    (aux_mem_lem_1892 hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [aux_mem_lem_1114 _, T.aux_sym_7336 _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem aux_mono_lem (hN : ∀ c, IsLUB (aux_sym_10853 A a c) (N c)) : Monotone N := fun _ _ h =>
  (hN _).mono (hN _) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem ennreal_le_lem_17 (hA : ∀ b, T.AuxNs94 (A b)) (hN : ∀ c, IsLUB (aux_sym_10853 A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.aux_sym_332 (A y)) ≤ T.rel (N y) (N x) := by
  have e : T.aux_sym_9569 (-x) (T.o.pow ι) = T.aux_sym_9569 (-y) (T.aux_sym_9569 (y - x) (T.o.pow ι)) := by rw [aux_eq_lem_722]; ring_nf
  calc ENNReal.ofReal ((y - x) * T.aux_sym_332 (A y)) = T.rel (T.aux_sym_9569 (-y) (A y)) (T.aux_sym_9569 (-x) (T.o.pow ι)) := by
        rw [e, aux_eq_lem_9031 _ (hA y).1 (aux_mem_lem_1114 _), aux_eq_lem_2998 (hA y) (sub_nonneg.2 h),
          ennreal_eq_lem_12 (hA y) (sub_nonneg.2 h)]
    _ ≤ T.rel (N y) (N x) := (T.aux_le_lem_5168 ((hN y).1 (Set.mem_insert_of_mem _ ⟨y, le_rfl, rfl⟩)) _).trans
        (T.aux_le_lem_9646 _ ((hN x).2 (aux_mem_lem_1892 hA hx le_rfl)))

theorem ennreal_le_lem_3 (hA : ∀ b, T.AuxNs94 (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (aux_sym_10853 A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.aux_sym_332 (A x)) := by
  have term : ∀ b ≤ x, T.aux_sym_9569 (-b) (A b) ≤ N x := fun b hb => (hN x).1 (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩)
  have up : N y ≤ N x ⊔ T.aux_sym_9569 (-y) (A x) := (hN y).2 <| aux_iff_lem_1395.2
    ⟨((hN x).1 (Set.mem_insert _ _)).trans le_sup_left, fun b hb => (le_or_gt b x).elim
      (fun hbx => (term b hbx).trans le_sup_left) fun hxb => le_sup_of_le_right <|
        ((aux_sym_4375 _ (hA b).1 (hA x).1).2 (anti hxb.le)).trans (aux_sym_9837 (neg_le_neg hb) (hA x).1)⟩
  have e : T.aux_sym_9569 (-x) (A x) = T.aux_sym_9569 (-y) (T.aux_sym_9569 (y - x) (A x)) := by rw [← aux_lem_19528 _ _ (hA x).1]; ring_nf
  calc T.rel (N y) (N x) ≤ T.rel (N x ⊔ T.aux_sym_9569 (-y) (A x)) (N x) := T.aux_le_lem_5168 up _
    _ = T.rel (T.aux_sym_9569 (-y) (A x)) (N x) := T.aux_eq_lem_3497 _ _
    _ ≤ T.rel (T.aux_sym_9569 (-y) (A x)) (T.aux_sym_9569 (-x) (A x)) := T.aux_le_lem_9646 _ (term x le_rfl)
    _ = _ := by rw [e, aux_eq_lem_9031 _ (hA x).1 (T.aux_sym_7336 _ _ (hA x).1), ennreal_eq_lem_12 (hA x) (sub_nonneg.2 h)]

theorem aux_lem_30208 (hA : ∀ b, T.AuxNs94 (A b)) (anti : Antitone A) : Antitone fun b => T.aux_sym_332 (A b) := fun b _ h =>
  ENNReal.toReal_mono (aux_ne_lem_109 (hA b).2.1 zero_le_one) (T.aux_le_lem_5168 (anti h) _)

theorem integral_card_eq_lem (hA : ∀ b, T.AuxNs94 (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (aux_sym_10853 A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toAuxStruct262.aux_sym_10069 (N c) = a * Fintype.card ι + ∫ b in a..c, T.aux_sym_332 (A b) := by
  have h_step_55367 : N a = T.aux_sym_9569 (-a) (T.o.pow ι) :=
    (hN a).unique (IsGreatest.isLUB ⟨Set.mem_insert _ _, aux_mem_lem_1892 hA le_rfl le_rfl⟩)
  have key : T.toAuxStruct262.aux_sym_10069 (N c) - T.toAuxStruct262.aux_sym_10069 (N a) = _ :=
    integral_eq_lem_77 (aux_lem_30208 hA anti) hc fun x y hx h => by
      have l₁ := ennreal_le_lem_17 hA hN hx h
      have l₂ := ennreal_le_lem_3 hA anti hN h
      rw [ennreal_eq_lem_20 (hL y) (hL x) (aux_mono_lem hN h)] at l₁ l₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (aux_sym_8681 (hL y) (hL x) (aux_mono_lem hN h)))).1 l₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 l₂⟩
  rw [h_step_55367, card_eq_lem_172 _ (T.aux_sym_2712 ι), AuxStruct262.aux_eq_zero_lem_1065] at key
  linarith
end Window

theorem integral_lem_8 {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ b in (0 : ℝ)..c, 0 :=
    intervalIntegral.integral_congr fun x hx => by simp [(Set.uIcc_of_le hc ▸ hx).1]
  rw [← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable anti.intervalIntegrable, h₁,
    intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun (g := fun _ => m) measurableSet_Ioo fun x hx => by simp [hx.2]]
  simp [ha]

theorem integral_card_lt_of_integrable_lem_2 (hA : ∀ b, T.AuxNs94 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.aux_sym_332 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.aux_sym_9569 (-a) (T.o.pow ι)) (Set.range fun b => T.aux_sym_9569 (-b) (A b))) M ∧
      T.toAuxStruct262.aux_sym_10069 M = ∫ b in Set.Ioi a, (T.aux_sym_332 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using aux_mem_lem_2477 hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun b b' h => by
    dsimp only; split_ifs <;> first | exact le_rfl | positivity | linarith
  obtain ⟨M, hM, lub, aux_sym_10069⟩ := eq_of_tendsto_nhds_lem_8 (fun n : ℕ => hL n) (fun _ _ h => aux_mono_lem hN (Nat.cast_le.2 h))
    ((intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop).congr fun n => by
      rw [intervalIntegral.integral_sub (aux_lem_30208 hA anti).intervalIntegrable step.intervalIntegrable,
        integral_lem_8 ha n.cast_nonneg step, integral_card_eq_lem hA anti hL hN (ha.trans n.cast_nonneg)]
      ring)
  have ub : upperBounds (Set.range fun n : ℕ => N n) =
      upperBounds (insert (T.aux_sym_9569 (-a) (T.o.pow ι)) (Set.range fun b => T.aux_sym_9569 (-b) (A b))) := by
    ext U; refine ⟨fun hU => ?_, fun hU => ?_⟩
    · rintro _ (rfl | ⟨b, rfl⟩)
      exacts [((hN 0).1 (Set.mem_insert _ _)).trans (by simpa using hU (Set.mem_range_self 0)),
        ((hN _).1 (Set.mem_insert_of_mem _ ⟨b, Nat.le_ceil b, rfl⟩)).trans (hU (Set.mem_range_self _))]
    · rintro _ ⟨n, rfl⟩
      exact (hN n).2 fun x hx => hU (Set.insert_subset_insert (Set.image_subset_range _ _) hx)
  exact ⟨M, hM, by unfold IsLUB; rw [← ub]; exact lub, aux_sym_10069⟩

theorem integral_card_lt_of_integrable_lem (hA : ∀ b, T.AuxNs94 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.aux_sym_332 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.AuxNs1647 (Set.range fun b => T.aux_sym_9569 (-b) (A b)) n ∧
      T.toAuxStruct262.aux_sym_10069 n = ∫ b, (T.aux_sym_332 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hM lub aux_sym_10069 using fun k : ℕ => integral_card_lt_of_integrable_lem_2 hA anti int (neg_nonpos.2 k.cast_nonneg)
  have h_step_35994 : Antitone M := fun k k' h => (lub k').2 <| by
    rintro _ (rfl | hx)
    exacts [(aux_sym_9837 (by simpa using h) aux_mem_lem_2553).trans ((lub k).1 (Set.mem_insert _ _)),
      (lub k).1 (Set.mem_insert_of_mem _ hx)]
  have U : (⋃ k : ℕ, Set.Ioi (-(k : ℝ))) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun x => (exists_nat_gt (-x)).imp fun n hn => by simp; linarith
  have lim := tendsto_setIntegral_of_monotone (s := fun k : ℕ => Set.Ioi (-(k : ℝ))) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Set.Ioi_subset_Ioi (by simpa using h)) int.integrableOn
  rw [U, setIntegral_univ] at lim
  obtain ⟨n, hn, aux_sym_7911, h_step_39279⟩ := eq_of_tendsto_nhds_lem_6 hM h_step_35994 (lim.congr fun k => (aux_sym_10069 k).symm)
  refine ⟨n, hn, ⟨T.fld_1412 ι hn, ?_, fun B hB ub => aux_le_lem_7928 (T.fld_1412 ι hn) hB fun k => ?_⟩, h_step_39279⟩
  · rintro _ ⟨b, rfl⟩
    exact aux_sym_7911.2 (by rintro _ ⟨k, rfl⟩; exact (lub k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩))
  refine (aux_sym_7911.1 ⟨k, rfl⟩).trans ((lub k).2 ?_)
  rintro _ (rfl | hx)
  exacts [by rw [neg_neg]; exact le_sup_right, (ub _ hx).trans le_sup_left]

end aux_sym_4249.AuxNs227
