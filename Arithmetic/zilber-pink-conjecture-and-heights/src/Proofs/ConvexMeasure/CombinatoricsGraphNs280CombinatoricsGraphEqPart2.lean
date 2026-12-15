module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart13
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs280
open CoreArithmeticNs3666 ConvexMeasureNs406
set_option warn.classDefReducibility false

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I : Finset N} {x y w : ConvexMeasureNs406 N}

omit [DecidableEq N] in
theorem combinatorics_graph_eq_lem_5412 (h : x.ConvexMeasureNs1992 I) {t : ℝ} (ht : 0 < t) : x.core_arithmetic_eq_lem_110 I t = x t := by
  rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110]; exact sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem convex_measure_eq_lem_7132 (hx : x.Chain2) {t : ℝ} (ht : t ≤ 0) : x.core_arithmetic_eq_lem_110 I t = coreArithmeticDef_826 I := by
  rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, hx.2 t ht, bot_sup_eq]

theorem combinatorics_graph_le_lem_2908 (I : Finset N) : coreArithmeticDef_826 I ⊓ IsTensorLiouvilleLtPred I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 e.1 n hn, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 e.2 n hn]

def core_arithmetic_prop_lem_2 (φ : ℝ → ConvexMeasureNs106 N) : ConvexMeasureNs406 N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem mono_exists_lem (φ : ℝ → ConvexMeasureNs106 N) {t : ℝ} (ht : 0 < t) : core_arithmetic_prop_lem_2 φ t = φ t := by simp [core_arithmetic_prop_lem_2, ht.not_ge]

theorem convex_measure_prop_of_mono_lem_2 {φ : ℝ → ConvexMeasureNs106 N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).ArtinGaloisNs2186 I) : (core_arithmetic_prop_lem_2 φ).Chain2 ∧ (core_arithmetic_prop_lem_2 φ).ConvexMeasureNs1992 I := by
  have neg : ∀ t, t ≤ 0 → core_arithmetic_prop_lem_2 φ t = ⊥ := fun t ht => by simp [core_arithmetic_prop_lem_2, ht]
  obtain ⟨T, hT⟩ := high
  have on : (core_arithmetic_prop_lem_2 φ).ConvexMeasureNs1992 I :=
    { mono := fun s t hst => by
        unfold core_arithmetic_prop_lem_2
        split_ifs <;> first | exact bot_le | exact mono hst | linarith
      finite := (fin.insert ⊥).subset <| Set.range_subset_iff.2 fun t => by
        unfold core_arithmetic_prop_lem_2
        split_ifs
        exacts [.inl rfl, .inr ⟨t, rfl⟩]
      left := fun t => by
        obtain ⟨ε, hε, e⟩ := left t
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨ε, hε, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
        rw [mono_exists_lem φ (by linarith [hs.1, min_le_right ε t]), mono_exists_lem φ ht]
        exact e s ⟨by linarith [hs.1, min_le_left ε t], hs.2⟩
      low := ⟨0, neg 0 le_rfl⟩
      high := ⟨max T 1, by
        rw [mono_exists_lem φ (lt_max_of_lt_right one_pos), top_le_iff.1 (hT.symm.trans_le (mono (le_max_left T 1)))]⟩
      pos := fun t ht => by rw [mono_exists_lem φ ht]; exact pos t ht
      neg := fun t ht => by rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, neg t ht, bot_sup_eq, combinatorics_graph_le_lem_2908] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

def InjSurjStruct (I : Finset N) (x : ConvexMeasureNs406 N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ artinGaloisDef_934 I (x t)}

private theorem core_arithmetic_iff_lem_680 {r t : ℝ} : t ∈ InjSurjStruct I x r ↔ 0 < t ∧ r ≤ artinGaloisDef_934 I (x t) := Iff.rfl

theorem convex_measure_le_of_mono_lem_2 (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ InjSurjStruct I x r) : t ≤ T := by
  refine le_of_not_gt fun hlt => ?_
  have := (core_arithmetic_iff_lem_680.1 ht).2
  rw [top_le_iff.1 (hT.symm.trans_le (h hlt.le)), combinatorics_graph_eq_zero_lem_530] at this
  linarith

theorem convex_measure_eq_lem_2934 (h : x.ConvexMeasureNs1992 I) {r : ℝ} (hr : 0 < r) : BddAbove (InjSurjStruct I x r) :=
  let ⟨_, hT⟩ := h.high
  ⟨_, fun _ ht => convex_measure_le_of_mono_lem_2 h.mono hT hr ht⟩

theorem convex_measure_le_lem_3556 (r : ℝ) : 0 ≤ sSup (InjSurjStruct I x r) :=
  Real.sSup_nonneg fun _ ht => (core_arithmetic_iff_lem_680.1 ht).1.le

theorem zmod_eq_lem_874 (hx : x.Chain2) (h : x.ConvexMeasureNs1992 I) {r : ℝ} (hr : 0 < r) : x.artinGaloisDef_40 I r = sSup (InjSurjStruct I x r) := by
  have mem : ∀ t, 0 < t → (r ≤ artinGaloisDef_934 I (x.core_arithmetic_eq_lem_110 I t) ↔ t ∈ InjSurjStruct I x r) := fun t ht => by
    simp [core_arithmetic_iff_lem_680, combinatorics_graph_eq_lem_5412 h ht, ht]
  have ub : ∀ t, r ≤ artinGaloisDef_934 I (x.core_arithmetic_eq_lem_110 I t) → t ≤ sSup (InjSurjStruct I x r) := fun t ht =>
    (le_or_gt t 0).elim (·.trans (convex_measure_le_lem_3556 r)) fun h0 => le_csSup (convex_measure_eq_lem_2934 h hr) ((mem t h0).1 ht)
  have zero : 0 ≤ sSup {t | r ≤ artinGaloisDef_934 I (x.core_arithmetic_eq_lem_110 I t)} := by
    by_cases e : r ≤ artinGaloisDef_934 I (x.core_arithmetic_eq_lem_110 I 0)
    · exact le_csSup ⟨_, ub⟩ e
    refine Real.sSup_nonneg fun t ht => (le_or_gt 0 t).resolve_right fun h0 => e ?_
    rwa [convex_measure_eq_lem_7132 hx le_rfl, ← convex_measure_eq_lem_7132 (I := I) hx h0.le]
  exact le_antisymm (Real.sSup_le ub (convex_measure_le_lem_3556 r))
    (Real.sSup_le (fun t ht => le_csSup ⟨_, ub⟩ ((mem t (core_arithmetic_iff_lem_680.1 ht).1).2 ht)) zero)

theorem combinatorics_graph_mem_lem_116 (x : ConvexMeasureNs406 N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.tensorLiouvilleDef_6 ξ).artinGaloisDef_40 I r = ξ * x.artinGaloisDef_40 I r := by
  show sSup {t | r ≤ artinGaloisDef_934 I (x.core_arithmetic_eq_lem_110 I (t / ξ))} = ξ * sSup {t | r ≤ artinGaloisDef_934 I (x.core_arithmetic_eq_lem_110 I t)}
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    div_eq_inv_mul]

theorem convex_measure_eq_lem_6904 (m : ConvexMeasureNs2058 N) (hw : w.Chain2) (hx : x.Chain2) (hy : y.Chain2) (core_arithmetic_eq_lem_9530 : CombinatoricsGraphNs962 I w x)
    (wittSubspaceDef_1018 : CombinatoricsGraphNs962 I w y) (idealDef_14 : CombinatoricsGraphNs962 I x y)
    (h : ∀ r, 0 < r → w.artinGaloisDef_40 I r = x.artinGaloisDef_40 I r + y.artinGaloisDef_40 I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, facts, pair⟩ := ConvexMeasureNs454.core_arithmetic_eq_lem_24 m.mass convex_measure_eq_lem_2768 m.normal
  have val_exists_of_sum_lem_8 : ∀ z : ConvexMeasureNs406 N, z.Chain2 → CombinatoricsGraphNs962 I w z →
      (∀ r, 0 < r → (w.artinGaloisDef_40 I r - 2 * z.artinGaloisDef_40 I r) ^ 2 = (x.artinGaloisDef_40 I r - y.artinGaloisDef_40 I r) ^ 2) →
      dist (m.F w) ((2 : ℝ≥0) • m.F z) = dist (m.F x) (m.F y) := by
    intro z hz wz hl
    rw [← (facts z hz).2.2.2 2 two_ne_zero, (pair I x y hx hy idealDef_14).2.1, (pair I w (z.tensorLiouvilleDef_6 ((2 : ℝ≥0) : ℝ)) hw
      (convex_measure_eq_lem_2768.scale hz (by norm_num)) ⟨wz.1, wz.2.1.tensorLiouvilleDef_6 (by norm_num), fun s t => wz.2.2 s _⟩).2.1]
    unfold ConvexMeasureNs406.integralDef_16
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (log_le_lem_810 I _)] at hr
    show (w.artinGaloisDef_40 I r - (z.tensorLiouvilleDef_6 ((2 : ℝ≥0) : ℝ)).artinGaloisDef_40 I r) ^ 2 = (x.artinGaloisDef_40 I r - y.artinGaloisDef_40 I r) ^ 2
    rw [combinatorics_graph_mem_lem_116 z (by norm_num) r]
    exact_mod_cast hl r hr.1
  exact convex_measure_eq_lem_1448 (val_exists_of_sum_lem_8 x hx core_arithmetic_eq_lem_9530 fun r hr => by rw [h r hr]; ring)
    (val_exists_of_sum_lem_8 y hy wittSubspaceDef_1018 fun r hr => by rw [h r hr]; ring)

omit [DecidableEq N] in
theorem convex_measure_prop_of_mono_lem_4 (hw : Monotone w) (hx : x.Chain2) (hy : y.Chain2) (h_step_hyp_42628 : x.ConvexMeasureNs1992 I) (h_step_hyp_41456 : y.ConvexMeasureNs1992 I)
    (tensorLiouvilleDef_118 : ∀ t, 0 < t → ∃ s, x t = w s) (coreArithmeticDef_2608 : ∀ t, 0 < t → ∃ s, y t = w s) : CombinatoricsGraphNs962 I x y := by
  refine ⟨h_step_hyp_42628, h_step_hyp_41456, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · left; rw [convex_measure_eq_lem_7132 hx hs]; exact le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · right; rw [convex_measure_eq_lem_7132 hy ht]; exact le_sup_right
  obtain ⟨a, matrix_linear_eq_lem_13958⟩ := tensorLiouvilleDef_118 s hs
  obtain ⟨b, artin_galois_le_lem_2990⟩ := coreArithmeticDef_2608 t ht
  rw [combinatorics_graph_eq_lem_5412 h_step_hyp_42628 hs, combinatorics_graph_eq_lem_5412 h_step_hyp_41456 ht, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990]
  exact (le_total a b).imp (hw ·) (hw ·)

def IsCombinatoricsGraphLtPred14 (a : ℝ) (x : ConvexMeasureNs406 N) : ConvexMeasureNs406 N := core_arithmetic_prop_lem_2 fun t => x (t + a)

theorem convex_measure_eq_lem_5072 (h : x.ConvexMeasureNs1992 I) {a : ℝ} (ha : 0 ≤ a) : (IsCombinatoricsGraphLtPred14 a x).Chain2 ∧ (IsCombinatoricsGraphLtPred14 a x).ConvexMeasureNs1992 I := by
  obtain ⟨T, hT⟩ := h.high
  refine convex_measure_prop_of_mono_lem_2 (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_)
    ⟨T - a, by rw [sub_add_cancel]; exact hT⟩ fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨t + a, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e (s + a) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

omit [DecidableEq N] in
theorem convex_measure_le_lem_1292 (Y : ConvexMeasureNs106 N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (ConvexMeasureNs406.F Y).tensorLiouvilleDef_6 a t = if t ≤ a then Y else ⊤ := by
  show (if t / a ≤ 0 then ⊥ else if t / a ≤ 1 then Y else ⊤) = _
  simp [(div_pos ht ha).not_ge, div_le_one ha]

theorem convex_measure_eq_lem_4386 (h : x.ConvexMeasureNs1992 I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (InjSurjStruct I x r) = sSup (InjSurjStruct I ((ConvexMeasureNs406.F (x a)).tensorLiouvilleDef_6 a) r) + sSup (InjSurjStruct I (IsCombinatoricsGraphLtPred14 a x) r) := by
  have h_mem_hyp_648 : ∀ t, t ∈ InjSurjStruct I (IsCombinatoricsGraphLtPred14 a x) r ↔ 0 < t ∧ r ≤ artinGaloisDef_934 I (x (t + a)) := fun t =>
    core_arithmetic_iff_lem_680.trans (and_congr_right fun ht => by simp [IsCombinatoricsGraphLtPred14, mono_exists_lem _ ht])
  have IsPrimeExistsPred186 : ∀ t, t ∈ InjSurjStruct I ((ConvexMeasureNs406.F (x a)).tensorLiouvilleDef_6 a) r ↔ t ∈ Set.Ioc 0 a ∧ r ≤ artinGaloisDef_934 I (x a) :=
    fun t => by
    rw [core_arithmetic_iff_lem_680]
    by_cases ht : 0 < t
    · rw [convex_measure_le_lem_1292 _ ha ht]
      split_ifs with core_arithmetic_prop_lem_2528 <;> simp [ht, core_arithmetic_prop_lem_2528, combinatorics_graph_eq_zero_lem_530, hr.not_ge]
    · simp [ht]
  have low : ∀ t, 0 < t → artinGaloisDef_934 I (x t) ≤ artinGaloisDef_934 I (x a) := fun t ht => by
    rcases le_total t a with core_arithmetic_prop_lem_2528 | core_arithmetic_prop_lem_2528
    · rw [first t ht core_arithmetic_prop_lem_2528]
    · exact combinatorics_graph_eq_zero_lem_470 I (h.mono core_arithmetic_prop_lem_2528)
  by_cases hY : r ≤ artinGaloisDef_934 I (x a)
  swap
  · have none (S : Set ℝ) (hS : ∀ t ∈ S, r ≤ artinGaloisDef_934 I (x a)) : sSup S = 0 := by
      rw [Set.eq_empty_of_forall_notMem fun t ht => hY (hS t ht), Real.sSup_empty]
    rw [none (InjSurjStruct I x r) fun t ht => (core_arithmetic_iff_lem_680.1 ht).2.trans (low t (core_arithmetic_iff_lem_680.1 ht).1),
      none _ fun t ht => ((IsPrimeExistsPred186 t).1 ht).2,
      none _ fun t ht => ((h_mem_hyp_648 t).1 ht).2.trans (low _ (by linarith [((h_mem_hyp_648 t).1 ht).1])), add_zero]
  rw [show InjSurjStruct I ((ConvexMeasureNs406.F (x a)).tensorLiouvilleDef_6 a) r = Set.Ioc 0 a from
    Set.ext fun t => (IsPrimeExistsPred186 t).trans (and_iff_left hY), csSup_Ioc ha]
  have matrix_linear_mem_lem_128 : ∀ t, 0 < t → t ≤ a → t ∈ InjSurjStruct I x r := fun t ht core_arithmetic_prop_lem_2528 => ⟨ht, by rwa [first t ht core_arithmetic_prop_lem_2528]⟩
  have shift : ∀ t, a < t → t ∈ InjSurjStruct I x r → t - a ∈ InjSurjStruct I (IsCombinatoricsGraphLtPred14 a x) r := fun t core_arithmetic_prop_lem_2528 ht =>
    (h_mem_hyp_648 _).2 ⟨by linarith, by simpa using (core_arithmetic_iff_lem_680.1 ht).2⟩
  have h_eq_hyp_1328 := convex_measure_eq_lem_2934 h hr
  have core_arithmetic_mem_lem_248 := le_csSup h_eq_hyp_1328 (matrix_linear_mem_lem_128 a ha le_rfl)
  have nn := convex_measure_le_lem_3556 (I := I) (x := IsCombinatoricsGraphLtPred14 a x) r
  refine le_antisymm (Real.sSup_le (fun t ht => ?_) (by linarith)) ?_
  · rcases le_or_gt t a with core_arithmetic_prop_lem_2528 | core_arithmetic_prop_lem_2528
    · linarith
    · linarith [le_csSup (convex_measure_eq_lem_2934 (convex_measure_eq_lem_5072 h ha.le).2 hr) (shift t core_arithmetic_prop_lem_2528 ht)]
  have : sSup (InjSurjStruct I (IsCombinatoricsGraphLtPred14 a x) r) ≤ sSup (InjSurjStruct I x r) - a := Real.sSup_le (fun c hc => by
    obtain ⟨hc, e⟩ := (h_mem_hyp_648 c).1 hc
    linarith [le_csSup h_eq_hyp_1328 (show c + a ∈ InjSurjStruct I x r from ⟨by linarith, e⟩)]) (by linarith)
  linarith

theorem convex_measure_eq_lem_5076 (m : ConvexMeasureNs2058 N) (hx : x.Chain2) (h : x.ConvexMeasureNs1992 I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (ConvexMeasureNs406.F (x a))) ⊞₂ m.F (IsCombinatoricsGraphLtPred14 a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY : ConvexMeasureNs106.ArtinGaloisNs2186 (x a) I := h.pos a ha'
  have step : ((ConvexMeasureNs406.F (x a)).tensorLiouvilleDef_6 a).Chain2 := convex_measure_eq_lem_2768.scale (convex_measure_lt_lem_286 hY) ha'
  have h_eq_hyp_8018 : ((ConvexMeasureNs406.F (x a)).tensorLiouvilleDef_6 a).ConvexMeasureNs1992 I := (convex_measure_eq_lem_6660 hY).tensorLiouvilleDef_6 ha'
  obtain ⟨h_step_hyp_25406, h_step_hyp_50028⟩ := convex_measure_eq_lem_5072 h ha'.le
  obtain ⟨-, facts, -⟩ := ConvexMeasureNs454.core_arithmetic_eq_lem_24 m.mass convex_measure_eq_lem_2768 m.normal
  obtain ⟨T, hT⟩ := h.high
  have h_exists_hyp_352 : ∀ t, 0 < t → ∃ s, (ConvexMeasureNs406.F (x a)).tensorLiouvilleDef_6 a t = x s := fun t ht => by
    rw [convex_measure_le_lem_1292 _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, ⟨T, hT.symm⟩]
  have h_exists_hyp_192 : ∀ t, 0 < t → ∃ s, IsCombinatoricsGraphLtPred14 a x t = x s := fun t ht => ⟨t + a, mono_exists_lem _ ht⟩
  rw [← (facts _ (convex_measure_lt_lem_286 hY)).2.2.2 a ha.ne']
  refine convex_measure_eq_lem_6904 m hx step h_step_hyp_25406
    (convex_measure_prop_of_mono_lem_4 h.mono hx step h h_eq_hyp_8018 (fun t _ => ⟨t, rfl⟩) h_exists_hyp_352)
    (convex_measure_prop_of_mono_lem_4 h.mono hx h_step_hyp_25406 h h_step_hyp_50028 (fun t _ => ⟨t, rfl⟩) h_exists_hyp_192)
    (convex_measure_prop_of_mono_lem_4 h.mono step h_step_hyp_25406 h_eq_hyp_8018 h_step_hyp_50028 h_exists_hyp_352 h_exists_hyp_192) fun r hr => ?_
  rw [zmod_eq_lem_874 hx h hr, zmod_eq_lem_874 step h_eq_hyp_8018 hr, zmod_eq_lem_874 h_step_hyp_25406 h_step_hyp_50028 hr]
  exact convex_measure_eq_lem_4386 h ha' first hr

end PlacedTensorLiouville.CombinatoricsGraphNs280
