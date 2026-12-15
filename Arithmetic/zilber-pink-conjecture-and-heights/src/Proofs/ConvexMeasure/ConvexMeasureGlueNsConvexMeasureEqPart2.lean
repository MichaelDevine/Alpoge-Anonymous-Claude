module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLtPart2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiMatrixLinearStruct4Part2
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureGlueNs
variable {I : Finset matrixDef_658}

theorem convex_measure_eq_zero_lem_808 (I : Finset matrixDef_658) : artinGaloisDef_934 I (⊤ : ConvexMeasureNs106 matrixDef_658) = 0 := by
  unfold artinGaloisDef_934
  exact expect_eq_zero fun a _ => by simp [Setoid.top_def]

open Classical in
private theorem convex_measure_lt_lem_380 (Y : ConvexMeasureNs106 matrixDef_658) (a : MatrixLinearStruct4 I) :
    (0 : ℝ) < dens (univ.filter fun b : MatrixLinearStruct4 I => Y (extend_2 I a) (extend_2 I b)) := by
  exact_mod_cast Nonempty.dens_pos ⟨a, mem_filter.2 ⟨mem_univ _, Y.iseqv.refl _⟩⟩

private theorem combinatorics_graph_eq_lem_6248 (ω : ConvexMeasureStruct2 matrixDef_658) : coreArithmeticDef_826 I ω (extend_2 I fun n => ω n) :=
  CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => by simp [extend_2, hn]

theorem convex_measure_lt_lem_66 {Y Y' : ConvexMeasureNs106 matrixDef_658} (hY : Y.ArtinGaloisNs2186 I) (h : Y < Y') : artinGaloisDef_934 I Y' < artinGaloisDef_934 I Y := by
  classical
  obtain ⟨hle, hn⟩ := lt_iff_le_not_ge.1 h
  obtain ⟨ω, ω', h1, h2⟩ : ∃ ω ω', Y' ω ω' ∧ ¬ Y ω ω' := by
    by_contra! H
    exact hn fun a b hab => H a b hab
  have F : ∀ {ω}, Y' ω (extend_2 I fun n => ω n) := (hY.trans hle) (combinatorics_graph_eq_lem_6248 _)
  have sub (a : MatrixLinearStruct4 I) : (univ.filter fun b : MatrixLinearStruct4 I => Y (extend_2 I a) (extend_2 I b)) ⊆
      univ.filter fun b => Y' (extend_2 I a) (extend_2 I b) :=
    fun b hb => mem_filter.2 ⟨mem_univ _, hle (mem_filter.1 hb).2⟩
  have matrixLinearDef_1370 := (ssubset_iff_of_subset (sub fun n => ω n)).2 ⟨fun n => ω' n,
    mem_filter.2 ⟨mem_univ _, Y'.iseqv.trans (Y'.iseqv.symm F) (Y'.iseqv.trans h1 F)⟩,
    fun hb => h2 <| Y.iseqv.trans (hY (combinatorics_graph_eq_lem_6248 ω)) <|
      Y.iseqv.trans (mem_filter.1 hb).2 (Y.iseqv.symm (hY (combinatorics_graph_eq_lem_6248 ω')))⟩
  unfold artinGaloisDef_934
  exact expect_lt_expect (fun a _ => neg_le_neg (Real.log_le_log (convex_measure_lt_lem_380 Y a)
    (by exact_mod_cast dens_le_dens (sub a)))) ⟨fun n => ω n, mem_univ _, neg_lt_neg
    (Real.log_lt_log (convex_measure_lt_lem_380 Y _) (by exact_mod_cast dens_lt_dens matrixLinearDef_1370))⟩

private theorem matrix_linear_eq_lem_192 {a b k : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ∀ h ∈ Set.Ioc a b, f h = k) :
    IntervalIntegrable f volume a b ∧ ∫ h in a..b, f h = k * (b - a) := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((integrableOn_const (C := k) measure_Ioc_lt_top.ne).congr_fun (fun h hh => (hf h hh).symm)
      measurableSet_Ioc), ?_⟩
  rw [intervalIntegral.integral_congr_ae (g := fun _ => k) (.of_forall fun h hh =>
    hf h (by rwa [Set.uIoc_of_le hab] at hh)), intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

theorem sum_integral_eq_lem_4 {q : ℕ} (E : Fin (q + 1) → ℝ) (hE : Antitone E) (f : ℝ → ℝ)
    (c : Fin q → ℝ) (hf : ∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) :
    ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) := by
  suffices ∀ q (E : Fin (q + 1) → ℝ), Antitone E → ∀ c : Fin q → ℝ,
      (∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) →
      IntervalIntegrable f volume (E (Fin.last q)) (E 0) ∧
        ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) from
    (this q E hE c hf).2
  intro q
  induction q with
  | zero =>
    intro E _ c _
    exact ⟨.refl, by rw [Fin.sum_univ_zero]; exact intervalIntegral.integral_same⟩
  | succ q ih =>
    intro E hE c hf
    obtain ⟨core_arithmetic_le_lem_4728, h1⟩ := ih (E ∘ Fin.succ) (hE.comp_monotone (Fin.strictMono_succ.monotone))
      (c ∘ Fin.succ) fun i h hh => hf i.succ h
        (by simpa only [Function.comp_apply, Fin.succ_castSucc] using hh)
    obtain ⟨i0, h0⟩ := matrix_linear_eq_lem_192 (hE (Fin.castSucc_lt_succ (i := (0 : Fin (q + 1)))).le) (hf 0)
    simp only [Function.comp_apply, Fin.succ_last, Nat.succ_eq_add_one, Fin.castSucc_zero]
      at core_arithmetic_le_lem_4728 h1 i0 h0
    refine ⟨core_arithmetic_le_lem_4728.trans i0, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals core_arithmetic_le_lem_4728 i0, h1, h0, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc]
    ring

structure ConvexMeasureNs434 (I : Finset matrixDef_658) where
  q : ℕ
  Y : Fin (q + 1) → ConvexMeasureNs106 matrixDef_658
  mono : StrictMono Y
  bot : Y 0 = coreArithmeticDef_826 I
  top : Y (Fin.last q) = ⊤

theorem convex_measure_exists_lem_340 {S : Set (ConvexMeasureNs106 matrixDef_658)} (hS : S.Finite) (hc : IsChain (· ≤ ·) S)
    (hI : ∀ Y ∈ S, ConvexMeasureNs106.ArtinGaloisNs2186 Y I) : ∃ c : ConvexMeasureNs434 I, ∀ Y ∈ S, ∃ m, c.Y m = Y := by
  classical
  have hT := (hS.insert ⊤).insert (coreArithmeticDef_826 I)
  have lo : ∀ Y ∈ insert (coreArithmeticDef_826 I) (insert ⊤ S), coreArithmeticDef_826 I ≤ Y := by
    rintro Y (rfl | rfl | hY)
    exacts [le_rfl, le_top, hI Y hY]
  have ch : IsChain (· ≤ ·) (insert (coreArithmeticDef_826 I) (insert ⊤ S)) :=
    (hc.insert fun _ _ _ => .inr le_top).insert fun b hb _ => .inl (lo b (.inr hb))
  let F := hT.toFinset
  let _ : LinearOrder F := { (inferInstance : PartialOrder F) with
    le_total := fun a b => ch.total (hT.mem_toFinset.1 a.2) (hT.mem_toFinset.1 b.2)
    toDecidableLE := Classical.decRel _ }
  have mem {Y} (h : Y ∈ insert (coreArithmeticDef_826 I) (insert ⊤ S)) : Y ∈ F := hT.mem_toFinset.2 h
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card F = q + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨⟨_, mem (.inl rfl)⟩⟩)).symm⟩
  let e := monoEquivOfFin F hq
  refine ⟨⟨q, fun m => (e m).1, Subtype.strictMono_coe _ |>.comp e.strictMono, ?_, ?_⟩,
    fun Y hY => ⟨e.symm ⟨Y, mem (.inr (.inr hY))⟩, by simp⟩⟩
  · exact le_antisymm ((e.monotone (Fin.zero_le _)).trans_eq
      (e.apply_symm_apply ⟨_, mem (.inl rfl)⟩)) (lo _ (hT.mem_toFinset.1 (e 0).2))
  · exact le_antisymm le_top
      ((e.apply_symm_apply ⟨⊤, mem (.inr (.inl rfl))⟩).symm.trans_le (e.monotone (Fin.le_last _)))

namespace ConvexMeasureNs434
variable (c : ConvexMeasureNs434 I)

theorem on (m : Fin (c.q + 1)) : (c.Y m).ArtinGaloisNs2186 I := by
  rw [ConvexMeasureNs106.ArtinGaloisNs2186, ← c.bot]
  exact c.mono.monotone (Fin.zero_le m)

def e (i : Fin c.q) : ℝ := artinGaloisDef_934 I (c.Y i.castSucc) - artinGaloisDef_934 I (c.Y i.succ)

theorem convex_measure_lt_lem_258 : StrictAnti fun m => artinGaloisDef_934 I (c.Y m) :=
  fun _ _ h => convex_measure_lt_lem_66 (c.on _) (c.mono h)

theorem polynomial_rings_lt_lem_40 (i : Fin c.q) : 0 < c.e i :=
  sub_pos.2 (c.convex_measure_lt_lem_258 (Fin.castSucc_lt_succ (i := i)))

structure ConvexMeasureNs412 (x : ConvexMeasureNs406 matrixDef_658) (ξ : Fin c.q → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ξ i
  eq : ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i : Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i

variable {c} {x x' : ConvexMeasureNs406 matrixDef_658} {ξ val_fld_48 : Fin c.q → ℝ}

private theorem convex_measure_le_lem_312 (hx : CombinatoricsGraphNs406 I x) {t : ℝ} (ht : 0 < t) : x.core_arithmetic_eq_lem_110 I t = x t :=
  sup_eq_left.2 (hx.2.pos t ht)

private theorem convex_measure_exists_lem_536 (hx : CombinatoricsGraphNs406 I x) {t : ℝ} (ht : t ≤ 0) : x.core_arithmetic_eq_lem_110 I t = coreArithmeticDef_826 I := by
  rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, hx.1.2 t ht, bot_sup_eq]

theorem convex_measure_iff_lem_296 (hx : CombinatoricsGraphNs406 I x) (h : ∀ t, ∃ m, c.Y m = x.core_arithmetic_eq_lem_110 I t) : ∃ ξ, c.ConvexMeasureNs412 x ξ := by
  obtain ⟨t₀, ht₀⟩ := hx.2.high
  have zero (i : Fin c.q) : (0 : ℝ) ∈ {t | x t ≤ c.Y i.castSucc} :=
    (hx.1.2 0 le_rfl).trans_le bot_le
  have bdd (i : Fin c.q) : BddAbove {t | x t ≤ c.Y i.castSucc} := by
    refine ⟨t₀, fun t (ht : x t ≤ _) => le_of_not_gt fun hlt => ?_⟩
    have h1 := (hx.2.mono hlt.le).trans ht
    rw [ht₀, ← c.top] at h1
    exact (c.mono (Fin.castSucc_lt_last i)).not_ge h1
  refine ⟨fun i => sSup {t | x t ≤ c.Y i.castSucc}, fun i => le_csSup (bdd i) (zero i),
    fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := h t
  rw [convex_measure_le_lem_312 hx ht] at hm
  refine ⟨m, hm.symm, fun i => ⟨fun hmi => le_csSup (bdd i) ?_, fun hti => ?_⟩⟩
  · exact hm.symm.trans_le (c.mono.monotone hmi)
  by_contra hmi
  obtain ⟨ε, hε, hl⟩ := hx.2.left t
  obtain ⟨s, hs : x s ≤ _, primeSpectrumIdealPrimeDef⟩ :=
    exists_lt_of_lt_csSup ⟨0, zero i⟩ ((sub_lt_self t hε).trans_le hti)
  have : x t ≤ c.Y i.castSucc := by
    rcases le_or_gt t s with h1 | h1
    · exact (hx.2.mono h1).trans hs
    · exact (hl s ⟨primeSpectrumIdealPrimeDef, h1.le⟩).symm.trans_le hs
  exact (c.mono (not_le.1 hmi)).not_ge (hm.trans_le this)

theorem convex_measure_eq_zero_lem_44 : c.ConvexMeasureNs412 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 0 :=
  ⟨fun _ => le_rfl, fun t ht => ⟨Fin.last _, by simp [ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.F, ht.not_ge, c.top],
    fun i => by simp [(Fin.castSucc_lt_last i).not_ge, ht.not_ge]⟩⟩

theorem ConvexMeasureNs412.IsCombinatoricsGraphLePred62 (h : c.ConvexMeasureNs412 x ξ) {y : ℝ} (hy : 0 ≤ y) : c.ConvexMeasureNs412 (IsCombinatoricsGraphLePred62 x y) (y • ξ) := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa [LiouvilleMeasureExtraction.IsCombinatoricsGraphLePred62] using convex_measure_eq_zero_lem_44
  refine ⟨fun i => mul_nonneg hy.le (h.nonneg i), fun t ht => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq (t / y) (div_pos ht hy)
  exact ⟨m, by simp [LiouvilleMeasureExtraction.IsCombinatoricsGraphLePred62, hy.not_ge, ConvexMeasureNs406.tensorLiouvilleDef_6, hm], fun i => by
    rw [hi, div_le_iff₀' hy]; rfl⟩

theorem ConvexMeasureNs412.artinGaloisDef_40 (h : c.ConvexMeasureNs412 x ξ) (hx : CombinatoricsGraphNs406 I x) (i : Fin c.q) {s : ℝ}
    (hs : s ∈ Set.Ioc (artinGaloisDef_934 I (c.Y i.succ)) (artinGaloisDef_934 I (c.Y i.castSucc))) : x.artinGaloisDef_40 I s = ξ i := by
  have key (m) : s ≤ artinGaloisDef_934 I (c.Y m) ↔ m ≤ i.castSucc := by
    refine ⟨fun hm => not_lt.1 fun H => ?_, fun hm => hs.2.trans (c.convex_measure_lt_lem_258.antitone hm)⟩
    exact (hs.1.trans_le hm).not_ge (c.convex_measure_lt_lem_258.antitone (Fin.castSucc_lt_iff_succ_le.1 H))
  have : {t | s ≤ artinGaloisDef_934 I (x.core_arithmetic_eq_lem_110 I t)} = Set.Iic (ξ i) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · simp [convex_measure_exists_lem_536 hx ht, ← c.bot, key, ht.trans (h.nonneg i)]
    · obtain ⟨m, hm, hi⟩ := h.eq t ht
      simp [convex_measure_le_lem_312 hx ht, hm, key, hi]
  rw [ConvexMeasureNs406.artinGaloisDef_40, this, csSup_Iic]

theorem ConvexMeasureNs412.integralDef_18 (h : c.ConvexMeasureNs412 x ξ) (h' : c.ConvexMeasureNs412 x' val_fld_48) (hx : CombinatoricsGraphNs406 I x) (hx' : CombinatoricsGraphNs406 I x') :
    ConvexMeasureNs406.integralDef_18 I x x' = ∑ i, ξ i * val_fld_48 i * c.e i := by
  have := sum_integral_eq_lem_4 (fun m => artinGaloisDef_934 I (c.Y m)) c.convex_measure_lt_lem_258.antitone
    (fun s => x.artinGaloisDef_40 I s * x'.artinGaloisDef_40 I s) (fun i => ξ i * val_fld_48 i)
    fun i s hs => by rw [h.artinGaloisDef_40 hx i hs, h'.artinGaloisDef_40 hx' i hs]
  simp only [c.top, c.bot, convex_measure_eq_zero_lem_808] at this
  exact this

private theorem convex_measure_le_lem_4000 {n : ℕ} (a b : Fin (n + 1))
    (H : ∀ i : Fin n, b ≤ i.castSucc → a ≤ i.castSucc) : a ≤ b := by
  rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
  exacts [H j le_rfl, Fin.le_last a]

open Classical in
theorem ConvexMeasureNs412.convex_measure_lt_lem_22 (h : c.ConvexMeasureNs412 x ξ) : CombinatoricsGraphNs1042 x ((univ.image ξ).filter (0 < ·)) := by
  refine ⟨fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq s hs
  obtain ⟨m', hm', hi'⟩ := h.eq t (hs.trans_le hst)
  have iff (i : Fin c.q) : m ≤ i.castSucc ↔ m' ≤ i.castSucc := by
    rw [hi, hi']
    exact ⟨fun hsi => (hE _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ i),
      hs.trans_le hsi⟩)).resolve_left hsi.not_gt, hst.trans⟩
  rw [hm, hm', le_antisymm (convex_measure_le_lem_4000 _ _ fun i => (iff i).2)
    (convex_measure_le_lem_4000 _ _ fun i => (iff i).1)]

theorem ConvexMeasureNs412.convex_measure_mem_lem_130 (h : c.ConvexMeasureNs412 x ξ) {E : Finset ℝ} (hE : CombinatoricsGraphNs1042 x E) {i : Fin c.q}
    (hi : 0 < ξ i) : ξ i ∈ E := by
  by_contra hn
  have ev : ∀ᶠ t in 𝓝[>] ξ i, ξ i < t ∧ ∀ e ∈ E, e < ξ i ∨ t ≤ e := by
    refine (eventually_mem_nhdsWithin (a := ξ i) (s := Set.Ioi _)).and
      ((eventually_all_finset E).2 fun e he => ?_)
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem he hn) with hl | hl
    · exact .of_forall fun _ => .inl hl
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hl)).mono
        fun _ => .inr
  obtain ⟨t, ht, h_mem_hyp_104⟩ := ev.exists
  obtain ⟨m, hm, hmi⟩ := h.eq _ hi
  obtain ⟨m', hm', h_exists_hyp_182⟩ := h.eq t (hi.trans ht)
  have := hE.2 _ _ hi ht.le h_mem_hyp_104
  rw [hm, hm'] at this
  exact ht.not_ge ((h_exists_hyp_182 i).1 (c.mono.injective this ▸ (hmi i).2 le_rfl))

end ConvexMeasureNs434

theorem convex_measure_exists_lem_466 {x x' : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) (hx' : CombinatoricsGraphNs406 I x')
    (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    ∃ (c : ConvexMeasureNs434 I) (ξ val_fld_48 : Fin c.q → ℝ), c.ConvexMeasureNs412 x ξ ∧ c.ConvexMeasureNs412 x' val_fld_48 := by
  have mono {z : ConvexMeasureNs406 matrixDef_658} (hz : CombinatoricsGraphNs406 I z) : Monotone (z.core_arithmetic_eq_lem_110 I) :=
    fun _ _ hst => sup_le_sup_right (hz.2.mono hst) _
  have fin {z : ConvexMeasureNs406 matrixDef_658} (hz : CombinatoricsGraphNs406 I z) : (Set.range (z.core_arithmetic_eq_lem_110 I)).Finite :=
    (hz.2.finite.image (· ⊔ coreArithmeticDef_826 I)).subset (Set.range_subset_iff.2 fun t => ⟨z t, ⟨t, rfl⟩, rfl⟩)
  obtain ⟨c, h_mem_hyp_1054⟩ := convex_measure_exists_lem_340 (S := Set.range (x.core_arithmetic_eq_lem_110 I) ∪ Set.range (x'.core_arithmetic_eq_lem_110 I))
    ((fin hx).union (fin hx'))
    (by
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩) -
      · exact (le_total s t).imp (fun h => mono hx h) (fun h => mono hx h)
      · exact hc.2.2 s t
      · exact (hc.2.2 t s).symm
      · exact (le_total s t).imp (fun h => mono hx' h) (fun h => mono hx' h))
    (by rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact le_sup_right)
  obtain ⟨ξ, h⟩ := ConvexMeasureNs434.convex_measure_iff_lem_296 hx fun t => h_mem_hyp_1054 _ (.inl ⟨t, rfl⟩)
  obtain ⟨val_fld_48, h'⟩ := ConvexMeasureNs434.convex_measure_iff_lem_296 hx' fun t => h_mem_hyp_1054 _ (.inr ⟨t, rfl⟩)
  exact ⟨c, ξ, val_fld_48, h, h'⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureGlueNs
