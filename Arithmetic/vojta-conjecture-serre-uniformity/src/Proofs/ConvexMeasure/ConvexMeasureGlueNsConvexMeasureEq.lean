module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLt
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiMatrixLinearStruct4
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureGlueNs
variable {I : Finset matrixDef_658}

theorem convex_measure_eq_zero_lem_808 (I : Finset matrixDef_658) : artinGaloisDef_934 I (⊤ : ConvexMeasureNs106 matrixDef_658) = 0 := by
  rw [artinGaloisDef_934]
  refine Finset.expect_eq_zero fun a _ => ?_
  simp

open Classical in
private theorem convex_measure_lt_lem_380 (Y : ConvexMeasureNs106 matrixDef_658) (a : MatrixLinearStruct4 I) :
    (0 : ℝ) < dens (univ.filter fun b : MatrixLinearStruct4 I => Y (extend_2 I a) (extend_2 I b)) := by
  have : (univ.filter fun b : MatrixLinearStruct4 I => Y (extend_2 I a) (extend_2 I b)).Nonempty := ⟨a, by simp⟩
  exact_mod_cast this.dens_pos

private theorem combinatorics_graph_eq_lem_6248 (ω : ConvexMeasureStruct2 matrixDef_658) : coreArithmeticDef_826 I ω (extend_2 I fun n => ω n) :=
  CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => by simp [extend_2, hn]

theorem convex_measure_lt_lem_66 {Y Y' : ConvexMeasureNs106 matrixDef_658} (hY : Y.ArtinGaloisNs2186 I) (h : Y < Y') : artinGaloisDef_934 I Y' < artinGaloisDef_934 I Y := by
  classical
  have hsub : ∀ a : MatrixLinearStruct4 I, (univ.filter fun b : MatrixLinearStruct4 I => Y (extend_2 I a) (extend_2 I b)) ⊆
      univ.filter fun b : MatrixLinearStruct4 I => Y' (extend_2 I a) (extend_2 I b) := fun a b hb => by
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact h.le hb
  obtain ⟨ω, ω', h', hn⟩ : ∃ ω ω', Y' ω ω' ∧ ¬Y ω ω' := by
    by_contra hc
    push Not at hc
    exact h.not_ge fun _ _ e => hc _ _ e
  have hY' : Y'.ArtinGaloisNs2186 I := le_trans hY h.le
  rw [artinGaloisDef_934, artinGaloisDef_934]
  refine Finset.expect_lt_expect (fun a _ => ?_) ⟨fun n => ω n, mem_univ _, ?_⟩
  · refine neg_le_neg (Real.log_le_log (convex_measure_lt_lem_380 Y a) ?_)
    exact_mod_cast dens_le_dens (hsub a)
  · refine neg_lt_neg (Real.log_lt_log (convex_measure_lt_lem_380 Y _) ?_)
    have : (univ.filter fun b : MatrixLinearStruct4 I => Y (extend_2 I fun n => ω n) (extend_2 I b)) ⊂
        univ.filter fun b : MatrixLinearStruct4 I => Y' (extend_2 I fun n => ω n) (extend_2 I b) := by
      refine (ssubset_iff_of_subset (hsub _)).2 ⟨fun n => ω' n, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact Y'.trans (Y'.symm (hY' (combinatorics_graph_eq_lem_6248 ω))) (Y'.trans h' (hY' (combinatorics_graph_eq_lem_6248 ω')))
      · simp only [mem_filter, mem_univ, true_and]
        exact fun e => hn (Y.trans (hY (combinatorics_graph_eq_lem_6248 ω)) (Y.trans e (Y.symm (hY (combinatorics_graph_eq_lem_6248 ω')))))
    exact_mod_cast dens_lt_dens this

theorem sum_integral_eq_lem_4 {q : ℕ} (E : Fin (q + 1) → ℝ) (hE : Antitone E) (f : ℝ → ℝ) (c : Fin q → ℝ)
    (hf : ∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) :
    ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) := by
  have hle : ∀ i : Fin q, E i.succ ≤ E i.castSucc := fun i => hE Fin.castSucc_lt_succ.le
  have hint : ∀ i : Fin q, IntervalIntegrable f volume (E i.castSucc) (E i.succ) := fun i => by
    refine IntervalIntegrable.symm ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hle i)]
    exact (integrableOn_const (by simp)).congr_fun (fun h hh => (hf i h hh).symm) measurableSet_Ioc
  have zmodDef_48 : ∀ i : Fin q, ∫ h in E i.castSucc..E i.succ, f h = -(c i * (E i.castSucc - E i.succ)) := fun i => by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (hle i),
      setIntegral_congr_fun measurableSet_Ioc (hf i), setIntegral_const, Real.volume_real_Ioc_of_le (hle i),
      smul_eq_mul, mul_comm]
  let a : ℕ → ℝ := fun k => if h : k < q + 1 then E ⟨k, h⟩ else 0
  have ha : ∀ i : Fin q, a i = E i.castSucc ∧ a (i + 1) = E i.succ := fun i =>
    ⟨dite_eq_left (by omega), dite_eq_left (by omega)⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f) (a := a) (n := q)
    fun k hk => by
      rw [(ha ⟨k, hk⟩).1, (ha ⟨k, hk⟩).2]
      exact hint _
  rw [Finset.sum_range, show a 0 = E 0 from dite_eq_left (by omega),
    show a q = E (Fin.last q) from dite_eq_left (by omega)] at hsum
  rw [intervalIntegral.integral_symm, ← hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(ha i).1, (ha i).2, zmodDef_48, neg_neg]

structure ConvexMeasureNs434 (I : Finset matrixDef_658) where
  q : ℕ
  Y : Fin (q + 1) → ConvexMeasureNs106 matrixDef_658
  mono : StrictMono Y
  bot : Y 0 = coreArithmeticDef_826 I
  top : Y (Fin.last q) = ⊤

theorem convex_measure_exists_lem_340 {S : Set (ConvexMeasureNs106 matrixDef_658)} (hS : S.Finite) (hc : IsChain (· ≤ ·) S) (hI : ∀ Y ∈ S, ConvexMeasureNs106.ArtinGaloisNs2186 Y I) :
    ∃ c : ConvexMeasureNs434 I, ∀ Y ∈ S, ∃ m, c.Y m = Y := by
  classical
  let T : Set (ConvexMeasureNs106 matrixDef_658) := insert (coreArithmeticDef_826 I) (insert ⊤ S)
  have hon : ∀ Y ∈ T, coreArithmeticDef_826 I ≤ Y := by
    rintro Y (rfl | rfl | hY)
    exacts [le_rfl, le_top, hI Y hY]
  have hT : IsChain (· ≤ ·) T :=
    (hc.insert fun _ _ _ => .inr le_top).insert fun Y hY _ => .inl (hon Y (.inr hY))
  have : Fintype T := ((hS.insert _).insert _).fintype
  let : LinearOrder T := hT.lt_of_le.linearOrder
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card T = q + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨⟨_, .inl rfl⟩⟩).ne'
  let σ := monoEquivOfFin T hq
  have hm : StrictMono fun m => (σ m : ConvexMeasureNs106 matrixDef_658) := fun _ _ h => σ.strictMono h
  have hs : ∀ Y ∈ T, ∃ m, (σ m : ConvexMeasureNs106 matrixDef_658) = Y := fun Y hY => ⟨σ.symm ⟨Y, hY⟩, by simp⟩
  refine ⟨⟨q, fun m => σ m, hm, le_antisymm ?_ (hon _ (σ 0).2), top_le_iff.1 ?_⟩, fun Y hY => hs Y (.inr (.inr hY))⟩
  · obtain ⟨m, e⟩ := hs _ (.inl rfl)
    exact e ▸ hm.monotone (Fin.zero_le m)
  · obtain ⟨m, e⟩ := hs ⊤ (.inr (.inl rfl))
    exact e ▸ hm.monotone (Fin.le_last m)

namespace ConvexMeasureNs434
variable (c : ConvexMeasureNs434 I)

theorem on (m : Fin (c.q + 1)) : (c.Y m).ArtinGaloisNs2186 I := c.bot.ge.trans (c.mono.monotone (Fin.zero_le m))

def e (i : Fin c.q) : ℝ := artinGaloisDef_934 I (c.Y i.castSucc) - artinGaloisDef_934 I (c.Y i.succ)

theorem convex_measure_lt_lem_258 : StrictAnti fun m => artinGaloisDef_934 I (c.Y m) := fun m _ h => convex_measure_lt_lem_66 (c.on m) (c.mono h)

theorem polynomial_rings_lt_lem_40 (i : Fin c.q) : 0 < c.e i := sub_pos.2 (c.convex_measure_lt_lem_258 Fin.castSucc_lt_succ)

structure ConvexMeasureNs412 (x : ConvexMeasureNs406 matrixDef_658) (ξ : Fin c.q → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ξ i
  eq : ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i : Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i

variable {c} {x x' : ConvexMeasureNs406 matrixDef_658} {ξ val_fld_48 : Fin c.q → ℝ}

private theorem convex_measure_le_lem_312 (hx : CombinatoricsGraphNs406 I x) {t : ℝ} (ht : 0 < t) : x.core_arithmetic_eq_lem_110 I t = x t := sup_eq_left.2 (hx.2.pos t ht)

private theorem convex_measure_exists_lem_536 (hx : CombinatoricsGraphNs406 I x) {t : ℝ} (ht : t ≤ 0) : x.core_arithmetic_eq_lem_110 I t = coreArithmeticDef_826 I := by
  rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, hx.1.2 t ht, bot_sup_eq]

theorem convex_measure_iff_lem_296 (hx : CombinatoricsGraphNs406 I x) (h : ∀ t, ∃ m, c.Y m = x.core_arithmetic_eq_lem_110 I t) : ∃ ξ, c.ConvexMeasureNs412 x ξ := by
  have key : ∀ i : Fin c.q, ∃ ξ, 0 ≤ ξ ∧ ∀ t, x t ≤ c.Y i.castSucc ↔ t ≤ ξ := fun i => by
    let S := {t | x t ≤ c.Y i.castSucc}
    have h0 : (0 : ℝ) ∈ S := (hx.1.2 0 le_rfl).le.trans bot_le
    obtain ⟨T, hT⟩ := hx.2.high
    have hb : BddAbove S := ⟨T, fun t ht => le_of_not_gt fun hlt => by
      have := (hT.ge.trans (hx.2.mono hlt.le)).trans ht
      rw [← c.top] at this
      exact (c.mono (Fin.castSucc_lt_last i)).not_ge this⟩
    refine ⟨sSup S, le_csSup hb h0, fun t => ⟨fun ht => le_csSup hb ht, fun ht => ?_⟩⟩
    obtain ⟨ε, hε, hl⟩ := hx.2.left (sSup S)
    obtain ⟨s, hs, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (sub_lt_self (sSup S) hε)
    exact (hx.2.mono ht).trans ((hl s ⟨hlt, le_csSup hb hs⟩).ge.trans hs)
  choose ξ h0 hξ using key
  refine ⟨ξ, h0, fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := h t
  rw [convex_measure_le_lem_312 hx ht] at hm
  exact ⟨m, hm.symm, fun i => by rw [← hξ, ← hm, c.mono.le_iff_le]⟩

theorem convex_measure_eq_zero_lem_44 : c.ConvexMeasureNs412 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 0 where
  nonneg _ := le_rfl
  eq t ht := ⟨Fin.last _, by rw [CombinatoricsGraphNs422.combinatorics_graph_le_lem, ite_eq_right ht.not_ge, c.top], fun i =>
    iff_of_false (Fin.castSucc_lt_last i).not_ge ht.not_ge⟩

theorem ConvexMeasureNs412.IsCombinatoricsGraphLePred62 (h : c.ConvexMeasureNs412 x ξ) {y : ℝ} (hy : 0 ≤ y) : c.ConvexMeasureNs412 (IsCombinatoricsGraphLePred62 x y) (y • ξ) := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [zero_smul, LiouvilleMeasureExtraction.IsCombinatoricsGraphLePred62, ite_eq_left le_rfl]
    exact convex_measure_eq_zero_lem_44
  rw [LiouvilleMeasureExtraction.IsCombinatoricsGraphLePred62, ite_eq_right hy.not_ge]
  refine ⟨fun i => mul_nonneg hy.le (h.nonneg i), fun t ht => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq (t / y) (div_pos ht hy)
  exact ⟨m, hm, fun i => by rw [hi, div_le_iff₀' hy, Pi.smul_apply, smul_eq_mul]⟩

theorem ConvexMeasureNs412.artinGaloisDef_40 (h : c.ConvexMeasureNs412 x ξ) (hx : CombinatoricsGraphNs406 I x) (i : Fin c.q) {s : ℝ}
    (hs : s ∈ Set.Ioc (artinGaloisDef_934 I (c.Y i.succ)) (artinGaloisDef_934 I (c.Y i.castSucc))) : x.artinGaloisDef_40 I s = ξ i := by
  have key : ∀ m, s ≤ artinGaloisDef_934 I (c.Y m) ↔ m ≤ i.castSucc := fun m =>
    ⟨fun hm => le_of_not_gt fun hlt => (hm.trans (c.convex_measure_lt_lem_258.antitone
      (Fin.castSucc_lt_iff_succ_le.1 hlt))).not_gt hs.1, fun hm => hs.2.trans (c.convex_measure_lt_lem_258.antitone hm)⟩
  have : {t | s ≤ artinGaloisDef_934 I (x.core_arithmetic_eq_lem_110 I t)} = Set.Iic (ξ i) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · rw [Set.mem_ofPred, convex_measure_exists_lem_536 hx ht, ← c.bot, key]
      exact iff_of_true (Fin.zero_le _) (ht.trans (h.nonneg i))
    · obtain ⟨m, hm, hi⟩ := h.eq t ht
      rw [Set.mem_ofPred, convex_measure_le_lem_312 hx ht, hm, key, hi, Set.mem_Iic]
  rw [ConvexMeasureNs406.artinGaloisDef_40, this, csSup_Iic]

theorem ConvexMeasureNs412.integralDef_18 (h : c.ConvexMeasureNs412 x ξ) (h' : c.ConvexMeasureNs412 x' val_fld_48) (hx : CombinatoricsGraphNs406 I x) (hx' : CombinatoricsGraphNs406 I x') :
    ConvexMeasureNs406.integralDef_18 I x x' = ∑ i, ξ i * val_fld_48 i * c.e i := by
  have := sum_integral_eq_lem_4 (fun m => artinGaloisDef_934 I (c.Y m)) c.convex_measure_lt_lem_258.antitone
    (fun s => x.artinGaloisDef_40 I s * x'.artinGaloisDef_40 I s) (fun i => ξ i * val_fld_48 i) fun i s hs => by
      rw [h.artinGaloisDef_40 hx i hs, h'.artinGaloisDef_40 hx' i hs]
  rw [c.top, c.bot, convex_measure_eq_zero_lem_808] at this
  exact this

open Classical in
theorem ConvexMeasureNs412.convex_measure_lt_lem_22 (h : c.ConvexMeasureNs412 x ξ) : CombinatoricsGraphNs1042 x ((univ.image ξ).filter (0 < ·)) := by
  refine ⟨fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq s hs
  obtain ⟨m', hm', hi'⟩ := h.eq t (hs.trans_le hst)
  have key : ∀ i : Fin c.q, m ≤ i.castSucc ↔ m' ≤ i.castSucc := fun i => by
    rw [hi, hi']
    refine ⟨fun hle => ?_, hst.trans⟩
    exact (hE (ξ i) (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ i), hs.trans_le hle⟩)).resolve_left hle.not_gt
  have hmm : m = m' := by
    rcases m.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl <;> rcases m'.eq_castSucc_or_eq_last with ⟨i', rfl⟩ | rfl
    · exact le_antisymm ((key i').2 le_rfl) ((key i).1 le_rfl)
    · exact absurd ((key i).1 le_rfl) (Fin.castSucc_lt_last i).not_ge
    · exact absurd ((key i').2 le_rfl) (Fin.castSucc_lt_last i').not_ge
    · rfl
  rw [hm, hm', hmm]

theorem ConvexMeasureNs412.convex_measure_mem_lem_130 (h : c.ConvexMeasureNs412 x ξ) {E : Finset ℝ} (hE : CombinatoricsGraphNs1042 x E) {i : Fin c.q} (hi : 0 < ξ i) :
    ξ i ∈ E := by
  by_contra hn
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝[>] ξ i, ∀ e ∈ E, e < ξ i ∨ t ≤ e := (eventually_all_finset E).2 fun e he => by
    rcases lt_trichotomy e (ξ i) with hlt | rfl | hlt
    · exact .of_forall fun _ => .inl hlt
    · exact absurd he hn
    · exact (eventually_le_nhds hlt).filter_mono nhdsWithin_le_nhds |>.mono fun _ ht => .inr ht
  obtain ⟨t, ht, hlt⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12.and self_mem_nhdsWithin).exists
  have hlt : ξ i < t := hlt
  obtain ⟨m, hm, h₁⟩ := h.eq _ hi
  obtain ⟨m', hm', h₂⟩ := h.eq t (hi.trans hlt)
  have hmm : m = m' := c.mono.injective (by rw [← hm, ← hm', hE.2 _ t hi hlt.le ht])
  exact hlt.not_ge ((h₂ i).1 (hmm ▸ (h₁ i).2 le_rfl))

end ConvexMeasureNs434

theorem convex_measure_exists_lem_466 {x x' : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) (hx' : CombinatoricsGraphNs406 I x') (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    ∃ (c : ConvexMeasureNs434 I) (ξ val_fld_48 : Fin c.q → ℝ), c.ConvexMeasureNs412 x ξ ∧ c.ConvexMeasureNs412 x' val_fld_48 := by
  have hfin : ∀ {x : ConvexMeasureNs406 matrixDef_658}, CombinatoricsGraphNs406 I x → (Set.range (x.core_arithmetic_eq_lem_110 I)).Finite := fun {x} hx =>
    (hx.2.finite.image (· ⊔ coreArithmeticDef_826 I)).subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩)
  obtain ⟨c, hS⟩ := convex_measure_exists_lem_340 (I := I) ((hfin hx).union (hfin hx'))
    (by
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩) -
      exacts [hx.combinatorics_graph_le_lem_182.2.2 s t, hc.2.2 s t, (hc.2.2 t s).symm, hx'.combinatorics_graph_le_lem_182.2.2 s t])
    (by rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> exact le_sup_right)
  obtain ⟨ξ, hξ⟩ := ConvexMeasureNs434.convex_measure_iff_lem_296 hx fun t => hS _ (.inl ⟨t, rfl⟩)
  obtain ⟨val_fld_48, h_step_hyp_30254⟩ := ConvexMeasureNs434.convex_measure_iff_lem_296 hx' fun t => hS _ (.inr ⟨t, rfl⟩)
  exact ⟨c, ξ, val_fld_48, hξ, h_step_hyp_30254⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureGlueNs
