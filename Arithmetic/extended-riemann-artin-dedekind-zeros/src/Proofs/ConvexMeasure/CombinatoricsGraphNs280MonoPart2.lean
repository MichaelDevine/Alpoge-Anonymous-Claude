module
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraph2Part2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs280AbelianHeightsEqPart2

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs280
open ConvexMeasureNs406 ComplexAnalyticNs196
set_option warn.classDefReducibility false

section General
variable {N N' : Type} [ConvexMeasureTypeclass N] [DecidableEq N] [ConvexMeasureTypeclass N'] [DecidableEq N'] {I : Finset N}
  {J : Finset N'} {x : ConvexMeasureNs406 N} {A A' : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N}

def monoDef (A : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) (x : ConvexMeasureNs406 N) : ConvexMeasureNs406 N' := core_arithmetic_prop_lem_2 fun t => Setoid.comap A (x t)

omit [DecidableEq N] [DecidableEq N'] in
theorem matrix_le_lem_8 (A : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) : Monotone (Setoid.comap A : ConvexMeasureNs106 N → ConvexMeasureNs106 N') :=
  fun _ _ h _ _ hab => h hab

private theorem convex_measure_eq_lem_3216 {M : Type} [ConvexMeasureTypeclass M] {K : Finset M} {u v : ConvexMeasureStruct2 M} :
    coreArithmeticDef_826 K u v ↔ (fun n : K => u n) = fun n : K => v n := Iff.rfl

omit [DecidableEq N] [DecidableEq N'] in
private theorem convex_measure_lt_lem_186 (A : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) : Setoid.comap A (⊤ : ConvexMeasureNs106 N) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => trivial

omit [DecidableEq N] [DecidableEq N'] in
private theorem convex_measure_le_lem_2580 {t : ℝ} (ht : 0 < t) : monoDef A x t = Setoid.comap A (x t) :=
  mono_exists_lem _ ht

omit [DecidableEq N] in
theorem convex_measure_prop_lem_1408 (h : x.ConvexMeasureNs1992 I) (hA : coreArithmeticDef_826 J ≤ Setoid.comap A (coreArithmeticDef_826 I)) :
    (monoDef A x).Chain2 ∧ (monoDef A x).ConvexMeasureNs1992 J :=
  convex_measure_prop_of_mono_lem_2 ((matrix_le_lem_8 A).comp h.mono)
    ((h.finite.image _).subset (Set.range_comp (Setoid.comap A) x).le)
    (fun t => (h.left t).imp fun _ ⟨hε, hs⟩ =>
      ⟨hε, fun s hs' => congrArg (Setoid.comap A) (hs s hs')⟩)
    (h.high.imp fun _ ht => (congrArg _ ht).trans (convex_measure_lt_lem_186 A))
    fun t ht => hA.trans (matrix_le_lem_8 A (h.pos t ht))

theorem combinatorics_graph_eq_lem_4112 (I : Finset N) (b : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N))) :
    (fun n : I => extend_2 I b n) = b := by
  funext n
  simp [extend_2]

theorem convex_measure_iff_lem_154 {ω : ConvexMeasureStruct2 N} {b : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N))} :
    coreArithmeticDef_826 I ω (extend_2 I b) ↔ (fun n : I => ω n) = b := by
  rw [convex_measure_eq_lem_3216, combinatorics_graph_eq_lem_4112]

theorem combinatorics_graph_eq_lem_6248 (I : Finset N) (ω : ConvexMeasureStruct2 N) : coreArithmeticDef_826 I ω (extend_2 I fun n => ω n) :=
  convex_measure_iff_lem_154.2 rfl

omit [DecidableEq N] in
theorem convex_measure_eq_lem_2296 (J : Finset N') (A : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) (Y : ConvexMeasureNs106 N) :
    artinGaloisDef_934 J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (extend_2 J a)) :=
  (combinatorics_graph_eq_lem_270 J _).trans (convex_measure_eq_lem_5230 fun _ _ => by
    simp only [Quotient.eq]
    rfl)

omit [DecidableEq N] in
theorem convex_measure_eq_lem_1428 (J : Finset N') (A A' : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) (Y : ConvexMeasureNs106 N) :
    artinGaloisDef_934 J (Setoid.comap A Y ⊓ Setoid.comap A' Y) - artinGaloisDef_934 J (Setoid.comap A' Y) =
      IsConvexMeasureLePred86 (fun a => Quotient.mk Y (A (extend_2 J a))) fun a => Quotient.mk Y (A' (extend_2 J a)) := by
  rw [convex_measure_eq_lem_2296 J A' Y, combinatorics_graph_eq_lem_270, IsConvexMeasureLePred86]
  congr 1
  exact convex_measure_eq_lem_5230 fun _ _ => by
    simp only [Prod.ext_iff, Quotient.eq]
    rfl

theorem convex_measure_exists_lem_18 (I : Finset N) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (J : Finset N')
    (A A' : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) (Y : ConvexMeasureNs106 N), Y.ArtinGaloisNs2186 I → convexMeasureDef_588 J (fun ω => ¬ coreArithmeticDef_826 I (A ω) (A' ω)) ≤ δ →
      abelian_heights_eq_lem_3072 J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hF⟩ := CombinatoricsGraphStruct20 (Fintype.card ((n : I) → Fin (ConvexMeasureTypeclass.size (n : N))))
    (pow_pos (half_pos hε) 2)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have key : ∀ B B' : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N, convexMeasureDef_588 J (fun ω => ¬ coreArithmeticDef_826 I (B ω) (B' ω)) ≤ δ →
      √(artinGaloisDef_934 J (Setoid.comap B Y ⊓ Setoid.comap B' Y) - artinGaloisDef_934 J (Setoid.comap B' Y)) ≤ ε / 2 := by
    intro B B' hB
    rw [convex_measure_eq_lem_1428, Real.sqrt_le_left (half_pos hε).le]
    exact (hF _ _ (Finset.univ.image fun b => Quotient.mk Y (extend_2 I b))
      (Finset.card_image_le.trans_eq Finset.card_univ)
      (fun a => Finset.mem_image.2 ⟨fun n : I => B (extend_2 J a) n, Finset.mem_univ _,
        (Quotient.sound (hY (combinatorics_graph_eq_lem_6248 I _))).symm⟩)
      ((convex_measure_iff_lem_124 fun _ h hf => h (Quotient.sound (hY hf))).trans hB))
  have h2 := key A' A ((convex_measure_eq_zero_lem_322 fun _ => not_congr ⟨(coreArithmeticDef_826 I).symm, (coreArithmeticDef_826 I).symm⟩).trans_le hp)
  rw [inf_comm] at h2
  unfold abelian_heights_eq_lem_3072
  linarith [key A A' hp]

theorem convex_measure_exists_lem_392 (m : ConvexMeasureNs2058 N') (h : x.ConvexMeasureNs1992 I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J : Finset N') (A A' : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N),
      coreArithmeticDef_826 J ≤ Setoid.comap A (coreArithmeticDef_826 I) → coreArithmeticDef_826 J ≤ Setoid.comap A' (coreArithmeticDef_826 I) →
      convexMeasureDef_588 J (fun ω => ¬ coreArithmeticDef_826 I (A ω) (A' ω)) ≤ δ →
      dist (m.F (monoDef A x)) (m.F (monoDef A' x)) ≤ ε := by
  obtain ⟨t₀, ht₀⟩ := h.high
  have hT : (0 : ℝ) < max t₀ 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, hg⟩ := convex_measure_exists_lem_18 (N' := N') I (div_pos hε hT)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  obtain ⟨c, o⟩ := convex_measure_prop_lem_1408 h hA
  obtain ⟨c', o'⟩ := convex_measure_prop_lem_1408 h hA'
  refine (convex_measure_le_lem_42 m (T := max t₀ 1) (ε := ε / max t₀ 1) c c' o o' hT.le (fun t ht => ?_)
    fun t ht => ?_).trans_eq (by field_simp)
  · simp only [convex_measure_le_lem_2580 (hT.trans ht), convex_measure_lt_lem_186,
      top_unique (ht₀.symm.trans_le (h.mono ((le_max_left _ _).trans ht.le)))]
  · simp only [convex_measure_le_lem_2580 ht]
    exact hg J A A' (x t) (h.pos t ht) hp

omit [DecidableEq N] [DecidableEq N'] in
theorem convex_measure_eq_lem_7282 (A : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) (g : Equiv.Perm (ConvexMeasureStruct2 N')) (x : ConvexMeasureNs406 N) :
    (monoDef A x).move g = monoDef (A ∘ g.symm) x := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [ConvexMeasureNs406.move, monoDef, core_arithmetic_prop_lem_2, ite_eq_left ht]
    exact eq_bot_iff.2 fun a b h => g.symm.injective h
  · simp only [ConvexMeasureNs406.move, monoDef, core_arithmetic_prop_lem_2, ite_eq_right ht]
    rfl

theorem log_card_le_lem_120 (J : Finset N') (A : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) {Y : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I) :
    artinGaloisDef_934 J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n : I) → Fin (ConvexMeasureTypeclass.size (n : N)))) := by
  rw [convex_measure_eq_lem_2296]
  exact (convex_measure_iff_lem_152 (Z := fun a => fun n : I => A (extend_2 J a) n)
    fun a a' h => Quotient.sound (hY h)).trans (log_card_sum_le_lem_20 _)

theorem integral_eq_lem_144 (hx : x.Chain2) (h : x.ConvexMeasureNs1992 I) {x' : ConvexMeasureNs406 N} (hx' : x'.Chain2) (h' : x'.ConvexMeasureNs1992 I)
    {L : ℝ} (hL : ∀ t, 0 < t → artinGaloisDef_934 I (x t) ≤ L) :
    integralDef_18 I x x' = ∫ r in Set.Ioc 0 L, sSup (InjSurjStruct I x r) * sSup (InjSurjStruct I x' r) := by
  have off : ∀ M, ∀ r ∈ Set.Ioc 0 M \ Set.Ioc 0 (min L (artinGaloisDef_934 I (coreArithmeticDef_826 I))),
      sSup (InjSurjStruct I x r) * sSup (InjSurjStruct I x' r) = 0 := fun M r hr => by
    rw [Set.eq_empty_of_forall_notMem (s := InjSurjStruct I x r) fun t ⟨ht, log_height_finrank_eq_zero_of_mvpoly_poly_lem⟩ => hr.2 ⟨hr.1.1,
      le_min (log_height_finrank_eq_zero_of_mvpoly_poly_lem.trans (hL t ht)) (log_height_finrank_eq_zero_of_mvpoly_poly_lem.trans (combinatorics_graph_eq_zero_lem_470 I (h.pos t ht)))⟩, Real.sSup_empty, zero_mul]
  rw [integralDef_18, intervalIntegral.integral_of_le (log_le_lem_810 _ _)]
  calc _ = ∫ r in Set.Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I)), sSup (InjSurjStruct I x r) * sSup (InjSurjStruct I x' r) :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr => by
          simp only [zmod_eq_lem_874 hx h hr.1, zmod_eq_lem_874 hx' h' hr.1]
    _ = _ := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_right _ _)) (off _),
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
          (Set.Ioc_subset_Ioc_right (min_le_left _ _)) (off _)]

theorem mono_le_lem_78 (h : x.ConvexMeasureNs1992 I) :
    AntitoneOn (fun r => sSup (InjSurjStruct I x r)) (Set.Ioi 0) := by
  intro r hr r' _ hrr'
  dsimp only
  rcases (InjSurjStruct I x r').eq_empty_or_nonempty with e | e
  · rw [e, Real.sSup_empty]
    exact convex_measure_le_lem_3556 r
  · exact csSup_le_csSup (convex_measure_eq_lem_2934 h hr) e fun t ht => ⟨ht.1, hrr'.trans ht.2⟩

theorem convex_measure_le_of_mono_lem_4 (h : Monotone x) {T : ℝ} (h₀ : 0 ≤ T) (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) :
    sSup (InjSurjStruct I x r) ≤ T :=
  Real.sSup_le (fun _ ht => convex_measure_le_of_mono_lem_2 h hT hr ht) h₀

private def convexMeasureDef_602 (J : Finset N') (e : Equiv.Perm ((n : J) → Fin (ConvexMeasureTypeclass.size (n : N')))) :
    Equiv.Perm (ConvexMeasureStruct2 N') where
  toFun ω n := if hn : n ∈ J then e (fun m : J => ω m) ⟨n, hn⟩ else ω n
  invFun ω n := if hn : n ∈ J then e.symm (fun m : J => ω m) ⟨n, hn⟩ else ω n
  left_inv ω := funext fun n => by by_cases hn : n ∈ J <;> simp [hn]
  right_inv ω := funext fun n => by by_cases hn : n ∈ J <;> simp [hn]

private theorem convex_measure_eq_lem_7304 (e : Equiv.Perm ((n : J) → Fin (ConvexMeasureTypeclass.size (n : N'))))
    (ω : ConvexMeasureStruct2 N') :
    (fun m : J => convexMeasureDef_602 J e ω m) = e fun m : J => ω m := funext fun m => dite_eq_left m.2

theorem abs_eq_of_sum_lem_8 (A : ConvexMeasureStruct2 N' → ConvexMeasureStruct2 N) (hA' : coreArithmeticDef_826 J ≤ Setoid.comap A' (coreArithmeticDef_826 I)) :
    ∃ h, Renaming h J ∧ convexMeasureDef_588 J (fun ω => ¬ coreArithmeticDef_826 I (A ω) (A' (h.symm ω))) ≤
      ∑ b : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N)),
        |card_abs_prod_le_lem (fun a => (fun n : I => A (extend_2 J a) n) = b) -
          card_abs_prod_le_lem fun a => (fun n : I => A' (extend_2 J a) n) = b| := by
  obtain ⟨e, he⟩ := abs_sum_ne_lem_2 (fun a => fun n : I => A (extend_2 J a) n)
    fun a => fun n : I => A' (extend_2 J a) n
  refine ⟨convexMeasureDef_602 J e.symm, ⟨fun ω => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun n hn => dite_eq_right hn, fun ω ω' hω =>
    convex_measure_eq_lem_3216.2 (by rw [convex_measure_eq_lem_7304, convex_measure_eq_lem_7304, convex_measure_eq_lem_3216.1 hω])⟩,
    (convex_measure_eq_zero_lem_322 fun a => ?_).trans_le he⟩
  have h1 : coreArithmeticDef_826 I (A' ((convexMeasureDef_602 J e.symm).symm (extend_2 J a))) (A' (extend_2 J (e a))) :=
    hA' (convex_measure_iff_lem_154.2 ((convex_measure_eq_lem_7304 e _).trans (congrArg e (combinatorics_graph_eq_lem_4112 J a))))
  dsimp only
  rw [convex_measure_eq_lem_3216, convex_measure_eq_lem_3216.1 h1, eq_comm]

private theorem convex_measure_eq_lem_4104 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (u : ConvexMeasureStruct2 N)
    (b : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N))) :
    (fun n : I => g.symm u n) = b ↔ (fun n : I => u n) = fun n : I => g (extend_2 I b) n := by
  have key : ∀ v : ConvexMeasureStruct2 N, (fun n : I => v n) = fun n : I => g (extend_2 I fun n : I => g.symm v n) n :=
    fun v => by
      have := hg.2 _ _ (combinatorics_graph_eq_lem_6248 I (g.symm v))
      rwa [Equiv.apply_symm_apply] at this
  have inj : Function.Injective fun c => fun n : I => g (extend_2 I c) n :=
    Finite.injective_iff_surjective.2 fun d => ⟨_, (key _).symm.trans (combinatorics_graph_eq_lem_4112 I d)⟩
  exact ⟨fun hb => hb ▸ key u, fun hu => inj ((key u).symm.trans hu)⟩
end General

variable {I : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16}

theorem sum_lt_lem_6 (k : ℕ) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : x.pull k = monoDef (CombinatoricsGraphNs16.approx k) x := rfl

theorem disjoint_eq_lem_54 (k : ℕ) (h : x.ConvexMeasureNs1992 I) : (x.pull k).Chain2 ∧ (x.pull k).ConvexMeasureNs1992 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) :=
  convex_measure_prop_lem_1408 h (combinatorics_graph_le_lem_500 subset_rfl)

theorem tendsto_card_eq_lem (I : Finset CombinatoricsGraphNs16) (b : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))) :
    Tendsto (fun k => card_abs_prod_le_lem fun a => (fun n : I => CombinatoricsGraphNs16.approx k (extend_2 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) a) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))))) := by
  simpa only [convexMeasureDef_588, convex_measure_iff_lem_154] using tendsto_card_eq_lem_6 I (extend_2 I b)

theorem tendsto_card_eq_lem_2 {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} (hg : Renaming g I)
    (b : (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))) :
    Tendsto (fun k => card_abs_prod_le_lem fun a =>
        (fun n : I => g.symm (CombinatoricsGraphNs16.approx k (extend_2 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) a)) n) = b)
      atTop (𝓝 (1 / Fintype.card ((n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))))) :=
  (tendsto_card_eq_lem I fun n : I => g (extend_2 I b) n).congr fun _ =>
    convex_measure_eq_zero_lem_322 fun _ => (convex_measure_eq_lem_4104 hg _ b).symm

theorem tendsto_eq_lem_18 {Y : ConvexMeasureNs106 CombinatoricsGraphNs16} (hY : Y.ArtinGaloisNs2186 I) :
    Tendsto (fun k => artinGaloisDef_934 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (Setoid.comap (CombinatoricsGraphNs16.approx k) Y)) atTop
      (𝓝 (artinGaloisDef_934 I Y)) := by
  rw [combinatorics_graph_eq_lem_270]
  refine (tendsto_eq_of_prime_zmod_lem (fun k (a : (n : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) → Fin (ConvexMeasureTypeclass.size (n : matrixDef_658))) =>
    fun n : I => CombinatoricsGraphNs16.approx k (extend_2 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) a) n) (tendsto_card_eq_lem I)
    fun b => Quotient.mk Y (extend_2 I b)).congr fun k => ?_
  rw [convex_measure_eq_lem_2296]
  exact congrArg H <| funext fun _ => (Quotient.sound (hY (combinatorics_graph_eq_lem_6248 I _))).symm

theorem convex_measure_eventually_lem_48 (h : x.ConvexMeasureNs1992 I) {r : ℝ} (hr : r ∉ artinGaloisDef_934 I '' Set.range x) :
    ∀ᶠ k in atTop, InjSurjStruct (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (x.pull k) r = InjSurjStruct I x r := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ Y ∈ Set.range x ∩ {Y | ConvexMeasureNs106.ArtinGaloisNs2186 Y I}, ∀ᶠ k in atTop,
      (r ≤ artinGaloisDef_934 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (Setoid.comap (CombinatoricsGraphNs16.approx k) Y) ↔ r ≤ artinGaloisDef_934 I Y) := by
    rintro Y ⟨⟨t, rfl⟩, hY⟩
    rcases lt_or_gt_of_ne (fun e => hr ⟨x t, ⟨t, rfl⟩, e.symm⟩ : r ≠ artinGaloisDef_934 I (x t)) with hl | hl
    · exact ((tendsto_eq_lem_18 hY).eventually (lt_mem_nhds hl)).mono fun k hk =>
        iff_of_true hk.le hl.le
    · exact ((tendsto_eq_lem_18 hY).eventually (gt_mem_nhds hl)).mono fun k hk =>
        iff_of_false hk.not_ge hl.not_ge
  refine ((Filter.eventually_all_finite (h.finite.inter_of_left _)).2 matrix_linear_eq_of_mvpoly_poly_lem_12).mono fun k hk =>
    Set.ext fun t => ?_
  simp only [InjSurjStruct, Set.mem_ofPred_eq]
  refine and_congr_right fun ht => ?_
  rw [sum_lt_lem_6, convex_measure_le_lem_2580 ht]
  exact hk _ ⟨⟨t, rfl⟩, h.pos t ht⟩

theorem matrix_linear_exists_lem_8 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) : ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := And.intro h.high h'.high
  exact ⟨max (max t t') 1, lt_max_of_lt_right one_pos,
    top_unique (ht.symm.trans_le (h.mono (by simp))),
    top_unique (ht'.symm.trans_le (h'.mono (by simp)))⟩

theorem tendsto_eq_lem_52 (hx : x.Chain2) (hx' : x'.Chain2) (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) :
    Tendsto (fun k => integralDef_18 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (x.pull k) (x'.pull k)) atTop
      (𝓝 (integralDef_18 I x x')) := by
  obtain ⟨T, hT, h_step_hyp_16180, h_step_hyp_28410⟩ := matrix_linear_exists_lem_8 h h'
  set L := Real.log (Fintype.card ((n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))))
  have top : ∀ {y : ConvexMeasureNs406 CombinatoricsGraphNs16}, y.ConvexMeasureNs1992 I → y T = ⊤ → ∀ k r, 0 < r →
      ‖sSup (InjSurjStruct (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (y.pull k) r)‖ ≤ T := fun hy hyT k r hr => by
    rw [Real.norm_of_nonneg (convex_measure_le_lem_3556 r)]
    exact convex_measure_le_of_mono_lem_4 (disjoint_eq_lem_54 k hy).2.mono hT.le
      (by rw [sum_lt_lem_6, convex_measure_le_lem_2580 hT, hyT, convex_measure_lt_lem_186]) hr
  have measurable_exp_eq_of_cont_lem_2 : ∀ {y : ConvexMeasureNs406 matrixDef_658} {J : Finset matrixDef_658}, y.ConvexMeasureNs1992 J →
      AEMeasurable (fun r => sSup (InjSurjStruct J y r)) (volume.restrict (Set.Ioc 0 L)) := fun hy =>
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((mono_le_lem_78 hy).mono Set.Ioc_subset_Ioi_self)
  rw [integral_eq_lem_144 hx h hx' h' (L := L) fun t ht => log_card_le_lem_120 I id (h.pos t ht)]
  refine Tendsto.congr (fun k => (integral_eq_lem_144 (disjoint_eq_lem_54 k h).1 (disjoint_eq_lem_54 k h).2
    (disjoint_eq_lem_54 k h').1 (disjoint_eq_lem_54 k h').2 (L := L) fun t ht => ?_).symm) ?_
  · rw [sum_lt_lem_6, convex_measure_le_lem_2580 ht]
    exact log_card_le_lem_120 _ _ (h.pos t ht)
  refine tendsto_integral_of_dominated_convergence (fun _ => T * T)
    (fun k => ((measurable_exp_eq_of_cont_lem_2 (disjoint_eq_lem_54 k h).2).mul (measurable_exp_eq_of_cont_lem_2 (disjoint_eq_lem_54 k h').2)).aestronglyMeasurable)
    (integrable_const _) (fun k => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_mul]
    exact mul_le_mul (top h h_step_hyp_16180 k r hr.1) (top h' h_step_hyp_28410 k r hr.1) (norm_nonneg _) hT.le
  · filter_upwards [ae_restrict_of_ae (((h.finite.image (artinGaloisDef_934 I)).union
      (h'.finite.image (artinGaloisDef_934 I))).countable.ae_notMem volume)] with r hr
    exact tendsto_const_nhds.congr' (((convex_measure_eventually_lem_48 h fun e => hr (Or.inl e)).and
      (convex_measure_eventually_lem_48 h' fun e => hr (Or.inr e))).mono fun k hk => by
        simp only [hk.1, hk.2])

theorem tendsto_eq_lem_382 {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} (hg : Renaming g I) :
    ∃ h : ℕ → Equiv.Perm (ConvexMeasureStruct2 matrixDef_658), (∀ k, Renaming (h k) (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I)) ∧
      Tendsto (fun k => convexMeasureDef_588 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) fun ω =>
        ¬ coreArithmeticDef_826 I (g.symm (CombinatoricsGraphNs16.approx k ω)) (CombinatoricsGraphNs16.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h hh hb using fun k => abs_eq_of_sum_lem_8 (J := CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (I := I)
    (fun ω => g.symm (CombinatoricsGraphNs16.approx k ω)) (combinatorics_graph_le_lem_500 (k := k) subset_rfl)
  refine ⟨h, hh, squeeze_zero (fun k => convex_measure_le_lem_3616 _) hb ?_⟩
  simpa only [sub_self, abs_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun b _ =>
    ((tendsto_card_eq_lem_2 hg b).sub (tendsto_card_eq_lem I b)).abs

end PlacedTensorLiouville.CombinatoricsGraphNs280
