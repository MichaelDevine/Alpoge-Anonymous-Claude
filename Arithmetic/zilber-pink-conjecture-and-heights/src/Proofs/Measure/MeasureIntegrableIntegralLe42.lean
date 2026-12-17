module

public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.General.AuxLeLemmas180

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249

namespace AuxStruct315
variable {L : Type*} [Lattice L] [AuxStruct315 L]

theorem aux_le_lem_4192 (a b : L) : rel a b ≤ aux_decl_247 a b := by
  have := aux_le_lem_5883 (le_sup_left : a ≤ a ⊔ b)
  simp only [rel, aux_decl_247]; linarith

theorem sum_le_of_finset_lem_69 [OrderBot L] {J : Type*} (s : Finset J) (a : J → L) (c : L) :
    rel (s.sup a) c ≤ ∑ j ∈ s, rel (a j) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rel]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    exact (aux_le_lem_717 _ _ _).trans (by linarith)
end AuxStruct315

namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L]

structure AuxNs381 (x : aux_sym_6440 L) (R : ℝ) : Prop where
  low : ∀ a ≤ -R, x.step a = ⊤
  high : ∀ a > R, x.step a = ⊥

theorem of_nnreal_lem_371 (x : aux_sym_6440 L) (R : ℝ≥0) : AuxNs381 (x.aux_decl_133 R) R := by
  refine ⟨fun a ha => by simp [aux_sym_7525, ha], fun a ha => ?_⟩
  have h0 : (0 : ℝ) ≤ R := R.2
  simp [aux_sym_7525, show ¬a ≤ -(R : ℝ) by linarith, show ¬a ≤ (R : ℝ) by linarith]

theorem aux_lt_lem_44 {x : aux_sym_6440 L} (hx : (range x.step).Finite) (a : ℝ) :
    ∃ b < a, x.step b = x.step a := by
  obtain ⟨m, hm⟩ := (hx.subset (image_subset_range x.step (Iio a))).exists_minimal
    (nonempty_Iio.image _)
  obtain ⟨b₀, hb₀, rfl⟩ := hm.prop
  refine ⟨b₀, hb₀, le_antisymm ?_ (x.anti hb₀.le)⟩
  rw [x.left a]
  exact le_iInf₂ fun b hb => (le_total b b₀).elim (fun h => x.anti h)
    fun h => hm.le_of_le ⟨b, hb, rfl⟩ (x.anti h)

theorem integrable_lem_3 {s : ℝ → L} (anti : Antitone s) {R : ℝ} (low : ∀ a ≤ -R, s a = ⊤)
    (high : ∀ a > R, s a = ⊥) : IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a * (aux_sym_127 L - val (s a))) (Iio 0) := by
  have aux_sym_6589 : Antitone fun a => val (s a) := fun a b h => aux_le_lem_5883 (anti h)
  have hw : Monotone fun a => aux_sym_127 L - val (s a) := fun a b h => sub_le_sub_left (aux_sym_6589 h) _
  constructor
  · have h1 : IntegrableOn (fun a => a * val (s a)) (Icc 0 |R|) :=
      ((aux_sym_6589.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id
        isCompact_Icc
    have h2 : IntegrableOn (fun a => a * val (s a)) (Ioi |R|) :=
      integrableOn_zero.congr_fun (fun a ha => by
        simp [high a ((le_abs_self R).trans_lt ha), aux_sym_7861.val_bot]) measurableSet_Ioi
    exact (h1.union h2).mono_set fun a ha => (le_or_gt a |R|).imp (fun h => ⟨ha.le, h⟩) id
  · have h1 : IntegrableOn (fun a => a * (aux_sym_127 L - val (s a))) (Icc (-|R|) 0) :=
      ((hw.monotoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id
        isCompact_Icc
    have h2 : IntegrableOn (fun a => a * (aux_sym_127 L - val (s a))) (Iio (-|R|)) :=
      integrableOn_zero.congr_fun (fun a ha => by
        simp [low a (ha.le.trans (neg_le_neg (le_abs_self R))), aux_sym_127]) measurableSet_Iio
    exact (h1.union h2).mono_set fun a ha => (le_or_gt (-|R|) a).imp (fun h => ⟨h, ha.le⟩) id

theorem aux_lem_5660 {x : aux_sym_6440 L} (hx : (range x.step).Finite) {R : ℝ} (hR : AuxNs381 x R) {f : L → L}
    (hf : Monotone f) (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥) : AuxNs639 fun a => f (x.step a) := by
  have anti : Antitone fun a => f (x.step a) := hf.comp_antitone x.anti
  have low : ∀ a ≤ -R, f (x.step a) = ⊤ := fun a ha => by rw [hR.low a ha, top]
  have high : ∀ a > R, f (x.step a) = ⊥ := fun a ha => by rw [hR.high a ha, bot]
  obtain ⟨hp, hn⟩ := integrable_lem_3 anti low high
  refine ⟨anti, fun a => ?_, ?_, ?_, hp, hn⟩
  · obtain ⟨b, hb, e⟩ := aux_lt_lem_44 hx a
    exact le_antisymm (le_iInf₂ fun c hc => anti hc.le) ((iInf₂_le b hb).trans_eq (congrArg f e))
  · exact eq_top_iff.2 (le_iSup_of_le (-R) (low _ le_rfl).ge)
  · exact eq_bot_iff.2 (iInf_le_of_le (R + 1) (high _ (by linarith)).le)

theorem indicator_le_lem_5 {x y : aux_sym_6440 L} {R ε : ℝ} (hx : AuxNs381 x R) (hy : AuxNs381 y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) {r : ℝ} (hr : 0 < r) :
    aux_sym_3447 x y r ≤ (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * ε) r := by
  unfold aux_sym_3447
  by_cases aux_sym_4352 : r ≤ 2 * R
  · rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, aux_sym_4352⟩)]
    have key : ∀ a, rel (x.step a) (y.step (a - r)) ≤ (Ioc (-R) R).indicator (fun _ => ε) a := by
      intro a
      by_cases ha : a ∈ Ioc (-R) R
      · rw [indicator_of_mem ha]
        exact (aux_le_lem_9646 _ (y.anti (by linarith))).trans (h a)
      · rw [indicator_of_notMem ha]
        rcases not_and_or.1 ha with ha | ha
        · rw [hx.low a (not_lt.1 ha), hy.low (a - r) (by linarith [not_lt.1 ha])]; simp [rel]
        · rw [hx.high a (not_le.1 ha)]; simp [rel]
    calc ∫ a, rel (x.step a) (y.step (a - r)) ≤ ∫ a, (Ioc (-R) R).indicator (fun _ => ε) a :=
          integral_mono_of_nonneg (Eventually.of_forall fun a => aux_le_lem_9282 _ _)
            ((continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
              measurableSet_Ioc) (Eventually.of_forall key)
      _ = 2 * R * ε := by
          rw [integral_indicator measurableSet_Ioc, setIntegral_const,
            Real.volume_real_Ioc_of_le (by linarith)]
          simp only [smul_eq_mul]; ring
  · rw [indicator_of_notMem (fun hm => aux_sym_4352 hm.2)]
    have : ∀ a, rel (x.step a) (y.step (a - r)) = 0 := by
      intro a
      rcases le_or_gt a R with ha | ha
      · rw [hy.low (a - r) (by linarith)]; simp [rel]
      · rw [hx.high a ha]; simp [rel]
    simp [this]

theorem aux_le_lem_9860 (x y : aux_sym_6440 L) (r : ℝ) : 0 ≤ aux_sym_3447 x y r :=
  integral_nonneg fun _ => aux_le_lem_9282 _ _

theorem dist_le_lem_74 {x y : aux_sym_6440 L} {R ε : ℝ} (hR : 0 ≤ R) (hx : AuxNs381 x R) (hy : AuxNs381 y R)
    (h : ∀ a, rel (x.step a) (y.step a) ≤ ε) (h' : ∀ a, rel (y.step a) (x.step a) ≤ ε) :
    dist x y ≤ √(16 * R ^ 2 * ε) := by
  have hg : ∀ r ∈ Ioi (0 : ℝ),
      aux_sym_3447 x y r + aux_sym_3447 y x r ≤ (Ioc 0 (2 * R)).indicator (fun _ => 4 * R * ε) r := by
    intro r hr
    have h1 := indicator_le_lem_5 hx hy h hr
    have h2 := indicator_le_lem_5 hy hx h' hr
    simp only [indicator_apply] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> linarith
  have hI : ∫ r in Ioi (0 : ℝ), (aux_sym_3447 x y r + aux_sym_3447 y x r) ≤ 8 * R ^ 2 * ε := by
    calc ∫ r in Ioi (0 : ℝ), (aux_sym_3447 x y r + aux_sym_3447 y x r)
        ≤ ∫ r in Ioi (0 : ℝ), (Ioc 0 (2 * R)).indicator (fun _ => 4 * R * ε) r :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun r => add_nonneg (aux_le_lem_9860 _ _ _) (aux_le_lem_9860 _ _ _))
            ((continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
              measurableSet_Ioc).integrableOn
            ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hg))
      _ = 8 * R ^ 2 * ε := by
          rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
            setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]
          simp only [smul_eq_mul]; ring
  rw [integral_dist_eq_lem_3]
  exact Real.sqrt_le_sqrt (by linarith)

theorem tendsto_nhds_lem_263 (x : aux_sym_6440 L) : Tendsto (fun n : ℕ => dist x (x.aux_decl_133 n)) atTop (𝓝 0) :=
  (tendsto_iff_dist_tendsto_zero.1 ((tendsto_nhds_lem_256 x).comp tendsto_natCast_atTop_atTop)).congr
    fun _ => dist_comm _ _

theorem of_nnreal_lem_439 (x : aux_sym_6440 L) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) (R : ℝ≥0) :
    (range ((x.aux_decl_82 δ θ hδ).aux_decl_133 R).step).Finite := by
  refine ((((Set.finite_Icc ⌈(-(R : ℝ) - θ) / δ⌉ ⌈((R : ℝ) - θ) / δ⌉).image
    fun k : ℤ => x.step (θ + δ * k)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [aux_sym_7525, aux_eq_lem_12189]
  split_ifs with h1 h2
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ⟨_, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;>
      exact div_le_div_of_nonneg_right (by linarith) hδ.le
  · exact Or.inl rfl

theorem dist_lt_lem (x : aux_sym_6440 L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : aux_sym_6440 L) (R : ℝ≥0), (range y.step).Finite ∧ AuxNs381 y R ∧ dist x y < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_nhds_lem_263 x).eventually (gt_mem_nhds (half_pos hε))).exists
  have hm : 0 ≤ √(aux_sym_127 L) := Real.sqrt_nonneg _
  have hδ : 0 < ε / (2 * (√(aux_sym_127 L) + 1)) := by positivity
  refine ⟨(x.aux_decl_82 _ 0 hδ).aux_decl_133 n, n, of_nnreal_lem_439 x 0 hδ n, of_nnreal_lem_371 _ _, ?_⟩
  have h1 := dist_le_lem_299 (θ := 0) hδ x
  have h2 : dist (x.aux_decl_133 n) ((x.aux_decl_82 _ 0 hδ).aux_decl_133 n) ≤ dist x (x.aux_decl_82 _ 0 hδ) := by
    simpa using (of_nnreal_lem_366 (L := L) (n : ℝ≥0)).dist_le_mul x (x.aux_decl_82 _ 0 hδ)
  have h3 : ε / (2 * (√(aux_sym_127 L) + 1)) * √(aux_sym_127 L) < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith [dist_triangle x (x.aux_decl_133 n) ((x.aux_decl_82 _ 0 hδ).aux_decl_133 n)]

theorem le_of_finset_lem_40 {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
    (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, aux_decl_247 a b < ε) (s : Finset L) (hs : ⊤ ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : L → L, Monotone f ∧ f ⊤ = ⊤ ∧ f ⊥ = ⊥ ∧ (∀ a, f a ∈ 𝒟) ∧
      ∀ a ∈ s, rel a (f a) ≤ ε ∧ rel (f a) a ≤ ε := by
  classical
  set η := ε / (s.card + 1) with h_step_55017
  have hη : 0 < η := by positivity
  have h_step_29779 : η ≤ ε := div_le_self hε.le (by linarith [(s.card.cast_nonneg : (0 : ℝ) ≤ s.card)])
  choose g h_step_9931 hgd using fun a => dense a η hη
  let g' : L → L := fun t => if t = ⊥ then ⊥ else if t = ⊤ then ⊤ else g t
  have h_step_18146 : g' ⊥ = ⊥ := by simp [g']
  have h_step_45407 : g' ⊤ = ⊤ := by by_cases h : (⊤ : L) = ⊥ <;> simp [g', h]
  have hg' : ∀ t, g' t ∈ 𝒟 ∧ aux_decl_247 t (g' t) < η := by
    intro t; simp only [g']; split_ifs with h1 h2
    exacts [⟨bot, by simp [h1, aux_decl_247, hη]⟩, ⟨top, by simp [h2, aux_decl_247, hη]⟩, ⟨h_step_9931 t, hgd t⟩]
  let f : L → L := fun a => (s.filter (· ≤ a)).sup g'
  have hmono : Monotone f := fun a b hab => Finset.sup_mono fun t ht => by
    simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.trans hab⟩
  have ftop : f ⊤ = ⊤ :=
    eq_top_iff.2 (h_step_45407.ge.trans (Finset.le_sup (Finset.mem_filter.2 ⟨hs, le_top⟩)))
  have aux_sym_5113 : f ⊥ = ⊥ := by
    refine (Finset.sup_eq_bot_iff _ _).2 fun t ht => ?_
    rw [le_bot_iff.1 (Finset.mem_filter.1 ht).2, h_step_18146]
  refine ⟨f, hmono, ftop, aux_sym_5113, fun a => Finset.sup_induction (p := (· ∈ 𝒟)) bot sup
    fun t _ => (hg' t).1, fun a ha => ⟨?_, ?_⟩⟩
  · calc rel a (f a) ≤ rel a (g' a) :=
          aux_le_lem_9646 _ (Finset.le_sup (Finset.mem_filter.2 ⟨ha, le_rfl⟩))
      _ ≤ aux_decl_247 a (g' a) := aux_le_lem_4192 _ _
      _ ≤ ε := ((hg' a).2.trans_le h_step_29779).le
  · calc rel (f a) a ≤ ∑ t ∈ s.filter (· ≤ a), rel (g' t) a := sum_le_of_finset_lem_69 _ _ _
      _ ≤ ∑ t ∈ s.filter (· ≤ a), η := Finset.sum_le_sum fun t ht =>
          ((aux_le_lem_9646 _ (Finset.mem_filter.1 ht).2).trans (aux_le_lem_4192 _ _)).trans
            (by rw [aux_eq_lem_10867]; exact (hg' t).2.le)
      _ ≤ (s.card + 1) * η := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_filter_le _ _).trans s.card.le_succ) hη.le
      _ = ε := by rw [h_step_55017, mul_div_assoc', mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero _)]

theorem aux_mem_lem_1588 {𝒟 : Set L} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense : ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, aux_decl_247 a b < ε) :
    Dense {y : aux_sym_6440 L | (range y.step).Finite ∧ ∀ a, y.step a ∈ 𝒟} := by
  classical
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨z, R, hz, h_step_27280, hxz⟩ := dist_lt_lem x (half_pos hε)
  set ε' := ε ^ 2 / (128 * ((R : ℝ) ^ 2 + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have htop : ⊤ ∈ hz.toFinset := hz.mem_toFinset.2 ⟨-R, h_step_27280.low _ le_rfl⟩
  obtain ⟨f, hf, aux_sym_8806, fb, h_step_47990, aux_sym_6822⟩ := le_of_finset_lem_40 top bot sup dense hz.toFinset htop hε'0
  let y : aux_sym_6440 L := aux_decl_157 _ (aux_lem_5660 hz h_step_27280 hf aux_sym_8806 fb)
  have hyR : AuxNs381 y R := ⟨fun a ha => (congrArg f (h_step_27280.low a ha)).trans aux_sym_8806,
    fun a ha => (congrArg f (h_step_27280.high a ha)).trans fb⟩
  have aux_sym_3679 : ∀ a, rel (z.step a) (y.step a) ≤ ε' ∧ rel (y.step a) (z.step a) ≤ ε' :=
    fun a => aux_sym_6822 _ (hz.mem_toFinset.2 ⟨a, rfl⟩)
  have hzy := dist_le_lem_74 R.2 h_step_27280 hyR (fun a => (aux_sym_3679 a).1) (fun a => (aux_sym_3679 a).2)
  have hs : √(16 * (R : ℝ) ^ 2 * ε') < ε / 2 := by
    rw [Real.sqrt_lt' (half_pos hε), hε', ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (R : ℝ)) (sq_nonneg ε), sq_pos_of_pos hε]
  refine ⟨y, ?_, ?_, fun a => h_step_47990 _⟩
  · rw [Metric.mem_ball, dist_comm]
    linarith [dist_triangle x z y, hzy.trans_lt hs]
  · exact (hz.image f).subset (range_subset_iff.2 fun a => ⟨z.step a, ⟨a, rfl⟩, rfl⟩)

theorem aux_mem_lem_1134 (x y : aux_sym_6440 L) (c : ℝ) :
    (x ⊞₂ y).step c ∈ sInf '' 𝒫 (sSup '' 𝒫 image2 (· ⊓ ·) (range x.step) (range y.step)) := by
  rw [aux_lem_27740]
  refine ⟨(fun c' => ⨆ a, x.step a ⊓ y.step (c' - a)) '' Iio c, ?_, sInf_image⟩
  rintro _ ⟨c', -, rfl⟩
  refine ⟨range fun a => x.step a ⊓ y.step (c' - a), ?_, sSup_range⟩
  rintro _ ⟨a, rfl⟩
  exact mem_image2_of_mem (mem_range_self a) (mem_range_self _)

theorem aux_lem_12887 {x y : aux_sym_6440 L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    (range (x ⊞₂ y).step).Finite :=
  (((hx.image2 _ hy).powerset.image _).powerset.image _).subset
    (range_subset_iff.2 (aux_mem_lem_1134 x y))

theorem aux_mem_lem_1495 {𝒟 : Set L} (sup : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (inf : ∀ s : Set L, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) {x y : aux_sym_6440 L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) (hx' : ∀ a, x.step a ∈ 𝒟) (hy' : ∀ a, y.step a ∈ 𝒟) (c : ℝ) :
    (x ⊞₂ y).step c ∈ 𝒟 := by
  have hI : (image2 (· ⊓ ·) (range x.step) (range y.step)).Finite := hx.image2 _ hy
  have h_step_39884 : image2 (· ⊓ ·) (range x.step) (range y.step) ⊆ 𝒟 := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    simpa [sInf_pair] using inf {x.step a, y.step b} ((finite_singleton _).insert _)
      (by rintro _ (rfl | rfl); exacts [hx' a, hy' b])
  obtain ⟨T, hT, e⟩ := aux_mem_lem_1134 x y c
  rw [← e]
  refine inf T ((hI.powerset.image _).subset hT) fun t ht => ?_
  obtain ⟨S, hS, rfl⟩ := hT ht
  exact sup S (hI.subset hS) (hS.trans h_step_39884)

end aux_sym_6440

end aux_sym_4249
