module

public import Proofs.Measure.MeasureIntegralFilterEq7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs1997
open aux_sym_10020 aux_sym_1917

variable {N : Type} [AuxClass N] [DecidableEq N] {I : Finset N} {x x' : aux_sym_1917 N}

def aux_sym_10411 (I : Finset N) (Y Y' : aux_sym_384 N) : ℝ := √(aux_sym_6188 I (Y ⊓ Y') - aux_sym_6188 I Y') + √(aux_sym_6188 I (Y ⊓ Y') - aux_sym_6188 I Y)

theorem aux_le_lem_9307 (I : Finset N) (Y Y' : aux_sym_384 N) : 0 ≤ aux_sym_10411 I Y Y' := by unfold aux_sym_10411; positivity

theorem eq_zero_of_finset_lem_12 (I : Finset N) (Y : aux_sym_384 N) : aux_sym_10411 I Y Y = 0 := by simp [aux_sym_10411]

theorem dist_eq_lem_124 (m : AuxNs6375 N) {Z Y : aux_sym_384 N} (aux_sym_5944 : Z.aux_sym_7508 I) (le : Z ≤ Y) :
    dist (m.F (aux_sym_1917.F Z)) (m.F (aux_sym_1917.F Y)) = √(aux_sym_6188 I Z - aux_sym_6188 I Y) := by
  have hY : Y.aux_sym_7508 I := aux_sym_5944.trans le
  rw [((AuxNs1559.aux_lem_53 m.mass aux_lem_12115 m.normal).2.2 I _ _ (aux_lem_23342 aux_sym_5944) (aux_lem_23342 hY)
    (aux_eq_lem_10505 aux_sym_5944 le).1).2.1]
  have sq := aux_eq_lem_11929 (aux_lem_28911 aux_sym_5944) (aux_lem_28911 hY)
  rw [(aux_eq_lem_10505 aux_sym_5944 le_rfl).2, (aux_eq_lem_10505 hY le_rfl).2, (aux_eq_lem_10505 aux_sym_5944 le).2] at sq
  rw [← Real.sqrt_sq (show 0 ≤ integralFinsetDef I (aux_sym_1917.F Z) (aux_sym_1917.F Y) from Real.sqrt_nonneg _), sq]
  congr 1
  ring

theorem dist_le_lem_59 (m : AuxNs6375 N) {Y Y' : aux_sym_384 N} (hY : Y.aux_sym_7508 I) (hY' : Y'.aux_sym_7508 I) :
    dist (m.F (aux_sym_1917.F Y)) (m.F (aux_sym_1917.F Y')) ≤ aux_sym_10411 I Y Y' := by
  have aux_sym_5944 : (Y ⊓ Y').aux_sym_7508 I := le_inf hY hY'
  rw [aux_sym_10411, ← dist_eq_lem_124 m aux_sym_5944 inf_le_left, ← dist_eq_lem_124 m aux_sym_5944 inf_le_right, add_comm]
  exact dist_triangle_left _ _ _

def AuxNs1774 (x : aux_sym_1917 N) (B : Finset ℝ) : Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t

omit [DecidableEq N] in
theorem AuxNs1774.mono {B B' : Finset ℝ} (h : AuxNs1774 x B) (le : B ⊆ B') : AuxNs1774 x B' :=
  fun s t hs hst hb => h s t hs hst fun b hb' => hb b (le hb')

omit [DecidableEq N] in
theorem finset_lt_lem_4 (h : x.AuxNs6217 I) : ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ AuxNs1774 x B := by
  classical
  refine ⟨(h.finite.toFinset.image fun Y => sSup {r | x r = Y}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hb => ?_⟩
  by_contra ne
  have lt : ∀ r ∈ {r | x r = x s}, r < t := fun r hr =>
    not_le.1 fun aux_sym_6778 => ne (le_antisymm (h.mono hst) ((h.mono aux_sym_6778).trans hr.le))
  have bdd : BddAbove {r | x r = x s} := ⟨t, fun r hr => (lt r hr).le⟩
  have aux_sym_8090 : s ≤ sSup {r | x r = x s} := le_csSup bdd rfl
  rcases hb _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le aux_sym_8090⟩) with hlt | hle
  · exact hlt.not_ge aux_sym_8090
  · obtain ⟨ε, hε, left⟩ := h.left t
    obtain ⟨r, hr, h_step_40268⟩ := exists_lt_of_lt_csSup (s := {r | x r = x s}) ⟨s, rfl⟩
      ((sub_lt_self t hε).trans_le hle)
    exact ne (hr.symm.trans (left r ⟨h_step_40268, (lt r hr).le⟩))

omit [DecidableEq N] in
theorem AuxNs1774.aux_sym_5108 {B : Finset ℝ} (h : AuxNs1774 x B) {a : ℝ} (ha : 0 ≤ a) :
    AuxNs1774 (aux_sym_5108 a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hb
  rw [AuxNs1997.aux_sym_5108, aux_eq_lem_3446 _ hs, aux_eq_lem_3446 _ (hs.trans_le hst)]
  refine h _ _ (by linarith) (by linarith) fun b h_step_12549 => ?_
  rcases eq_or_ne b a with rfl | ne
  · exact Or.inl (by linarith)
  · refine (hb (b - a) (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨ne, h_step_12549⟩))).imp ?_ ?_ <;>
      intro _ <;> linarith

omit [DecidableEq N] in
theorem AuxNs1774.aux_eq_lem_163 (h : AuxNs1774 x ∅) (on : x.AuxNs6217 I) {t : ℝ} (ht : 0 < t) : x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left _ _) (by simp)]
  exact top_le_iff.1 (hT.ge.trans (on.mono (le_max_right _ _)))

theorem integrable_integral_eq_lem_8 {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → f t = c)
    (tail : ∀ t, 0 < t → g t = f (t + a)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = a * c + ∫ t in Set.Ioi 0, g t := by
  have eq₁ : Set.EqOn (fun _ => c) f (Set.Ioc 0 a) := fun t ht => (first t ht.1 ht.2).symm
  have eq₂ : Set.EqOn g (fun t => f (t + a)) (Set.Ioi 0) := fun t ht => tail t ht
  have i₁ : IntegrableOn f (Set.Ioc 0 a) :=
    (integrableOn_const (by simp)).congr_fun eq₁ measurableSet_Ioc
  have pre : (· + a) ⁻¹' Set.Ioi a = Set.Ioi 0 := by ext t; simp
  have mp := measurePreserving_add_right (volume : Measure ℝ) a
  have emb := measurableEmbedding_addRight a
  have i₂ : IntegrableOn f (Set.Ioi a) := by
    rw [← mp.integrableOn_comp_preimage emb, pre]
    exact hg.congr_fun eq₂ measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le]
  refine ⟨i₁.union i₂, ?_⟩
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i₁ i₂,
    ← setIntegral_congr_fun measurableSet_Ioc eq₁, ← mp.setIntegral_preimage_emb emb f, pre,
    Set.Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_congr_fun measurableSet_Ioi eq₂]
  simp [ha.le]

theorem integrable_integral_le_lem_4 (m : AuxNs6375 N) (n : ℕ) : ∀ {x x' : aux_sym_1917 N} (B : Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.AuxNs423 → x'.AuxNs423 → x.AuxNs6217 I → x'.AuxNs6217 I → AuxNs1774 x B → AuxNs1774 x' B →
    IntegrableOn (fun t => aux_sym_10411 I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, aux_sym_10411 I (x t) (x' t) := by
  have base : ∀ {x x' : aux_sym_1917 N}, x.AuxNs423 → x'.AuxNs423 → x.AuxNs6217 I → x'.AuxNs6217 I → AuxNs1774 x ∅ → AuxNs1774 x' ∅ →
      IntegrableOn (fun t => aux_sym_10411 I (x t) (x' t)) (Set.Ioi 0) ∧
        dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, aux_sym_10411 I (x t) (x' t) := by
    intro x x' hx hx' h h' hB hB'
    have : x = x' := funext fun t => by
      rcases le_or_gt t 0 with ht | ht
      · rw [hx.2 t ht, hx'.2 t ht]
      · rw [hB.aux_eq_lem_163 h ht, hB'.aux_eq_lem_163 h' ht]
    simp [this, eq_zero_of_finset_lem_12]
  induction n with
  | zero =>
    intro x x' B hn _ hx hx' h h' hB hB'
    obtain rfl : B = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    exact base hx hx' h h' hB hB'
  | succ n ih =>
    intro x x' B hn pos hx hx' h h' hB hB'
    rcases B.eq_empty_or_nonempty with rfl | ne
    · exact base hx hx' h h' hB hB'
    have mem := B.min'_mem ne
    have least := B.min'_le
    set a := B.min' ne
    have ha : 0 < a := pos a mem
    have first : ∀ {y : aux_sym_1917 N}, AuxNs1774 y B → ∀ t, 0 < t → t ≤ a → y t = y a := fun hy t ht aux_sym_7163 =>
      hy t a ht aux_sym_7163 fun b hb => Or.inr (least b hb)
    obtain ⟨int, le⟩ := ih ((B.erase a).image (· - a))
      (Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem mem]; omega))
      (fun b hb => by
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
        rw [Finset.mem_erase] at hb'
        exact sub_pos.2 (lt_of_le_of_ne (least b' hb'.2) hb'.1.symm))
      (aux_lem_22490 h ha.le).1 (aux_lem_22490 h' ha.le).1 (aux_lem_22490 h ha.le).2 (aux_lem_22490 h' ha.le).2
      (hB.aux_sym_5108 ha.le) (hB'.aux_sym_5108 ha.le)
    obtain ⟨aux_sym_3811, eq⟩ := integrable_integral_eq_lem_8 (f := fun t => aux_sym_10411 I (x t) (x' t)) (c := aux_sym_10411 I (x a) (x' a)) ha
      (fun t ht aux_sym_7163 => by rw [first hB t ht aux_sym_7163, first hB' t ht aux_sym_7163])
      (fun t ht => by rw [aux_sym_5108, aux_sym_5108, aux_eq_lem_3446 _ ht, aux_eq_lem_3446 _ ht]) int
    refine ⟨aux_sym_3811, ?_⟩
    rw [eq, eq_of_nnreal_lem_360 m hx h (a := ⟨a, ha.le⟩) ha (first hB), eq_of_nnreal_lem_360 m hx' h' (a := ⟨a, ha.le⟩) ha (first hB')]
    refine (dist_lem_19 _ _ _ _).trans (add_le_add ?_ le)
    exact (aux_sym_10020.dist_eq_of_nnreal_lem _ _ _).trans_le
      (mul_le_mul_of_nonneg_left (dist_le_lem_59 m (h.pos a ha) (h'.pos a ha)) ha.le)

theorem aux_le_lem_87 (m : AuxNs6375 N) (hx : x.AuxNs423) (hx' : x'.AuxNs423) (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, aux_sym_10411 I (x t) (x' t) := by
  obtain ⟨B, pos, hB⟩ := finset_lt_lem_4 h
  obtain ⟨B', pos', hB'⟩ := finset_lt_lem_4 h'
  exact (integrable_integral_le_lem_4 m _ (B ∪ B') le_rfl (fun b hb => (Finset.mem_union.1 hb).elim (pos b) (pos' b))
    hx hx' h h' (hB.mono Finset.subset_union_left) (hB'.mono Finset.subset_union_right)).2

theorem dist_le_lem_3 (m : AuxNs6375 N) (hx : x.AuxNs423) (hx' : x'.AuxNs423) (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) {T ε : ℝ}
    (hT : 0 ≤ T) (top : ∀ t, T < t → x t = x' t) (close : ∀ t, 0 < t → aux_sym_10411 I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T * ε := by
  refine (aux_le_lem_87 m hx hx' h h').trans ?_
  have le : ∫ t in Set.Ioi 0, aux_sym_10411 I (x t) (x' t) ≤ ∫ t in Set.Ioi 0, (Set.Iic T).indicator (fun _ => ε) t := by
    refine integral_mono_of_nonneg (.of_forall fun t => aux_le_lem_9307 _ _ _) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic]
      exact integrableOn_const (by simp [Set.Iic_inter_Ioi])
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
      rcases le_or_gt t T with htT | htT
      · simpa [htT] using close t ht
      · simp [htT.not_ge, top t htT, eq_zero_of_finset_lem_12]
  refine le.trans_eq ?_
  rw [integral_indicator measurableSet_Iic]
  simp [Set.Iic_inter_Ioi, hT]

end aux_sym_4249.AuxNs1997
