module
public import Proofs.Measure.MeasureIntegralEventuallyEq3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs1997
open aux_sym_10020 aux_sym_1917

variable {N : Type} [AuxClass N] [DecidableEq N] {I : Finset N} {x x' : aux_sym_1917 N}

def aux_sym_10411 (I : Finset N) (Y Y' : aux_sym_384 N) : ℝ := √(aux_sym_6188 I (Y ⊓ Y') - aux_sym_6188 I Y') + √(aux_sym_6188 I (Y ⊓ Y') - aux_sym_6188 I Y)

theorem aux_le_lem_9307 (I : Finset N) (Y Y' : aux_sym_384 N) : 0 ≤ aux_sym_10411 I Y Y' :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem eq_zero_of_finset_lem_12 (I : Finset N) (Y : aux_sym_384 N) : aux_sym_10411 I Y Y = 0 := by simp [aux_sym_10411]

theorem dist_eq_lem_124 (m : AuxNs6375 N) {Z Y : aux_sym_384 N} (aux_sym_5944 : Z.aux_sym_7508 I) (le : Z ≤ Y) :
    dist (m.F (aux_sym_1917.F Z)) (m.F (aux_sym_1917.F Y)) = √(aux_sym_6188 I Z - aux_sym_6188 I Y) := by
  obtain ⟨hc, h_step_36932⟩ := aux_eq_lem_10505 aux_sym_5944 le
  have sq : dist (m.F (aux_sym_1917.F Z)) (m.F (aux_sym_1917.F Y)) ^ 2 = aux_sym_6188 I Z - aux_sym_6188 I Y := by
    rw [m.rep.dist_eq_of_finset_lem aux_lem_12115 m.aux_lem_7770 (aux_lem_23342 aux_sym_5944) (aux_lem_23342 (aux_sym_5944.trans le)) hc, aux_eq_lem_11929 hc.1 hc.2.1,
      (aux_eq_lem_10505 aux_sym_5944 le_rfl).2, (aux_eq_lem_10505 (aux_sym_5944.trans le) le_rfl).2, h_step_36932]
    ring
  rw [← sq, Real.sqrt_sq dist_nonneg]

theorem dist_le_lem_59 (m : AuxNs6375 N) {Y Y' : aux_sym_384 N} (hY : Y.aux_sym_7508 I) (hY' : Y'.aux_sym_7508 I) :
    dist (m.F (aux_sym_1917.F Y)) (m.F (aux_sym_1917.F Y')) ≤ aux_sym_10411 I Y Y' := by
  have hm : (Y ⊓ Y').aux_sym_7508 I := le_inf hY hY'
  refine (dist_triangle_left _ _ (m.F (aux_sym_1917.F (Y ⊓ Y')))).trans_eq ?_
  rw [dist_eq_lem_124 m hm inf_le_left, dist_eq_lem_124 m hm inf_le_right, aux_sym_10411, add_comm]

def AuxNs1774 (x : aux_sym_1917 N) (B : Finset ℝ) : Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t

omit [DecidableEq N] in
theorem AuxNs1774.mono {B B' : Finset ℝ} (h : AuxNs1774 x B) (le : B ⊆ B') : AuxNs1774 x B' :=
  fun s t hs hst hB => h s t hs hst fun b hb => hB b (le hb)

omit [DecidableEq N] in
theorem finset_lt_lem_4 (h : x.AuxNs6217 I) : ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ AuxNs1774 x B := by
  classical
  obtain ⟨mono, fin, left, -, -, -, -⟩ := h
  refine ⟨(fin.toFinset.image fun v => sSup {u | x u = v}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hB => ?_⟩
  by_contra aux_sym_8036
  set S : Set ℝ := {u | x u = x s}
  have below : ∀ u ∈ S, u < t := fun u hu =>
    lt_of_not_ge fun hut => aux_sym_8036 (le_antisymm (mono hst) (hu ▸ mono hut))
  have ne : S.Nonempty := ⟨s, rfl⟩
  have ub : t ∈ upperBounds S := fun u hu => (below u hu).le
  have hs' : s ≤ sSup S := le_csSup ⟨t, ub⟩ rfl
  have lt : sSup S < t := by
    refine (csSup_le ne ub).lt_of_ne fun e => ?_
    obtain ⟨ε, hε, hc⟩ := left t
    obtain ⟨u, hu, hut⟩ := exists_lt_of_lt_csSup ne (show t - ε < sSup S by linarith)
    exact aux_sym_8036 (hu.symm.trans (hc u ⟨hut, ub hu⟩))
  rcases hB _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, fin.mem_toFinset.2 ⟨s, rfl⟩, rfl⟩,
    hs.trans_le hs'⟩) with h1 | h1 <;> linarith

omit [DecidableEq N] in
theorem AuxNs1774.aux_sym_5108 {B : Finset ℝ} (h : AuxNs1774 x B) {a : ℝ} (ha : 0 ≤ a) :
    AuxNs1774 (aux_sym_5108 a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hB
  show aux_sym_23 (fun t => x (t + a)) s = aux_sym_23 (fun t => x (t + a)) t
  rw [aux_eq_lem_3446 _ hs, aux_eq_lem_3446 _ (hs.trans_le hst)]
  refine h (s + a) (t + a) (by linarith) (by linarith) fun b hb => ?_
  rcases eq_or_ne b a with rfl | hba
  · left; linarith
  rcases hB (b - a) (Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hba, hb⟩, rfl⟩) with h | h
  exacts [Or.inl (by linarith), Or.inr (by linarith)]

omit [DecidableEq N] in
theorem AuxNs1774.aux_eq_lem_163 (h : AuxNs1774 x ∅) (on : x.AuxNs6217 I) {t : ℝ} (ht : 0 < t) : x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left t T) (by simp)]
  exact top_unique (hT ▸ on.mono (le_max_right t T))

theorem integrable_integral_eq_lem_8 {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → f t = c)
    (tail : ∀ t, 0 < t → g t = f (t + a)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = a * c + ∫ t in Set.Ioi 0, g t := by
  have h1 : IntegrableOn f (Set.Ioc 0 a) :=
    (integrableOn_const (C := c) measure_Ioc_lt_top.ne).congr_fun
      (fun t ht => (first t ht.1 ht.2).symm) measurableSet_Ioc
  have shift : (Set.Ioi a).indicator f = fun t => (Set.Ioi 0).indicator g (t - a) := by
    funext t
    simp only [Set.indicator_apply, Set.mem_Ioi, sub_pos]
    split_ifs with ht
    · rw [tail _ (sub_pos.2 ht), sub_add_cancel]
    · rfl
  have h2 : IntegrableOn f (Set.Ioi a) := by
    rw [← integrable_indicator_iff measurableSet_Ioi, shift]
    exact ((integrable_indicator_iff measurableSet_Ioi).2 hg).comp_sub_right a
  have split : Set.Ioc 0 a ∪ Set.Ioi a = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi ha.le
  refine ⟨split ▸ h1.union h2, ?_⟩
  rw [← split, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2,
    setIntegral_congr_fun measurableSet_Ioc fun t ht => first t ht.1 ht.2, setIntegral_const,
    ← integral_indicator measurableSet_Ioi, shift, integral_sub_right_eq_self (fun t => (Set.Ioi 0).indicator g t) a,
    integral_indicator measurableSet_Ioi, split]
  simp [measureReal_def, ha.le]

theorem integrable_integral_le_lem_4 (m : AuxNs6375 N) (n : ℕ) : ∀ {x x' : aux_sym_1917 N} (B : Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.AuxNs423 → x'.AuxNs423 → x.AuxNs6217 I → x'.AuxNs6217 I → AuxNs1774 x B → AuxNs1774 x' B →
      IntegrableOn (fun t => aux_sym_10411 I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, aux_sym_10411 I (x t) (x' t) := by
  induction n with
  | zero =>
    intro x x' B hB _ hx hx' h h' b b'
    obtain rfl : B = ∅ := by simpa using hB
    obtain rfl : x = x' := funext fun t => (le_or_gt t 0).elim (fun ht => by rw [hx.2 t ht, hx'.2 t ht])
      fun ht => by rw [b.aux_eq_lem_163 h ht, b'.aux_eq_lem_163 h' ht]
    simp [eq_zero_of_finset_lem_12]
  | succ n ih =>
    intro x x' B hB pos hx hx' h h' b b'
    rcases B.eq_empty_or_nonempty with rfl | aux_sym_8036
    · exact ih ∅ (by simp) pos hx hx' h h' b b'
    set a := B.min' aux_sym_8036
    have ha : 0 < a := pos a (B.min'_mem aux_sym_8036)
    have first : ∀ {y : aux_sym_1917 N}, AuxNs1774 y B → ∀ t : ℝ, 0 < t → t ≤ a → y t = y a :=
      fun hy t ht aux_sym_7163 => hy t a ht aux_sym_7163 fun c hc => Or.inr (B.min'_le c hc)
    have card : ((B.erase a).image (· - a)).card ≤ n :=
      Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem (B.min'_mem aux_sym_8036)]; omega)
    have pos' : ∀ c ∈ (B.erase a).image (· - a), 0 < c := by
      simp only [Finset.forall_mem_image, Finset.mem_erase, sub_pos]
      exact fun c ⟨hca, hc⟩ => (B.min'_le c hc).lt_of_ne' hca
    obtain ⟨rc, aux_sym_2058⟩ := aux_lem_22490 h ha.le
    obtain ⟨aux_sym_8938, rh'⟩ := aux_lem_22490 h' ha.le
    obtain ⟨int, le⟩ := ih _ card pos' rc aux_sym_8938 aux_sym_2058 rh' (b.aux_sym_5108 ha.le) (b'.aux_sym_5108 ha.le)
    obtain ⟨fint, aux_sym_2389⟩ := integrable_integral_eq_lem_8 (f := fun t => aux_sym_10411 I (x t) (x' t)) (c := aux_sym_10411 I (x a) (x' a)) ha
      (fun t ht aux_sym_7163 => by simp only [first b t ht aux_sym_7163, first b' t ht aux_sym_7163])
      (fun t ht => by simp only [AuxNs1997.aux_sym_5108, aux_eq_lem_3446 _ ht]) int
    refine ⟨fint, ?_⟩
    rw [eq_of_nnreal_lem_360 m hx h (a := (⟨a, ha.le⟩ : ℝ≥0)) ha (first b),
      eq_of_nnreal_lem_360 m hx' h' (a := (⟨a, ha.le⟩ : ℝ≥0)) ha (first b'), aux_sym_2389]
    refine (dist_lem_19 _ _ _ _).trans (add_le_add ?_ le)
    erw [aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left (dist_le_lem_59 m (h.pos a ha) (h'.pos a ha)) ha.le

theorem aux_le_lem_87 (m : AuxNs6375 N) (hx : x.AuxNs423) (hx' : x'.AuxNs423) (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, aux_sym_10411 I (x t) (x' t) := by
  obtain ⟨B, hB, aux_sym_3409⟩ := finset_lt_lem_4 h
  obtain ⟨B', hB', h_step_33881⟩ := finset_lt_lem_4 h'
  exact (integrable_integral_le_lem_4 m _ (B ∪ B') le_rfl
    (fun b hb => (Finset.mem_union.1 hb).elim (hB b) (hB' b)) hx hx' h h'
    (aux_sym_3409.mono Finset.subset_union_left) (h_step_33881.mono Finset.subset_union_right)).2

theorem dist_le_lem_3 (m : AuxNs6375 N) (hx : x.AuxNs423) (hx' : x'.AuxNs423) (h : x.AuxNs6217 I) (h' : x'.AuxNs6217 I) {T ε : ℝ}
    (hT : 0 ≤ T) (top : ∀ t, T < t → x t = x' t) (close : ∀ t, 0 < t → aux_sym_10411 I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T * ε := by
  refine (aux_le_lem_87 m hx hx' h h').trans ?_
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc 0 T) measurableSet_Ioi
    Set.Ioc_subset_Ioi_self fun t ht => ?_]
  · refine (Real.le_norm_self _).trans <|
      (norm_setIntegral_le_of_norm_le_const (C := ε) measure_Ioc_lt_top fun t ht => ?_).trans_eq
        (by simp [measureReal_def, hT, mul_comm])
    rw [Real.norm_of_nonneg (aux_le_lem_9307 I _ _)]
    exact close t ht.1
  · rw [top t (lt_of_not_ge fun hle => ht.2 ⟨ht.1, hle⟩), eq_zero_of_finset_lem_12]

end aux_sym_4249.AuxNs1997
