module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs280CombinatoricsGraphEqPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs280
open CoreArithmeticNs3666 ConvexMeasureNs406

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I : Finset N} {x x' : ConvexMeasureNs406 N}

def abelian_heights_eq_lem_3072 (I : Finset N) (Y Y' : ConvexMeasureNs106 N) : ℝ := √(artinGaloisDef_934 I (Y ⊓ Y') - artinGaloisDef_934 I Y') + √(artinGaloisDef_934 I (Y ⊓ Y') - artinGaloisDef_934 I Y)

theorem convex_measure_eq_zero_lem_1006 (I : Finset N) (Y Y' : ConvexMeasureNs106 N) : 0 ≤ abelian_heights_eq_lem_3072 I Y Y' :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem convex_measure_eq_zero_lem_244 (I : Finset N) (Y : ConvexMeasureNs106 N) : abelian_heights_eq_lem_3072 I Y Y = 0 := by simp [abelian_heights_eq_lem_3072]

theorem convex_measure_eq_lem_6102 (m : ConvexMeasureNs2058 N) {Z Y : ConvexMeasureNs106 N} (IsConvexMeasureExistsPred82 : Z.ArtinGaloisNs2186 I) (le : Z ≤ Y) :
    dist (m.F (ConvexMeasureNs406.F Z)) (m.F (ConvexMeasureNs406.F Y)) = √(artinGaloisDef_934 I Z - artinGaloisDef_934 I Y) := by
  obtain ⟨hc, h_le_hyp_10358⟩ := combinatorics_graph_eq_lem_3946 IsConvexMeasureExistsPred82 le
  have sq : dist (m.F (ConvexMeasureNs406.F Z)) (m.F (ConvexMeasureNs406.F Y)) ^ 2 = artinGaloisDef_934 I Z - artinGaloisDef_934 I Y := by
    rw [m.rep.convex_measure_eq_lem_724 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 (convex_measure_lt_lem_286 IsConvexMeasureExistsPred82) (convex_measure_lt_lem_286 (IsConvexMeasureExistsPred82.trans le)) hc, combinatorics_graph_eq_lem_4506 hc.1 hc.2.1,
      (combinatorics_graph_eq_lem_3946 IsConvexMeasureExistsPred82 le_rfl).2, (combinatorics_graph_eq_lem_3946 (IsConvexMeasureExistsPred82.trans le) le_rfl).2, h_le_hyp_10358]
    ring
  rw [← sq, Real.sqrt_sq dist_nonneg]

theorem convex_measure_le_of_abs_lem (m : ConvexMeasureNs2058 N) {Y Y' : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I) (hY' : Y'.ArtinGaloisNs2186 I) :
    dist (m.F (ConvexMeasureNs406.F Y)) (m.F (ConvexMeasureNs406.F Y')) ≤ abelian_heights_eq_lem_3072 I Y Y' := by
  have hm : (Y ⊓ Y').ArtinGaloisNs2186 I := le_inf hY hY'
  refine (dist_triangle_left _ _ (m.F (ConvexMeasureNs406.F (Y ⊓ Y')))).trans_eq ?_
  rw [convex_measure_eq_lem_6102 m hm inf_le_left, convex_measure_eq_lem_6102 m hm inf_le_right, abelian_heights_eq_lem_3072, add_comm]

def ConvexMeasureNs522 (x : ConvexMeasureNs406 N) (B : Finset ℝ) : Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t

omit [DecidableEq N] in
theorem ConvexMeasureNs522.mono {B B' : Finset ℝ} (h : ConvexMeasureNs522 x B) (le : B ⊆ B') : ConvexMeasureNs522 x B' :=
  fun s t hs hst hB => h s t hs hst fun b hb => hB b (le hb)

omit [DecidableEq N] in
theorem abs_lt_lem_136 (h : x.ConvexMeasureNs1992 I) : ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ ConvexMeasureNs522 x B := by
  classical
  obtain ⟨mono, fin, left, -, -, -, -⟩ := h
  refine ⟨(fin.toFinset.image fun v => sSup {u | x u = v}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hB => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  set S : Set ℝ := {u | x u = x s}
  have below : ∀ u ∈ S, u < t := fun u hu =>
    lt_of_not_ge fun hut => coeff_ne_zero_of_val_lem (le_antisymm (mono hst) (hu ▸ mono hut))
  have ne : S.Nonempty := ⟨s, rfl⟩
  have ub : t ∈ upperBounds S := fun u hu => (below u hu).le
  have hs' : s ≤ sSup S := le_csSup ⟨t, ub⟩ rfl
  have lt : sSup S < t := by
    refine (csSup_le ne ub).lt_of_ne fun e => ?_
    obtain ⟨ε, hε, hc⟩ := left t
    obtain ⟨u, hu, hut⟩ := exists_lt_of_lt_csSup ne (show t - ε < sSup S by linarith)
    exact coeff_ne_zero_of_val_lem (hu.symm.trans (hc u ⟨hut, ub hu⟩))
  rcases hB _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, fin.mem_toFinset.2 ⟨s, rfl⟩, rfl⟩,
    hs.trans_le hs'⟩) with h1 | h1 <;> linarith

omit [DecidableEq N] in
theorem ConvexMeasureNs522.IsCombinatoricsGraphLtPred14 {B : Finset ℝ} (h : ConvexMeasureNs522 x B) {a : ℝ} (ha : 0 ≤ a) :
    ConvexMeasureNs522 (IsCombinatoricsGraphLtPred14 a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hB
  show core_arithmetic_prop_lem_2 (fun t => x (t + a)) s = core_arithmetic_prop_lem_2 (fun t => x (t + a)) t
  rw [mono_exists_lem _ hs, mono_exists_lem _ (hs.trans_le hst)]
  refine h (s + a) (t + a) (by linarith) (by linarith) fun b hb => ?_
  rcases eq_or_ne b a with rfl | hba
  · left; linarith
  rcases hB (b - a) (Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hba, hb⟩, rfl⟩) with h | h
  exacts [Or.inl (by linarith), Or.inr (by linarith)]

omit [DecidableEq N] in
theorem ConvexMeasureNs522.convex_measure_eq_lem_86 (h : ConvexMeasureNs522 x ∅) (on : x.ConvexMeasureNs1992 I) {t : ℝ} (ht : 0 < t) : x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left t T) (by simp)]
  exact top_unique (hT ▸ on.mono (le_max_right t T))

theorem integrable_integral_eq_lem_22 {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → f t = c)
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

theorem integrable_card_integral_le_lem (m : ConvexMeasureNs2058 N) (n : ℕ) : ∀ {x x' : ConvexMeasureNs406 N} (B : Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.Chain2 → x'.Chain2 → x.ConvexMeasureNs1992 I → x'.ConvexMeasureNs1992 I → ConvexMeasureNs522 x B → ConvexMeasureNs522 x' B →
      IntegrableOn (fun t => abelian_heights_eq_lem_3072 I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, abelian_heights_eq_lem_3072 I (x t) (x' t) := by
  induction n with
  | zero =>
    intro x x' B hB _ hx hx' h h' b b'
    obtain rfl : B = ∅ := by simpa using hB
    obtain rfl : x = x' := funext fun t => (le_or_gt t 0).elim (fun ht => by rw [hx.2 t ht, hx'.2 t ht])
      fun ht => by rw [b.convex_measure_eq_lem_86 h ht, b'.convex_measure_eq_lem_86 h' ht]
    simp [convex_measure_eq_zero_lem_244]
  | succ n ih =>
    intro x x' B hB pos hx hx' h h' b b'
    rcases B.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
    · exact ih ∅ (by simp) pos hx hx' h h' b b'
    set a := B.min' coeff_ne_zero_of_val_lem
    have ha : 0 < a := pos a (B.min'_mem coeff_ne_zero_of_val_lem)
    have first : ∀ {y : ConvexMeasureNs406 N}, ConvexMeasureNs522 y B → ∀ t : ℝ, 0 < t → t ≤ a → y t = y a :=
      fun hy t ht core_arithmetic_prop_lem_2528 => hy t a ht core_arithmetic_prop_lem_2528 fun c hc => Or.inr (B.min'_le c hc)
    have card : ((B.erase a).image (· - a)).card ≤ n :=
      Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem (B.min'_mem coeff_ne_zero_of_val_lem)]; omega)
    have pos' : ∀ c ∈ (B.erase a).image (· - a), 0 < c := by
      simp only [Finset.forall_mem_image, Finset.mem_erase, sub_pos]
      exact fun c ⟨hca, hc⟩ => (B.min'_le c hc).lt_of_ne' hca
    obtain ⟨rc, matrixLinearDef_284⟩ := convex_measure_eq_lem_5072 h ha.le
    obtain ⟨tensor_liouville_eq_lem_788, rh'⟩ := convex_measure_eq_lem_5072 h' ha.le
    obtain ⟨int, le⟩ := ih _ card pos' rc tensor_liouville_eq_lem_788 matrixLinearDef_284 rh' (b.IsCombinatoricsGraphLtPred14 ha.le) (b'.IsCombinatoricsGraphLtPred14 ha.le)
    obtain ⟨fint, core_arithmetic_eq_lem_5096⟩ := integrable_integral_eq_lem_22 (f := fun t => abelian_heights_eq_lem_3072 I (x t) (x' t)) (c := abelian_heights_eq_lem_3072 I (x a) (x' a)) ha
      (fun t ht core_arithmetic_prop_lem_2528 => by simp only [first b t ht core_arithmetic_prop_lem_2528, first b' t ht core_arithmetic_prop_lem_2528])
      (fun t ht => by simp only [CombinatoricsGraphNs280.IsCombinatoricsGraphLtPred14, mono_exists_lem _ ht]) int
    refine ⟨fint, ?_⟩
    rw [convex_measure_eq_lem_5076 m hx h (a := (⟨a, ha.le⟩ : ℝ≥0)) ha (first b),
      convex_measure_eq_lem_5076 m hx' h' (a := (⟨a, ha.le⟩ : ℝ≥0)) ha (first b'), core_arithmetic_eq_lem_5096]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ?_ le)
    erw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left (convex_measure_le_of_abs_lem m (h.pos a ha) (h'.pos a ha)) ha.le

theorem integral_le_lem (m : ConvexMeasureNs2058 N) (hx : x.Chain2) (hx' : x'.Chain2) (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, abelian_heights_eq_lem_3072 I (x t) (x' t) := by
  obtain ⟨B, hB, artin_galois_eq_lem_2998⟩ := abs_lt_lem_136 h
  obtain ⟨B', hB', h_step_hyp_38374⟩ := abs_lt_lem_136 h'
  exact (integrable_card_integral_le_lem m _ (B ∪ B') le_rfl
    (fun b hb => (Finset.mem_union.1 hb).elim (hB b) (hB' b)) hx hx' h h'
    (artin_galois_eq_lem_2998.mono Finset.subset_union_left) (h_step_hyp_38374.mono Finset.subset_union_right)).2

theorem convex_measure_le_lem_42 (m : ConvexMeasureNs2058 N) (hx : x.Chain2) (hx' : x'.Chain2) (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I) {T ε : ℝ}
    (hT : 0 ≤ T) (top : ∀ t, T < t → x t = x' t) (close : ∀ t, 0 < t → abelian_heights_eq_lem_3072 I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T * ε := by
  refine (integral_le_lem m hx hx' h h').trans ?_
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc 0 T) measurableSet_Ioi
    Set.Ioc_subset_Ioi_self fun t ht => ?_]
  · refine (Real.le_norm_self _).trans <|
      (norm_setIntegral_le_of_norm_le_const (C := ε) measure_Ioc_lt_top fun t ht => ?_).trans_eq
        (by simp [measureReal_def, hT, mul_comm])
    rw [Real.norm_of_nonneg (convex_measure_eq_zero_lem_1006 I _ _)]
    exact close t ht.1
  · rw [top t (lt_of_not_ge fun hle => ht.2 ⟨ht.1, hle⟩), convex_measure_eq_zero_lem_244]

end PlacedTensorLiouville.CombinatoricsGraphNs280
