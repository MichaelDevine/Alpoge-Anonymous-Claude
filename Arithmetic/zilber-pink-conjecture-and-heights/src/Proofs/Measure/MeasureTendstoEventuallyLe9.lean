module

public import Proofs.Measure.MeasureIntegrableEventuallyDefs
public import Proofs.Measure.MeasureIntegrableIntegralEq60

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L]

theorem dist_le_lem_274 (x y : aux_sym_6440 L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h := (le_div_iff₀' (by positivity)).2 (aux_le_lem_2020 x y a hr)
  have := aux_sym_5520 (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  unfold rel at h
  linarith

private theorem eventually_dist_lt_of_tendsto_lem {α X : Type*} [PseudoMetricSpace X] {l : Filter α}
    {x : α → X} {x₀ : X} (hx : Tendsto x l (𝓝 x₀)) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, dist (x n) x₀ ^ 2 / r ^ 2 < ε :=
  (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _).eventually_lt_const (by simpa)

theorem le_of_tendsto_nhds_lem_10 {L' : Type*} [aux_sym_7861 L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → aux_sym_6440 L}
    {y : α → aux_sym_6440 L'} {x₀ : aux_sym_6440 L} {y₀ : aux_sym_6440 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) :
    val (x₀.step a) ≤ val (y₀.step a) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨b, hb, hbv⟩ := aux_lt_lem_1277 y₀ a (ε := ε / 3) (by positivity)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith, by ring⟩
  obtain ⟨n, hn1, hn2⟩ := ((eventually_dist_lt_of_tendsto_lem hx r (ε := ε / 3) (by positivity)).and
    (eventually_dist_lt_of_tendsto_lem hy r (ε := ε / 3) (by positivity))).exists
  have e1 := dist_le_lem_274 x₀ (x n) a hr
  rw [dist_comm] at e1
  linarith [h n (a - r), dist_le_lem_274 (y n) y₀ (a - r) hr]

private local instance h_step_23019 (x : aux_sym_6440 L) : IsFiniteMeasure (aux_decl_825 x x) :=
  (aux_lem_8969 x x).choose_spec.1

private local instance h_step_28725 (x : aux_sym_6440 L) : IsFiniteMeasure x.aux_decl_3 := by
  unfold aux_decl_3
  infer_instance

private theorem aux_eq_lem_12356 (x : aux_sym_6440 L) (a : ℝ) : x.aux_decl_3.real (Set.Ici a) = val (x.step a) := by
  have h1 : (aux_decl_825 x x).real (Set.Ici a ×ˢ Set.Ici a) = val (x.step a ⊓ x.step a) :=
    (aux_lem_8969 x x).choose_spec.2 a a
  rw [aux_decl_3, map_measureReal_apply measurable_fst measurableSet_Ici, ← Set.prod_univ,
    ← Set.Ici_union_Iio (a := a), Set.prod_union, measureReal_union
      (Set.disjoint_prod.2 (.inr (Set.Ici_disjoint_Iio le_rfl))) (measurableSet_Ici.prod
      measurableSet_Iio), h1, aux_eq_lem_6837, rel, add_sub_cancel]

theorem eq_of_tendsto_nhds_lem_11 {L' : Type*} [aux_sym_7861 L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → aux_sym_6440 L}
    {y : α → aux_sym_6440 L'} {x₀ : aux_sym_6440 L} {y₀ : aux_sym_6440 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.aux_decl_3 = y₀.aux_decl_3 := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal, aux_eq_lem_12356, aux_eq_lem_12356,
    le_antisymm (le_of_tendsto_nhds_lem_10 hx hy (fun n b => (h n b).le) a)
      (le_of_tendsto_nhds_lem_10 hy hx (fun n b => (h n b).ge) a)]

theorem le_of_nnreal_lem_161 (t : ℝ≥0) {x y : aux_sym_6440 L} (h : x ≤ y) : t • x ≤ t • y := by
  intro a
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simpa only [aux_sym_10291 ht] using h _

theorem le_of_nnreal_lem_185 (A : ℝ≥0) {x y : aux_sym_6440 L} (h : x ≤ y) : x.aux_decl_133 A ≤ y.aux_decl_133 A := by
  intro a
  rw [aux_sym_7525, aux_sym_7525]
  split_ifs <;> simp [h a]

theorem eq_of_nnreal_lem_78 {t : ℝ≥0} (ht : t ≠ 0) (x : aux_sym_6440 L) (c : ℝ) :
    t • x.aux_sym_366 c = (t • x).aux_sym_366 (t * c) := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  simp [aux_sym_10291 ht, sub_div, ht]

private theorem dist_le_lem_194 (x : aux_sym_6440 L) (c d : ℝ) :
    dist (x.aux_sym_366 c) (x.aux_sym_366 d) ≤ |c - d| * √(aux_sym_127 L) := by
  apply dist_le_lem_143 (abs_nonneg _) <;> intro a <;> simp only [aux_sym_3903] <;>
    exact x.anti (by linarith [le_abs_self (c - d), neg_abs_le (c - d)])

theorem tendsto_nhds_of_filter_lem_10 {α : Type*} {l : Filter α} {x : α → aux_sym_6440 L} {c : α → ℝ} {x₀ : aux_sym_6440 L}
    {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).aux_sym_366 (c n)) l (𝓝 (x₀.aux_sym_366 c₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (x₀.aux_sym_366 (c n)) _).trans
    (add_le_add (dist_eq_lem_94 (x n) x₀ (c n)).le (dist_le_lem_194 x₀ (c n) c₀))) ?_
  simpa [Real.dist_eq] using hx.add ((tendsto_iff_dist_tendsto_zero.1 hc).mul_const (√(aux_sym_127 L)))

end aux_sym_6440
end aux_sym_4249
