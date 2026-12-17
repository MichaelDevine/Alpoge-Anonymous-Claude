module

public import Proofs.Measure.MeasureIntegrableFilterDefs
public import Proofs.Measure.MeasureIntegrableIntegral28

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
  have h : rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 / r ^ 2 :=
    (le_div_iff₀' (by positivity)).2 (aux_le_lem_2020 x y a hr)
  have := aux_sym_5520 (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  rw [rel] at h
  linarith

theorem le_of_tendsto_nhds_lem_10 {L' : Type*} [aux_sym_7861 L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → aux_sym_6440 L}
    {y : α → aux_sym_6440 L'} {x₀ : aux_sym_6440 L} {y₀ : aux_sym_6440 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) : val (x₀.step a) ≤ val (y₀.step a) := by
  refine ge_of_tendsto (tendsto_nhds_lem_297 y₀ a) (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  have hr : 0 < (a - b) / 2 := by linarith
  set r := (a - b) / 2 with hrd
  have lim : Tendsto (fun n => val (y₀.step b) + dist (y n) y₀ ^ 2 / r ^ 2 + dist x₀ (x n) ^ 2 / r ^ 2) l
      (𝓝 (val (y₀.step b) + dist y₀ y₀ ^ 2 / r ^ 2 + dist x₀ x₀ ^ 2 / r ^ 2)) :=
    ((((hy.dist tendsto_const_nhds).pow 2).div_const _).const_add _).add
      (((tendsto_const_nhds.dist hx).pow 2).div_const _)
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := dist_le_lem_274 x₀ (x n) a hr
  have h₂ := dist_le_lem_274 (y n) y₀ (a - r) hr
  rw [show a - r - r = b by rw [hrd]; ring] at h₂
  linarith [h n (a - r)]

theorem eq_of_tendsto_nhds_lem_11 {L' : Type*} [aux_sym_7861 L'] {α : Type*} {l : Filter α} [l.NeBot] {x : α → aux_sym_6440 L}
    {y : α → aux_sym_6440 L'} {x₀ : aux_sym_6440 L} {y₀ : aux_sym_6440 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.aux_decl_3 = y₀.aux_decl_3 :=
  aux_eq_lem_9475 _ fun a => by
    rw [aux_eq_lem_3850]
    exact le_antisymm (le_of_tendsto_nhds_lem_10 hy hx (fun n b => (h n b).ge) a)
      (le_of_tendsto_nhds_lem_10 hx hy (fun n b => (h n b).le) a)

theorem le_of_nnreal_lem_161 (t : ℝ≥0) {x y : aux_sym_6440 L} (h : x ≤ y) : t • x ≤ t • y := fun a => by
  rw [aux_eq_lem_22, aux_eq_lem_22, aux_lem_33349, aux_lem_33349]
  split_ifs
  exacts [le_rfl, h _]

theorem le_of_nnreal_lem_185 (A : ℝ≥0) {x y : aux_sym_6440 L} (h : x ≤ y) : x.aux_decl_133 A ≤ y.aux_decl_133 A := fun a => by
  rw [aux_sym_7525, aux_sym_7525]
  split_ifs
  exacts [le_rfl, h _, le_rfl]

theorem eq_of_nnreal_lem_78 {t : ℝ≥0} (ht : t ≠ 0) (x : aux_sym_6440 L) (c : ℝ) :
    t • x.aux_sym_366 c = (t • x).aux_sym_366 (t * c) := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_sym_10291 ht, aux_sym_3903, aux_sym_3903, aux_sym_10291 ht, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]

theorem tendsto_nhds_of_filter_lem_10 {α : Type*} {l : Filter α} {x : α → aux_sym_6440 L} {c : α → ℝ} {x₀ : aux_sym_6440 L} {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).aux_sym_366 (c n)) l (𝓝 (x₀.aux_sym_366 c₀)) := by
  have bound : ∀ n, dist ((x n).aux_sym_366 (c n)) (x₀.aux_sym_366 c₀) ≤ dist (x n) x₀ + |c n - c₀| * √(aux_sym_127 L) :=
    fun n => (dist_triangle _ (x₀.aux_sym_366 (c n)) _).trans (add_le_add (dist_eq_lem_94 _ _ _).le
      (dist_le_lem_143 (abs_nonneg _) (fun a => x₀.anti (by linarith [le_abs_self (c n - c₀)]))
        fun a => x₀.anti (by linarith [neg_abs_le (c n - c₀)])))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) bound ?_)
  simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add ((hc.sub_const c₀).abs.mul_const √(aux_sym_127 L))

end aux_sym_6440
end aux_sym_4249
