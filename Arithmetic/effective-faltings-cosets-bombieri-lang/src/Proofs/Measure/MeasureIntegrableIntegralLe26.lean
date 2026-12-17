module

public import Proofs.Measure.MeasureIntegrableFilterDefs
public import Proofs.Measure.MeasurableMeasureIntegrable43
public import Proofs.Measure.MeasureFilterEnnrealLe
public import Proofs.Measure.MeasureIntegralFilterEq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L L' : Type*} [aux_sym_7861 L] [aux_sym_7861 L']

theorem aux_le_lem_8210 {f : L → L'} (hf : Monotone f)
    (aux_sym_10973 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  have h₁ := aux_sym_10973 a (a ⊓ b) inf_le_left
  have h₂ := aux_sym_5520 (hf.map_inf_le a b)
  rw [rel, rel]
  linarith

theorem le_of_tendsto_nhds_lem_23 {f : L → L'} (hf : Monotone f)
    (aux_sym_10973 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → aux_sym_6440 L} {y : α → aux_sym_6440 L'} {x₀ : aux_sym_6440 L} {y₀ : aux_sym_6440 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => aux_le_lem_4638 ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith [mem_Iio.1 hb], by ring⟩
  have bound : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤ dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2 := by
    intro n
    have h₁ := aux_le_lem_7259 (f (x₀.step a)) (f ((x n).step (a - r))) (y₀.step (a - r - r))
    have h₂ := aux_le_lem_8210 hf aux_sym_10973 (x₀.step a) ((x n).step (a - r))
    have h₃ := aux_le_lem_5168 (h n (a - r)) (y₀.step (a - r - r))
    have h₄ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃)) (sq_nonneg r)
    linarith [aux_le_lem_2020 x₀ (x n) a hr, aux_le_lem_2020 (y n) y₀ (a - r) hr]
  have lim : Tendsto (fun n => dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x₀)).dist hx).pow 2).add ((hy.dist (tendsto_const_nhds (x := y₀))).pow 2)
  have := ge_of_tendsto' lim bound
  exact nonpos_of_mul_nonpos_right this (by positivity)

theorem dist_le_lem_222 {x y : aux_sym_6440 L} {R : ℝ} (hx : AuxNs381 x R) (hy : AuxNs381 y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.aux_sym_181 - x.aux_sym_181) := by
  have e : ∫ p, |p.1 - p.2| ∂aux_decl_825 x y = y.aux_sym_181 - x.aux_sym_181 := by
    rw [integral_eq_lem_109 x y, integral_eq_lem_87 x y, ← integral_sub (integrable_lem_50 x y) (integrable_lem_87 x y)]
    refine integral_congr_ae ((aux_le_lem_3372 h).mono fun p hp => ?_)
    simp only [abs_sub_comm p.1, abs_of_nonneg (sub_nonneg.2 hp)]
  exact e ▸ (integral_dist_le_lem_3 hx hy).1

theorem dist_le_of_nnreal_lem_60 {x y : aux_sym_6440 L} {R : ℝ≥0} (hy : AuxNs381 y R) : dist x (x.aux_decl_133 R) ≤ 2 * dist x y := by
  have h₁ := (of_nnreal_lem_366 (L := L) R).dist_le_mul y x
  rw [hy.aux_eq_lem_10710, NNReal.coe_one, one_mul, dist_comm y x] at h₁
  linarith [dist_triangle x y (x.aux_decl_133 R)]

theorem dist_le_of_nnreal_lem_30 (x : aux_sym_6440 L) {A B : ℝ≥0} (h : A ≤ B) : dist x (x.aux_decl_133 B) ≤ 2 * dist x (x.aux_decl_133 A) :=
  dist_le_of_nnreal_lem_60 ((of_nnreal_lem_371 x A).mono h)

theorem aux_iff_lem_219 {x : aux_sym_6440 L} {R : ℝ} : AuxNs381 x R ↔
    (∀ a, (const (-R) : aux_sym_6440 L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : aux_sym_6440 L).step a := by
  constructor
  · refine fun h => ⟨fun a => ?_, fun a => ?_⟩ <;> rw [aux_sym_7735] <;> split_ifs with ha
    exacts [(h.low a ha).ge, bot_le, le_top, (h.high a (not_le.1 ha)).le]
  · exact fun h => ⟨fun a ha => top_unique ((aux_eq_lem_12571 ha).ge.trans (h.1 a)),
      fun a ha => bot_unique ((h.2 a).trans (aux_eq_lem_3421 ha).le)⟩

theorem AuxNs381.aux_le_lem_6447 {x : aux_sym_6440 L} {R : ℝ} (h : AuxNs381 x R) (hR : 0 ≤ R) : aux_sym_2804 x ≤ R * √(aux_sym_127 L) := by
  refine (pow_le_pow_iff_left₀ (aux_sym_6881 x) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt aux_sym_7861.aux_sym_505]
  exact aux_le_lem_8212 (h.low _ le_rfl) h.high

theorem sum_le_of_finset_lem_68 {J : Type*} (s : Finset J) {V y : aux_sym_6440 L} {z : J → aux_sym_6440 L}
    (pos : ∀ a, ∑ j ∈ s, aux_sym_6129 (aux_sym_294 (V.step a)) (z j) ≤ aux_sym_6129 (aux_sym_294 (V.step a)) y) (hm : y.aux_sym_181 = ∑ j ∈ s, (z j).aux_sym_181)
    (h : aux_sym_6129 V y ≤ ∑ j ∈ s, aux_sym_6129 V (z j)) (a : ℝ) : aux_sym_6129 (aux_sym_294 (V.step a)) y ≤ ∑ j ∈ s, aux_sym_6129 (aux_sym_294 (V.step a)) (z j) := by
  obtain ⟨aux_sym_2235, h_step_35699⟩ : ∃ aux_sym_2235 : aux_sym_6440 L → ℝ → ℝ,
      ∀ w b, aux_sym_2235 w b = aux_sym_6129 (aux_sym_294 (V.step b)) w - if b ≤ 0 then w.aux_sym_181 else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ → ℝ, ∀ b, ε b = aux_sym_6129 (aux_sym_294 (V.step b)) y - ∑ j ∈ s, aux_sym_6129 (aux_sym_294 (V.step b)) (z j) :=
    ⟨_, fun _ => rfl⟩
  have int : ∀ w, Integrable (aux_sym_2235 w) := fun w => funext (h_step_35699 w) ▸ integrable_le_lem_5 V w
  have eq : ∀ w, ∫ b, aux_sym_2235 w b = aux_sym_6129 V w := fun w => by simp only [h_step_35699, ← integral_lem_11]
  have split : ε = fun b => aux_sym_2235 y b - ∑ j ∈ s, aux_sym_2235 (z j) b := funext fun b => by
    simp only [hε, h_step_35699, hm, Finset.sum_sub_distrib]
    split_ifs <;> simp
  have aux_sym_2670 : Integrable fun b => ∑ j ∈ s, aux_sym_2235 (z j) b := integrable_finsetSum s fun j _ => int _
  have h_step_46634 : Integrable ε := split ▸ (int y).sub aux_sym_2670
  have nonneg : 0 ≤ ε := fun b => hε b ▸ sub_nonneg.2 (pos b)
  have zero : ∫ b, ε b = 0 := by
    refine le_antisymm ?_ (integral_nonneg nonneg)
    rw [split, integral_sub (int _) aux_sym_2670, integral_finsetSum s fun j _ => int _]
    simpa only [eq, sub_nonpos] using h
  have ae := (integral_eq_zero_iff_of_nonneg nonneg h_step_46634).1 zero
  have cont : ∀ w : aux_sym_6440 L, Tendsto (fun b => aux_sym_6129 (aux_sym_294 (V.step b)) w) (𝓝[<] a) (𝓝 (aux_sym_6129 (aux_sym_294 (V.step a)) w)) :=
    fun w => ((continuous_lem_125.comp (Continuous.prodMk_left w)).tendsto _).comp (tendsto_nhds_lem_208 V a)
  have h_step_37607 : Tendsto ε (𝓝[<] a) (𝓝 (ε a)) := by
    rw [funext hε]
    exact (cont y).sub (tendsto_finsetSum s fun j _ => cont _)
  have : ε a = 0 := by
    refine tendsto_nhds_unique_of_frequently_eq h_step_37607 tendsto_const_nhds
      ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
    by_contra! aux_sym_8036
    have := measure_mono_null (s := Ioo l a) (fun b hb => aux_sym_8036 b hb) ae
    simp [hl.not_ge] at this
  exact (sub_eq_zero.1 (hε a ▸ this)).le

end aux_sym_6440
end aux_sym_4249
