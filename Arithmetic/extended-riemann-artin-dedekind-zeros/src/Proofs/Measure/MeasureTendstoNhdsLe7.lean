module

public import Proofs.Measure.MeasureIntegrableEventuallyDefs
public import Proofs.Measure.MeasurableMeasureIntegrable148
public import Proofs.Measure.MeasureIntegrableIntegralLe41
public import Proofs.Measure.MeasureIntegralFilterMem

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L L' : Type*} [aux_sym_7861 L] [aux_sym_7861 L']

theorem aux_le_lem_8210 {f : L → L'} (hf : Monotone f)
    (aux_sym_10973 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    rel (f a) (f b) ≤ rel a b := by
  have := aux_sym_5520 (le_inf (hf (inf_le_left : a ⊓ b ≤ a)) (hf inf_le_right))
  unfold AuxStruct315.rel
  linarith [aux_sym_10973 a (a ⊓ b) inf_le_left]

theorem le_of_tendsto_nhds_lem_23 {f : L → L'} (hf : Monotone f)
    (aux_sym_10973 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α}
    [l.NeBot] {x : α → aux_sym_6440 L} {y : α → aux_sym_6440 L'} {x₀ : aux_sym_6440 L} {y₀ : aux_sym_6440 L'}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => aux_le_lem_4638 ?_
  have hr : 0 < (a - b) / 2 := by linarith [mem_Iio.1 hb]
  rw [show b = a - (a - b) / 2 - (a - b) / 2 by ring]
  generalize (a - b) / 2 = r at hr ⊢
  have key : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤
      dist (x n) x₀ ^ 2 + dist (y n) y₀ ^ 2 := fun n => by
    have e₁ := aux_le_lem_2020 x₀ (x n) a hr
    rw [dist_comm] at e₁
    have := (aux_le_lem_7259 (f (x₀.step a)) _ (y₀.step (a - r - r))).trans <| add_le_add
      ((aux_le_lem_9646 _ (h n (a - r))).trans (aux_le_lem_8210 hf aux_sym_10973 _ _)) le_rfl
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg r), aux_le_lem_2020 (y n) y₀ (a - r) hr]
  have lim := ((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).add
    ((tendsto_iff_dist_tendsto_zero.1 hy).pow 2)
  nlinarith [ge_of_tendsto' (by simpa using lim) key, pow_pos hr 2]

theorem dist_le_lem_222 {x y : aux_sym_6440 L} {R : ℝ} (hx : AuxNs381 x R) (hy : AuxNs381 y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.aux_sym_181 - x.aux_sym_181) := by
  refine (integral_dist_le_lem_3 hx hy).1.trans_eq ?_
  rw [integral_eq_lem_87 x y, integral_eq_lem_109 x y, ← integral_sub (integrable_lem_50 x y) (integrable_lem_87 x y)]
  exact congrArg _ (integral_congr_ae ((aux_le_lem_3372 h).mono fun p hp =>
    (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _)))

theorem dist_le_of_nnreal_lem_60 {x y : aux_sym_6440 L} {R : ℝ≥0} (hy : AuxNs381 y R) :
    dist x (x.aux_decl_133 R) ≤ 2 * dist x y := by
  have hl : dist (y.aux_decl_133 R) (x.aux_decl_133 R) ≤ dist y x := by simpa using (of_nnreal_lem_366 R).dist_le_mul y x
  rw [hy.aux_eq_lem_10710] at hl
  linarith [dist_triangle x y (x.aux_decl_133 R), dist_comm x y]

theorem dist_le_of_nnreal_lem_30 (x : aux_sym_6440 L) {A B : ℝ≥0} (h : A ≤ B) :
    dist x (x.aux_decl_133 B) ≤ 2 * dist x (x.aux_decl_133 A) :=
  dist_le_of_nnreal_lem_60 ((of_nnreal_lem_371 x A).mono (by exact_mod_cast h))

theorem aux_iff_lem_219 {x : aux_sym_6440 L} {R : ℝ} : AuxNs381 x R ↔
    (∀ a, (const (-R) : aux_sym_6440 L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : aux_sym_6440 L).step a := by
  constructor
  · intro hx
    refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [aux_sym_7735] <;> split_ifs with ha <;>
      simp_all [hx.low a, hx.high a]
  · exact fun ⟨h₁, h₂⟩ => ⟨fun a ha => by simpa [aux_eq_lem_12571 ha] using h₁ a,
      fun a ha => by simpa [aux_eq_lem_3421 ha] using h₂ a⟩

theorem AuxNs381.aux_le_lem_6447 {x : aux_sym_6440 L} {R : ℝ} (h : AuxNs381 x R) (hR : 0 ≤ R) :
    aux_sym_2804 x ≤ R * √(aux_sym_127 L) := by
  rw [← Real.sqrt_sq hR, ← Real.sqrt_mul (sq_nonneg R)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (aux_le_lem_8212 (h.low (-R) le_rfl) h.high))

theorem sum_le_of_finset_lem_68 {J : Type*} (s : Finset J) {V y : aux_sym_6440 L} {z : J → aux_sym_6440 L}
    (pos : ∀ a, ∑ j ∈ s, aux_sym_6129 (aux_sym_294 (V.step a)) (z j) ≤ aux_sym_6129 (aux_sym_294 (V.step a)) y)
    (hm : y.aux_sym_181 = ∑ j ∈ s, (z j).aux_sym_181) (h : aux_sym_6129 V y ≤ ∑ j ∈ s, aux_sym_6129 V (z j)) (a : ℝ) :
    aux_sym_6129 (aux_sym_294 (V.step a)) y ≤ ∑ j ∈ s, aux_sym_6129 (aux_sym_294 (V.step a)) (z j) := by
  have hint := fun w : aux_sym_6440 L => integrable_le_lem_5 V w
  have hsum := integrable_finsetSum s fun j _ => hint (z j)
  let g : ℝ → ℝ := fun c => aux_sym_6129 (aux_sym_294 (V.step c)) y - ∑ j ∈ s, aux_sym_6129 (aux_sym_294 (V.step c)) (z j)
  have hg : g = fun c => (aux_sym_6129 (aux_sym_294 (V.step c)) y - if c ≤ 0 then y.aux_sym_181 else 0) -
      ∑ j ∈ s, (aux_sym_6129 (aux_sym_294 (V.step c)) (z j) - if c ≤ 0 then (z j).aux_sym_181 else 0) := by
    funext c
    by_cases hc : c ≤ 0 <;> simp [g, hc, hm, Finset.sum_sub_distrib]
  have g_nonneg : 0 ≤ g := fun c => sub_nonneg.2 (pos c)
  have aux_sym_9332 : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg g_nonneg (by rw [hg]; exact (hint y).sub hsum)).1
      (le_antisymm ?_ (integral_nonneg g_nonneg))
    rw [hg, integral_sub (hint y) hsum, integral_finsetSum s fun j _ => hint (z j)]
    simp only [← integral_lem_11]
    linarith
  have hcont : Continuous fun u : aux_sym_6440 L => aux_sym_6129 u y - ∑ j ∈ s, aux_sym_6129 u (z j) := by
    unfold aux_sym_6129 aux_sym_2804
    fun_prop
  by_contra aux_sym_8036
  obtain ⟨c, hc, hcU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 <|
    ((hcont.tendsto _).comp (tendsto_nhds_lem_208 V a)).eventually_ne
      (sub_pos.2 (not_le.1 aux_sym_8036)).ne'
  have := measure_mono_null hcU (ae_iff.1 aux_sym_9332)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith [mem_Iio.1 hc]

end aux_sym_6440
end aux_sym_4249
