module

public import Proofs.Measure.MeasureIntegrableIntegralLe20
public import Proofs.Measure.MeasureIntegrableIntegralLe8
public import Proofs.Measure.MeasurableMeasureIntegrableLe13

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L] {x x' n n' y : aux_sym_6440 L} {S T : L}

theorem aux_sym_9799.aux_lem_32928 (hx : aux_sym_9799 x x') (hn : aux_sym_9799 n n') (h : AuxNs5301 n n' x) (h' : AuxNs5301 n n' x') :
    AuxNs5301 x x' n ∧ AuxNs5301 x x' n' := by
  rw [hn.aux_sym_6701, aux_sym_876 x, aux_sym_876 x] at h
  rw [hn.aux_sym_6701, aux_sym_876 x', aux_sym_876 x'] at h'
  rw [hx.aux_sym_6701, hx.aux_sym_6701]
  constructor <;> linarith [hx.aux_le_lem_6218 n, hx.aux_le_lem_6218 n']

theorem aux_sym_9799.aux_lem_31950 (h : aux_sym_9799 x x') (hS : AuxNs6352 x x' S) (hT : AuxNs6352 x x' T) :
    AuxNs6352 x x' (S ⊔ T) ∧ AuxNs6352 x x' (S ⊓ T) := by
  unfold AuxNs6352 at *
  constructor <;> linarith [h.aux_le_lem_6218 (aux_sym_294 (S ⊔ T)), h.aux_le_lem_6218 (aux_sym_294 (S ⊓ T)), aux_le_lem_735 x S T,
    aux_le_lem_735 x' S T]

theorem aux_lem_25144 (x x' : aux_sym_6440 L) : AuxNs6352 x x' ⊥ := by simp [AuxNs6352, aux_eq_zero_lem_892]

theorem aux_sym_9799.aux_lem_19603 (h : aux_sym_9799 x x') : x.aux_sym_181 + x'.aux_sym_181 = 0 := by rw [← aux_eq_lem_2289, h, aux_sym_8397]

theorem aux_sym_9799.aux_lem_32204 (h : aux_sym_9799 x x') : AuxNs6352 x x' ⊤ := by
  simpa [AuxNs6352, aux_eq_lem_4087, aux_eq_lem_2372] using h.aux_lem_19603

theorem aux_sym_9799.of_finset_lem_170 (h : aux_sym_9799 x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, AuxNs6352 x x' (A j)) : AuxNs6352 x x' (s.sup A) :=
  Finset.sup_induction (aux_lem_25144 x x') (fun _ a _ b => (h.aux_lem_31950 a b).1) hA

theorem AuxNs6352.smul (h : AuxNs6352 x x' S) (c : ℝ≥0) : AuxNs6352 (c • x) (c • x') S := by
  rw [AuxNs6352, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, ← mul_add, h, mul_zero]

theorem aux_sym_9799.aux_eq_lem_3966 (h : aux_sym_9799 x x') (h' : aux_sym_9799 x y) (hy : AuxNs5301 x x' y) : y = x' :=
  h.aux_lem_114 hy h.aux_lem_6816 (Eq.trans h'.symm (Eq.symm h.symm))

theorem aux_sym_9799.aux_eq_lem_5913 (h : aux_sym_9799 x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  have := aux_le_lem_6193 x x' a b
  rwa [h, aux_eq_lem_274, aux_eq_lem_3421 hab, le_bot_iff] at this

theorem aux_lem_23755 (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥) (hm : 0 ≤ x.aux_sym_181 + x'.aux_sym_181) : aux_sym_9799 x x' := by
  refine aux_eq_lem_1030 (fun a b => ?_) (by rwa [aux_sym_8397])
  rcases le_or_gt (a + b) 0 with hab | hab
  · rw [aux_eq_lem_274, aux_eq_lem_12571 hab]; exact le_top
  · rw [h a b hab]; exact bot_le

theorem aux_sym_9799.aux_sym_366 (h : aux_sym_9799 x x') (c : ℝ) : aux_sym_9799 (x.aux_sym_366 c) (x'.aux_sym_366 (-c)) :=
  aux_lem_23755 (fun a b hab => h.aux_eq_lem_5913 (by linarith))
    (by rw [aux_eq_lem_11344, aux_eq_lem_11344]; linarith [h.aux_lem_19603])

theorem aux_sym_9799.aux_lem_575 (hx : aux_sym_9799 x x') (hn : aux_sym_9799 n n') (h : AuxNs5301 n n' x') (h' : AuxNs5301 x x' n) :
    dist x' n' = dist x n := by
  rw [hn.aux_sym_6701] at h
  rw [hx.aux_sym_6701, aux_sym_876 n, aux_sym_876 n] at h'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_lem, dist_lem, (dist_eq_lem_16 hx).1, (dist_eq_lem_16 hn).1]
  linarith

theorem eq_of_nnreal_lem_516 {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : aux_sym_6440 L) : (c • x).aux_decl_133 (c * A) = c • x.aux_decl_133 A := by
  have hc' : (0 : ℝ) < c := by positivity
  ext a
  rw [aux_sym_7525, aux_sym_10291 hc, aux_sym_10291 hc, aux_sym_7525]
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl) <;> rw [div_le_iff₀' hc', NNReal.coe_mul]
  rw [mul_neg]

theorem dist_le_lem_361 {R η : ℝ} (hR : 0 ≤ R) (hx : AuxNs381 x R) (hy : AuxNs381 y R)
    (h : ∀ a, aux_decl_247 (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (aux_le_lem_7355 _ _).trans (h 0)
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (aux_decl_825 x y) := (integrable_lem_87 x y).sub (integrable_lem_50 x y)
  have aux_sym_3811 : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (aux_decl_825 x y) := (integrable_lem_50 x y).sub (integrable_lem_87 x y)
  have swap : ∫ p, max (p.2 - p.1) 0 ∂aux_decl_825 x y = ∫ a, rel (y.step a) (x.step a) := by
    rw [← integral_eq_lem_107, aux_eq_lem_4314 x y, integral_map measurable_swap.aemeasurable (by fun_prop)]
    rfl
  have abs : ∫ p, |p.1 - p.2| ∂aux_decl_825 x y = ∫ a, aux_decl_247 (x.step a) (y.step a) := by
    simp only [aux_eq_lem_3486]
    rw [integral_add (integrable_lem_73 x y) (integrable_lem_73 y x), ← swap, ← integral_eq_lem_107,
      ← integral_add int.pos_part aux_sym_3811.pos_part]
    congr 1
    ext p
    rw [← neg_sub p.1 p.2, max_zero_add_max_neg_zero_eq_abs_self]
  have bound : ∫ a, aux_decl_247 (x.step a) (y.step a) ≤ 2 * R * η := by
    have e : ∫ a, (Ioc (-R) R).indicator (fun _ => η) a = 2 * R * η := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
        smul_eq_mul]
      ring
    rw [← e]
    refine integral_mono_of_nonneg (ae_of_all _ fun a => aux_le_lem_7355 _ _)
      ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)) (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a
    · simp only [indicator_of_notMem ha]
      rcases not_and_or.1 ha with l | l
      · rw [hx.low a (not_lt.1 l), hy.low a (not_lt.1 l), aux_sym_5233]
      · rw [hx.high a (not_le.1 l), hy.high a (not_le.1 l), aux_sym_5233]
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ((integral_dist_le_lem_3 hx hy).1.trans ?_)
  rw [abs, mul_pow, Real.sq_sqrt hη, sq, mul_assoc (2 * R)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

theorem dist_le_of_nnreal_lem_8 {η : ℝ} (h : ∀ a, aux_decl_247 (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.aux_decl_133 A) + dist y (y.aux_decl_133 A) + 2 * A * √η := by
  have aux_sym_3679 : dist (x.aux_decl_133 A) (y.aux_decl_133 A) ≤ 2 * A * √η :=
    dist_le_lem_361 A.2 (of_nnreal_lem_371 x A) (of_nnreal_lem_371 y A) fun a => by
      rw [aux_sym_7525, aux_sym_7525]
      split_ifs
      exacts [(aux_sym_5233 _).trans_le ((aux_le_lem_7355 _ _).trans (h a)), h a,
        (aux_sym_5233 _).trans_le ((aux_le_lem_7355 _ _).trans (h a))]
  linarith [dist_triangle4 x (x.aux_decl_133 A) (y.aux_decl_133 A) y, dist_comm y (y.aux_decl_133 A)]

theorem dist_eq_of_nnreal_lem_11 {L' : Type*} [aux_sym_7861 L'] {y : aux_sym_6440 L'} (h : x.aux_decl_3 = y.aux_decl_3) (A : ℝ≥0) :
    dist x (x.aux_decl_133 A) = dist y (y.aux_decl_133 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, integral_dist_eq_of_nnreal_lem, integral_dist_eq_of_nnreal_lem, h]

section Map
variable {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem aux_eq_lem_6008 {V : aux_sym_6440 L} (h : aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht V) (aux_decl_211 f aux_sym_6589 ht y) ≤ aux_sym_6129 V y) (a : ℝ) :
    aux_sym_6129 (aux_sym_294 (f (V.step a))) (aux_decl_211 f aux_sym_6589 ht y) = aux_sym_6129 (aux_sym_294 (V.step a)) y := by
  rw [← aux_sym_824 f aux_sym_6589 ht, integral_le_lem_12, integral_le_lem_12, aux_eq_lem_3696 f aux_sym_6589 ht h]

theorem aux_eq_lem_5172 {V : aux_sym_6440 L} (h : aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht V) (aux_decl_211 f aux_sym_6589 ht y) ≤ aux_sym_6129 V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = aux_sym_6129 x y := by
  rw [integral_lem_11, integral_lem_11 x y, aux_eq_lem_4859]
  congr 1
  ext a
  congr 1
  rcases hx a with e | e | ⟨b, e⟩ <;> rw [aux_sym_824, e]
  · rw [ht, aux_eq_lem_4087, aux_eq_lem_4087, aux_eq_lem_2372, aux_eq_lem_2372, aux_eq_lem_4859]
  · rw [aux_eq_lem_5399 f aux_sym_6589, aux_eq_zero_lem_892, aux_eq_zero_lem_892, aux_eq_zero_lem_1076, aux_eq_zero_lem_1076]
  · exact aux_eq_lem_6008 f aux_sym_6589 ht h b
end Map

end aux_sym_6440
end aux_sym_4249
