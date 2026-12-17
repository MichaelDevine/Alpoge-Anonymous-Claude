module

public import Proofs.Measure.MeasurableMeasureIntegrableLe61
public import Proofs.Measure.MeasureIntegrableIntegralLe42
public import Proofs.Measure.MeasurableMeasureIntegrableLe64

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L] {x x' n n' y : aux_sym_6440 L} {S T : L}

private theorem aux_eq_lem_3025 (a b : L) : aux_decl_247 a b = rel a b + rel b a := by
  have := AuxStruct315.aux_sym_4634 a b
  simp only [AuxStruct315.aux_decl_247, AuxStruct315.rel, inf_comm b a]; linarith

theorem aux_sym_9799.aux_lem_32928 (hx : aux_sym_9799 x x') (hn : aux_sym_9799 n n') (h : AuxNs5301 n n' x) (h' : AuxNs5301 n n' x') :
    AuxNs5301 x x' n ∧ AuxNs5301 x x' n' := by
  constructor <;> refine (hx.aux_sym_6701 _).2 ?_ <;> linarith [(hn.aux_sym_6701 x).1 h,
    (hn.aux_sym_6701 x').1 h', hx.aux_le_lem_6218 n, hx.aux_le_lem_6218 n', aux_sym_876 x n, aux_sym_876 x n', aux_sym_876 x' n,
    aux_sym_876 x' n']

theorem aux_sym_9799.aux_lem_31950 (h : aux_sym_9799 x x') (hS : AuxNs6352 x x' S) (hT : AuxNs6352 x x' T) :
    AuxNs6352 x x' (S ⊔ T) ∧ AuxNs6352 x x' (S ⊓ T) :=
  ⟨h.aux_subset_lem_98.2.2.1 hS hT, h.aux_subset_lem_98.2.2.2.1 hS hT⟩

theorem aux_lem_25144 (x x' : aux_sym_6440 L) : AuxNs6352 x x' ⊥ := by
  simp [AuxNs6352, aux_eq_zero_lem_892]

theorem aux_sym_9799.aux_lem_19603 (h : aux_sym_9799 x x') : x.aux_sym_181 + x'.aux_sym_181 = 0 := by
  rw [h.aux_sym_181]; ring

theorem aux_sym_9799.aux_lem_32204 (h : aux_sym_9799 x x') : AuxNs6352 x x' ⊤ := h.aux_subset_lem_98.2.1

theorem aux_sym_9799.of_finset_lem_170 (h : aux_sym_9799 x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, AuxNs6352 x x' (A j)) : AuxNs6352 x x' (s.sup A) :=
  Finset.sup_induction (aux_lem_25144 x x')
    (fun _ ha _ hb => h.aux_subset_lem_98.2.2.1 ha hb) hA

theorem AuxNs6352.smul (h : AuxNs6352 x x' S) (c : ℝ≥0) : AuxNs6352 (c • x) (c • x') S := by
  simp_all [AuxNs6352, eq_of_nnreal_lem_359, ← mul_add]

theorem aux_sym_9799.aux_eq_lem_3966 (h : aux_sym_9799 x x') (h' : aux_sym_9799 x y) (hy : AuxNs5301 x x' y) : y = x' :=
  h.aux_lem_114 hy h.aux_lem_6816
    ((h'.symm : y ⊞₂ x = 0).trans (Eq.symm h.symm))

theorem aux_sym_9799.aux_eq_lem_5913 (h : aux_sym_9799 x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  refine disjoint_iff.1 ((h.i_sup_mem_lem_5 a).disjoint.mono_right ?_)
  exact le_biSup _ (mem_Ioi.2 (by linarith))

theorem aux_lem_23755 (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥)
    (hm : 0 ≤ x.aux_sym_181 + x'.aux_sym_181) : aux_sym_9799 x x' := by
  refine aux_eq_lem_1030 (fun a b => ?_) (by rwa [aux_sym_8397])
  rw [aux_sym_8603]; split_ifs with hab
  exacts [le_top, (h a b (not_le.1 hab)).le]

theorem aux_sym_9799.aux_sym_366 (h : aux_sym_9799 x x') (c : ℝ) : aux_sym_9799 (x.aux_sym_366 c) (x'.aux_sym_366 (-c)) := by
  refine aux_lem_23755 (fun a b hab => ?_) ?_
  · simp only [aux_sym_3903, sub_neg_eq_add]; exact h.aux_eq_lem_5913 (by linarith)
  · rw [aux_eq_lem_11344, aux_eq_lem_11344]; linarith [h.aux_lem_19603]

theorem aux_sym_9799.aux_lem_575 (hx : aux_sym_9799 x x') (hn : aux_sym_9799 n n') (h : AuxNs5301 n n' x') (h' : AuxNs5301 x x' n) :
    dist x' n' = dist x n := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_lem x' n', dist_lem x n, (dist_eq_lem_16 hx).1,
    (dist_eq_lem_16 hn).1]
  linarith [(hn.aux_sym_6701 x').1 h, (hx.aux_sym_6701 n).1 h', aux_sym_876 x' n, aux_sym_876 n x]

theorem eq_of_nnreal_lem_516 {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : aux_sym_6440 L) :
    (c • x).aux_decl_133 (c * A) = c • x.aux_decl_133 A := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  simp only [aux_sym_7525, aux_sym_10291 hc, NNReal.coe_mul, div_le_iff₀ (NNReal.coe_pos.2 hc.bot_lt),
    neg_mul, mul_comm (A : ℝ)]

private theorem integral_eq_lem_65 (x y : aux_sym_6440 L) :
    ∫ p, |p.1 - p.2| ∂aux_decl_825 x y = ∫ a, aux_decl_247 (x.step a) (y.step a) := by
  have hyx := integral_eq_lem_107 y x
  rw [aux_eq_lem_4314 x y, integral_map measurable_swap.aemeasurable (by fun_prop)] at hyx
  simp only [← max_zero_add_max_neg_zero_eq_abs_self, neg_sub, aux_eq_lem_3025]
  rw [integral_add (integrable_lem_73 x y) (integrable_lem_73 y x), ← integral_eq_lem_107,
    ← hyx]
  exact integral_add ((integrable_lem_87 x y).sub (integrable_lem_50 x y)).pos_part
    ((integrable_lem_50 x y).sub (integrable_lem_87 x y)).pos_part

theorem dist_le_lem_361 {R η : ℝ} (hR : 0 ≤ R) (hx : AuxNs381 x R) (hy : AuxNs381 y R)
    (h : ∀ a, aux_decl_247 (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (aux_le_lem_7355 _ _).trans (h 0)
  have aux_sym_1538 : ∀ a, a ∉ Ioc (-R) R → aux_decl_247 (x.step a) (y.step a) = 0 := fun a ha => by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with h | h
    · simp [hx.low a h, hy.low a h, AuxStruct315.aux_decl_247]
    · simp [hx.high a h, hy.high a h, AuxStruct315.aux_decl_247]
  have hI : ∫ a, aux_decl_247 (x.step a) (y.step a) ≤ 2 * R * η := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero aux_sym_1538]
    refine (Real.le_norm_self _).trans
      ((norm_setIntegral_le_of_norm_le_const (C := η) measure_Ioc_lt_top fun a _ => ?_).trans_eq ?_)
    · exact (Real.norm_of_nonneg (aux_le_lem_7355 _ _)).trans_le (h a)
    · rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have hsq := integral_eq_lem_65 x y ▸ (integral_dist_le_lem_3 hx hy).1
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt hη]; nlinarith

theorem dist_le_of_nnreal_lem_8 {η : ℝ} (h : ∀ a, aux_decl_247 (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.aux_decl_133 A) + dist y (y.aux_decl_133 A) + 2 * A * √η := by
  have hc : dist (x.aux_decl_133 A) (y.aux_decl_133 A) ≤ 2 * A * √η := by
    refine dist_le_lem_361 A.2 (of_nnreal_lem_371 x A) (of_nnreal_lem_371 y A) (fun a => ?_)
    rw [aux_sym_7525, aux_sym_7525]
    split_ifs <;> first | exact h a | simpa [AuxStruct315.aux_decl_247] using (aux_le_lem_7355 _ _).trans (h 0)
  linarith [dist_triangle4 x (x.aux_decl_133 A) (y.aux_decl_133 A) y, dist_comm (y.aux_decl_133 A) y]

theorem dist_eq_of_nnreal_lem_11 {L' : Type*} [aux_sym_7861 L'] {y : aux_sym_6440 L'} (h : x.aux_decl_3 = y.aux_decl_3) (A : ℝ≥0) :
    dist x (x.aux_decl_133 A) = dist y (y.aux_decl_133 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, integral_dist_eq_of_nnreal_lem, integral_dist_eq_of_nnreal_lem, h]

private theorem continuous_lem_197 (w : aux_sym_6440 L) : Continuous fun z : aux_sym_6440 L => aux_sym_6129 z w := by
  simp only [aux_sym_10020.aux_sym_6129, aux_sym_10020.aux_sym_2804]
  fun_prop

private theorem eq_zero_of_measure_tendsto_lem {g : ℝ → ℝ} (ae : g =ᵐ[volume] 0) {a : ℝ}
    (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : g a = 0 := by
  by_contra aux_sym_8036
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hg.eventually_ne aux_sym_8036)
  have h0 : volume (Ioo l a) = 0 := measure_mono_null hsub (ae_iff.1 ae)
  simp at h0; linarith [mem_Iio.1 hl]

section Map
variable {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem aux_eq_lem_6008 {V : aux_sym_6440 L}
    (h : aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht V) (aux_decl_211 f aux_sym_6589 ht y) ≤ aux_sym_6129 V y) (a : ℝ) :
    aux_sym_6129 (aux_sym_294 (f (V.step a))) (aux_decl_211 f aux_sym_6589 ht y) = aux_sym_6129 (aux_sym_294 (V.step a)) y := by
  set g : ℝ → ℝ := fun b => aux_sym_6129 (aux_sym_294 (f (V.step b))) (aux_decl_211 f aux_sym_6589 ht y) - aux_sym_6129 (aux_sym_294 (V.step b)) y
  have aux_sym_6713 : ∀ b, 0 ≤ g b := fun b =>
    sub_nonneg.2 (by simpa [aux_eq_lem_1166] using (aux_le_lem_396 f aux_sym_6589 ht (aux_sym_294 (V.step b)) y).1)
  have hA := integrable_le_lem_5 (aux_decl_211 f aux_sym_6589 ht V) (aux_decl_211 f aux_sym_6589 ht y)
  have hB := integrable_le_lem_5 V y
  have aux_sym_5176 : Integrable g :=
    (hA.sub hB).congr (ae_of_all _ fun b => by simp [g, aux_sym_824, aux_eq_lem_4859])
  have h_step_6834 : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg aux_sym_6713 aux_sym_5176).1 (le_antisymm ?_ (integral_nonneg aux_sym_6713))
    have := sub_nonpos.2 h
    rw [integral_lem_11 (aux_decl_211 f aux_sym_6589 ht V), integral_lem_11 V y, ← integral_sub hA hB] at this
    simpa [g, aux_sym_824, aux_eq_lem_4859] using this
  have gc : Tendsto g (𝓝[<] a) (𝓝 (g a)) := by
    simpa only [Function.comp_def, aux_sym_824, g] using
      (((continuous_lem_197 _).tendsto _).comp (tendsto_nhds_lem_208 (aux_decl_211 f aux_sym_6589 ht V) a)).sub
        (((continuous_lem_197 y).tendsto _).comp (tendsto_nhds_lem_208 V a))
  exact sub_eq_zero.1 (eq_zero_of_measure_tendsto_lem h_step_6834 gc)

theorem aux_eq_lem_5172 {V : aux_sym_6440 L}
    (h : aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht V) (aux_decl_211 f aux_sym_6589 ht y) ≤ aux_sym_6129 V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = aux_sym_6129 x y := by
  rw [integral_lem_11 (aux_decl_211 f aux_sym_6589 ht x), integral_lem_11 x y]
  simp only [aux_sym_824, aux_eq_lem_4859]
  congr 1; funext a; congr 1
  rcases hx a with e | e | ⟨b, e⟩
  · simp [e, ht, aux_eq_lem_4633, aux_eq_lem_4859]
  · simp [e, aux_eq_lem_5399 f aux_sym_6589, aux_eq_zero_lem_892]
  · rw [e]; exact aux_eq_lem_6008 f aux_sym_6589 ht h b
end Map

end aux_sym_6440
end aux_sym_4249
