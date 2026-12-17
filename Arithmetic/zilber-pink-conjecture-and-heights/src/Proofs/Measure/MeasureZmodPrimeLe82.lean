module

public import Proofs.Measure.MeasureSubgroupZmod8
import Proofs.Measure.MeasurableMeasureIntegrable176
import Proofs.Measure.MeasureFilterDistEqZero4

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs6603)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs284
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020

theorem aux_le_lem_2945 {A B B' : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : aux_sym_297 A ≤ aux_sym_297 B + aux_sym_297 B' := by
  calc aux_sym_297 A ≤ aux_sym_297 fun ω => B ω ∨ B' ω := measureReal_mono fun ω hω => h ω hω
    _ ≤ aux_sym_297 B + aux_sym_297 B' := measureReal_union_le _ _

theorem aux_eq_lem_7773 {Γ : Type} (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 g⁻¹ (aux_decl_574 g Z) = Z := by
  funext ω; simp [aux_decl_574, Equiv.Perm.inv_def]

theorem aux_lem_31063 {m : ℕ} [NeZero m] {E₁ E₂ : aux_sym_1797 → ZMod m} (h : AuxNs2909 (aux_sym_352 E₁ E₂)) (c : ℤ) :
    AuxNs2909 (aux_decl_292 E₁ E₂ c) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m := ⟨fun x => (x.1 + c * x.2, x.2),
    fun x => (x.1 - c * x.2, x.2), fun x => by simp, fun x => by simp⟩
  exact (aux_sym_3104.1 (h.comp (aux_lem_18682 e) : AuxNs2909 (aux_sym_352 (aux_decl_292 E₁ E₂ c) E₂))).1

theorem of_zmod_lem_20 {s : Sc} {m : ℕ} [NeZero m] {E : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} {g : auxDef_4947}
    (h : aux_sym_7357 s E (aux_decl_574 g V)) (hV : Loc V) : aux_sym_7357 s (aux_decl_574 g⁻¹ E) V := by
  simpa [aux_eq_lem_7773] using h.aux_decl_574 (hV.aux_decl_574 g) g⁻¹

theorem of_zmod_lem_96 {s : Sc} (aux_sym_5952 : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : aux_sym_1797 → ZMod m} {X Y : aux_sym_1797 → ℤ}
    {g : auxDef_4947} {v : ℤ} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (h : aux_sym_297 (fun ω => E₁ ω ≠ aux_sym_4713 _ X ω ∨ E₂ ω ≠ aux_sym_4713 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : aux_sym_297 (fun ω => aux_decl_574 g (aux_sym_352 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    aux_sym_7357 s (aux_decl_292 E₁ E₂ v) (aux_decl_574 g X) ∧ aux_sym_7357 s E₂ (aux_decl_574 g Y) := by
  have h4 : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) aux_sym_5952
  have key : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4]
  have aux_sym_4440 : ∀ A : aux_sym_1797 → Prop, (∀ ω, A ω → (E₁ ω ≠ aux_sym_4713 _ X ω ∨ E₂ ω ≠ aux_sym_4713 _ Y ω) ∨
      aux_decl_574 g (aux_sym_352 X Y) ω ≠ (X ω + v * Y ω, Y ω)) → aux_sym_297 A ≤ s.J⁻¹ ^ 4 := fun A hA =>
    (aux_le_lem_2945 hA).trans (by linarith)
  refine ⟨⟨aux_lem_31063 hE v, aux_sym_4440 _ fun ω hω => ?_⟩, ⟨(aux_sym_3104.1 hE).2.1, aux_sym_4440 _ fun ω hω => ?_⟩⟩
  all_goals
    by_contra hc; push Not at hc; obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    simp only [aux_decl_574, aux_sym_352, Function.comp, Prod.mk.injEq] at h3
    apply hω; simp only [aux_decl_292, aux_sym_4713, aux_decl_574, Function.comp, h1, h2, h3.1, h3.2]
    all_goals push_cast; ring

theorem aux_le_lem_1687 {C₀ : ℕ} {J ε : ℝ} {Q : aux_sym_4191 C₀ J → Prop} (h : AuxNs6603 ε Q) (hn : 0 < aux_sym_8061 C₀ J) :
    0 ≤ ε := by
  obtain ⟨aux_sym_8494, hb, -⟩ := h
  have : (0 : ℝ) < aux_sym_8061 C₀ J := by exact_mod_cast hn
  nlinarith [(Nat.cast_nonneg aux_sym_8494.card : (0 : ℝ) ≤ _)]

theorem aux_le_lem_3726 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y : X) :
    aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  simpa [aux_sym_2804] using dist_lem_19 x y 0 0

theorem dist_le_lem_127 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x y : X) :
    |aux_sym_2804 x - aux_sym_2804 y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem dist_eq_lem_154 {L : Type*} [aux_sym_7861 L] (hm : aux_sym_127 L = 1) (y : aux_sym_6440 L) :
    dist y.aux_sym_2728 y = |y.aux_sym_181| := by
  have h := aux_sym_6440.dist_eq_lem_100 hm y.aux_sym_2728 y
  rw [aux_sym_6440.aux_eq_lem_9342 hm, dist_self, aux_sym_6440.aux_eq_zero_lem_991 hm] at h
  rw [← Real.sqrt_sq dist_nonneg, h, ← Real.sqrt_sq_eq_abs]; ring_nf

structure AuxNs6111 (η l : ℝ) : Prop where
  pos : 0 < η
  small : η < 1 / 4
  fld_1878 : η / 2 ≤ aux_sym_197 η
  aux_sym_5122 : aux_sym_197 η ≤ η
  aux_sym_4968 : Real.exp (aux_sym_197 η) ≤ 1 + η
  aux_sym_4805 : l / 2 ≤ lo η l
  lo_le : lo η l ≤ l
  len : aux_sym_231 η l - lo η l ≤ (1 + η) * lo η l * aux_sym_197 η

theorem aux_sym_3054 {η l : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 0 ≤ l) : AuxNs6111 η l := by
  have hx : 0 < 1 - η / 4 := by linarith
  have hq : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have hw : aux_sym_197 η = Real.log ((1 + η / 2) / (1 - η / 4)) := rfl
  have up := Real.log_le_sub_one_of_pos hq
  have aux_sym_9054 := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div, one_sub_div (by positivity), div_le_iff₀ (by linarith), ← hw] at aux_sym_9054
  rw [div_sub_one hx.ne', le_div_iff₀ hx, ← hw] at up
  have hw0 : 0 ≤ aux_sym_197 η := by nlinarith
  refine ⟨h0, h4, by nlinarith, by nlinarith, ?_, by simp only [lo]; nlinarith,
    by simp only [lo]; nlinarith, ?_⟩
  · rw [hw, Real.exp_log hq, div_le_iff₀ hx]; nlinarith
  · simp only [aux_sym_231, lo]
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_9054 hl, mul_nonneg (mul_nonneg hl hw0) h0.le,
      mul_nonneg (mul_nonneg hl hw0) (mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ 1 - η))]

theorem eventually_lem_24 : ∀ᶠ s : Sc in aux_decl_282, AuxNs6111 s.aux_sym_36 s.lam := by
  filter_upwards [aux_lem_1510 3, eventually_le_lem_19 0] with s ht hl
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have hp : 0 < s.t⁻¹ := inv_pos.2 (by linarith)
  have he : s.aux_sym_36 = s.t⁻¹ ^ 2 := rfl
  exact aux_sym_3054 (by rw [he]; positivity) (by rw [he]; nlinarith) hl

theorem eventually_le_lem_35 : ∀ᶠ s : Sc in aux_decl_282, s.t⁻¹ / 2 ≤ √(aux_sym_197 s.aux_sym_36) ∧ √(aux_sym_197 s.aux_sym_36) ≤ s.t⁻¹ := by
  filter_upwards [eventually_lem_24, aux_lem_1510 3] with s w ht
  have aux_sym_9449 : 0 ≤ s.t⁻¹ := inv_nonneg.2 (by linarith)
  have he : s.aux_sym_36 = s.t⁻¹ ^ 2 := rfl
  constructor
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ s.t⁻¹ / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [w.fld_1878])
  · rw [← Real.sqrt_sq aux_sym_9449, ← he]; exact Real.sqrt_le_sqrt w.aux_sym_5122

theorem eventually_le_lem_43 : ∀ᶠ s : Sc in aux_decl_282, 0 ≤ (1 + 3 / √s.t) * lo s.aux_sym_36 s.lam * aux_sym_197 s.aux_sym_36 ∧
    (1 + 3 / √s.t) * lo s.aux_sym_36 s.lam * aux_sym_197 s.aux_sym_36 ≤ s.lam := by
  filter_upwards [eventually_lem_24, aux_lem_1510 3] with s w ht
  have hr : 3 / √s.t ≤ 3 := div_le_self (by norm_num) (Real.one_le_sqrt.2 (by linarith))
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have he : s.aux_sym_36 ≤ 1 / 9 := show s.t⁻¹ ^ 2 ≤ 1 / 9 by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
  have hl : 0 ≤ s.lam := by linarith [w.aux_sym_4805, w.lo_le]
  have h_step_17229 : 0 ≤ lo s.aux_sym_36 s.lam := by linarith [w.aux_sym_4805]
  have hw0 : 0 ≤ aux_sym_197 s.aux_sym_36 := by linarith [w.fld_1878, w.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.aux_sym_36 s.lam * aux_sym_197 s.aux_sym_36 ≤ 4 * s.lam * s.aux_sym_36 := by
        gcongr <;> first | linarith | exact w.lo_le | exact w.aux_sym_5122
    _ ≤ s.lam := by nlinarith [mul_le_mul_of_nonneg_left he hl]

section aux_sym_10526
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n j : ℕ} {lam η α : ℝ}
  (T : AuxStruct14 W n lam η)

theorem aux_eq_lem_15336 (j : ℕ) : T.aux_sym_10526 j 1 = T.G (j + 1) := by
  funext E; simp [AuxStruct14.aux_sym_10526, auxDef_3367]

theorem aux_lem_23104 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : AuxStruct273 (T.aux_sym_10526 j α) :=
  T.aux_sym_2680 j hj α hα

theorem aux_lem_10294 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.aux_sym_10526 j α) (aux_sym_9505 W) :=
  T.aux_sym_1350 j hj α hα

theorem aux_le_lem_896 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ aux_sym_197 η) {E} (hE : AuxNs2909 E) :
    aux_sym_2804 (T.aux_sym_10526 j α E) ≤ √(n * aux_sym_197 η) := by
  have hn : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.aux_sym_8891 j hj α hα E hE).2.1.trans (by nlinarith))

theorem aux_le_lem_2839 (hj : j ≤ n) (hw : 0 ≤ aux_sym_197 η) {E} (hE : AuxNs2909 E) :
    aux_sym_2804 (T.G j E) ≤ √(n * aux_sym_197 η) := by
  have hn : (j : ℝ) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le (by nlinarith [(T.fld_2418 j hj E hE).1])

theorem dist_eq_lem_83 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : AuxNs2909 E) :
    dist (T.aux_sym_10526 j α E) (T.G (j + 1) E) = (1 - α) * √(aux_sym_197 η) := by
  rw [← Real.sqrt_sq dist_nonneg, AuxStruct14.aux_sym_10526, (T.aux_sym_8891 j hj α hα E hE).2.2,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hα.2])]

end aux_sym_10526

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs284
