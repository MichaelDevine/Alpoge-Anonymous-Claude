module

public import Proofs.Measure.MeasureSubgroupZmod
import Proofs.Measure.MeasurableMeasureIntegrable32
import Proofs.Measure.MeasureFilterDistEqZero2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs284
open aux_sym_10020

theorem aux_le_lem_2945 {A B B' : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : aux_sym_297 A ≤ aux_sym_297 B + aux_sym_297 B' :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | B' ω}) fun ω hω => h ω hω).trans (measureReal_union_le _ _)

theorem aux_eq_lem_7773 {Γ : Type} (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 g⁻¹ (aux_decl_574 g Z) = Z := by
  funext ω
  change Z (g.1.symm (g.1 ω)) = Z ω
  rw [Equiv.symm_apply_apply]

theorem aux_lem_31063 {m : ℕ} [NeZero m] {E₁ E₂ : aux_sym_1797 → ZMod m} (h : AuxNs2909 (aux_sym_352 E₁ E₂)) (c : ℤ) : AuxNs2909 (aux_decl_292 E₁ E₂ c) := by
  obtain ⟨h₁, -, hi⟩ := aux_sym_3104.1 h
  exact (Indep.aux_sym_4519 h₁ hi fun z => Equiv.addRight ((c : ZMod m) * z)).1

theorem of_zmod_lem_20 {s : Sc} {m : ℕ} [NeZero m] {E : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} {g : auxDef_4947} (h : aux_sym_7357 s E (aux_decl_574 g V))
    (hV : Loc V) : aux_sym_7357 s (aux_decl_574 g⁻¹ E) V := by
  simpa only [aux_eq_lem_7773] using h.aux_decl_574 (hV.aux_decl_574 g) g⁻¹

theorem of_zmod_lem_96 {s : Sc} (aux_sym_5952 : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : aux_sym_1797 → ZMod m} {X Y : aux_sym_1797 → ℤ} {g : auxDef_4947} {v : ℤ}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (h : aux_sym_297 (fun ω => E₁ ω ≠ aux_sym_4713 _ X ω ∨ E₂ ω ≠ aux_sym_4713 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : aux_sym_297 (fun ω => aux_decl_574 g (aux_sym_352 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    aux_sym_7357 s (aux_decl_292 E₁ E₂ v) (aux_decl_574 g X) ∧ aux_sym_7357 s E₂ (aux_decl_574 g Y) := by
  have h_step_35628 : 0 < s.J := by linarith
  have four : 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 :=
    calc 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 = 4 * s.J⁻¹ * s.J⁻¹ ^ 4 := by ring
      _ ≤ s.J * s.J⁻¹ * s.J⁻¹ ^ 4 := by gcongr
      _ = s.J⁻¹ ^ 4 := by rw [mul_inv_cancel₀ h_step_35628.ne', one_mul]
  have key : ∀ B : aux_sym_1797 → Prop, (∀ ω, E₁ ω = aux_sym_4713 m X ω → E₂ ω = aux_sym_4713 m Y ω → aux_decl_574 g X ω = X ω + v * Y ω →
      aux_decl_574 g Y ω = Y ω → ¬ B ω) → aux_sym_297 B ≤ s.J⁻¹ ^ 4 := fun B hB => by
    refine (aux_le_lem_2945 fun ω hω => ?_).trans ((add_le_add h hg).trans four)
    by_contra aux_sym_8036
    simp only [not_or, not_not, Prod.ext_iff] at aux_sym_8036
    exact hB ω aux_sym_8036.1.1 aux_sym_8036.1.2 aux_sym_8036.2.1 aux_sym_8036.2.2 hω
  refine ⟨⟨aux_lem_31063 hE v, key _ fun ω h₁ h₂ h₃ _ => ?_⟩, (aux_sym_3104.1 hE).2.1, key _ fun ω _ h₂ _ h₄ => ?_⟩
  · simp only [aux_decl_292, aux_sym_4713, h₁, h₂, h₃, not_not]
    push_cast
    rfl
  · simp only [aux_sym_4713, h₂, h₄, not_not]

theorem aux_le_lem_1687 {C₀ : ℕ} {J ε : ℝ} {Q : aux_sym_4191 C₀ J → Prop} (h : AuxNs6603 ε Q) (hn : 0 < aux_sym_8061 C₀ J) : 0 ≤ ε := by
  obtain ⟨b, hb, -⟩ := h
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hb) (by exact_mod_cast hn)

theorem aux_le_lem_3726 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y : X) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  simpa only [aux_sym_4274, aux_sym_2804] using dist_lem_19 x y 0 0

theorem dist_le_lem_127 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x y : X) : |aux_sym_2804 x - aux_sym_2804 y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem dist_eq_lem_154 {L : Type*} [aux_sym_7861 L] (hm : aux_sym_127 L = 1) (y : aux_sym_6440 L) : dist y.aux_sym_2728 y = |y.aux_sym_181| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), aux_sym_6440.dist_eq_lem_100 hm, aux_sym_6440.aux_eq_lem_9342 hm, aux_sym_6440.aux_eq_zero_lem_991 hm]
  simp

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
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨h₁, h₂, h₃⟩ := aux_sym_5591.aux_sym_5122 (p := 7) (η := η) (l := 2) ⟨le_rfl, h0, h4, le_rfl, by norm_num⟩
  have hlo : l / 2 ≤ lo η l := by unfold lo; nlinarith
  refine ⟨h0, h4, h₁, h₂, h₃, hlo, by unfold lo; nlinarith, ?_⟩
  have hw : 0 ≤ aux_sym_197 η := by linarith
  have hhi : aux_sym_231 η l = lo η l * Real.exp (aux_sym_197 η) := by
    have : 0 < 1 - η / 4 := by linarith
    have h₀ := h0.le
    rw [aux_sym_197, Real.exp_log (by positivity), aux_sym_231, lo, mul_assoc, mul_div_cancel₀ _ this.ne']
  have aux_sym_4200 : Real.exp (aux_sym_197 η) - 1 ≤ Real.exp (aux_sym_197 η) * aux_sym_197 η := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-aux_sym_197 η)) (Real.exp_pos (aux_sym_197 η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  calc aux_sym_231 η l - lo η l = lo η l * (Real.exp (aux_sym_197 η) - 1) := by rw [hhi]; ring
    _ ≤ lo η l * ((1 + η) * aux_sym_197 η) := by
        gcongr
        · linarith
        · exact aux_sym_4200.trans (by gcongr)
    _ = _ := by ring

theorem eventually_lem_24 : ∀ᶠ s : Sc in aux_decl_282, AuxNs6111 s.aux_sym_36 s.lam := by
  filter_upwards [aux_lem_1510 3, eventually_le_lem_19 0] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine aux_sym_3054 (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith

theorem eventually_le_lem_35 : ∀ᶠ s : Sc in aux_decl_282, s.t⁻¹ / 2 ≤ √(aux_sym_197 s.aux_sym_36) ∧ √(aux_sym_197 s.aux_sym_36) ≤ s.t⁻¹ := by
  filter_upwards [eventually_lem_24, aux_lem_1510 1] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.aux_sym_36 = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.aux_sym_5122⟩⟩
  have := h.fld_1878
  rw [e] at this ⊢
  nlinarith

theorem eventually_le_lem_43 : ∀ᶠ s : Sc in aux_decl_282, 0 ≤ (1 + 3 / √s.t) * lo s.aux_sym_36 s.lam * aux_sym_197 s.aux_sym_36 ∧
    (1 + 3 / √s.t) * lo s.aux_sym_36 s.lam * aux_sym_197 s.aux_sym_36 ≤ s.lam := by
  filter_upwards [eventually_lem_24, aux_lem_1510 1, eventually_le_lem_19 0] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.aux_sym_36 s.lam := by linarith [h.aux_sym_4805]
  have h₄ : 0 ≤ aux_sym_197 s.aux_sym_36 := by linarith [h.fld_1878, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.aux_sym_36 s.lam * aux_sym_197 s.aux_sym_36 ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.aux_sym_5122, h.small]
    _ = s.lam := by ring

section aux_sym_10526
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n j : ℕ} {lam η α : ℝ} (T : AuxStruct14 W n lam η)

theorem aux_eq_lem_15336 (j : ℕ) : T.aux_sym_10526 j 1 = T.G (j + 1) := by
  funext E
  simp [AuxStruct14.aux_sym_10526, auxDef_3367]

theorem aux_lem_23104 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : AuxStruct273 (T.aux_sym_10526 j α) := T.aux_sym_2680 j hj α hα
theorem aux_lem_10294 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.aux_sym_10526 j α) (aux_sym_9505 W) := T.aux_sym_1350 j hj α hα

theorem aux_le_lem_896 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ aux_sym_197 η) {E} (hE : AuxNs2909 E) :
    aux_sym_2804 (T.aux_sym_10526 j α E) ≤ √(n * aux_sym_197 η) := by
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.aux_sym_8891 j hj α hα E hE).2.1.trans (by gcongr))

theorem aux_le_lem_2839 (hj : j ≤ n) (hw : 0 ≤ aux_sym_197 η) {E} (hE : AuxNs2909 E) : aux_sym_2804 (T.G j E) ≤ √(n * aux_sym_197 η) :=
  Real.le_sqrt_of_sq_le ((T.fld_2418 j hj E hE).1.trans_le (by gcongr))

theorem dist_eq_lem_83 (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : AuxNs2909 E) :
    dist (T.aux_sym_10526 j α E) (T.G (j + 1) E) = (1 - α) * √(aux_sym_197 η) := by
  have h := congrArg (√·) (T.aux_sym_8891 j hj α hα E hE).2.2
  have h₁ : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  simpa only [AuxStruct14.aux_sym_10526, Real.sqrt_sq dist_nonneg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h₁] using h
end aux_sym_10526

end aux_sym_4249.aux_sym_1256.AuxNs284
