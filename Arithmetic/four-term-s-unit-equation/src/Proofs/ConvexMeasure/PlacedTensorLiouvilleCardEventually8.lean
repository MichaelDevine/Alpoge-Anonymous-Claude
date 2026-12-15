module

public import Proofs.ConvexMeasure.PlacedTensorLiouvillePermMatrixLinearIff

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs644
open MatrixLinearNs110
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342}

theorem card_eventually_lem_8 (l l' : ConvexMeasureNs644 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (l.m J)) (Nat.cast_nonneg (l'.m J)) 3
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  norm_num at this
  linarith

theorem matrix_exp_eventually_lem (l l' : ConvexMeasureNs644 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    IsAbsMatrixLePred (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.tendsto_log_eventually_lem_2] with J h h' pos k i
  cases i with
  | inl i => exact (h k i).trans (by gcongr; exact le_max_left _ _)
  | inr i => exact (h' k i).trans (by gcongr; exact le_max_right _ _)

theorem matrix_exp_eventually_lem_2 (l l' : ConvexMeasureNs644 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    IsAbsMatrixLePred (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  refine l'.norm.imp fun c hc => hc.mono fun J h k i => ?_
  cases i with
  | inl i => simpa using (Real.exp_pos _).le
  | inr i => exact h k i

def sum_eq_lem_52 (l l' : ConvexMeasureNs644 A σ) : ConvexMeasureNs644 A σ :=
  convexMeasureDef_16 (fun J => matrix_linear_prop_lem_1388 (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => convex_measure_eq_lem_7706 (l.word J) (l'.word J)) (card_eventually_lem_8 l l') (matrix_exp_eventually_lem l l')

def IsMatrixIffPred10 (l l' : ConvexMeasureNs644 A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  matrix_linear_prop_lem_1388 (l.S J) (l'.S J) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem convex_measure_iff_lem_108 {l l' : ConvexMeasureNs644 A σ} {J : ℕ} {x} : x ∈ (IsMatrixIffPred10 l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      PlacedTensorLiouville.arithmeticAction A.M.W (l.t J) (x ∘ .inl) + PlacedTensorLiouville.arithmeticAction A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [IsMatrixIffPred10, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_2, matrix_eq_lem_122]
  rfl

theorem convex_measure_eq_lem_1018 (l l' : ConvexMeasureNs644 A σ) (J : ℕ) : A.ConvexMeasureNs104 (IsMatrixIffPred10 l l' J) :=
  convex_measure_eq_lem_690 (convex_measure_eq_lem_7706 (l.word J) (l'.word J)) (matrix_eq_lem_860 _ convex_measure_eq_lem_6724)

def exp_le_of_measurable_lem (l l' : ConvexMeasureNs644 A σ) : ConvexMeasureNs644 A σ :=
  convexMeasureDef_16 (IsMatrixIffPred10 l l') (fun J => Matrix.fromCols 0 (l'.t J)) (convex_measure_eq_lem_1018 l l') (card_eventually_lem_8 l l') (matrix_exp_eventually_lem_2 l l')

theorem convex_measure_le_lem_2706 (l l' : ConvexMeasureNs644 A σ) : l ≤ sum_eq_lem_52 l l' :=
  convex_measure_iff_lem_278.2 ⟨_, (matrix_lt_lem_74 fun _ => id).matrix_eq_lem_20 matrix_eq_lem_14, .of_forall fun J x hx => by
    rw [matrix_eq_lem_2080, matrix_linear_eq_lem_7196, matrix_eq_zero_lem_84, matrix_eq_lem_122]
    exact ⟨⟨hx, (l'.S J).1.zero_mem⟩, by simp [← Pi.zero_def]⟩⟩

theorem convex_measure_le_lem_2972 (l l' : ConvexMeasureNs644 A σ) : l' ≤ sum_eq_lem_52 l l' :=
  convex_measure_iff_lem_278.2 ⟨_, matrix_eq_lem_14.matrix_eq_lem_20 (matrix_lt_lem_74 fun _ => id), .of_forall fun J x hx => by
    rw [matrix_eq_lem_2080, matrix_linear_eq_lem_7196, matrix_eq_zero_lem_84, matrix_eq_lem_122]
    exact ⟨⟨(l.S J).1.zero_mem, hx⟩, by simp [← Pi.zero_def]⟩⟩

theorem convex_measure_le_lem_2546 (l l' : ConvexMeasureNs644 A σ) : exp_le_of_measurable_lem l l' ≤ l :=
  convex_measure_iff_lem_146.2 ⟨_, (matrix_lt_lem_74 fun _ => .inl).mvpoly_poly_eq_lem_14, .of_forall fun J x hx => by
    rw [polynomial_rings_eq_lem_5172, matrix_linear_eq_lem_7196, matrix_eq_lem_122, matrix_eq_zero_lem_84, zero_add, map_neg]
    exact ⟨(l.S J).1.neg_mem (convex_measure_iff_lem_108.1 hx).1.1, eq_neg_of_add_eq_zero_right (convex_measure_iff_lem_108.1 hx).2⟩⟩

theorem convex_measure_le_lem_2966 (l l' : ConvexMeasureNs644 A σ) : exp_le_of_measurable_lem l l' ≤ l' :=
  convex_measure_iff_lem_146.2 ⟨_, matrix_lt_lem_74 fun _ => .inr, .of_forall fun J x hx => by
    rw [matrix_linear_eq_lem_7196, matrix_eq_lem_122, matrix_eq_zero_lem_84, zero_add]
    exact ⟨(convex_measure_iff_lem_108.1 hx).1.2, rfl⟩⟩

theorem ConvexMeasureFamilyNs.mono {l l' : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (le : l ≤ l') : l'.ConvexMeasureFamilyNs :=
  h.imp fun _ hφ => hφ.trans le

theorem convex_measure_le_lem_3050 : (o : ConvexMeasureNs644 A σ).ConvexMeasureFamilyNs := ⟨0, by rw [neg_zero]; exact convex_measure_le_lem_3750 o⟩

theorem convex_measure_le_lem_3528 (l : ConvexMeasureNs644 A σ) {ϑ h_step_hyp_49074 : ℝ} (h : ϑ ≤ h_step_hyp_49074) : mvpolyPolyDef_12 ϑ l ≤ mvpolyPolyDef_12 h_step_hyp_49074 l :=
  (matrix_eq_zero_lem_258 (h_step_hyp_49074 - ϑ) (sub_nonneg.2 h) _).trans (by simpa using (convex_measure_le_lem_3572 ϑ (h_step_hyp_49074 - ϑ) l).1)

theorem ConvexMeasureFamilyNs.exp_le_of_measurable_lem {l l' : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (h' : l'.ConvexMeasureFamilyNs) : (exp_le_of_measurable_lem l l').ConvexMeasureFamilyNs := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, e⟩ := convex_measure_iff_lem_12.1 ((convex_measure_le_lem_3528 o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', e'⟩ := convex_measure_iff_lem_12.1 ((convex_measure_le_lem_3528 o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', convex_measure_iff_lem_72.2 ⟨_, hg.mvpoly_poly_eq_lem_14.matrix_eq_lem_20 hg', ?_⟩⟩
  filter_upwards [e, e'] with J e e' x hx
  rw [matrix_eq_lem_2080, polynomial_rings_eq_lem_5172, convex_measure_iff_lem_108, matrix_eq_lem_122, matrix_eq_zero_lem_84, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
    map_neg, ← (e x hx).2, ← (e' x hx).2]
  exact ⟨⟨⟨(l.S J).1.neg_mem (e x hx).1, (e' x hx).1⟩, neg_add_cancel _⟩, (e' x hx).2⟩

theorem matrix_eq_lem_2182 (d : ConvexMeasureNs62 A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.matrixDef_868 S t + d.matrixDef_868 S' t' - d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (Matrix.fromCols t t') := by
  classical
  set K : A.M.Sub (ι ⊕ ι') := matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols t t') ⊥ with hK
  set pr : Matrix ι' (ι ⊕ ι') ℚ := Matrix.fromCols 0 1 with hpr
  have polynomial_rings_eq_lem_1488 : ∀ x, PlacedTensorLiouville.arithmeticAction A.M.W pr x = fun k => x (.inr k) := fun x => by
    rw [matrix_eq_lem_122, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, zero_add]
  have wK : A.ConvexMeasureNs104 K := convex_measure_eq_lem_690 (convex_measure_eq_lem_7706 hS hS') (matrix_eq_lem_860 _ convex_measure_eq_lem_6724)
  have mul : t' * pr = Matrix.fromCols 0 t' := by simp [hpr, Matrix.mul_fromCols]
  have combinatorics_graph_eq_lem_462 : (K.map pr : A.M.Sub ι') = S' := by
    refine CoreArithmeticNs170.Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun hy => ?_⟩
    · rw [← e, polynomial_rings_eq_lem_1488]
      exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -PlacedTensorLiouville.arithmeticAction A.M.W t' y ∈ (S.map t).1 := ht ▸ CoreArithmeticNs170.Sub.submodule_iff_lem_4 _
      refine ⟨Sum.elim x y, ⟨⟨hx, hy⟩, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 (CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 ?_)⟩, polynomial_rings_eq_lem_1488 _⟩
      rw [matrix_eq_lem_122]
      exact add_eq_zero_iff_eq_neg.2 e
  have ker : K ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t' * pr) ⊥ = matrix_linear_prop_lem_1388 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) (S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t' ⊥) := by
    refine CoreArithmeticNs170.Sub.ext fun x => ?_
    simp only [hK, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_2, matrix_eq_lem_122, core_arithmetic_eq_lem_24950, polynomial_rings_eq_lem_1488]
    exact ⟨fun ⟨⟨h, e⟩, e'⟩ => ⟨⟨h.1, by simpa [e'] using e⟩, h.2, e'⟩,
      fun ⟨h, h'⟩ => ⟨⟨⟨h.1, h'.1⟩, by rw [h.2, h'.2, add_zero]⟩, h'.2⟩⟩
  have zero : ∀ {X : A.M.Sub ι} {X' : A.M.Sub ι'}, A.ConvexMeasureNs104 X → A.ConvexMeasureNs104 X' → d.matrixDef_868 (matrix_linear_prop_lem_1388 X X') pr = 0 := by
    intro X X' hX hX'
    have := d.matrix_eq_lem_1176 hX hX' (0 : Matrix Unit ι ℚ) 0 (by simp)
    rw [Matrix.fromCols_zero, d.matrix_linear_eq_zero_of_matrix_lem_46 hX (by simp), d.matrix_linear_eq_zero_of_matrix_lem_46 (convex_measure_eq_lem_7706 hX hX') (by simp),
      CoreArithmeticNs170.Sub.matrix_abs_lt_lem, inf_top_eq] at this
    linarith
  have h₁ := d.matrix_eq_lem_1176 hS hS' t t' (ht ▸ le_top)
  have h₂ := d.matrix_linear_eq_of_matrix_lem_1330 wK t' pr
  rw [ker, zero (convex_measure_eq_lem_690 hS (matrix_eq_lem_860 _ convex_measure_eq_lem_6724)) (convex_measure_eq_lem_690 hS' (matrix_eq_lem_860 _ convex_measure_eq_lem_6724)), combinatorics_graph_eq_lem_462, mul] at h₂
  linarith

variable {d : ConvexMeasureNs62 A} (R : (matrix_linear_ne_zero_lem_22 d σ).Real)

theorem convex_measure_le_lem_1228 (l l' : ConvexMeasureNs644 A σ) : R.U (sum_eq_lem_52 l l') = R.U l ⊔ R.U l' := by
  have le : R.U l ⊔ R.U l' ≤ R.U (sum_eq_lem_52 l l') := sup_le (R.mono (convex_measure_le_lem_2706 l l')) (R.mono (convex_measure_le_lem_2972 l l'))
  have mem := (R.C.C Unit).supClosed (R.mem l) (R.mem l')
  refine le_antisymm (Closed2.convex_measure_le_lem_3230 (R.mem _) mem fun φ => ?_) le
  refine le_sup_left.trans (ge_of_eq (b := R.C.coreArithmeticDef_804 φ (R.U (sum_eq_lem_52 l l'))) ?_)
  have convex_measure_eq_lem_7024 : _ = R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.C.coreArithmeticDef_804 φ (R.U (sum_eq_lem_52 l l'))) :=
    tendsto_nhds_unique (matrix_tendsto_eq_lem_8 R φ l l') (matrix_tendsto_eq_lem_6 R φ)
  exact congrArg Subtype.val (ConvexMeasureNs2062.convex_measure_le_lem_460 (L := R.C.L Unit)
    (a := ⟨_, R.C.prop_fld_1992 φ _ mem⟩) (b := ⟨_, R.C.prop_fld_1992 φ _ (R.mem _)⟩) (sup_le_sup_right le _) convex_measure_eq_lem_7024.ge)

theorem convex_measure_le_lem_3706 {l l' : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (h' : l'.ConvexMeasureFamilyNs) : R.U (exp_le_of_measurable_lem l l') = R.U l ⊓ R.U l' := by
  have le : R.U (exp_le_of_measurable_lem l l') ≤ R.U l ⊓ R.U l' := le_inf (R.mono (convex_measure_le_lem_2546 l l')) (R.mono (convex_measure_le_lem_2966 l l'))
  obtain ⟨mem, -, lim⟩ := h.U R
  obtain ⟨mem', -, lim'⟩ := h'.U R
  obtain ⟨-, -, h_step_hyp_62820⟩ := (h.mono (convex_measure_le_lem_2706 l l')).U R
  obtain ⟨h_step_hyp_48900, -, polynomial_rings_eq_lem_5136⟩ := (h.exp_le_of_measurable_lem h').U R
  have convex_measure_eq_lem_7024 := tendsto_nhds_unique polynomial_rings_eq_lem_5136 (((lim.add lim').sub h_step_hyp_62820).congr' ?_)
  · have matrix_linear_exists_of_matrix_lem_30 := ConvexMeasureNs1682.convex_measure_eq_lem_3024 (⟨_, mem⟩ : R.C.L Unit) ⟨_, mem'⟩
    rw [convex_measure_le_lem_1228] at convex_measure_eq_lem_7024
    refine congrArg Subtype.val (ConvexMeasureNs2062.convex_measure_le_lem_460 (L := R.C.L Unit)
      (a := ⟨_, h_step_hyp_48900⟩) (b := ⟨_, mem⟩ ⊓ ⟨_, mem'⟩) le ?_)
    exact (eq_sub_of_add_eq' matrix_linear_exists_of_matrix_lem_30).le.trans convex_measure_eq_lem_7024.ge
  · filter_upwards [h.convex_measure_eventually_lem_134] with J matrix_eq_zero_lem_168
    rw [exp_le_of_measurable_lem, sum_eq_lem_52, convex_measure_eq_lem_1938, convex_measure_eq_lem_1938, IsMatrixIffPred10, matrix_eq_lem_2182 d (l.word J) (l'.word J) _ matrix_eq_zero_lem_168, sub_div, add_div]

theorem convex_measure_le_lem_2636 (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) {l l' : ConvexMeasureNs644 A σ} (h : l ≤ l') : matrix_linear_eq_lem_120 g l ≤ matrix_linear_eq_lem_120 g l' := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, e.mono fun J matrix_eq_zero_lem_168 => ⟨?_, ?_⟩⟩
  · exact ((A.act.hom (g J)).core_arithmetic_eq_lem_4674 _ _).ge.trans ((A.act.hom (g J)).mono matrix_eq_zero_lem_168.1)
  · refine ((A.act.hom (g J)).mono matrix_eq_zero_lem_168.2).trans_eq ?_
    rw [CoreArithmeticNs170.Hom.matrix_fld_26, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968]
    rfl

theorem convex_measure_eq_lem_1392 (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) :
    (matrix_linear_eq_lem_120 g (core_arithmetic_prop_lem_12 S h) : ConvexMeasureNs644 A σ) = core_arithmetic_prop_lem_12 (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => convex_measure_mem_lem_258 _ (h J) := by
  simp only [matrix_linear_eq_lem_120, core_arithmetic_prop_lem_12, convexMeasureDef_16]
  congr
  exact funext fun J => (A.act.hom (g J)).core_arithmetic_eq_lem_4674 _ _

theorem convex_measure_eq_lem_3182 (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) : (matrix_linear_eq_lem_120 g o : ConvexMeasureNs644 A σ) = o := by
  rw [o, convex_measure_eq_lem_1392]
  simp only [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016]

end ConvexMeasureNs644
end PlacedTensorLiouville
