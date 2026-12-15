module

public import Proofs.ConvexMeasure.PlacedTensorLiouvillePermMatrixLinearIffPart2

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
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ l.m J + l'.m J)
    (sq_nonneg ((l.m J : ℝ) - l'.m J))]
theorem matrix_exp_eventually_lem (l l' : ConvexMeasureNs644 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    IsAbsMatrixLePred (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.tendsto_log_eventually_lem_2] with J h h' pos
  rintro k (i | i) <;> [refine (h k i).trans ?_; refine (h' k i).trans ?_] <;>
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by simp) pos.le)
theorem matrix_exp_eventually_lem_2 (l l' : ConvexMeasureNs644 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    IsAbsMatrixLePred (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l'.norm
  refine ⟨c, hc.mono fun J h => ?_⟩
  rintro k (i | i)
  · simpa using (Real.exp_pos _).le
  · exact h k i
def sum_eq_lem_52 (l l' : ConvexMeasureNs644 A σ) : ConvexMeasureNs644 A σ :=
  convexMeasureDef_16 (fun J => matrix_linear_prop_lem_1388 (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => convex_measure_eq_lem_7706 (l.word J) (l'.word J)) (card_eventually_lem_8 l l') (matrix_exp_eventually_lem l l')

def IsMatrixIffPred10 (l l' : ConvexMeasureNs644 A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  matrix_linear_prop_lem_1388 (l.S J) (l'.S J) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem convex_measure_iff_lem_108 {l l' : ConvexMeasureNs644 A σ} {J : ℕ} {x} : x ∈ (IsMatrixIffPred10 l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      PlacedTensorLiouville.arithmeticAction A.M.W (l.t J) (x ∘ .inl) + PlacedTensorLiouville.arithmeticAction A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [IsMatrixIffPred10, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_2, matrix_eq_lem_122]
  exact Iff.rfl
theorem convex_measure_eq_lem_1018 (l l' : ConvexMeasureNs644 A σ) (J : ℕ) : A.ConvexMeasureNs104 (IsMatrixIffPred10 l l' J) := by
  exact convex_measure_eq_lem_690 (convex_measure_eq_lem_7706 (l.word J) (l'.word J)) (matrix_eq_lem_860 _ convex_measure_eq_lem_6724)
def exp_le_of_measurable_lem (l l' : ConvexMeasureNs644 A σ) : ConvexMeasureNs644 A σ :=
  convexMeasureDef_16 (IsMatrixIffPred10 l l') (fun J => Matrix.fromCols 0 (l'.t J)) (convex_measure_eq_lem_1018 l l') (card_eventually_lem_8 l l')
    (matrix_exp_eventually_lem_2 l l')

theorem convex_measure_le_lem_2706 (l l' : ConvexMeasureNs644 A σ) : l ≤ sum_eq_lem_52 l l' := by
  refine convex_measure_iff_lem_278.2 ⟨fun _ => Matrix.fromRows (IsCoreArithmeticExistsPred526 ℚ id) 0, (matrix_lt_lem_74 _).matrix_eq_lem_20 matrix_eq_lem_14,
    .of_forall fun J x hx => ?_⟩
  rw [matrix_eq_lem_2080, matrix_linear_eq_lem_7196, matrix_eq_zero_lem_84]
  exact ⟨CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.2 ⟨hx, zero_mem _⟩, by simp [matrix_eq_lem_122]; exact map_zero _⟩
theorem convex_measure_le_lem_2972 (l l' : ConvexMeasureNs644 A σ) : l' ≤ sum_eq_lem_52 l l' := by
  refine convex_measure_iff_lem_278.2 ⟨fun _ => Matrix.fromRows 0 (IsCoreArithmeticExistsPred526 ℚ id), matrix_eq_lem_14.matrix_eq_lem_20 (matrix_lt_lem_74 _),
    .of_forall fun J x hx => ?_⟩
  rw [matrix_eq_lem_2080, matrix_linear_eq_lem_7196, matrix_eq_zero_lem_84]
  exact ⟨CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.2 ⟨zero_mem _, hx⟩, by simp [matrix_eq_lem_122]; exact map_zero _⟩
theorem convex_measure_le_lem_2546 (l l' : ConvexMeasureNs644 A σ) : exp_le_of_measurable_lem l l' ≤ l := by
  refine convex_measure_iff_lem_146.2 ⟨fun _ => -IsCoreArithmeticExistsPred526 ℚ Sum.inl, (matrix_lt_lem_74 _).mvpoly_poly_eq_lem_14, .of_forall fun J x hx => ?_⟩
  obtain ⟨⟨h₁, -⟩, h₃⟩ := convex_measure_iff_lem_108.1 hx
  rw [polynomial_rings_eq_lem_5172, matrix_linear_eq_lem_7196, matrix_eq_lem_122, matrix_eq_zero_lem_84, zero_add, map_neg]
  exact ⟨neg_mem h₁, eq_neg_of_add_eq_zero_right h₃⟩
theorem convex_measure_le_lem_2966 (l l' : ConvexMeasureNs644 A σ) : exp_le_of_measurable_lem l l' ≤ l' := by
  refine convex_measure_iff_lem_146.2 ⟨fun _ => IsCoreArithmeticExistsPred526 ℚ Sum.inr, matrix_lt_lem_74 _, .of_forall fun J x hx => ?_⟩
  rw [matrix_linear_eq_lem_7196, matrix_eq_lem_122, matrix_eq_zero_lem_84, zero_add]
  exact ⟨(convex_measure_iff_lem_108.1 hx).1.2, rfl⟩

theorem ConvexMeasureFamilyNs.mono {l l' : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (le : l ≤ l') : l'.ConvexMeasureFamilyNs := by
  exact h.imp fun _ hφ => hφ.trans le
theorem convex_measure_le_lem_3050 : (o : ConvexMeasureNs644 A σ).ConvexMeasureFamilyNs := by
  exact ⟨0, by simpa using convex_measure_le_lem_3750 o⟩
theorem convex_measure_le_lem_3528 (l : ConvexMeasureNs644 A σ) {ϑ h_step_hyp_49074 : ℝ} (h : ϑ ≤ h_step_hyp_49074) : mvpolyPolyDef_12 ϑ l ≤ mvpolyPolyDef_12 h_step_hyp_49074 l := by
  simpa using (matrix_eq_zero_lem_258 _ (sub_nonneg.2 h) _).trans (convex_measure_le_lem_3572 ϑ (h_step_hyp_49074 - ϑ) l).1
theorem ConvexMeasureFamilyNs.exp_le_of_measurable_lem {l l' : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (h' : l'.ConvexMeasureFamilyNs) : (exp_le_of_measurable_lem l l').ConvexMeasureFamilyNs := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, ev⟩ := convex_measure_iff_lem_12.1 ((convex_measure_le_lem_3528 o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', matrix_linear_ne_zero_of_mvpoly_poly_lem_16⟩ :=
    convex_measure_iff_lem_12.1 ((convex_measure_le_lem_3528 o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', convex_measure_iff_lem_72.2
    ⟨fun J => Matrix.fromRows (-g J) (g' J), hg.mvpoly_poly_eq_lem_14.matrix_eq_lem_20 hg', ?_⟩⟩
  filter_upwards [ev, matrix_linear_ne_zero_of_mvpoly_poly_lem_16] with J e e' x hx
  obtain ⟨m, v⟩ := e x hx
  obtain ⟨m', v'⟩ := e' x hx
  rw [matrix_eq_lem_2080, polynomial_rings_eq_lem_5172]
  refine ⟨convex_measure_iff_lem_108.2 ⟨⟨neg_mem m, m'⟩, ?_⟩, ?_⟩
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [map_neg, ← v, ← v', neg_add_cancel]
  · rw [matrix_eq_lem_122, matrix_eq_zero_lem_84, zero_add]
    exact v'

theorem matrix_eq_lem_2182 (d : ConvexMeasureNs62 A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι}
    {S' : A.M.Sub ι'}
    (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.matrixDef_868 S t + d.matrixDef_868 S' t' - d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (Matrix.fromCols t t') := by
  classical
  have p₁ := d.matrix_eq_lem_1176 hS hS' t t' (ht ▸ le_top)
  set K := matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols t t') ⊥
  have p₂ := d.matrix_linear_eq_of_matrix_lem_1330 (S := K) (convex_measure_eq_lem_690 (convex_measure_eq_lem_7706 hS hS') (matrix_eq_lem_860 _ convex_measure_eq_lem_6724)) t'
    (Matrix.fromCols (0 : Matrix ι' ι ℚ) 1)
  have e₂ : (K.map (Matrix.fromCols (0 : Matrix ι' ι ℚ) 1) : A.M.Sub ι') = S' := by
    refine CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, ⟨⟨-, hx⟩, -⟩, rfl⟩
      rw [matrix_eq_lem_122, matrix_eq_zero_lem_84, zero_add, core_arithmetic_eq_lem_248]
      exact hx
    · obtain ⟨z, hz, hz'⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 (ht ▸ CoreArithmeticNs170.Sub.submodule_iff_lem_4 (-PlacedTensorLiouville.arithmeticAction A.M.W t' y))
      refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2
        ⟨Sum.elim z y, ⟨⟨hz, hy⟩, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 (CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 ?_)⟩, by simp [matrix_eq_lem_122]⟩
      rw [matrix_eq_lem_122]
      simp [hz']
  have e₃ : K ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols 0 t') ⊥ =
      matrix_linear_prop_lem_1388 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) (S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t' ⊥) :=
    CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun x => by
      simp only [K, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_2,
        matrix_eq_lem_122, matrix_eq_zero_lem_84, zero_add]
      aesop
  have matrix_linear_mem_lem_1976 : ∀ {μ : Type} [Fintype μ] (X : A.M.Sub μ),
      (X.map (0 : Matrix Unit μ ℚ) : A.M.Sub Unit) ≤ ⊥ :=
    fun _ => CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4.2 (by rw [CoreArithmeticNs170.Sub.matrix_abs_lt_lem]; exact le_top)
  have k₁ := convex_measure_eq_lem_690 hS (matrix_eq_lem_860 t convex_measure_eq_lem_6724)
  have k₂ := convex_measure_eq_lem_690 hS' (matrix_eq_lem_860 t' convex_measure_eq_lem_6724)
  have p₃ := d.matrix_eq_lem_1176 k₁ k₂ (0 : Matrix Unit ι ℚ) 0 ((matrix_linear_mem_lem_1976 _).trans bot_le)
  rw [Matrix.fromCols_zero, d.matrix_linear_eq_zero_of_matrix_lem_46 (convex_measure_eq_lem_7706 k₁ k₂) (le_bot_iff.1 (matrix_linear_mem_lem_1976 _)),
    d.matrix_linear_eq_zero_of_matrix_lem_46 k₁ (le_bot_iff.1 (matrix_linear_mem_lem_1976 _)), CoreArithmeticNs170.Sub.matrix_abs_lt_lem, inf_top_eq] at p₃
  rw [Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one, e₂, e₃] at p₂
  linarith
private theorem convex_measure_eq_lem_7172 {T : Closed2} {S S' : T.Sub Unit} (hS : S ∈ T.L Unit) (hS' : S' ∈ T.L Unit)
    (le : S ≤ S') (e : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S = T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 S') : S = S' := by
  by_contra ne
  exact (T.toConvexMeasureNs1682.convex_measure_eq_lem_3082 Unit (a := ⟨S, hS⟩) (b := ⟨S', hS'⟩)
    (lt_of_le_of_ne le fun h => ne (congrArg Subtype.val h))).ne e

variable {d : ConvexMeasureNs62 A} (R : (matrix_linear_ne_zero_lem_22 d σ).Real)

theorem convex_measure_le_lem_1228 (l l' : ConvexMeasureNs644 A σ) : R.U (sum_eq_lem_52 l l') = R.U l ⊔ R.U l' := by
  have hX := (R.C.C Unit).sup_mem (R.mem l) (R.mem l')
  have le := sup_le (R.mono (convex_measure_le_lem_2706 l l')) (R.mono (convex_measure_le_lem_2972 l l'))
  refine le_antisymm (Closed2.convex_measure_le_lem_3230 (R.mem _) hX fun φ => le_sup_left.trans
    (convex_measure_eq_lem_7172 (R.C.prop_fld_1992 φ _ hX) (R.C.prop_fld_1992 φ _ (R.mem _)) (sup_le_sup_right le _)
      (tendsto_nhds_unique (matrix_tendsto_eq_lem_8 R φ l l') (matrix_tendsto_eq_lem_6 R φ))).ge) le
theorem convex_measure_le_lem_3706 {l l' : ConvexMeasureNs644 A σ} (h : l.ConvexMeasureFamilyNs) (h' : l'.ConvexMeasureFamilyNs) :
    R.U (exp_le_of_measurable_lem l l') = R.U l ⊓ R.U l' := by
  obtain ⟨L₁, -, v₁⟩ := h.U R
  obtain ⟨L₂, -, v₂⟩ := h'.U R
  obtain ⟨L₃, -, v₃⟩ := (h.exp_le_of_measurable_lem h').U R
  obtain ⟨-, -, h_eq_hyp_874⟩ := (h.mono (convex_measure_le_lem_2706 l l')).U R
  rw [convex_measure_le_lem_1228 R] at h_eq_hyp_874
  have core_arithmetic_le_lem_5014 := tendsto_nhds_unique (v₃.congr fun J => congrArg (· / σ.u J) (convex_measure_eq_lem_1938 d J))
    (((v₁.add v₂).sub (h_eq_hyp_874.congr fun J => congrArg (· / σ.u J) (convex_measure_eq_lem_1938 d J))).congr' (by
      filter_upwards [h.convex_measure_eventually_lem_134] with J matrix_eq_zero_lem_168
      rw [IsMatrixIffPred10, matrix_eq_lem_2182 d (l.word J) (l'.word J) (l'.t J) matrix_eq_zero_lem_168]
      ring))
  have hI := (R.C.L Unit).inf_mem L₁ L₂
  have m := ConvexMeasureNs1682.convex_measure_eq_lem_3024 (N := R.C.toConvexMeasureNs1682) ⟨_, L₁⟩ ⟨_, L₂⟩
  rw [Sublattice.coe_sup, Sublattice.coe_inf] at m
  exact convex_measure_eq_lem_7172 L₃ hI (le_inf (R.mono (convex_measure_le_lem_2546 l l')) (R.mono (convex_measure_le_lem_2966 l l')))
    (by linarith)

theorem convex_measure_le_lem_2636 (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) {l l' : ConvexMeasureNs644 A σ} (h : l ≤ l') : matrix_linear_eq_lem_120 g l ≤ matrix_linear_eq_lem_120 g l' := by
  obtain ⟨G, hG, ev⟩ := h
  refine (⟨G, hG, ev.mono fun J matrix_eq_zero_lem_168 => ⟨?_, ?_⟩⟩ : Le (matrix_linear_eq_lem_120 g l) (matrix_linear_eq_lem_120 g l'))
  · exact ((A.act.hom (g J)).core_arithmetic_eq_lem_4674 _ _).symm.le.trans ((A.act.hom (g J)).mono matrix_eq_zero_lem_168.1)
  · exact ((A.act.hom (g J)).mono matrix_eq_zero_lem_168.2).trans_eq
      (((A.act.hom (g J)).matrix_fld_26 _ _).trans (congrArg _ (A.act.hom (g J)).matrix_linear_eq_lem_9968))
theorem convex_measure_eq_lem_1392 (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.ConvexMeasureNs104 (S J)) :
    (matrix_linear_eq_lem_120 g (core_arithmetic_prop_lem_12 S h) : ConvexMeasureNs644 A σ) =
      core_arithmetic_prop_lem_12 (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => convex_measure_mem_lem_258 _ (h J) := by
  simp only [matrix_linear_eq_lem_120, core_arithmetic_prop_lem_12, convexMeasureDef_16]
  congr
  exact funext fun J => (A.act.hom (g J)).core_arithmetic_eq_lem_4674 _ _
theorem convex_measure_eq_lem_3182 (g : ℕ → SchemesCurvesNs400 CombinatoricsGraphNs16) : (matrix_linear_eq_lem_120 g o : ConvexMeasureNs644 A σ) = o := by
  exact (convex_measure_eq_lem_1392 g _).trans (by simp only [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016]; rfl)
end ConvexMeasureNs644
end PlacedTensorLiouville
