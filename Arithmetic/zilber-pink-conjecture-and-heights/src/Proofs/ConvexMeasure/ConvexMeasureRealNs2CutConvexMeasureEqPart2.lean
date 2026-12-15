module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLtPart2
public import Proofs.CoreArithmetic.ConvexMeasureRealNs2RelAbsLe1920Part2
public import Proofs.ConvexMeasure.ConvexMeasureRealNs2RealExpIntegralEqPart2

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureRealNs2
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

variable {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} {I : Finset matrixDef_658} {A : MatrixStruct58 r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem convex_measure_eq_lem_6984 (x : ConvexMeasureNs406 matrixDef_658) : IsCombinatoricsGraphLePred62 x 0 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := by
  simp [IsCombinatoricsGraphLePred62]

private theorem convex_measure_eq_lem_308 y (_ : Bool) : A.pc (IsCombinatoricsGraphLePred62 y 0) = A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := by
  rw [convex_measure_eq_lem_6984]

private theorem absDef_564 y (_ : Bool) : A.pr (IsCombinatoricsGraphLePred62 y 0) = A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := by
  rw [convex_measure_eq_lem_6984]

theorem wittMatrixDef_20 (h : CombinatoricsGraphNs402 r) (A : MatrixStruct58 r I) {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) :
    TensorLiouvilleNs56 A.r (fun (_ : Bool) y => A.pc (IsCombinatoricsGraphLePred62 x y)) (fun _ y => A.pr (IsCombinatoricsGraphLePred62 x y))
      fun _ _ => ConvexMeasureNs406.integralDef_18 I x x :=
  let ⟨q, ξ, r', hF, hg, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.combinatorics_graph_le_lem_182
  ⟨q, ξ, r', hF, hg, fun b a m => by
    rw [← hN]
    exact A.agree (fun k => ⟨IsCombinatoricsGraphLePred62 x (b k).2.1, (b k).2.2⟩) (fun i => ⟨IsCombinatoricsGraphLePred62 x (a i).2.1, (a i).2.2⟩)
      m (fun _ => hx.IsCombinatoricsGraphLePred62 _) fun _ => hx.IsCombinatoricsGraphLePred62 _⟩

abbrev CoreArithmeticNs98 (ρ : CoreArithmeticNs1212 A.r) : ρ.Sub Unit := ρ.K ⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩
abbrev IsArtinGaloisEqPred1428 (ρ : CoreArithmeticNs1212 A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, c⟩
abbrev core_arithmetic_prop_lem_2390 (ρ : CoreArithmeticNs1212 A.r) (x : ConvexMeasureNs406 matrixDef_658) (c b : ℝ) : ρ.Sub Unit :=
  ρ.core_arithmetic_prop_lem_2 ⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ (fun y => A.pc (IsCombinatoricsGraphLePred62 x y)) c b
def IsConvexMeasureExistsPred148 (A : MatrixStruct58 r I) (u : A.C) : Prop :=
  u = A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∨ ∃ x b, CombinatoricsGraphNs406 I x ∧ 0 < combinatoricsGraphDef_620 I x ∧ u = A.mvpoly_poly_ideal_mem_lem_34 x b

section cut
variable {C R : Type} {r : PolynomialRingsNs2058 C R} (ρ : CoreArithmeticNs1212 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem matrix_linear_eq_zero_lem_1060 : ρ.K k₀ ≤ ρ.core_arithmetic_prop_lem_2 k₀ γ c b :=
  (ρ.abs_exists_lem_32 k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right

theorem convex_measure_le_lem_4042 {y : ℝ} (hy : 0 ≤ y) : ρ.core_arithmetic_prop_lem_2 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.abs_exists_lem_32 k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem convex_measure_le_lem_2410 : ρ.core_arithmetic_prop_lem_2 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa using convex_measure_le_lem_4042 ρ k₀ γ c b le_rfl
end cut

theorem core_arithmetic_eq_zero_lem_362 (b : ℝ) : IsNormAbsLePred 0 b = if b ≤ 0 then 1 else 0 := by
  unfold IsNormAbsLePred; split_ifs <;> simp [*]

variable (ρ : CoreArithmeticNs1212 A.r)

theorem convex_measure_exists_lem_174 (x : ConvexMeasureNs406 matrixDef_658) (c b : ℝ) : core_arithmetic_prop_lem_2390 ρ x c b ≤ IsArtinGaloisEqPred1428 ρ c ⊔ CoreArithmeticNs98 ρ := by
  simpa only [convex_measure_eq_lem_6984] using convex_measure_le_lem_2410 ρ ⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ (fun y => A.pc (IsCombinatoricsGraphLePred62 x y)) c b

theorem convex_measure_exists_lem_162 (h : CombinatoricsGraphNs402 r) {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) (b : ℝ) :
    (∃ u, IsConvexMeasureExistsPred148 A u ∧ ∀ c, core_arithmetic_prop_lem_2390 ρ x c b = ρ.U ⟨u, c⟩ ⊔ CoreArithmeticNs98 ρ) ∨ ∀ c, core_arithmetic_prop_lem_2390 ρ x c b = CoreArithmeticNs98 ρ := by
  have hF := wittMatrixDef_20 h A hx
  rcases lt_or_ge 0 (combinatoricsGraphDef_620 I x) with hs | hs
  · exact Or.inl ⟨A.mvpoly_poly_ideal_mem_lem_34 x b, Or.inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      (hF.tensor_liouville_eq_lem_96 (convex_measure_eq_lem_308 x) (absDef_564 x) ρ A.matrixDef_46 true (Real.sqrt_pos.1 hs) (A.source x b hx hs)
        c).symm⟩
  have h0 : √(ConvexMeasureNs406.integralDef_18 I x x) = 0 := le_antisymm hs (Real.sqrt_nonneg _)
  have hrel := fun c => hF.exp_eq_lem_6 (convex_measure_eq_lem_308 x) (absDef_564 x) ρ true c b
  by_cases hb : b ≤ 0 <;> simp only [h0, core_arithmetic_eq_zero_lem_362, hb, ↓reduceIte] at hrel
  · refine Or.inl ⟨A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, Or.inl rfl, fun c =>
      le_antisymm (convex_measure_exists_lem_174 ρ x c b) (ρ.M.strict ?_)⟩
    have hU : ρ.M.rel (IsArtinGaloisEqPred1428 ρ c ⊔ CoreArithmeticNs98 ρ) (CoreArithmeticNs98 ρ) = ENNReal.ofReal (Real.exp c) := by
      rw [CoreArithmeticNs3730.matrix_linear_eq_lem_12718, CoreArithmeticNs1212.matrix_eq_lem_2910]
      congr 1
      simpa [convex_measure_eq_lem_6984] using hF.exp_norm_eq_lem (convex_measure_eq_lem_308 x) (absDef_564 x) true le_rfl c 0
    have := ρ.M.rel_add (matrix_linear_eq_zero_lem_1060 ρ _ _ c b) (convex_measure_exists_lem_174 ρ x c b)
    rw [hU, hrel c, mul_one] at this
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [zero_add]; exact this.symm)
  · exact Or.inr fun c => le_antisymm
      (ρ.M.strict (by simp [hrel])) (matrix_linear_eq_zero_lem_1060 ρ _ _ c b)

omit [DecidableEq σ] in
theorem matrix_linear_exists_lem_944 (h : CombinatoricsGraphNs402 r) {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) (b : ℝ) (v : σ → ℚ) :
    ∃ u w, IsConvexMeasureExistsPred148 A u ∧ ∀ c, suppSumDef v (core_arithmetic_prop_lem_2390 ρ x c b) ⊔ pow σ (CoreArithmeticNs98 ρ) =
      suppSumDef w (ρ.U ⟨u, c⟩) ⊔ pow σ (CoreArithmeticNs98 ρ) := by
  rcases convex_measure_exists_lem_162 ρ h hx b with ⟨u, hu, he⟩ | he
  · exact ⟨u, v, hu, fun c => by rw [he, matrix_le_lem_26, sup_assoc, sup_eq_right.2 (matrix_le_lem_28 v _)]⟩
  · exact ⟨A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, fun _ => 0, Or.inl rfl, fun c => by
      rw [he, sup_eq_right.2 (matrix_le_lem_28 v _), core_arithmetic_le_lem_5802, bot_sup_eq]⟩

theorem matrix_linear_eq_of_matrix_lem_948 {C R : Type} [Preorder C] [Preorder R] {r : CoreArithmeticNs760 C R} (ρ : CoreArithmeticNs1212 r) (k : R)
    (a : ι → C) (w : Matrix σ ι ℚ) :
    ρ.M.rel (det_ne_zero_of_lin_indep_lem w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [CoreArithmeticNs3730.matrix_linear_eq_lem_12718, ← matrix_eq_lem_2984]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def polynomialRingsDef_20 (ρ : CoreArithmeticNs1212 A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (IsArtinGaloisEqPred1428 ρ c ⊔ CoreArithmeticNs98 ρ)

def matrixExpMatrixDef (ρ : CoreArithmeticNs1212 A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  det_ne_zero_of_lin_indep_lem w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (CoreArithmeticNs98 ρ)

section matrixExpMatrixDef
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem exp_eq_lem_128 (c : ℝ) : ρ.M.rel (matrixExpMatrixDef ρ u w c) (pow σ (CoreArithmeticNs98 ρ)) =
    ENNReal.ofReal
      (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  have := A.matrixDef_46.col (fun _ : σ => (⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ : Tag A.R)) (fun i => ⟨u i, 0⟩) w c
  simp only [Function.comp_def, Tag.up, zero_add] at this
  rw [matrixExpMatrixDef, matrix_linear_eq_of_matrix_lem_948, ← this, ENNReal.ofReal_coe_nnreal]

theorem exp_card_eq_lem (hu : ∀ i, IsConvexMeasureExistsPred148 A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (matrixExpMatrixDef ρ u w c ⊔ polynomialRingsDef_20 ρ σ c') (pow σ (CoreArithmeticNs98 ρ)) =
      ENNReal.ofReal ((Real.exp c - Real.exp c') *
        A.r.N (fun _ : σ => ⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun i => ⟨u i, 0⟩) w +
          Real.exp c' * Fintype.card σ) := by
  have e : matrixExpMatrixDef ρ u w c ⊔ polynomialRingsDef_20 ρ σ c' = det_ne_zero_of_lin_indep_lem (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, c'⟩) ⊔ pow σ (CoreArithmeticNs98 ρ) := by
    rw [Sum.comp_elim, core_arithmetic_eq_of_matrix_lem_666, matrixExpMatrixDef, polynomialRingsDef_20, submodule_eq_lem_430, sup_sup_sup_comm, sup_idem]
    congr 2
    exact (matrix_eq_lem_2734 _).symm
  have hs := A.matrixDef_46.col (fun _ : σ => (⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ : Tag A.R))
    (Sum.elim (fun i => (⟨u i, c - c'⟩ : Tag A.C)) fun _ : σ => ⟨A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)
    (Matrix.fromCols w 1) c'
  rw [A.core_arithmetic_prop_of_matrix_lem_18 u w (c - c') (sub_nonneg.2 hc) hu, Sum.comp_elim] at hs
  simp only [Function.comp_def, Tag.up, sub_add_cancel, add_sub_cancel, zero_add, add_zero] at hs
  rw [e, matrix_linear_eq_of_matrix_lem_948, ← ENNReal.ofReal_coe_nnreal, hs,
    show Real.exp c = Real.exp (c - c') * Real.exp c' by rw [← Real.exp_add, sub_add_cancel]]
  congr 1
  ring
end matrixExpMatrixDef

variable (v : Matrix σ ι ℚ) (x : ι → ConvexMeasureNs406 matrixDef_658) (β₀ : ι → ℝ)

def card_le_lem_910 (β c : ℝ) : ρ.Sub σ := (det_ne_zero_of_lin_indep_lem v fun i => core_arithmetic_prop_lem_2390 ρ (x i) c (β - β₀ i)) ⊔ pow σ (CoreArithmeticNs98 ρ)

def IsConvexMeasureLePred122 (β : ℝ) : ℝ := (ρ.M.rel (card_le_lem_910 ρ v x β₀ β 0) (pow σ (CoreArithmeticNs98 ρ))).toReal

omit [DecidableEq σ] in
theorem convex_measure_le_lem_98 {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') :
    card_le_lem_910 ρ v x β₀ β c ≤ card_le_lem_910 ρ v x β₀ β' c' :=
  sup_le_sup_right (matrix_le_lem_130 v fun _ => ρ.tensor_liouville_le_lem_94 _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem convex_measure_le_lem_1480 (β c : ℝ) : card_le_lem_910 ρ v x β₀ β c ≤ polynomialRingsDef_20 ρ σ c :=
  sup_le (matrix_linear_le_of_matrix_lem_52 v fun _ => convex_measure_exists_lem_174 ρ _ c _) (matrix_linear_le_lem_1692 le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem matrix_exists_lem_144 (h : CombinatoricsGraphNs402 r) (hx : ∀ i, CombinatoricsGraphNs406 I (x i)) (β : ℝ) :
    ∃ (u : ι → A.C) (w : Matrix σ ι ℚ), (∀ i, IsConvexMeasureExistsPred148 A (u i)) ∧
      ∀ c, card_le_lem_910 ρ v x β₀ β c = matrixExpMatrixDef ρ u w c := by
  choose u w hu he using fun i => matrix_linear_exists_lem_944 ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, fun m i => w i m, hu, fun c => core_arithmetic_eq_of_matrix_lem_640 fun i => he i c⟩

theorem polynomialRingsDef_610 (h : CombinatoricsGraphNs402 r) (hx : ∀ i, CombinatoricsGraphNs406 I (x i)) :
    ConvexMeasureRealNs (pow σ (CoreArithmeticNs98 ρ)) (card_le_lem_910 ρ v x β₀) (polynomialRingsDef_20 ρ σ) (IsConvexMeasureLePred122 ρ v x β₀) := by
  have hrel : ∀ β c, ρ.M.rel (card_le_lem_910 ρ v x β₀ β c) (pow σ (CoreArithmeticNs98 ρ)) =
      ENNReal.ofReal (Real.exp c * IsConvexMeasureLePred122 ρ v x β₀ β) := fun β c => by
    obtain ⟨u, w, -, he⟩ := matrix_exists_lem_144 ρ v β₀ h hx β
    simp only [IsConvexMeasureLePred122, he, exp_eq_lem_128, Real.exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_toReal]
  refine ⟨fun _ _ => le_sup_right, convex_measure_le_lem_98 ρ v x β₀, fun c c' hc =>
      matrix_linear_le_lem_1692 (sup_le_sup_right (ρ.mono_fld_14 (a := ⟨_, c⟩) (b := ⟨_, c'⟩) ⟨rfl, hc⟩) _),
    convex_measure_le_lem_1480 ρ v x β₀, fun a b hab => ENNReal.toReal_mono (by simp [hrel])
      (ρ.M.convex_measure_le_lem_2076 (convex_measure_le_lem_98 ρ v x β₀ hab le_rfl) _), fun _ => ENNReal.toReal_nonneg,
    hrel, fun β {c c'} hc => ?_⟩
  obtain ⟨u, w, hu, he⟩ := matrix_exists_lem_144 ρ v β₀ h hx β
  have h2 := exp_card_eq_lem ρ u w hu (le_refl c')
  rw [sub_self, zero_mul, zero_add,
    sup_eq_right.2 ((he c').symm.trans_le (convex_measure_le_lem_1480 ρ v x β₀ β c'))] at h2
  have h3 := ρ.M.rel_add (A := matrixExpMatrixDef ρ u w c ⊔ polynomialRingsDef_20 ρ σ c') (B := polynomialRingsDef_20 ρ σ c')
    (matrix_linear_le_lem_1692 le_sup_right) le_sup_right
  rw [exp_card_eq_lem ρ u w hu hc, CoreArithmeticNs3730.matrix_linear_eq_lem_12718, ← he, h2,
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hc)) (NNReal.coe_nonneg _))
      (by positivity)] at h3
  rw [IsConvexMeasureLePred122, he 0, exp_eq_lem_128, Real.exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_toReal]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h3.symm

def convex_measure_prop_lem_12 (ρ : CoreArithmeticNs1212 A.r) (v : Matrix σ ι ℚ) (x : ι → ConvexMeasureNs406 matrixDef_658) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  det_ne_zero_of_lin_indep_lem v (ρ.U ∘ fun i => ⟨A.pc (IsCombinatoricsGraphLePred62 (x i) a), a * β₀ i⟩) ⊔ pow σ (CoreArithmeticNs98 ρ)

omit [DecidableEq σ] in
theorem convex_measure_le_lem_3278 {a : ℝ} (ha : 0 < a) (β : ℝ) :
    card_le_lem_910 ρ v x β₀ β (a * β) ≤ convex_measure_prop_lem_12 ρ v x β₀ a := by
  rw [card_le_lem_910, convex_measure_prop_lem_12]
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have h1 := convex_measure_le_lem_4042 ρ ⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ (fun y => A.pc (IsCombinatoricsGraphLePred62 (x i) y)) (a * β) (β - β₀ i) ha.le
  rw [mul_sub, sub_sub_cancel] at h1
  have h2 := core_arithmetic_le_of_matrix_lem_44 v (ρ.U ∘ fun i => (⟨A.pc (IsCombinatoricsGraphLePred62 (x i) a), a * β₀ i⟩ : Tag A.C)) i
  exact (abs_le_lem_1920 _ h1).trans ((matrix_le_lem_54 _ _ _).trans (sup_le_sup_right h2 _))

omit [DecidableEq σ] in
theorem convex_measure_le_lem_3578 (h : CombinatoricsGraphNs402 r) (hx : ∀ i, CombinatoricsGraphNs406 I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (convex_measure_prop_lem_12 ρ v x β₀ a)
      ((B.sup fun β => card_le_lem_910 ρ v x β₀ β (a * β)) ⊔ pow σ (CoreArithmeticNs98 ρ)) ≤ ε := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i =>
    (wittMatrixDef_20 h A (hx i)).tensor_liouville_le_lem_82 (convex_measure_eq_lem_308 (x i)) (absDef_564 (x i)) ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), (matrix_sum_le_lem_8 _ _ _ _).trans
    (add_le_of_le_of_nonpos ((sum_le_of_matrix_lem_42 _ v _ _ fun i => (matrix_le_lem_54 _ _ _).trans
      (sup_le ?_ le_sup_right)).trans ((sum_le_sum fun i _ => hB i).trans
        ((ENNReal.sum_le_tsum _).trans hsum.le))) (ρ.M.convex_measure_eq_zero_lem_766 le_sup_right).le)⟩
  refine Finset.sup_induction (p := fun Y => suppSumDef (fun m => v m i) Y ≤ _)
    ((matrix_le_lem_28 _ _).trans ((matrix_linear_le_lem_1692 bot_le).trans le_sup_right))
    (fun _ h₁ _ h₂ => (matrix_le_lem_26 _ _ _).trans_le (sup_le h₁ h₂)) fun b hb => ?_
  have := core_arithmetic_le_of_matrix_lem_44 v (fun j => core_arithmetic_prop_lem_2390 ρ (x j) (a * (β₀ i + b)) (β₀ i + b - β₀ j)) i
  simp only [add_sub_cancel_left] at this
  simp only [← mul_add]
  exact this.trans (le_sup_left.trans ((Finset.le_sup (f := fun β => card_le_lem_910 ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ _, mem_image_of_mem _ hb⟩)).trans le_sup_left))

theorem tensor_liouville_eq_lem_180 (h : CombinatoricsGraphNs402 r) (hx : ∀ i, CombinatoricsGraphNs406 I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * IsConvexMeasureLePred122 ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun i => ⟨A.pc (IsCombinatoricsGraphLePred62 (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * IsConvexMeasureLePred122 ρ v x β₀ β :=
  (polynomialRingsDef_610 ρ v β₀ h hx).integrable_exp_integral_eq_lem_6 ha (convex_measure_le_lem_3278 ρ v β₀ ha) (NNReal.coe_nonneg _)
    (by rw [convex_measure_prop_lem_12, matrix_linear_eq_of_matrix_lem_948, ENNReal.ofReal_coe_nnreal]) fun _ => convex_measure_le_lem_3578 ρ v β₀ h hx ha

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureRealNs2
