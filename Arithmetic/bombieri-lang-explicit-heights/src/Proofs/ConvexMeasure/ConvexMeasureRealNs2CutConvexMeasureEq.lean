module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLt
public import Proofs.CoreArithmetic.ConvexMeasureRealNs2RelAbsLe1920
public import Proofs.ConvexMeasure.ConvexMeasureRealNs2RealExpIntegralEq

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureRealNs2
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

variable {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} {I : Finset matrixDef_658} {A : MatrixStruct58 r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem convex_measure_eq_lem_6984 (x : ConvexMeasureNs406 matrixDef_658) : IsCombinatoricsGraphLePred62 x 0 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := ite_eq_left le_rfl

theorem wittMatrixDef_20 (h : CombinatoricsGraphNs402 r) (A : MatrixStruct58 r I) {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) :
    TensorLiouvilleNs56 A.r (fun (_ : Bool) y => A.pc (IsCombinatoricsGraphLePred62 x y)) (fun _ y => A.pr (IsCombinatoricsGraphLePred62 x y))
      fun _ _ => ConvexMeasureNs406.integralDef_18 I x x := by
  obtain ⟨q, ξ, r', hr', hξ, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.combinatorics_graph_le_lem_182
  refine ⟨q, ξ, r', hr', hξ, fun b a m => (A.agree (fun k => ⟨IsCombinatoricsGraphLePred62 x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨IsCombinatoricsGraphLePred62 x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.IsCombinatoricsGraphLePred62 _) fun _ => hx.IsCombinatoricsGraphLePred62 _).trans (hN b a m)⟩

abbrev CoreArithmeticNs98 (ρ : CoreArithmeticNs1212 A.r) : ρ.Sub Unit := ρ.K ⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩
abbrev IsArtinGaloisEqPred1428 (ρ : CoreArithmeticNs1212 A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, c⟩
abbrev core_arithmetic_prop_lem_2390 (ρ : CoreArithmeticNs1212 A.r) (x : ConvexMeasureNs406 matrixDef_658) (c b : ℝ) : ρ.Sub Unit :=
  ρ.core_arithmetic_prop_lem_2 ⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ (fun y => A.pc (IsCombinatoricsGraphLePred62 x y)) c b
def IsConvexMeasureExistsPred148 (A : MatrixStruct58 r I) (u : A.C) : Prop :=
  u = A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∨ ∃ x b, CombinatoricsGraphNs406 I x ∧ 0 < combinatoricsGraphDef_620 I x ∧ u = A.mvpoly_poly_ideal_mem_lem_34 x b

section cut
variable {C R : Type} {r : PolynomialRingsNs2058 C R} (ρ : CoreArithmeticNs1212 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem matrix_linear_eq_zero_lem_1060 : ρ.K k₀ ≤ ρ.core_arithmetic_prop_lem_2 k₀ γ c b :=
  (ρ.abs_exists_lem_32 k₀ γ c b).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem convex_measure_le_lem_4042 {y : ℝ} (hy : 0 ≤ y) : ρ.core_arithmetic_prop_lem_2 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.abs_exists_lem_32 k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem convex_measure_le_lem_2410 : ρ.core_arithmetic_prop_lem_2 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa only [zero_mul, sub_zero] using convex_measure_le_lem_4042 ρ k₀ γ c b le_rfl
end cut

theorem core_arithmetic_eq_zero_lem_362 (b : ℝ) : IsNormAbsLePred 0 b = if b ≤ 0 then 1 else 0 := by
  rw [IsNormAbsLePred]
  split_ifs with hb <;> simp [hb]

variable (ρ : CoreArithmeticNs1212 A.r)

theorem convex_measure_exists_lem_174 (x : ConvexMeasureNs406 matrixDef_658) (c b : ℝ) : core_arithmetic_prop_lem_2390 ρ x c b ≤ IsArtinGaloisEqPred1428 ρ c ⊔ CoreArithmeticNs98 ρ := by
  simpa only [convex_measure_eq_lem_6984] using convex_measure_le_lem_2410 ρ ⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ (fun y => A.pc (IsCombinatoricsGraphLePred62 x y)) c b

theorem convex_measure_exists_lem_162 (h : CombinatoricsGraphNs402 r) {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) (b : ℝ) :
    (∃ u, IsConvexMeasureExistsPred148 A u ∧ ∀ c, core_arithmetic_prop_lem_2390 ρ x c b = ρ.U ⟨u, c⟩ ⊔ CoreArithmeticNs98 ρ) ∨ ∀ c, core_arithmetic_prop_lem_2390 ρ x c b = CoreArithmeticNs98 ρ := by
  have hc : ∀ _ : Bool, A.pc (IsCombinatoricsGraphLePred62 x 0) = A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := fun _ => by rw [convex_measure_eq_lem_6984]
  have hr : ∀ _ : Bool, A.pr (IsCombinatoricsGraphLePred62 x 0) = A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := fun _ => by rw [convex_measure_eq_lem_6984]
  rcases (convex_measure_le_lem_1726 I x).eq_or_lt with h₀ | h₀
  · have len : ∀ c, ρ.M.rel (core_arithmetic_prop_lem_2390 ρ x c b) (CoreArithmeticNs98 ρ) = ENNReal.ofReal (Real.exp c * if b ≤ 0 then 1 else 0) :=
      fun c => by rw [(wittMatrixDef_20 h A hx).exp_eq_lem_6 hc hr ρ true c b, ← h₀, Real.sqrt_zero, core_arithmetic_eq_zero_lem_362]
    by_cases hb : b ≤ 0
    · refine .inl ⟨_, .inl rfl, fun c => le_antisymm (convex_measure_exists_lem_174 ρ x c b) (ρ.M.strict ?_)⟩
      have e := ρ.M.rel_add (matrix_linear_eq_zero_lem_1060 ρ _ _ c b) (convex_measure_exists_lem_174 ρ x c b)
      have one := (wittMatrixDef_20 h A hx).exp_norm_eq_lem hc hr true le_rfl c 0
      rw [convex_measure_eq_lem_6984] at one
      rw [ρ.M.matrix_linear_eq_lem_12718, ρ.matrix_eq_lem_2910, one, len, ite_eq_left hb] at e
      simp only [sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        add_zero] at e
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (zero_add _).symm)
    · refine .inr fun c => le_antisymm (ρ.M.strict ?_) (matrix_linear_eq_zero_lem_1060 ρ _ _ c b)
      rw [len, ite_eq_right hb, mul_zero, ENNReal.ofReal_zero]
  · have hs : 0 < combinatoricsGraphDef_620 I x := Real.sqrt_pos.2 h₀
    exact .inl ⟨_, .inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      ((wittMatrixDef_20 h A hx).tensor_liouville_eq_lem_96 hc hr ρ A.matrixDef_46 true h₀ (A.source x b hx hs) c).symm⟩

omit [DecidableEq σ] in
theorem matrix_linear_exists_lem_944 (h : CombinatoricsGraphNs402 r) {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) (b : ℝ) (v : σ → ℚ) : ∃ u w, IsConvexMeasureExistsPred148 A u ∧
    ∀ c, suppSumDef v (core_arithmetic_prop_lem_2390 ρ x c b) ⊔ pow σ (CoreArithmeticNs98 ρ) = suppSumDef w (ρ.U ⟨u, c⟩) ⊔ pow σ (CoreArithmeticNs98 ρ) := by
  rcases convex_measure_exists_lem_162 ρ h hx b with ⟨u, hu, e⟩ | e
  · refine ⟨u, v, hu, fun c => ?_⟩
    rw [e, matrix_le_lem_26, sup_assoc, sup_eq_right.2 (matrix_le_lem_28 _ _)]
  · refine ⟨_, fun _ => 0, .inl rfl, fun c => ?_⟩
    rw [e, core_arithmetic_le_lem_5802, bot_sup_eq, sup_eq_right.2 (matrix_le_lem_28 _ _)]

theorem matrix_linear_eq_of_matrix_lem_948 {C R : Type} [Preorder C] [Preorder R] {r : CoreArithmeticNs760 C R} (ρ : CoreArithmeticNs1212 r) (k : R) (a : ι → C)
    (w : Matrix σ ι ℚ) : ρ.M.rel (det_ne_zero_of_lin_indep_lem w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [ρ.M.matrix_linear_eq_lem_12718, ← matrix_eq_lem_2984]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def polynomialRingsDef_20 (ρ : CoreArithmeticNs1212 A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (IsArtinGaloisEqPred1428 ρ c ⊔ CoreArithmeticNs98 ρ)

def matrixExpMatrixDef (ρ : CoreArithmeticNs1212 A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  det_ne_zero_of_lin_indep_lem w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (CoreArithmeticNs98 ρ)

section matrixExpMatrixDef
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem exp_eq_lem_128 (c : ℝ) : ρ.M.rel (matrixExpMatrixDef ρ u w c) (pow σ (CoreArithmeticNs98 ρ)) =
    ENNReal.ofReal (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  rw [matrixExpMatrixDef, matrix_linear_eq_of_matrix_lem_948, ← A.matrixDef_46.col, ENNReal.ofReal_coe_nnreal]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem exp_card_eq_lem (hu : ∀ i, IsConvexMeasureExistsPred148 A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (matrixExpMatrixDef ρ u w c ⊔ polynomialRingsDef_20 ρ σ c') (pow σ (CoreArithmeticNs98 ρ)) = ENNReal.ofReal ((Real.exp c - Real.exp c') *
      A.r.N (fun _ : σ => ⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun i => ⟨u i, 0⟩) w + Real.exp c' * Fintype.card σ) := by
  have e : matrixExpMatrixDef ρ u w c ⊔ polynomialRingsDef_20 ρ σ c' = det_ne_zero_of_lin_indep_lem (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, c'⟩) ⊔ pow σ (CoreArithmeticNs98 ρ) := by
    rw [matrixExpMatrixDef, polynomialRingsDef_20, submodule_eq_lem_430, Sum.comp_elim, core_arithmetic_eq_of_matrix_lem_666, ← sup_sup_distrib_right, ← matrix_eq_lem_2734 (IsArtinGaloisEqPred1428 ρ c')]
    rfl
  have tags : (Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, c'⟩ : ι ⊕ σ → Tag A.C) =
      Tag.up c' ∘ Sum.elim (fun i => ⟨u i, c - c'⟩) fun _ : σ => ⟨A.pc ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ := by
    funext i
    cases i <;> simp [Tag.up]
  rw [e, matrix_linear_eq_of_matrix_lem_948, ← ENNReal.ofReal_coe_nnreal, tags, A.matrixDef_46.col, A.core_arithmetic_prop_of_matrix_lem_18 u w _ (sub_nonneg.2 hc) hu,
    Real.exp_sub]
  congr 1
  field_simp
end matrixExpMatrixDef

variable (v : Matrix σ ι ℚ) (x : ι → ConvexMeasureNs406 matrixDef_658) (β₀ : ι → ℝ)

def card_le_lem_910 (β c : ℝ) : ρ.Sub σ := (det_ne_zero_of_lin_indep_lem v fun i => core_arithmetic_prop_lem_2390 ρ (x i) c (β - β₀ i)) ⊔ pow σ (CoreArithmeticNs98 ρ)

def IsConvexMeasureLePred122 (β : ℝ) : ℝ := (ρ.M.rel (card_le_lem_910 ρ v x β₀ β 0) (pow σ (CoreArithmeticNs98 ρ))).toReal

omit [DecidableEq σ] in
theorem convex_measure_le_lem_98 {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') : card_le_lem_910 ρ v x β₀ β c ≤ card_le_lem_910 ρ v x β₀ β' c' :=
  sup_le_sup_right (matrix_le_lem_130 _ fun _ => ρ.tensor_liouville_le_lem_94 _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem convex_measure_le_lem_1480 (β c : ℝ) : card_le_lem_910 ρ v x β₀ β c ≤ polynomialRingsDef_20 ρ σ c :=
  sup_le (matrix_linear_le_of_matrix_lem_52 _ fun _ => convex_measure_exists_lem_174 ρ _ _ _) (matrix_linear_le_lem_1692 le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem matrix_exists_lem_144 (h : CombinatoricsGraphNs402 r) (hx : ∀ i, CombinatoricsGraphNs406 I (x i)) (β : ℝ) : ∃ (u : ι → A.C) (w : Matrix σ ι ℚ),
    (∀ i, IsConvexMeasureExistsPred148 A (u i)) ∧ ∀ c, card_le_lem_910 ρ v x β₀ β c = matrixExpMatrixDef ρ u w c := by
  choose u w hu e using fun i => matrix_linear_exists_lem_944 ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, Matrix.of fun m i => w i m, hu, fun c => core_arithmetic_eq_of_matrix_lem_640 fun i => e i c⟩

theorem polynomialRingsDef_610 (h : CombinatoricsGraphNs402 r) (hx : ∀ i, CombinatoricsGraphNs406 I (x i)) :
    ConvexMeasureRealNs (pow σ (CoreArithmeticNs98 ρ)) (card_le_lem_910 ρ v x β₀) (polynomialRingsDef_20 ρ σ) (IsConvexMeasureLePred122 ρ v x β₀) := by
  choose u w hu e using matrix_exists_lem_144 ρ v β₀ h hx
  have len : ∀ β, IsConvexMeasureLePred122 ρ v x β₀ β = A.r.N (fun _ : σ => ⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun i => ⟨u β i, 0⟩) (w β) :=
    fun β => by rw [IsConvexMeasureLePred122, e, exp_eq_lem_128, Real.exp_zero, one_mul, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
  have rel : ∀ β c, ρ.M.rel (card_le_lem_910 ρ v x β₀ β c) (pow σ (CoreArithmeticNs98 ρ)) =
      ENNReal.ofReal (Real.exp c * IsConvexMeasureLePred122 ρ v x β₀ β) := fun β c => by rw [len, e, exp_eq_lem_128]
  refine ⟨fun _ _ => le_sup_right, convex_measure_le_lem_98 ρ v x β₀, fun c c' hc => ?_, convex_measure_le_lem_1480 ρ v x β₀, fun β β' hβ => ?_,
    fun _ => ENNReal.toReal_nonneg, rel, fun β c c' hc => ?_⟩
  · exact matrix_linear_le_lem_1692 (sup_le_sup_right (ρ.mono_fld_14 (show (⟨_, c⟩ : Tag A.C) ≤ ⟨_, c'⟩ from ⟨rfl, hc⟩)) _)
  · exact ENNReal.toReal_mono (rel β 0 ▸ ENNReal.ofReal_ne_top)
      (ρ.M.convex_measure_le_lem_2076 (convex_measure_le_lem_98 ρ v x β₀ hβ le_rfl) _)
  · have low := exp_card_eq_lem ρ (u β) (w β) (hu β) (le_refl c')
    rw [← e, sup_eq_right.2 (convex_measure_le_lem_1480 ρ v x β₀ β c'), sub_self, zero_mul, zero_add] at low
    have join := exp_card_eq_lem ρ (u β) (w β) (hu β) hc
    have h₁ : 0 ≤ Real.exp c - Real.exp c' := sub_nonneg.2 (Real.exp_le_exp.2 hc)
    rw [← e, ρ.M.rel_add (B := polynomialRingsDef_20 ρ σ c') (matrix_linear_le_lem_1692 le_sup_right) le_sup_right, ρ.M.matrix_linear_eq_lem_12718, low,
      ENNReal.ofReal_add (by positivity) (by positivity), ← len] at join
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 join

def convex_measure_prop_lem_12 (ρ : CoreArithmeticNs1212 A.r) (v : Matrix σ ι ℚ) (x : ι → ConvexMeasureNs406 matrixDef_658) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  det_ne_zero_of_lin_indep_lem v (ρ.U ∘ fun i => ⟨A.pc (IsCombinatoricsGraphLePred62 (x i) a), a * β₀ i⟩) ⊔ pow σ (CoreArithmeticNs98 ρ)

omit [DecidableEq σ] in
theorem convex_measure_le_lem_3278 {a : ℝ} (ha : 0 < a) (β : ℝ) : card_le_lem_910 ρ v x β₀ β (a * β) ≤ convex_measure_prop_lem_12 ρ v x β₀ a := by
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have e : a * β - a * (β - β₀ i) = a * β₀ i := by ring
  refine (abs_le_lem_1920 _ (convex_measure_le_lem_4042 ρ _ _ _ _ ha.le)).trans ((matrix_le_lem_54 _ _ _).trans (sup_le_sup_right ?_ _))
  rw [e]
  exact core_arithmetic_le_of_matrix_lem_44 v (ρ.U ∘ fun i => ⟨A.pc (IsCombinatoricsGraphLePred62 (x i) a), a * β₀ i⟩) i

omit [DecidableEq σ] in
theorem convex_measure_le_lem_3578 (h : CombinatoricsGraphNs402 r) (hx : ∀ i, CombinatoricsGraphNs406 I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (convex_measure_prop_lem_12 ρ v x β₀ a)
      ((B.sup fun β => card_le_lem_910 ρ v x β₀ β (a * β)) ⊔ pow σ (CoreArithmeticNs98 ρ)) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i => (wittMatrixDef_20 h A (hx i)).tensor_liouville_le_lem_82 (fun _ => by rw [convex_measure_eq_lem_6984]) (fun _ => by rw [convex_measure_eq_lem_6984])
    ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), ?_⟩
  rw [convex_measure_prop_lem_12]
  refine (matrix_sum_le_lem_8 _ _ _ _).trans ?_
  rw [ρ.M.convex_measure_eq_zero_lem_766 le_sup_right, add_zero]
  refine (sum_le_of_matrix_lem_42 _ v _ _ fun i => ?_).trans
    ((sum_le_sum fun i _ => hB i).trans ((tsum_fintype δ).ge.trans hsum.le))
  refine (matrix_le_lem_54 _ _ _).trans (sup_le_sup_right (submodule_matrix_iff_lem_4.2 (Finset.sup_le fun b hb => ?_)) _)
  refine submodule_matrix_iff_lem_4.1 (le_trans ?_ (le_sup (f := fun β => card_le_lem_910 ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ i, mem_image_of_mem _ hb⟩)))
  refine le_sup_of_le_left (le_trans (le_of_eq ?_) (core_arithmetic_le_of_matrix_lem_44 v _ i))
  rw [add_sub_cancel_left, mul_add]
  rfl

theorem tensor_liouville_eq_lem_180 (h : CombinatoricsGraphNs402 r) (hx : ∀ i, CombinatoricsGraphNs406 I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * IsConvexMeasureLePred122 ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun i => ⟨A.pc (IsCombinatoricsGraphLePred62 (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * IsConvexMeasureLePred122 ρ v x β₀ β :=
  (polynomialRingsDef_610 ρ v β₀ h hx).integrable_exp_integral_eq_lem_6 ha (convex_measure_le_lem_3278 ρ v β₀ ha) (NNReal.coe_nonneg _)
    ((matrix_linear_eq_of_matrix_lem_948 ρ _ _ v).trans ENNReal.ofReal_coe_nnreal.symm) fun _ => convex_measure_le_lem_3578 ρ v β₀ h hx ha

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureRealNs2
