module

public import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBij
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart22

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176

section Prod
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
def convexMeasureDef_624 (x : (towerBound → Γ) → W.M.F) (y : (towerBound → Δ) → W.M.F) (e : towerBound → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem convex_measure_prop_lem_866 {e : towerBound → Γ × Δ} (he : MatrixLinearNs1134 e) :
    MatrixLinearNs1134 (Prod.fst ∘ e) ∧ MatrixLinearNs1134 (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) := convex_measure_iff_lem_102.1 he

variable [W.IsDense]
theorem convex_measure_prop_lem_1776 {x : (towerBound → Γ) → W.M.F} {y : (towerBound → Δ) → W.M.F} (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) {e : towerBound → Γ}
    {e' : towerBound → Δ} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) : ConvexMeasureConeNs14 (x e ⊞₂ y e') :=
  let ⟨u, u', i⟩ := convex_measure_iff_lem_102.1 he
  (convex_measure_eq_lem_350 i (hx.coreArithmeticDef_824 e u) (hx.eqv.polynomial_rings_exists_lem u) (hy.eqv.polynomial_rings_exists_lem u')).2 (hy.coreArithmeticDef_824 e' u')
omit [W.IsDense] in
theorem convex_measure_prop_lem_528 {x : (towerBound → Γ) → W.M.F} {y : (towerBound → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {e : towerBound → Γ}
    {e' : towerBound → Δ} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 e e') (x e ⊞₂ y e') :=
  let ⟨u, u', _⟩ := convex_measure_iff_lem_102.1 he
  (closed_abs_eq_lem_2 _).1.box _ ((hx.polynomial_rings_exists_lem u).mono (convex_measure_eq_lem_7102 e e')) _ ((hy.polynomial_rings_exists_lem u').mono (inj_eq_lem_156 e e'))

theorem convex_measure_prop_lem_104 {x : (towerBound → Γ) → W.M.F} {y : (towerBound → Δ) → W.M.F} (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) : ConvexMeasureStruct116 (convexMeasureDef_624 x y) where
  eqv g e he := by
    rw [convexMeasureDef_624, convex_measure_eq_lem_3814, hx.eqv g _ (convex_measure_prop_lem_866 he).1, hy.eqv g _ (convex_measure_prop_lem_866 he).2.1]; rfl
  coreArithmeticDef_824 e he := convex_measure_prop_lem_1776 hx hy he
omit [W.IsDense] in
theorem core_arithmetic_eq_lem_6528 {x : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x) (c : ℝ≥0) : ConvexMeasureStruct116 fun e => c • x e where
  eqv g e he := by rw [smul_comm, hx.eqv g e he]
  coreArithmeticDef_824 e he := (hx.coreArithmeticDef_824 e he).smul c

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem convex_measure_prop_lem_1134 {x x' : (towerBound → Γ) → W.M.F} {y y' : (towerBound → Δ) → W.M.F} (hx : ConvexMeasureStruct116 x) (hx' : ConvexMeasureStruct116 x') (hy : Eqv y)
    (hy' : Eqv y') (h : Le x x') (h' : Le y y') : Le (convexMeasureDef_624 x y) (convexMeasureDef_624 x' y') := by
  have convex_measure_eq_lem_4402 : ∀ e e', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e') → convexMeasureDef_624 x y e ⊞₂ convexMeasureDef_624 x' y' e' =
      (x (Prod.fst ∘ e) ⊞₂ x' (Prod.fst ∘ e')) ⊞₂ (y (Prod.snd ∘ e) ⊞₂ y' (Prod.snd ∘ e')) ∧
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (Prod.fst ∘ e) (Prod.fst ∘ e')) ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (Prod.snd ∘ e) (Prod.snd ∘ e')) := fun e e' he => by
    obtain ⟨u, u', i⟩ := convex_measure_prop_lem_866 (he.comp (convex_measure_eq_lem_4216 (Equiv.prodProdProdComm Γ Δ Γ Δ)))
    change MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (Prod.fst ∘ e) (Prod.fst ∘ e')) at u
    change MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (Prod.snd ∘ e) (Prod.snd ∘ e')) at u'
    exact ⟨(convex_measure_eq_lem_7626 i (hx.coreArithmeticDef_824 _ (convex_measure_prop_lem_866 u).1) (hx'.coreArithmeticDef_824 _ (convex_measure_prop_lem_866 u).2.1) (convex_measure_prop_lem_1776 hx hx' u)
      ((hx.eqv.polynomial_rings_exists_lem (convex_measure_prop_lem_866 u).1).mono (convex_measure_exists_lem_434 _ _)) ((hx'.eqv.polynomial_rings_exists_lem (convex_measure_prop_lem_866 u).2.1).mono (convex_measure_exists_lem_434 _ _))
      ((hy.polynomial_rings_exists_lem (convex_measure_prop_lem_866 u').1).mono (convex_measure_exists_lem_434 _ _))
      ((hy'.polynomial_rings_exists_lem (convex_measure_prop_lem_866 u').2.1).mono (convex_measure_exists_lem_434 _ _))).2.2, u, u'⟩
  intro e e' he
  obtain ⟨u, u', i⟩ := convex_measure_iff_lem_102.1 he
  have sh := Indep.wittSubspaceDef_454 u i fun z => Equiv.addRight z
  obtain ⟨e₂, u₁, tensorLiouvilleDef_56⟩ := convex_measure_eq_lem_4402 e e' he
  rw [e₂, (convex_measure_eq_lem_4402 (fun ω => e ω + e' ω) e' (convex_measure_iff_lem_102.2 ⟨sh.1, u', sh.2⟩)).1, ← h _ _ u₁, ← h' _ _ tensorLiouvilleDef_56]
  rfl

theorem ConvexMeasureNs862.convexMeasureDef_624 {θ : ℝ≥0} {M P : (towerBound → Γ) → W.M.F} {M' P' : (towerBound → Δ) → W.M.F} (h : ConvexMeasureNs862 θ M P)
    (h' : ConvexMeasureNs862 θ M' P') : ConvexMeasureNs862 θ (convexMeasureDef_624 M M') (convexMeasureDef_624 P P') := by
  have top : ∀ e : towerBound → Γ × Δ, MatrixLinearNs1134 e → ConvexMeasureNs878.convexMeasureDef_624 (fun e => θ • IsMvpolyPolyIdealEqZeroPred12 W e) (fun e => θ • IsMvpolyPolyIdealEqZeroPred12 W e) e = θ • IsMvpolyPolyIdealEqZeroPred12 W e :=
    fun e he => by rw [ConvexMeasureNs878.convexMeasureDef_624, ← convex_measure_eq_lem_5054, ← (convex_measure_eq_zero_lem_1022 (convex_measure_prop_lem_866 he).2.2).1]; rfl
  refine ⟨convex_measure_prop_lem_104 h.zmod_le_lem_104 h'.zmod_le_lem_104, convex_measure_prop_lem_104 h.IsPrimeCardLePred h'.IsPrimeCardLePred, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · obtain ⟨u, u', i⟩ := convex_measure_prop_lem_866 he
    rw [← top e he, ConvexMeasureNs878.convexMeasureDef_624, ConvexMeasureNs878.convexMeasureDef_624, ConvexMeasureNs878.convexMeasureDef_624, ← h.sum _ u, ← h'.sum _ u']
    exact (convex_measure_eq_lem_7626 i (h.IsPrimeCardLePred.coreArithmeticDef_824 _ u) (h.zmod_le_lem_104.coreArithmeticDef_824 _ u) (h.sum _ u ▸ (convex_measure_eq_lem_3042 u.1).smul θ) (h.IsPrimeCardLePred.eqv.polynomial_rings_exists_lem u)
      (h.zmod_le_lem_104.eqv.polynomial_rings_exists_lem u) (h'.IsPrimeCardLePred.eqv.polynomial_rings_exists_lem u') (h'.zmod_le_lem_104.eqv.polynomial_rings_exists_lem u')).2.2
  · beta_reduce
    rw [← top e' (convex_measure_prop_lem_866 he).2.1]
    exact convex_measure_prop_lem_1134 h.zmod_le_lem_104 (core_arithmetic_eq_lem_6528 convex_measure_eq_lem_1964 θ) h'.zmod_le_lem_104.eqv (core_arithmetic_eq_lem_6528 convex_measure_eq_lem_1964 θ).eqv h.le h'.le e e' he
  · rw [ConvexMeasureNs878.convexMeasureDef_624, ConvexMeasureNs878.convexMeasureDef_624, ← h.neg _ (convex_measure_prop_lem_866 he).1, ← h'.neg _ (convex_measure_prop_lem_866 he).2.1]; rfl
end Prod

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n : ℕ}
def IsZmodZmodLtPred10 (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (bij_zmod_eq_lem_2 n)
def mvpoly_poly_coeff_ne_zero_lem (c c' : ZMod p) (L L' : towerBound → ZMod (p ^ n)) : towerBound → ZMod (p ^ n) := fun ω =>
  (IsZmodZmodLtPred10 p n).symm (c • IsZmodZmodLtPred10 p n (L ω) + c' • IsZmodZmodLtPred10 p n (L' ω))

theorem zmod_eq_lem_1012 (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) : zmodZmodDef_58 p i ((IsZmodZmodLtPred10 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((IsZmodZmodLtPred10 p n).apply_symm_apply v) ⟨i, hi⟩
theorem convex_measure_eq_of_zmod_lem_366 (c c' : ZMod p) (L L' : towerBound → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    zmodZmodDef_58 p i ∘ mvpoly_poly_coeff_ne_zero_lem c c' L L' = fun ω => c * zmodZmodDef_58 p i (L ω) + c' * zmodZmodDef_58 p i (L' ω) :=
  funext fun _ => zmod_eq_lem_1012 _ hi
theorem convex_measure_prop_of_zmod_lem_168 {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_coeff_ne_zero_lem c c' L L') L') :=
  convex_measure_prop_of_bij_lem_18 h (f := fun x => ((IsZmodZmodLtPred10 p n).symm (c • IsZmodZmodLtPred10 p n x.1 + c' • IsZmodZmodLtPred10 p n x.2), x.2))
    (Finite.injective_iff_bijective.1 fun x y e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      replace e₂ : x.2 = y.2 := e₂
      have e₃ := (IsZmodZmodLtPred10 p n).symm.injective e₁
      rw [e₂, add_left_inj] at e₃
      exact Prod.ext ((IsZmodZmodLtPred10 p n).injective (smul_right_injective _ hc e₃)) e₂)
theorem core_arithmetic_eq_lem_4472 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : towerBound → Γ} {e' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e' e) := convex_measure_prop_of_bij_lem_18 h Prod.swap_bijective
theorem combinatorics_graph_subset_lem_4 {L L' : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) {i : ℕ} (hi : i < n) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ L) (zmodZmodDef_58 p i ∘ L')) :=
  let ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 h
  convex_measure_iff_lem_102.2 ⟨u.comp (zmod_eq_lem_1084 hi), u'.comp (zmod_eq_lem_1084 hi), ind.mono (convex_measure_exists_lem_434 _ _) (convex_measure_exists_lem_434 _ _)⟩
theorem convex_measure_eq_lem_430 {Γ : Type} [Fintype Γ] {e e' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) :
    MatrixLinearNs1134 fun ω (α : Fin 2) => ![e, e'] α ω := by
  convert h.comp (convex_measure_eq_lem_4216 (finTwoArrowEquiv Γ).symm) using 2 with ω
  funext α
  fin_cases α <;> rfl

variable [W.IsDense] (D : ConvexMeasureNs90 W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0} {L L' : towerBound → ZMod (p ^ n)}
theorem convex_measure_eq_of_zmod_lem_608 {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : D.zmod_eq_of_measurable_lem_2 γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.zmod_eq_of_measurable_lem_2 γ' e' = D.zmod_eq_of_measurable_lem_2 γ e ⊞₂ D.zmod_eq_of_measurable_lem_2 γ' e' := by
  obtain ⟨u, u', i⟩ := convex_measure_iff_lem_102.1 he
  have sh := Indep.wittSubspaceDef_454 u i fun _ => Equiv.mulLeft₀ c hc
  have := (D.le hγ hγ' h).polynomial_rings_eq_zero_lem_4 (D.eqv γ hγ) (D.eqv γ' hγ') c'.val (convex_measure_iff_lem_102.2 ⟨sh.1, u', sh.2⟩)
  simpa [D.tensor_liouville_prop_lem_2 hγ u hc] using this

theorem convex_measure_eq_lem_3566 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i)) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    convexMeasureDef_818 D n γ L ⊞₂ convexMeasureDef_818 D n γ' L' =
      core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (γ i) (zmodZmodDef_58 p i ∘ L) ⊞₂ D.zmod_eq_of_measurable_lem_2 (γ' i) (zmodZmodDef_58 p i ∘ L') := by
  have u := h.comp (convex_measure_eq_lem_4216 (((IsZmodZmodLtPred10 p n).prodCongr (IsZmodZmodLtPred10 p n)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm))
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (σ := Fin n ⊕ Fin n)
    (E := Sum.elim (fun i => zmodZmodDef_58 p i ∘ L) fun i => zmodZmodDef_58 p i ∘ L') (by
      convert u using 2 with ω
      funext α
      cases α <;> rfl)
  exact convex_measure_eq_lem_5844 flat (fun i hi => mem _ (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i))
    fun i hi => mem _ (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)

theorem convex_measure_eq_of_zmod_lem_396 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : convexMeasureDef_818 D n γ (mvpoly_poly_coeff_ne_zero_lem c c' L L') ⊞₂ convexMeasureDef_818 D n γ' L' = convexMeasureDef_818 D n γ L ⊞₂ convexMeasureDef_818 D n γ' L' := by
  rw [convex_measure_eq_lem_3566 D hγ hγ' h, convex_measure_eq_lem_3566 D hγ hγ' (convex_measure_prop_of_zmod_lem_168 hc c' h)]
  refine convex_measure_eq_lem_5068 fun i hi => ?_
  rw [convex_measure_eq_of_zmod_lem_366 c c' L L' (Finset.mem_range.1 hi)]
  exact convex_measure_eq_of_zmod_lem_608 D (hγ i) (hγ' i) (hle i) (combinatorics_graph_subset_lem_4 h (Finset.mem_range.1 hi)) hc c'

theorem convex_measure_eq_lem_604 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : MatrixLinearNs1134 L) : convexMeasureDef_818 D n γ L = convexMeasureDef_818 D n γ' L := by
  refine convex_measure_eq_lem_5068 fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (zmod_eq_lem_1084 (Finset.mem_range.1 hi))) ?_
  filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae D.m from D.log_eq_zero_lem_28.2.1] with μ hμ using h i (Finset.mem_range.1 hi) μ hμ

theorem convex_measure_eq_lem_2018 {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : MatrixLinearNs1134 L) :
    convexMeasureDef_818 D n (fun i => if i = m then a else 0) L = D.zmod_eq_of_measurable_lem_2 a (zmodZmodDef_58 p m ∘ L) := by
  rw [convexMeasureDef_818, convex_measure_eq_lem_1656 (Finset.mem_range.2 hm) fun i hi coeff_ne_zero_of_val_lem => by
    rw [ite_eq_right coeff_ne_zero_of_val_lem, D.mvpoly_poly_eq_lem_20 (hL.comp (zmod_eq_lem_1084 (Finset.mem_range.1 hi)))], ite_eq_left rfl]

theorem convex_measure_eq_zero_lem_284 (hL : MatrixLinearNs1134 L) : convexMeasureDef_818 D n 0 L = 0 :=
  convex_measure_eq_zero_lem_176 fun _ hi => D.mvpoly_poly_eq_lem_20 (hL.comp (zmod_eq_lem_1084 (Finset.mem_range.1 hi)))

theorem convex_measure_eq_lem_1898 (θ : ℝ≥0) (hL : MatrixLinearNs1134 L) : convexMeasureDef_818 D n (fun _ _ => θ) L = θ • IsMvpolyPolyIdealEqZeroPred12 W L := by
  have one : ∀ _ : ℕ, ConvexMeasureNs1140 p 1 := fun _ => ConvexMeasureNs1140.const 1
  rw [← convex_measure_eq_of_zmod_lem_620 (D := D) hL, ← (sum_integral_mem_of_zmod_lem_6 one one θ hL).2.1]
  congr 1
  funext i μ
  simp

theorem convex_measure_eq_lem_4204 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i)) (hδ : ∀ i, ConvexMeasureNs1140 p (δ i))
    (prop_fld_1140 : ∀ i, ConvexMeasureNs1140 p (δ' i)) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    convexMeasureDef_818 D n (γ + δ) L ⊞₂ convexMeasureDef_818 D n (γ' + δ') L' =
      (convexMeasureDef_818 D n γ L ⊞₂ convexMeasureDef_818 D n γ' L') ⊞₂ (convexMeasureDef_818 D n δ L ⊞₂ convexMeasureDef_818 D n δ' L') ∧
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n γ L ⊞₂ convexMeasureDef_818 D n γ' L') (convexMeasureDef_818 D n δ L ⊞₂ convexMeasureDef_818 D n δ' L') =
      tensorLiouvilleDef_126 (convexMeasureDef_818 D n γ L) (convexMeasureDef_818 D n δ L) + tensorLiouvilleDef_126 (convexMeasureDef_818 D n γ' L') (convexMeasureDef_818 D n δ' L') := by
  obtain ⟨u, u', i⟩ := convex_measure_iff_lem_102.1 h
  have e := (sum_integral_mem_of_zmod_lem_6 (D := D) hγ hδ 1 u).1
  have := convex_measure_eq_lem_7626 i ((convex_measure_eq_lem_2480 hγ).coreArithmeticDef_824 L u) ((convex_measure_eq_lem_2480 hδ).coreArithmeticDef_824 L u)
    (e ▸ (convex_measure_eq_lem_2480 (γ := γ + δ) fun i => (hγ i).add (hδ i)).coreArithmeticDef_824 L u) ((convex_measure_eq_lem_2480 (D := D) hγ).eqv.polynomial_rings_exists_lem u)
    ((convex_measure_eq_lem_2480 (D := D) hδ).eqv.polynomial_rings_exists_lem u) ((convex_measure_eq_lem_2480 (D := D) hγ').eqv.polynomial_rings_exists_lem u') ((convex_measure_eq_lem_2480 (D := D) prop_fld_1140).eqv.polynomial_rings_exists_lem u')
  exact ⟨by rw [this.2.2, e, (sum_integral_mem_of_zmod_lem_6 hγ' prop_fld_1140 1 u').1], this.2.1⟩

def IsZmodEqPred32 (D : ConvexMeasureNs90 W) (γ : ℕ → ℝ → ℝ≥0) (e : towerBound → Fin n → ZMod p) : W.M.F := convexMeasureDef_818 D n γ ((IsZmodZmodLtPred10 p n).symm ∘ e)

theorem convex_measure_eq_lem_3398 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) : ConvexMeasureStruct116 (IsZmodEqPred32 (n := n) D γ) :=
  ⟨(convex_measure_eq_lem_2480 hγ).eqv.comp (convex_measure_eq_lem_4216 _), fun _ he => (convex_measure_eq_lem_2480 hγ).coreArithmeticDef_824 _ (he.comp (convex_measure_eq_lem_4216 _))⟩

theorem convex_measure_prop_lem_786 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (θ : ℝ≥0) :
    ConvexMeasureNs862 θ (IsZmodEqPred32 (n := n) D (γ ⊓ fun _ _ => θ)) (IsZmodEqPred32 D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, ConvexMeasureNs1140 p ((γ ⊓ fun _ _ => θ) i) := fun i => (hγ i).min measurable_const
  have hP : ∀ i, ConvexMeasureNs1140 p (((fun _ _ => θ) - γ : ℕ → ℝ → ℝ≥0) i) := fun i => (ConvexMeasureNs1140.const θ).core_arithmetic_prop_lem_12 (hγ i).1
  have top : ∀ e : towerBound → Fin n → ZMod p, MatrixLinearNs1134 e → convexMeasureDef_818 D n (fun _ _ => θ) ((IsZmodZmodLtPred10 p n).symm ∘ e) = θ • IsMvpolyPolyIdealEqZeroPred12 W e :=
    fun e he => by
      rw [convex_measure_eq_lem_1898 D θ (he.comp (convex_measure_eq_lem_4216 _)),
        convex_measure_eq_lem_5488 (convex_measure_exists_lem_434 e _) fun _ _ h => (IsZmodZmodLtPred10 p n).symm.injective h]
  refine ⟨convex_measure_eq_lem_3398 D hM, convex_measure_eq_lem_3398 D hP, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · rw [IsZmodEqPred32, IsZmodEqPred32, ← (sum_integral_mem_of_zmod_lem_6 hP hM 1 (he.comp (convex_measure_eq_lem_4216 _))).1, ← top e he]
    congr 1
    funext i μ
    simp [min_comm (γ i μ), tsub_add_min]
  · have := convex_measure_eq_of_zmod_lem_396 D (L := (IsZmodZmodLtPred10 p n).symm ∘ e) (L' := (IsZmodZmodLtPred10 p n).symm ∘ e') hM (fun _ => ConvexMeasureNs1140.const θ)
      (fun _ _ _ => inf_le_right)
      (he.comp (convex_measure_eq_lem_4216 ((IsZmodZmodLtPred10 p n).symm.prodCongr (IsZmodZmodLtPred10 p n).symm))) one_ne_zero 1
    rwa [top e' (convex_measure_prop_lem_866 he).2.1, show mvpoly_poly_coeff_ne_zero_lem 1 1 ((IsZmodZmodLtPred10 p n).symm ∘ e) ((IsZmodZmodLtPred10 p n).symm ∘ e') =
      (IsZmodZmodLtPred10 p n).symm ∘ fun ω => e ω + e' ω from funext fun ω => by simp [mvpoly_poly_coeff_ne_zero_lem]] at this
  · refine convex_measure_eq_lem_5068 fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [← D.tensor_liouville_prop_lem_2 (hM i) ((he.comp (convex_measure_eq_lem_4216 (IsZmodZmodLtPred10 p n).symm)).comp (zmod_eq_lem_1084 hi))
      (neg_ne_zero.2 one_ne_zero)]
    congr 1
    funext ω
    simp [zmod_eq_lem_1012 _ hi]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
