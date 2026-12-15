module

public import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2

public import Proofs.ConvexMeasure.WittSubspaceNs122ConvexMeasureEqPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878.CoreArithmeticNs488
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878.CoreArithmeticNs488 (convex_measure_eq_lem_4402)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878.CoreArithmeticNs488
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878 (ConvexMeasureNs862 convex_measure_eq_lem_5844 convex_measure_eq_lem_5068 convex_measure_eq_lem_1656 convex_measure_eq_zero_lem_176 convex_measure_exists_lem_434)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878 (convex_measure_eq_lem_7102 inj_eq_lem_156 convex_measure_prop_of_bij_lem_18)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (zmod_eq_lem_1084 bij_zmod_eq_lem_2 propIndicator)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878

open CoreArithmeticNs3666 CoreArithmeticNs176

section Prod

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def convexMeasureDef_624 (x : (towerBound → Γ) → W.M.F) (y : (towerBound → Δ) → W.M.F) (e : towerBound → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem convex_measure_prop_lem_866 {e : towerBound → Γ × Δ} (he : MatrixLinearNs1134 e) :
    MatrixLinearNs1134 (Prod.fst ∘ e) ∧ MatrixLinearNs1134 (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) :=
  convex_measure_iff_lem_102.1 he

variable [W.IsDense]

theorem convex_measure_prop_lem_1776 {x : (towerBound → Γ) → W.M.F} {y : (towerBound → Δ) → W.M.F} (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y)
    {e : towerBound → Γ} {e' : towerBound → Δ} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) : ConvexMeasureConeNs14 (x e ⊞₂ y e') :=
  let ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 he
  (convex_measure_eq_lem_350 ind (hx.coreArithmeticDef_824 e u) (hx.eqv.polynomial_rings_exists_lem u) (hy.eqv.polynomial_rings_exists_lem u')).2 (hy.coreArithmeticDef_824 e' u')

omit [W.IsDense] in
theorem convex_measure_prop_lem_528 {x : (towerBound → Γ) → W.M.F} {y : (towerBound → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {e : towerBound → Γ} {e' : towerBound → Δ} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) :
    ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 e e') (x e ⊞₂ y e') := fun g hg => by
  rw [convex_measure_eq_lem_3814, hx.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 he).1 g (congrArg (Prod.fst ∘ ·) hg),
    hy.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 he).2.1 g (congrArg (Prod.snd ∘ ·) hg)]

theorem convex_measure_prop_lem_104 {x : (towerBound → Γ) → W.M.F} {y : (towerBound → Δ) → W.M.F} (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) :
    ConvexMeasureStruct116 (convexMeasureDef_624 x y) :=
  ⟨fun g E hE => by
    rw [convexMeasureDef_624, convexMeasureDef_624, convex_measure_eq_lem_3814, hx.eqv g _ (convex_measure_prop_lem_866 hE).1, hy.eqv g _ (convex_measure_prop_lem_866 hE).2.1]; rfl,
    fun E hE => convex_measure_prop_lem_1776 hx hy hE⟩

omit [W.IsDense] in
theorem core_arithmetic_eq_lem_6528 {x : (towerBound → Γ) → W.M.F} (hx : ConvexMeasureStruct116 x) (c : ℝ≥0) : ConvexMeasureStruct116 fun e => c • x e :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.coreArithmeticDef_824 E hE).smul c⟩

variable [AddCommGroup Γ] [AddCommGroup Δ]

private theorem convex_measure_eq_lem_3482 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : towerBound → Γ}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + E' ω) E') :=
  convex_measure_prop_of_bij_lem_18 h (Equiv.bijective ⟨fun x : Γ × Γ => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2),
    fun x => by simp, fun x => by simp⟩)

theorem convex_measure_prop_lem_1134 {x x' : (towerBound → Γ) → W.M.F} {y y' : (towerBound → Δ) → W.M.F} (hx : ConvexMeasureStruct116 x)
    (hx' : ConvexMeasureStruct116 x') (hy : Eqv y) (hy' : Eqv y') (h : Le x x') (h' : Le y y') :
    Le (convexMeasureDef_624 x y) (convexMeasureDef_624 x' y') := by
  intro E E' hE
  have all : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (Prod.fst ∘ E) (Prod.fst ∘ E'))
      (mvpoly_poly_eq_lem_28 (Prod.snd ∘ E) (Prod.snd ∘ E'))) :=
    hE.comp (convex_measure_eq_lem_4216 (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 all
  have prod := fun {a : towerBound → Γ} {c : towerBound → Δ} (ha : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 a (Prod.fst ∘ E')))
      (hc : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 c (Prod.snd ∘ E'))) (fa : IsConvexMeasureEqPred184 a (mvpoly_poly_eq_lem_28 (Prod.fst ∘ E) (Prod.fst ∘ E')))
      (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : IsConvexMeasureEqPred184 c (mvpoly_poly_eq_lem_28 (Prod.snd ∘ E) (Prod.snd ∘ E'))) =>
    (convex_measure_eq_lem_7626 ind (hx.coreArithmeticDef_824 _ (convex_measure_iff_lem_102.1 ha).1) (hx'.coreArithmeticDef_824 _ (convex_measure_iff_lem_102.1 u).2.1)
      (convex_measure_prop_lem_1776 hx hx' ha) ((hx.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 ha).1).mono fa)
      ((hx'.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 u).2.1).mono (inj_eq_lem_156 _ _))
      ((hy.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 hc).1).mono linear_recurrence_eq_zero_of_submodule_matrix_lem_4)
      ((hy'.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 u').2.1).mono (inj_eq_lem_156 _ _))).2.2
  have l := prod (convex_measure_eq_lem_3482 u) (convex_measure_eq_lem_3482 u')
    (convex_measure_exists_lem_434 _ fun c : Γ × Γ => c.1 + c.2) (convex_measure_exists_lem_434 _ fun c : Δ × Δ => c.1 + c.2)
  have r := prod u u' (convex_measure_eq_lem_7102 _ _) (convex_measure_eq_lem_7102 _ _)
  simp only [convexMeasureDef_624] at l r ⊢
  exact l.trans ((congrArg₂ _ (h _ _ u) (h' _ _ u')).trans r.symm)

theorem ConvexMeasureNs862.convexMeasureDef_624 {θ : ℝ≥0} {M P : (towerBound → Γ) → W.M.F} {M' P' : (towerBound → Δ) → W.M.F}
    (h : ConvexMeasureNs862 θ M P) (h' : ConvexMeasureNs862 θ M' P') : ConvexMeasureNs862 θ (convexMeasureDef_624 M M') (convexMeasureDef_624 P P') := by
  have abelianHeightsDef_16 : ∀ e : towerBound → Γ × Δ, MatrixLinearNs1134 e →
      ConvexMeasureNs878.convexMeasureDef_624 (fun e => θ • IsMvpolyPolyIdealEqZeroPred12 W e) (fun e => θ • IsMvpolyPolyIdealEqZeroPred12 W e) e = θ • IsMvpolyPolyIdealEqZeroPred12 W e :=
    fun e he => by
    rw [ConvexMeasureNs878.convexMeasureDef_624, ← convex_measure_eq_lem_5054, ← (convex_measure_eq_zero_lem_1022 (convex_measure_prop_lem_866 he).2.2).1]; rfl
  refine ⟨convex_measure_prop_lem_104 h.zmod_le_lem_104 h'.zmod_le_lem_104, convex_measure_prop_lem_104 h.IsPrimeCardLePred h'.IsPrimeCardLePred, fun e he => ?_, fun E E' hE => ?_,
    fun e he => ?_⟩
  · obtain ⟨u, u', ind⟩ := convex_measure_prop_lem_866 he
    rw [← abelianHeightsDef_16 e he, ConvexMeasureNs878.convexMeasureDef_624, ConvexMeasureNs878.convexMeasureDef_624, ConvexMeasureNs878.convexMeasureDef_624, (convex_measure_eq_lem_7626 ind (h.IsPrimeCardLePred.coreArithmeticDef_824 _ u)
      (h.zmod_le_lem_104.coreArithmeticDef_824 _ u) (h.sum _ u ▸ (convex_measure_eq_lem_3042 u.1).smul θ) (h.IsPrimeCardLePred.eqv.polynomial_rings_exists_lem u) (h.zmod_le_lem_104.eqv.polynomial_rings_exists_lem u)
      (h'.IsPrimeCardLePred.eqv.polynomial_rings_exists_lem u') (h'.zmod_le_lem_104.eqv.polynomial_rings_exists_lem u')).2.2, h.sum _ u, h'.sum _ u']
  · have u' := (convex_measure_iff_lem_102.1 hE).2.1
    show _ ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E' = _ ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 W E'
    rw [← abelianHeightsDef_16 _ u', convex_measure_prop_lem_1134 h.zmod_le_lem_104 (core_arithmetic_eq_lem_6528 convex_measure_eq_lem_1964 θ) h'.zmod_le_lem_104.eqv (core_arithmetic_eq_lem_6528 convex_measure_eq_lem_1964 θ).eqv h.le h'.le
      E E' hE, abelianHeightsDef_16 _ u']
  · simp only [ConvexMeasureNs878.convexMeasureDef_624]; rw [← h.neg _ (convex_measure_prop_lem_866 he).1, ← h'.neg _ (convex_measure_prop_lem_866 he).2.1]; rfl

end Prod

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n : ℕ}

def IsZmodZmodLtPred10 (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (bij_zmod_eq_lem_2 n)

def mvpoly_poly_coeff_ne_zero_lem (c c' : ZMod p) (L L' : towerBound → ZMod (p ^ n)) : towerBound → ZMod (p ^ n) := fun ω =>
  (IsZmodZmodLtPred10 p n).symm (c • IsZmodZmodLtPred10 p n (L ω) + c' • IsZmodZmodLtPred10 p n (L' ω))

theorem zmod_eq_lem_1012 (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) :
    zmodZmodDef_58 p i ((IsZmodZmodLtPred10 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((IsZmodZmodLtPred10 p n).apply_symm_apply v) ⟨i, hi⟩

theorem convex_measure_eq_of_zmod_lem_366 (c c' : ZMod p) (L L' : towerBound → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    zmodZmodDef_58 p i ∘ mvpoly_poly_coeff_ne_zero_lem c c' L L' = fun ω => c * zmodZmodDef_58 p i (L ω) + c' * zmodZmodDef_58 p i (L' ω) := funext fun ω => by
  simp only [Function.comp_apply, mvpoly_poly_coeff_ne_zero_lem, zmod_eq_lem_1012 _ hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl

theorem convex_measure_prop_of_zmod_lem_168 {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : towerBound → ZMod (p ^ n)}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_coeff_ne_zero_lem c c' L L') L') := by
  refine convex_measure_prop_of_bij_lem_18 (f := fun x => ((IsZmodZmodLtPred10 p n).symm (c • IsZmodZmodLtPred10 p n x.1 + c' • IsZmodZmodLtPred10 p n x.2), x.2))
    h (Finite.injective_iff_bijective.1 ?_)
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  obtain ⟨e, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
  exact Prod.ext ((IsZmodZmodLtPred10 p n).injective (smul_right_injective _ hc
    (add_right_cancel ((IsZmodZmodLtPred10 p n).symm.injective e)))) rfl

theorem core_arithmetic_eq_lem_4472 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : towerBound → Γ} {e' : towerBound → Δ}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e' e) :=
  let ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 h
  convex_measure_iff_lem_102.2 ⟨u', u, ind.symm⟩

theorem combinatorics_graph_subset_lem_4 {L L' : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) {i : ℕ} (hi : i < n) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p i ∘ L) (zmodZmodDef_58 p i ∘ L')) :=
  let ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 h
  convex_measure_iff_lem_102.2 ⟨u.comp (zmod_eq_lem_1084 hi), u'.comp (zmod_eq_lem_1084 hi),
    ind.mono (convex_measure_exists_lem_434 _ _) (convex_measure_exists_lem_434 _ _)⟩

theorem convex_measure_eq_lem_430 {Γ : Type} [Fintype Γ] {e e' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e')) :
    MatrixLinearNs1134 fun ω (α : Fin 2) => ![e, e'] α ω := by
  have e₀ : (fun ω (α : Fin 2) => ![e, e'] α ω) = (piFinTwoEquiv fun _ => Γ).symm ∘ mvpoly_poly_eq_lem_28 e e' :=
    funext fun ω => funext fun α => by fin_cases α <;> rfl
  exact e₀ ▸ convex_measure_prop_of_bij_lem_18 h (Equiv.bijective _)

variable [W.IsDense] (D : ConvexMeasureNs90 W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0}
  {L L' : towerBound → ZMod (p ^ n)}

private theorem convex_measure_lt_of_zmod_lem_2 (D : ConvexMeasureNs90 W) {L L' : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    ∃ K : Set W.M.F, CoreArithmeticNs488 K ∧ (∀ γ, ConvexMeasureNs1140 p γ → ∀ i < n,
      D.zmod_eq_of_measurable_lem_2 γ (zmodZmodDef_58 p i ∘ L) ∈ K ∧ D.zmod_eq_of_measurable_lem_2 γ (zmodZmodDef_58 p i ∘ L') ∈ K) ∧ ∀ x ∈ K, ConvexMeasureConeNs14 x := by
  obtain ⟨K, flat, mem, coreArithmeticDef_824, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω =>
    Sum.elim (fun i : Fin n => zmodZmodDef_58 p i (L ω)) (fun i : Fin n => zmodZmodDef_58 p i (L' ω)) α) (convex_measure_prop_of_bij_lem_18 h
      (((IsZmodZmodLtPred10 p n).prodCongr (IsZmodZmodLtPred10 p n)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).bijective)
  exact ⟨K, flat, fun γ hγ i hi => ⟨mem γ (.inl ⟨i, hi⟩) hγ, mem γ (.inr ⟨i, hi⟩) hγ⟩,
    fun x hx => (coreArithmeticDef_824 x hx).1⟩

theorem convex_measure_eq_of_zmod_lem_608 {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e e'))
    {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) :
    D.zmod_eq_of_measurable_lem_2 γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.zmod_eq_of_measurable_lem_2 γ' e' = D.zmod_eq_of_measurable_lem_2 γ e ⊞₂ D.zmod_eq_of_measurable_lem_2 γ' e' := by
  obtain ⟨u, u', -⟩ := convex_measure_iff_lem_102.1 he
  rcases eq_or_ne c' 0 with rfl | hc'
  · simpa only [zero_mul, add_zero] using congrArg (· ⊞₂ D.zmod_eq_of_measurable_lem_2 γ' e') (D.tensor_liouville_prop_lem_2 hγ u hc)
  have := D.le hγ hγ' h _ _ (convex_measure_prop_of_bij_lem_18 (f := fun x : ZMod p × ZMod p => (c * x.1, c' * x.2)) he
    (Finite.injective_iff_bijective.1 fun a b e => Prod.ext (mul_left_cancel₀ hc
      (congrArg Prod.fst e)) (mul_left_cancel₀ hc' (congrArg Prod.snd e))))
  rwa [D.tensor_liouville_prop_lem_2 hγ' u' hc', D.tensor_liouville_prop_lem_2 hγ u hc] at this

theorem convex_measure_eq_lem_3566 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i))
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) : convexMeasureDef_818 D n γ L ⊞₂ convexMeasureDef_818 D n γ' L' = core_arithmetic_prop_lem_1546 (Finset.range n)
      fun i => D.zmod_eq_of_measurable_lem_2 (γ i) (zmodZmodDef_58 p i ∘ L) ⊞₂ D.zmod_eq_of_measurable_lem_2 (γ' i) (zmodZmodDef_58 p i ∘ L') := by
  obtain ⟨K, flat, mem, -⟩ := convex_measure_lt_of_zmod_lem_2 D h
  exact convex_measure_eq_lem_5844 flat (fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1)
    fun i hi => (mem _ (hγ' i) i (Finset.mem_range.1 hi)).2

theorem convex_measure_eq_of_zmod_lem_396 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) {c : ZMod p}
    (hc : c ≠ 0) (c' : ZMod p) :
    convexMeasureDef_818 D n γ (mvpoly_poly_coeff_ne_zero_lem c c' L L') ⊞₂ convexMeasureDef_818 D n γ' L' = convexMeasureDef_818 D n γ L ⊞₂ convexMeasureDef_818 D n γ' L' := by
  rw [convex_measure_eq_lem_3566 D hγ hγ' (convex_measure_prop_of_zmod_lem_168 hc c' h), convex_measure_eq_lem_3566 D hγ hγ' h]
  refine convex_measure_eq_lem_5068 fun i hi => ?_
  rw [convex_measure_eq_of_zmod_lem_366 c c' L L' (Finset.mem_range.1 hi)]
  exact convex_measure_eq_of_zmod_lem_608 D (hγ i) (hγ' i) (hle i) (combinatorics_graph_subset_lem_4 h (Finset.mem_range.1 hi)) hc c'

theorem convex_measure_eq_lem_604 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : MatrixLinearNs1134 L) :
    convexMeasureDef_818 D n γ L = convexMeasureDef_818 D n γ' L :=
  convex_measure_eq_lem_5068 fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (zmod_eq_lem_1084 (Finset.mem_range.1 hi)))
    (by filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from D.log_eq_zero_lem_28.2.1] with μ hμ
        exact h i (Finset.mem_range.1 hi) μ hμ)

theorem convex_measure_eq_lem_2018 {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : MatrixLinearNs1134 L) :
    convexMeasureDef_818 D n (fun i => if i = m then a else 0) L = D.zmod_eq_of_measurable_lem_2 a (zmodZmodDef_58 p m ∘ L) := by
  unfold convexMeasureDef_818
  rw [convex_measure_eq_lem_1656 (Finset.mem_range.2 hm) fun i hi coeff_ne_zero_of_val_lem => ?_]
  · exact congrArg (D.zmod_eq_of_measurable_lem_2 · _) (by simp)
  · simpa only [coeff_ne_zero_of_val_lem, ↓reduceIte] using D.mvpoly_poly_eq_lem_20 (hL.comp (zmod_eq_lem_1084 (Finset.mem_range.1 hi)))

theorem convex_measure_eq_zero_lem_284 (hL : MatrixLinearNs1134 L) : convexMeasureDef_818 D n 0 L = 0 :=
  convex_measure_eq_zero_lem_176 fun i hi => D.mvpoly_poly_eq_lem_20 (hL.comp (zmod_eq_lem_1084 (Finset.mem_range.1 hi)))

theorem convex_measure_eq_lem_1898 (θ : ℝ≥0) (hL : MatrixLinearNs1134 L) : convexMeasureDef_818 D n (fun _ _ => θ) L = θ • IsMvpolyPolyIdealEqZeroPred12 W L := by
  have e : (fun (_ : ℕ) (_ : ℝ) => θ) = θ • fun _ => (1 : ℝ → ℝ≥0) := by funext _ _; simp
  rw [e, (sum_integral_mem_of_zmod_lem_6 (D := D) (γ := fun _ => (1 : ℝ → ℝ≥0)) (γ' := fun _ => (1 : ℝ → ℝ≥0))
    (fun _ => .const 1) (fun _ => .const 1) θ hL).2.1, convex_measure_eq_of_zmod_lem_620 hL]

theorem convex_measure_eq_lem_4204 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hγ' : ∀ i, ConvexMeasureNs1140 p (γ' i)) (hδ : ∀ i, ConvexMeasureNs1140 p (δ i))
    (prop_fld_1140 : ∀ i, ConvexMeasureNs1140 p (δ' i)) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    convexMeasureDef_818 D n (γ + δ) L ⊞₂ convexMeasureDef_818 D n (γ' + δ') L' =
      (convexMeasureDef_818 D n γ L ⊞₂ convexMeasureDef_818 D n γ' L') ⊞₂ (convexMeasureDef_818 D n δ L ⊞₂ convexMeasureDef_818 D n δ' L') ∧
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n γ L ⊞₂ convexMeasureDef_818 D n γ' L') (convexMeasureDef_818 D n δ L ⊞₂ convexMeasureDef_818 D n δ' L') =
      tensorLiouvilleDef_126 (convexMeasureDef_818 D n γ L) (convexMeasureDef_818 D n δ L) + tensorLiouvilleDef_126 (convexMeasureDef_818 D n γ' L') (convexMeasureDef_818 D n δ' L') := by
  obtain ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 h
  obtain ⟨K, flat, mem, -⟩ := convex_measure_lt_of_zmod_lem_2 D h
  have cone : ConvexMeasureConeNs22 K := ⟨flat.zero, flat.smul, flat.box⟩
  have h_step_hyp_33088 : ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, ConvexMeasureNs1140 p (γ i)) → convexMeasureDef_818 D n γ L ∈ K ∧ convexMeasureDef_818 D n γ L' ∈ K :=
    fun γ hγ => ⟨cone.core_arithmetic_prop_lem_1546 fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1,
      cone.core_arithmetic_prop_lem_1546 fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).2⟩
  have ha := (h_step_hyp_33088 γ hγ).1
  have hb := (h_step_hyp_33088 δ hδ).1
  have hc := (h_step_hyp_33088 γ' hγ').2
  have hd := (h_step_hyp_33088 δ' prop_fld_1140).2
  rw [(sum_integral_mem_of_zmod_lem_6 hγ hδ 1 u).1, (sum_integral_mem_of_zmod_lem_6 hγ' prop_fld_1140 1 u').1]
  refine ⟨CoreArithmeticNs488.convex_measure_eq_lem_4402 flat ha hb hc hd, ?_⟩
  rw [flat.add _ hb _ hd _ (flat.box _ ha _ hc), convex_measure_eq_lem_500 _ (convexMeasureDef_818 D n δ L),
    convex_measure_eq_lem_500 _ (convexMeasureDef_818 D n δ' L'), flat.add _ ha _ hc _ hb, flat.add _ ha _ hc _ hd,
    convex_measure_eq_zero_lem_192 ind ((convex_measure_eq_lem_2480 hδ).coreArithmeticDef_824 _ u) ((convex_measure_eq_lem_2480 hδ).eqv.polynomial_rings_exists_lem u) ((convex_measure_eq_lem_2480 hγ').eqv.polynomial_rings_exists_lem u'),
    convex_measure_eq_zero_lem_192 ind.symm ((convex_measure_eq_lem_2480 prop_fld_1140).coreArithmeticDef_824 _ u') ((convex_measure_eq_lem_2480 prop_fld_1140).eqv.polynomial_rings_exists_lem u')
      ((convex_measure_eq_lem_2480 hγ).eqv.polynomial_rings_exists_lem u), convex_measure_eq_lem_500 (convexMeasureDef_818 D n δ L), convex_measure_eq_lem_500 (convexMeasureDef_818 D n δ' L')]
  ring

def IsZmodEqPred32 (D : ConvexMeasureNs90 W) (γ : ℕ → ℝ → ℝ≥0) (e : towerBound → Fin n → ZMod p) : W.M.F :=
  convexMeasureDef_818 D n γ ((IsZmodZmodLtPred10 p n).symm ∘ e)

theorem convex_measure_eq_lem_3398 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) : ConvexMeasureStruct116 (IsZmodEqPred32 (n := n) D γ) :=
  ⟨(convex_measure_eq_lem_2480 (D := D) hγ).eqv.comp (convex_measure_eq_lem_4216 (IsZmodZmodLtPred10 p n).symm),
    fun E hE => (convex_measure_eq_lem_2480 (D := D) hγ).coreArithmeticDef_824 _ (hE.comp (convex_measure_eq_lem_4216 (IsZmodZmodLtPred10 p n).symm))⟩

theorem convex_measure_prop_lem_786 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (θ : ℝ≥0) :
    ConvexMeasureNs862 θ (IsZmodEqPred32 (n := n) D (γ ⊓ fun _ _ => θ)) (IsZmodEqPred32 D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, ConvexMeasureNs1140 p ((γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) i) := fun i =>
    (hγ i).min measurable_const
  have hP : ∀ i, ConvexMeasureNs1140 p (((fun (_ : ℕ) (_ : ℝ) => θ) - γ) i) := fun i =>
    (ConvexMeasureNs1140.const θ).core_arithmetic_prop_lem_12 (hγ i).1
  have abelianHeightsDef_16 : ∀ e : towerBound → Fin n → ZMod p, IsMvpolyPolyIdealEqZeroPred12 W e = IsMvpolyPolyIdealEqZeroPred12 W ((IsZmodZmodLtPred10 p n).symm ∘ e) := fun e =>
    convex_measure_eq_lem_5488 (fun a b h => (IsZmodZmodLtPred10 p n).symm.injective h) (convex_measure_exists_lem_434 _ _)
  have val_exists_lem_42 : ∀ {e : towerBound → Fin n → ZMod p}, MatrixLinearNs1134 e → MatrixLinearNs1134 ((IsZmodZmodLtPred10 p n).symm ∘ e) := fun he =>
    convex_measure_prop_of_bij_lem_18 he (IsZmodZmodLtPred10 p n).symm.bijective
  refine ⟨convex_measure_eq_lem_3398 D hM, convex_measure_eq_lem_3398 D hP, fun e he => ?_, fun E E' hE => ?_, fun e he => ?_⟩
  · rw [IsZmodEqPred32, IsZmodEqPred32, ← (sum_integral_mem_of_zmod_lem_6 hP hM 1 (val_exists_lem_42 he)).1, abelianHeightsDef_16, show ((fun (_ : ℕ) (_ : ℝ) => θ) - γ) +
      (γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) = fun (_ : ℕ) (_ : ℝ) => θ from
      funext fun i => funext fun μ => by simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply,
        min_comm, tsub_add_min], convex_measure_eq_lem_1898 D θ (val_exists_lem_42 he)]
  · have hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 ((IsZmodZmodLtPred10 p n).symm ∘ E) ((IsZmodZmodLtPred10 p n).symm ∘ E')) :=
      hE.comp (convex_measure_eq_lem_4216 ((IsZmodZmodLtPred10 p n).symm.prodCongr (IsZmodZmodLtPred10 p n).symm))
    simp only [IsZmodEqPred32]
    rw [show (IsZmodZmodLtPred10 p n).symm ∘ (fun ω => E ω + E' ω) =
        mvpoly_poly_coeff_ne_zero_lem 1 1 ((IsZmodZmodLtPred10 p n).symm ∘ E) ((IsZmodZmodLtPred10 p n).symm ∘ E') from funext fun ω => by simp [mvpoly_poly_coeff_ne_zero_lem],
      abelianHeightsDef_16, ← convex_measure_eq_lem_1898 D θ (convex_measure_iff_lem_102.1 hL).2.1]
    exact convex_measure_eq_of_zmod_lem_396 D hM (fun _ => ConvexMeasureNs1140.const θ) (fun i μ _ => inf_le_right) hL one_ne_zero 1
  · refine convex_measure_eq_lem_5068 fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [show zmodZmodDef_58 p i ∘ (IsZmodZmodLtPred10 p n).symm ∘ (fun ω => -e ω) =
      fun ω => (-1 : ZMod p) * (zmodZmodDef_58 p i ∘ (IsZmodZmodLtPred10 p n).symm ∘ e) ω from funext fun ω => by
        simp [zmod_eq_lem_1012 _ hi]]
    exact D.tensor_liouville_prop_lem_2 (hM i) ((val_exists_lem_42 he).comp (zmod_eq_lem_1084 hi)) (neg_ne_zero.2 one_ne_zero)

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
