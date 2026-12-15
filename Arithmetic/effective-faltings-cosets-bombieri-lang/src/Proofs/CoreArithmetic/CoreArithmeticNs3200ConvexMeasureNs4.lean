module

public import Proofs.MatrixLinear.CoreArithmeticNs3200MatrixSumIff

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3200
open MatrixLinearNs110

structure ConvexMeasureNs4 (A : MatrixLinearNs110) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  S : A.M.Sub ι
  word : A.ConvexMeasureNs104 S
attribute [instance] ConvexMeasureNs4.fin

variable {A : MatrixLinearNs110} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

instance (A : MatrixLinearNs110) : Setoid (ConvexMeasureNs4 A) where
  r x y := ∃ e : x.ι ≃ y.ι, combinatoricsGraphDef_24 e x.S = y.S
  iseqv := {
    refl := fun x => ⟨.refl _, matrix_linear_eq_lem_1576 _⟩
    symm := fun ⟨e, h⟩ => ⟨e.symm, by rw [← h, matrix_linear_eq_lem_7504, e.self_trans_symm, matrix_linear_eq_lem_1576]⟩
    trans := fun ⟨e, h⟩ ⟨f, h'⟩ => ⟨e.trans f, by rw [← matrix_linear_eq_lem_7504, h, h']⟩ }

def MatrixLinearNs62 (A : MatrixLinearNs110) : Type 1 := Quotient (inferInstance : Setoid (ConvexMeasureNs4 A))

def IsSubmoduleIffPred (S : A.M.Sub ι) (h : A.ConvexMeasureNs104 S) : MatrixLinearNs62 A := Quotient.mk _ ⟨ι, S, h⟩

theorem core_arithmetic_eq_lem_344 {S : A.M.Sub ι} {S' : A.M.Sub κ} {h h'} : IsSubmoduleIffPred S h = IsSubmoduleIffPred S' h' ↔ ∃ e : ι ≃ κ, combinatoricsGraphDef_24 e S = S' :=
  Quotient.eq

theorem core_arithmetic_eq_lem_20480 (e : ι ≃ κ) {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) (h') : IsSubmoduleIffPred (combinatoricsGraphDef_24 e S) h' = IsSubmoduleIffPred S h :=
  (core_arithmetic_eq_lem_344.2 ⟨e, rfl⟩).symm

theorem core_arithmetic_eq_lem_25524 {S S' : A.M.Sub ι} (e : S = S') (h h') : IsSubmoduleIffPred S h = IsSubmoduleIffPred S' h' := by subst e; rfl

@[elab_as_elim]
theorem MatrixLinearNs62.propIndicator {P : MatrixLinearNs62 A → Prop} (h : ∀ (ι : Type) [Fintype ι] (S : A.M.Sub ι) (h : A.ConvexMeasureNs104 S), P (IsSubmoduleIffPred S h))
    (a : MatrixLinearNs62 A) : P a := Quotient.ind (fun x => h x.ι x.S x.word) a

theorem core_arithmetic_prop_lem_1580 ⦃x x' : ConvexMeasureNs4 A⦄ (h : x ≈ x') ⦃y y' : ConvexMeasureNs4 A⦄ (h' : y ≈ y') :
    (⟨_, matrix_linear_prop_lem_1388 x.S y.S, convex_measure_eq_lem_7706 x.word y.word⟩ : ConvexMeasureNs4 A) ≈ ⟨_, matrix_linear_prop_lem_1388 x'.S y'.S, convex_measure_eq_lem_7706 x'.word y'.word⟩ := by
  obtain ⟨e, h⟩ := h
  obtain ⟨f, h'⟩ := h'
  exact ⟨e.sumCongr f, by rw [matrix_linear_eq_lem_11850, h, h']⟩

instance : Add (MatrixLinearNs62 A) := ⟨Quotient.map₂ (fun x y => ⟨_, matrix_linear_prop_lem_1388 x.S y.S, convex_measure_eq_lem_7706 x.word y.word⟩) core_arithmetic_prop_lem_1580⟩
instance : Zero (MatrixLinearNs62 A) := ⟨IsSubmoduleIffPred (⊥ : A.M.Sub Empty) convex_measure_eq_lem_6724⟩

theorem core_arithmetic_eq_lem_15324 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.ConvexMeasureNs104 S) (h' : A.ConvexMeasureNs104 S') (h'') :
    IsSubmoduleIffPred (matrix_linear_prop_lem_1388 S S') h'' = IsSubmoduleIffPred S h + IsSubmoduleIffPred S' h' := rfl

theorem MatrixLinearNs62.core_arithmetic_eq_lem_280 (a b : MatrixLinearNs62 A) : a + b = b + a := by
  induction a using MatrixLinearNs62.propIndicator
  induction b using MatrixLinearNs62.propIndicator
  exact core_arithmetic_eq_lem_344.2 ⟨_, matrix_linear_eq_lem_2842 _ _⟩

theorem MatrixLinearNs62.core_arithmetic_eq_lem_96 (a b c : MatrixLinearNs62 A) : a + b + c = a + (b + c) := by
  induction a using MatrixLinearNs62.propIndicator
  induction b using MatrixLinearNs62.propIndicator
  induction c using MatrixLinearNs62.propIndicator
  exact core_arithmetic_eq_lem_344.2 ⟨_, matrix_linear_eq_lem_6830 _ _ _⟩

theorem core_arithmetic_eq_lem_3510 [IsEmpty ι] {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) (a : MatrixLinearNs62 A) : IsSubmoduleIffPred S h + a = a := by
  induction a using MatrixLinearNs62.propIndicator
  exact core_arithmetic_eq_lem_344.2 ⟨_, matrix_linear_eq_lem_12832 _ _⟩

instance : AddCommMonoid (MatrixLinearNs62 A) where
  add_assoc := MatrixLinearNs62.core_arithmetic_eq_lem_96
  add_comm := MatrixLinearNs62.core_arithmetic_eq_lem_280
  zero_add := core_arithmetic_eq_lem_3510 _
  add_zero a := (MatrixLinearNs62.core_arithmetic_eq_lem_280 a 0).trans (core_arithmetic_eq_lem_3510 _ a)
  nsmul := nsmulRec

theorem core_arithmetic_eq_zero_lem_534 [IsEmpty ι] {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) : IsSubmoduleIffPred S h = 0 :=
  (add_zero _).symm.trans (core_arithmetic_eq_lem_3510 h 0)

theorem core_arithmetic_prop_lem_1788 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) ⦃x y : ConvexMeasureNs4 A⦄ (h : x ≈ y) :
    (⟨_, (A.act.hom g).app _ x.S, convex_measure_mem_lem_258 g x.word⟩ : ConvexMeasureNs4 A) ≈ ⟨_, (A.act.hom g).app _ y.S, convex_measure_mem_lem_258 g y.word⟩ := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, ((A.act.hom g).core_arithmetic_eq_lem_4674 _ _).symm.trans (congrArg _ h)⟩

instance : SMul (SchemesCurvesNs400 CombinatoricsGraphNs16) (MatrixLinearNs62 A) :=
  ⟨fun g => Quotient.map (fun x => ⟨_, (A.act.hom g).app _ x.S, convex_measure_mem_lem_258 g x.word⟩) (core_arithmetic_prop_lem_1788 g)⟩

theorem core_arithmetic_eq_lem_19082 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {S : A.M.Sub ι} (h : A.ConvexMeasureNs104 S) :
    g • IsSubmoduleIffPred S h = IsSubmoduleIffPred ((A.act.hom g).app ι S) (convex_measure_mem_lem_258 g h) := rfl

instance : MulAction (SchemesCurvesNs400 CombinatoricsGraphNs16) (MatrixLinearNs62 A) where
  one_smul a := by
    induction a using MatrixLinearNs62.propIndicator
    exact core_arithmetic_eq_lem_25524 (A.act.one _ _) _ _
  mul_smul g h a := by
    induction a using MatrixLinearNs62.propIndicator
    exact core_arithmetic_eq_lem_25524 (A.act.mul g h _ _) _ _

theorem MatrixLinearNs62.core_arithmetic_eq_lem_148 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (a b : MatrixLinearNs62 A) : g • (a + b) = g • a + g • b := by
  induction a using MatrixLinearNs62.propIndicator
  induction b using MatrixLinearNs62.propIndicator
  exact core_arithmetic_eq_lem_25524 (matrix_linear_eq_lem_10418 _ _ _) _ _

end PlacedTensorLiouville.CoreArithmeticNs3200
