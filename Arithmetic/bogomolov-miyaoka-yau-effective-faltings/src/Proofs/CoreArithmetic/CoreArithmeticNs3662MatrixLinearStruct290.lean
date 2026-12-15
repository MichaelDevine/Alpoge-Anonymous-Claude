import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open Module
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

structure MatrixLinearStruct290 {K : Type} [Field K] [Algebra L K] (T : K) (pt : Option L → Place L K) : Prop where
  bij : Function.Bijective pt
  inf : ∀ c, (pt none).nat_deg_exists_lem (T - algebraMap L K c) = -1
  fin : ∀ l c, (pt (some l)).nat_deg_exists_lem (T - algebraMap L K c) = if l = c then 1 else 0
  genus : genus L K = 0

variable (L Ω F) in
structure CutOutInWeight where
  K : Type
  [field : Field K]
  [alg : Algebra L K]
  [polynomial_rings_mem_of_has_deriv_deriv_lem : MatrixLinearNs232 L K]
  X : Frame L K
  pt : Option L → Place L K
  line : MatrixLinearStruct290 X.x pt
  m : Valuation F ℝ≥0
  red : F → K
  z : F
  τ : Place Ω F → Option L

attribute [instance] CutOutInWeight.field CutOutInWeight.alg CutOutInWeight.polynomial_rings_mem_of_has_deriv_deriv_lem

abbrev CutOutInWeight.coreArithmeticDef_86 (C : CutOutInWeight L Ω F) : MatrixLinearNs2202 L where
  ι := Unit
  K _ := C.K
  X _ := C.X
  matrix_linear_eq_lem_3368 := id
  pos := ⟨()⟩
  prop_fld_1118 _ := rfl
  fin := by simp
  other _ h := (h rfl).elim

abbrev CutOutInWeight.artin_galois_prop_lem_12 (C : CutOutInWeight L Ω F) : CoreArithmeticNs3360 F C.coreArithmeticDef_86 := ⟨fun _ => C.m, fun _ => C.red, fun _ => C.z⟩

structure ConvexMeasureNs98 (b : Valuation Ω ℝ≥0) {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (β : S.CoreArithmeticNs3758) (c : Ω) (C : CutOutInWeight L Ω F) : Prop where
  sum_mem_of_ideal_lem_10 : M.CoreArithmeticNs2922 b β c
  mid : M.IsCoreArithmeticLePred340 b β c C.m
  verts : CoreArithmeticNs1792 b C.artin_galois_prop_lem_12
  coord : C.z = M.par β / algebraMap Ω F c
  out : ∀ x, M.Over x β → (C.τ x = none ↔ b c < b (x.val (M.par β)))
  dir : ∀ x, M.Over x β → ∀ l, C.τ x = some l ↔ b (x.val (M.par β) / c - algebraMap L Ω l) < 1

namespace MatrixLinearNs2202
variable (S : MatrixLinearNs2202 L)

def IsAbsMemPred20 (E : Finset S.CoreArithmeticNs3758) : Prop := ∀ β ∈ E, β ∈ S.convexMeasureDef_14 ∧ S.matrix_linear_eq_lem_3368 β ∉ E

def IsAbsPropPred22 {E : Finset S.CoreArithmeticNs3758} (C : E → CutOutInWeight L Ω F) : S.ι ⊕ E → Type
  | .inl i => S.K i
  | .inr e => (C e).K

instance h_step_hyp_9366 {E : Finset S.CoreArithmeticNs3758} (C : E → CutOutInWeight L Ω F) : ∀ i, Field (S.IsAbsPropPred22 C i)
  | .inl i => S.field i
  | .inr e => (C e).field

instance h_step_hyp_16560 {E : Finset S.CoreArithmeticNs3758} (C : E → CutOutInWeight L Ω F) : ∀ i, Algebra L (S.IsAbsPropPred22 C i)
  | .inl i => S.alg i
  | .inr e => (C e).alg

instance h_step_hyp_48010 {E : Finset S.CoreArithmeticNs3758} (C : E → CutOutInWeight L Ω F) : ∀ i, MatrixLinearNs232 L (S.IsAbsPropPred22 C i)
  | .inl i => S.polynomial_rings_mem_of_has_deriv_deriv_lem i
  | .inr e => (C e).polynomial_rings_mem_of_has_deriv_deriv_lem

def core_arithmetic_eq_lem_15082 {E : Finset S.CoreArithmeticNs3758} (C : E → CutOutInWeight L Ω F) (β : S.CoreArithmeticNs3758) : Σ i, Place L (S.IsAbsPropPred22 C i) := ⟨.inl β.1, β.2⟩

def coreArithmeticDef_18 {E : Finset S.CoreArithmeticNs3758} (C : E → CutOutInWeight L Ω F) (e : E) (l : Option L) : Σ i, Place L (S.IsAbsPropPred22 C i) :=
  ⟨.inr e, (C e).pt l⟩

structure CoreArithmeticNs1380 {E : Finset S.CoreArithmeticNs3758} (C : E → CutOutInWeight L Ω F) where
  matrix_linear_eq_lem_3368 : (Σ i, Place L (S.IsAbsPropPred22 C i)) → Σ i, Place L (S.IsAbsPropPred22 C i)
  prop_fld_1118 : ∀ β, matrix_linear_eq_lem_3368 (matrix_linear_eq_lem_3368 β) = β
  fin : {β | matrix_linear_eq_lem_3368 β ≠ β}.Finite
  other : ∀ β, matrix_linear_eq_lem_3368 β ≠ β → (matrix_linear_eq_lem_3368 β).1 ≠ β.1
  keep : ∀ β, β ∉ E → S.matrix_linear_eq_lem_3368 β ∉ E → matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β) = S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 β)
  head : ∀ e : E, matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C e.1) = S.coreArithmeticDef_18 C e none
  tail : ∀ e : E, matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 e.1)) = S.coreArithmeticDef_18 C e (some 0)
  free : ∀ e l, l ≠ 0 → matrix_linear_eq_lem_3368 (S.coreArithmeticDef_18 C e (some l)) = S.coreArithmeticDef_18 C e (some l)

def CoreArithmeticNs1380.coreArithmeticDef_86 {S : MatrixLinearNs2202 L} {E : Finset S.CoreArithmeticNs3758} {C : E → CutOutInWeight L Ω F} (I : S.CoreArithmeticNs1380 C) : MatrixLinearNs2202 L where
  ι := S.ι ⊕ E
  K := S.IsAbsPropPred22 C
  X | .inl i => S.X i
    | .inr e => (C e).X
  matrix_linear_eq_lem_3368 := I.matrix_linear_eq_lem_3368
  pos := S.pos.map .inl
  prop_fld_1118 := I.prop_fld_1118
  fin := I.fin
  other := I.other

def CoreArithmeticNs1380.artin_galois_prop_lem_12 {S : MatrixLinearNs2202 L} {E : Finset S.CoreArithmeticNs3758} {C : E → CutOutInWeight L Ω F} (I : S.CoreArithmeticNs1380 C) (V : CoreArithmeticNs3360 F S) : CoreArithmeticNs3360 F I.coreArithmeticDef_86 where
  v := Sum.elim V.v fun e => (C e).m
  red | .inl i => V.red i
      | .inr e => (C e).red
  z := Sum.elim V.z fun e => (C e).z

def next (T : Set S.ι) (β : S.CoreArithmeticNs3758) : S.CoreArithmeticNs3758 := if (S.matrix_linear_eq_lem_3368 β).1 ∈ T then S.log_eventually_lem_8 β else S.matrix_linear_eq_lem_3368 β

structure CoreArithmeticStruct336 (T : Set S.ι) : Prop where
  small : ∀ i ∈ T, genus L (S.K i) = 0 ∧ (S.val i = 1 ∨ S.val i = 2)
  IsMatrixLePred24 : S.CoreArithmeticNs1634 T
  coreArithmeticDef_324 : ∀ β ∈ S.convexMeasureDef_14, (S.matrix_linear_eq_lem_3368 β).1 ∈ T → S.log_eventually_lem_8 β ≠ β → (S.log_eventually_lem_8 β).1 ≠ β.1

def coreArithmeticDef_1080 (T : Set S.ι) (β : Σ i : {i // i ∉ T}, Place L (S.K i.1)) : S.CoreArithmeticNs3758 := ⟨β.1.1, β.2⟩

structure CoreArithmeticNs2686 (T : Set S.ι) where
  matrix_linear_eq_lem_3368 : (Σ i : {i // i ∉ T}, Place L (S.K i.1)) → Σ i : {i // i ∉ T}, Place L (S.K i.1)
  pos : Nonempty {i // i ∉ T}
  prop_fld_1118 : ∀ β, matrix_linear_eq_lem_3368 (matrix_linear_eq_lem_3368 β) = β
  fin : {β | matrix_linear_eq_lem_3368 β ≠ β}.Finite
  other : ∀ β, matrix_linear_eq_lem_3368 β ≠ β → (matrix_linear_eq_lem_3368 β).1 ≠ β.1
  spec : ∀ β, S.coreArithmeticDef_1080 T (matrix_linear_eq_lem_3368 β) = S.next T (S.coreArithmeticDef_1080 T β)

def CoreArithmeticNs2686.coreArithmeticDef_86 {S : MatrixLinearNs2202 L} {T : Set S.ι} (D : S.CoreArithmeticNs2686 T) : MatrixLinearNs2202 L where
  ι := {i // i ∉ T}
  K i := S.K i.1
  X i := S.X i.1
  matrix_linear_eq_lem_3368 := D.matrix_linear_eq_lem_3368
  pos := D.pos
  prop_fld_1118 := D.prop_fld_1118
  fin := D.fin
  other := D.other

def IsCoreArithmeticEqZeroPred4 : Prop := ∀ i, 0 ≤ S.d i ∧ (S.d i = 0 → genus L (S.K i) = 0)

end MatrixLinearNs2202

namespace ComplexAnalyticNs64
variable {S S' : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S)

def CoreArithmeticNs212 (i : S.ι) (x : Place Ω F) : Prop := ∃ γ : S.CoreArithmeticNs3758, γ.1 = i ∧ M.Over x γ

def IsCoreArithmeticExistsPred338 (b : Valuation Ω ℝ≥0) (β : S.CoreArithmeticNs3758) (m : Valuation F ℝ≥0) : Prop :=
  ∃ c, c ≠ 0 ∧ 2 * matrixLinearDef_900 (b c) = M.mvpolyPolySuppDef β ∧ M.IsCoreArithmeticLePred340 b β c m

def MatrixLinearNs92 (j : CoreArithmeticValuesNs2 Ω F F) : Prop := ∀ i, ∃ i', ∀ f, M.v i' (j.σ f) = M.v i f

def WittSubspaceWeightsNs : Prop := ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.matrix_linear_eq_lem_3368 β).1 (c' • a) = 1 →
  ∑ᶠ (x) (_ : M.Over x β), x.nat_deg_exists_lem a = β.2.nat_deg_exists_lem (M.red β.1 (c • a)) +
    if β ∈ S.convexMeasureDef_14 then (S.matrix_linear_eq_lem_3368 β).2.nat_deg_exists_lem (M.red (S.matrix_linear_eq_lem_3368 β).1 (c' • a)) else 0

def ConvexMeasureNs1122 (b : Valuation Ω ℝ≥0) : Prop := ∀ β, M.par β ∈ M.CoreArithmeticNs16 β ∧ β.2.nat_deg_exists_lem (M.red β.1 (M.par β)) = 1 ∧
  (β ∈ S.convexMeasureDef_14 → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c)

def CoreArithmeticNs2600 (b : Valuation Ω ℝ≥0) : Prop :=
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.CoreArithmeticNs16 β, w a ≤ 1

def ComplexAnalyticAnalysisNs (M' : ComplexAnalyticNs64 Ω F S') (e : S.CoreArithmeticNs3758 ≃ S'.CoreArithmeticNs3758) : Prop := ∀ β, M'.v (e β).1 = M.v β.1 ∧ ∀ f, M.v β.1 f ≤ 1 →
  (e β).2.nat_deg_exists_lem (M'.red (e β).1 f) = β.2.nat_deg_exists_lem (M.red β.1 f) ∧ (e β).2.val (M'.red (e β).1 f) = β.2.val (M.red β.1 f)

def CoreArithmeticNs2844 (β : S.CoreArithmeticNs3758) (p : F) : Prop :=
  (∀ x, M.CoreArithmeticNs212 (S.matrix_linear_eq_lem_3368 β).1 x → x.suppSumProdDef 0 p) ∧ M.v β.1 p = 1 ∧ β.2.nat_deg_exists_lem (M.red β.1 p) = 1

structure CoreArithmeticNs40 (M' : ComplexAnalyticNs64 Ω F S') where
  ι : S.ι ↪ S'.ι
  up : S.CoreArithmeticNs3758 ↪ S'.CoreArithmeticNs3758
  fst : ∀ β, (up β).1 = ι β.1
  combinatorics_graph_eq_lem_462 : ∀ (β' : S'.CoreArithmeticNs3758) i, β'.1 = ι i → ∃ β, up β = β'
  genus : ∀ i, genus L (S'.K (ι i)) = genus L (S.K i)
  v : ∀ i, M'.v (ι i) = M.v i
  ord : ∀ β a, (up β).2.nat_deg_exists_lem (M'.red (up β).1 a) = β.2.nat_deg_exists_lem (M.red β.1 a)

def derivDef_8 {T : Set S.ι} (D : S.CoreArithmeticNs2686 T) (sp : Place Ω F → D.coreArithmeticDef_86.CoreArithmeticNs3758) (p : S.CoreArithmeticNs3758 → F) : ComplexAnalyticNs64 Ω F D.coreArithmeticDef_86 where
  v i := M.v i.1
  red i := M.red i.1
  z i := M.z i.1
  sp := sp
  par β := if (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 ∈ T then p (S.coreArithmeticDef_1080 T β) else M.par (S.coreArithmeticDef_1080 T β)

def matrix_linear_eq_lem_220 {E : Finset S.CoreArithmeticNs3758} {C : E → CutOutInWeight L Ω F} (I : S.CoreArithmeticNs1380 C) (sp : Place Ω F → I.coreArithmeticDef_86.CoreArithmeticNs3758) (p : I.coreArithmeticDef_86.CoreArithmeticNs3758 → F) :
    ComplexAnalyticNs64 Ω F I.coreArithmeticDef_86 := { I.artin_galois_prop_lem_12 M.toCoreArithmeticNs3360 with sp := sp, par := p }

end ComplexAnalyticNs64

variable (L) in
def ConvexMeasureNs1540 (b : Valuation Ω ℝ≥0) (j : CoreArithmeticValuesNs2 Ω F F) : Prop :=
  (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) ∧ ∀ c, b (j.τ c) = b c

structure CoreArithmeticStruct244 {S S' : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} {M' : ComplexAnalyticNs64 Ω F S'} (e : M.CoreArithmeticNs40 M') (E : Finset S.CoreArithmeticNs3758)
    (new : S.CoreArithmeticNs3758 → S'.ι) : Prop where
  all : ∀ i', (∃ i, e.ι i = i') ∨ ∃ β ∈ E, new β = i'
  core_arithmetic_eq_lem_5888 : ∀ β ∈ E, (∀ i, e.ι i ≠ new β) ∧ genus L (S'.K (new β)) = 0 ∧ S'.val (new β) = 2
  inj : Set.InjOn new E
  nodes : ∀ β, e.up β ∈ S'.convexMeasureDef_14 ↔ β ∈ S.convexMeasureDef_14
  val : ∀ i, S'.val (e.ι i) = S.val i
  keep : ∀ β, β ∉ E → S.matrix_linear_eq_lem_3368 β ∉ E → S'.matrix_linear_eq_lem_3368 (e.up β) = e.up (S.matrix_linear_eq_lem_3368 β)
  cut : ∀ β ∈ E, (S'.matrix_linear_eq_lem_3368 (e.up β)).1 = new β ∧ (S'.matrix_linear_eq_lem_3368 (e.up (S.matrix_linear_eq_lem_3368 β))).1 = new β
  par : ∀ β, M'.par (e.up β) = M.par β

structure CoreArithmeticStruct254 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) {E : Finset S.CoreArithmeticNs3758} {C : E → CutOutInWeight L Ω F} (I : S.CoreArithmeticNs1380 C)
    (sp : Place Ω F → I.coreArithmeticDef_86.CoreArithmeticNs3758) (p : I.coreArithmeticDef_86.CoreArithmeticNs3758 → F) : Prop where
  keep : ∀ β, β ∉ E → S.matrix_linear_eq_lem_3368 β ∉ E → ∀ x, (M.matrix_linear_eq_lem_220 I sp p).Over x (S.core_arithmetic_eq_lem_15082 C β) ↔ M.Over x β
  cut : ∀ e l x, (M.matrix_linear_eq_lem_220 I sp p).Over x (S.coreArithmeticDef_18 C e l) ↔ M.Over x e.1 ∧ (C e).τ x = l
  core_arithmetic_eq_lem_15082 : ∀ β, p (S.core_arithmetic_eq_lem_15082 C β) = M.par β
  inf : ∀ e, p (S.coreArithmeticDef_18 C e none) = (C e).z⁻¹
  fin : ∀ e l, p (S.coreArithmeticDef_18 C e (some l)) = (C e).z - algebraMap Ω F (algebraMap L Ω l)
  nodes : (∀ β, S.core_arithmetic_eq_lem_15082 C β ∈ I.coreArithmeticDef_86.convexMeasureDef_14 ↔ β ∈ S.convexMeasureDef_14) ∧
    ∀ e l, S.coreArithmeticDef_18 C e l ∈ I.coreArithmeticDef_86.convexMeasureDef_14 ↔ l = none ∨ l = some 0
  cases : ∀ β' : I.coreArithmeticDef_86.CoreArithmeticNs3758, (∃ β, β' = S.core_arithmetic_eq_lem_15082 C β) ∨ ∃ e l, β' = S.coreArithmeticDef_18 C e l

end Arithmetic2.CoreArithmeticNs3662
