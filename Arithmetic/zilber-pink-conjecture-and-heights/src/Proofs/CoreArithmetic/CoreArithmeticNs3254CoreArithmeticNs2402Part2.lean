module
public import Proofs.CoreArithmetic.CoreArithmeticNs3254CoreArithmetic230Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev CoreArithmeticNs2402 (J : Type) (x : ℕ) := J ⊕ combinatoricsGraphDef_198 x × J × Bool
abbrev CombinatoricsGraphNs6 (J : Type) (x w : ℕ) := J × (MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w) ⊕ Bool × CoreArithmeticNs2402 J x
abbrev MatrixLinearNs2 (J T : Type) (x w : ℕ) := combinatoricsGraphDef_198 x × ConvexMeasureNs1100 J T x w ⊕ Bool × CoreArithmeticNs2402 J x
abbrev complexAnalyticDef_22 (J WittSubspaceNs754 T : Type) (x w : ℕ) := (coreArithmeticDef_230 J WittSubspaceNs754 x w ⊕ CombinatoricsGraphNs6 J x w) ⊕ MatrixLinearNs2 J T x w
abbrev CombinatoricsGraphNs80 (J : Type) (x : ℕ) := Option (PolynomialRingsNs1248 x) × J ⊕ combinatoricsGraphDef_198 x × J × combinatoricsGraphDef_322 (x + 1)
abbrev MatrixLinearNs1586 (J WittSubspaceNs754 : Type) (x : ℕ) :=
  (J × (Bool ⊕ WittSubspaceNs754) ⊕ J × MatrixLinearNs2044 x) ⊕ combinatoricsGraphDef_198 x × J × combinatoricsGraphDef_322 (x + 1) ⊕ Bool × CoreArithmeticNs2402 J x ⊕ Bool × CoreArithmeticNs2402 J x

variable {x w D i s u m : ℕ} {p : TensorLiouvilleNs32} {J WittSubspaceNs754 T T' : Type} [Fintype J] [Fintype WittSubspaceNs754] [Fintype T] [Fintype T']
  (A : CoreArithmeticNs2606 x w) (PolynomialRingsNs2010 : coreArithmeticDef_1692 J WittSubspaceNs754 T x w) (measurableDef_2 : WittSubspaceNs754 ↪ T) (em : MatrixLinearNs2044 x ↪ Fin w) (e : (Option (PolynomialRingsNs1248 x) ⊕ combinatoricsGraphDef_198 x) ⊕ T ↪ T')

def coreArithmeticDef_2308 (c : J → Bool ⊕ WittSubspaceNs754 → F) (m : J → MatrixLinearNs2044 x → F) (q : Bool × CoreArithmeticNs2402 J x) : F :=
  q.2.elim (fun j => m j (.inl (.inl q.1)) * c j (.inl false)) fun _ => 0
def ArtinGaloisStruct264 (Y : combinatoricsGraphDef_198 x → ConvexMeasureNs1100 J T x w → F) (q : Bool × CoreArithmeticNs2402 J x) : F :=
  q.2.elim (fun _ => 0) fun r => Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl true)) *
    Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl false))
def coreArithmeticDef_1986 (z : coreArithmeticDef_230 J WittSubspaceNs754 x w → F) (a : CombinatoricsGraphNs6 J x w → F) : ConvexMeasureNs1494 :=
  propIndicator ((fun q => a (.inr q)) = coreArithmeticDef_2308 (fun j k => z (.inl (j, .inl k))) fun j k => a (.inl (j, .inl (.inl k))))
def coreArithmeticDef_2528 (z : coreArithmeticDef_230 J WittSubspaceNs754 x w → F) (a : CombinatoricsGraphNs6 J x w → F) : ConvexMeasureNs1494 :=
  coreArithmeticDef_1986 z a * PolynomialRingsNs1186 A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (.inl (j, k))
def matrixDef_200 (z : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F) : ConvexMeasureNs1494 :=
  propIndicator ((fun q => z (.inr (.inr q))) = ArtinGaloisStruct264 fun κ k => z (.inr (.inl (κ, k)))) *
    (coreArithmeticDef_1986 (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
      CoreArithmeticCatNs A PolynomialRingsNs2010 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) fun κ k => z (.inr (.inl (κ, k))))
def coreArithmeticDef_2548 (z : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F) (q : CombinatoricsGraphNs80 J x × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  q.1.elim (fun o => coreArithmeticDef_72 measurableDef_2 em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) o.1 (o.2, q.2)) fun κ => z (.inr (.inl (κ.1, κ.2, q.2)))
def core_arithmetic_le_lem_14 (z : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F) : CombinatoricsGraphNs80 J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  IsInjProdExistsPred e (Sum.map Prod.fst Prod.fst) (coreArithmeticDef_2548 measurableDef_2 em z)
def coreArithmeticDef_582 : MatrixLinearNs1586 J WittSubspaceNs754 x → complexAnalyticDef_22 J WittSubspaceNs754 T x w :=
  Sum.elim (Sum.elim (fun q => .inl (.inl (.inl (q.1, .inl q.2)))) fun q => .inl (.inr (.inl (q.1, .inl (.inl q.2)))))
    (Sum.elim (fun q => .inr (.inl (q.1, q.2, .inl (.inl true))))
      (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inr (.inr q)))

lemma core_arithmetic_eq_lem_13234 (z : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F) : CoreArithmeticInjNs2 (core_arithmetic_le_lem_14 measurableDef_2 em e z) = IsCoreArithmeticEqZeroPred28 measurableDef_2 em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) fun κ k => z (.inr (.inl (κ, k))) :=
  core_arithmetic_eq_of_prod_lem_4 e (coreArithmeticDef_2548 measurableDef_2 em z)

lemma core_arithmetic_eq_lem_10922 (c : J → Bool ⊕ WittSubspaceNs754 → F) (m : J → MatrixLinearNs2044 x → F) (b : Bool) :
    wt (fun j => coreArithmeticDef_2308 c m (b, j)) = wt fun j => m j (.inl (.inl b)) * c j (.inl false) := by
  rw [sum_eq_lem_1000]
  exact (congrArg _ mvpoly_poly_eq_zero_lem_176).trans (add_zero _)
private lemma sum_iff_lem_48 {a b : F} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  revert a b
  decide

lemma sum_iff_lem_62 (Y : combinatoricsGraphDef_198 x → ConvexMeasureNs1100 J T x w → F) (b : Bool) : wt (fun j => ArtinGaloisStruct264 Y (b, j)) = ∑ κ, absDef_510 (Y κ) b := by
  rw [sum_eq_lem_1000, show (fun j => ArtinGaloisStruct264 Y (b, Sum.inl j)) = fun _ => 0 from rfl, mvpoly_poly_eq_zero_lem_176, zero_add, sum_eq_lem_694]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [wt, absDef_510, ArtinGaloisStruct264, Sum.elim_inr, sum_iff_lem_48]

variable {A}
lemma core_arithmetic_eq_lem_17364 (h0 : CombinatoricsGraphNs858 A) (h1 : CombinatoricsGraphNs422 A) (h2 : IsSumProdEqPred6 A D i p) :
    ConvexMeasureNs88 D i p (card J) 0 (fun z : coreArithmeticDef_230 J WittSubspaceNs754 x w → F => CoreArithmeticInjNs2 (fun j => z (.inl j)) *
      propIndicator (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) (coreArithmeticDef_2528 A) fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine core_arithmetic_eq_lem_8792 (f' := fun (z : coreArithmeticDef_230 J WittSubspaceNs754 x w → F) (a : J × (MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w) → F) => PolynomialRingsNs1186 A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (j, k))
    (g := fun (z : coreArithmeticDef_230 J WittSubspaceNs754 x w → F) (a : J × (MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w) → F) => coreArithmeticDef_2308 (fun j k => z (.inl (j, .inl k))) fun j k => a (j, .inl (.inl k))) ?_
  refine combinatorics_graph_ne_lem_68 fun z => ?_
  refine (prod_eq_lem_114 h0 h1 h2 (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    fun j q => z (.inr (q.1, j, q.2))).congr (fun _ => ?_) fun _ k => ?_
  · simp only [IsCoreArithmeticEqPred2136, prod_eq_lem_438]
    congr 1
    exact core_arithmetic_eq_lem_7614 ⟨fun h j k => h (j, k), fun h q => h q.1 q.2⟩
  · simp only [core_arithmetic_eq_lem_10922]
    exact sum_eq_lem_208 fun v => propIndicator ((fun b => wt fun j => v j (complex_analytic_mem_lem b) * z (.inl (j, .inl (.inl false)))) = k) *
      PolynomialRingsNs1186 A _ _ _ v

lemma core_arithmetic_eq_lem_10628 (h1 : CombinatoricsGraphNs422 A) (hA : ∀ b y, WittSubspaceNs1200 i (i + 1) (A b y) ∧ norm_integral_eq_of_measurable_lem D (A b y) ≤ 2 ^ (2 * s))
    (h3 : IsCoreArithmeticNeZeroPred16 PolynomialRingsNs2010 D (i + 1) p u m) :
    ConvexMeasureNs88 D (i + 1) p (card (combinatoricsGraphDef_198 x) * u) (card J * (2 * s) + card (combinatoricsGraphDef_198 x) * m)
      (fun z : (coreArithmeticDef_230 J WittSubspaceNs754 x w → F) × (CombinatoricsGraphNs6 J x w → F) => coreArithmeticDef_2528 A z.1 z.2)
      (fun z a => matrixDef_200 A PolynomialRingsNs2010 (Sum.elim (Sum.elim z.1 z.2) a) * CoreArithmeticInjNs2 (core_arithmetic_le_lem_14 measurableDef_2 em e (Sum.elim (Sum.elim z.1 z.2) a)))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  simp only [matrixDef_200, core_arithmetic_eq_lem_13234, mul_assoc]
  refine core_arithmetic_eq_lem_8792 (f' := fun (z : (coreArithmeticDef_230 J WittSubspaceNs754 x w → F) × (CombinatoricsGraphNs6 J x w → F)) (a : combinatoricsGraphDef_198 x × ConvexMeasureNs1100 J T x w → F) => coreArithmeticDef_1986 z.1 z.2 *
    (CoreArithmeticCatNs A PolynomialRingsNs2010 (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.1 (.inl (j, .inr k)))
      (fun j q => z.1 (.inr (q.1, j, q.2))) (fun j k => z.2 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inr k)))
      (fun κ k => a (κ, k)) *
      IsCoreArithmeticEqZeroPred28 measurableDef_2 em (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inl k))) fun κ k => a (κ, k)))
    (g := fun (_ : (coreArithmeticDef_230 J WittSubspaceNs754 x w → F) × (CombinatoricsGraphNs6 J x w → F)) (a : combinatoricsGraphDef_198 x × ConvexMeasureNs1100 J T x w → F) => ArtinGaloisStruct264 fun κ k => a (κ, k)) ?_
  refine combinatorics_graph_ne_lem_68 fun z => ?_
  have h := core_arithmetic_eq_lem_124 (m' := 0) (sum_eq_lem_1124 PolynomialRingsNs2010 measurableDef_2 em (c := fun j k => z.1 (.inl (j, .inl k)))
    (y := fun j k => z.1 (.inl (j, .inr k))) (t := fun j q => z.1 (.inr (q.1, j, q.2))) h1 hA h3
    fun j k => z.2 (.inl (j, k))) (fun _ => coreArithmeticDef_1986 z.1 z.2) (fun _ => TensorLiouvilleNs178.tensor_liouville_eq_lem (TensorLiouvilleNs178.propIndicator _))
    fun _ => (convex_measure_le_lem_1518 _).trans (by norm_num)
  refine (h.mono le_rfl (zero_add _).le).congr (fun _ => rfl) fun _ k => ?_
  simp only [sum_iff_lem_62]
  exact sum_eq_lem_208 fun Y => propIndicator ((fun b => ∑ κ, absDef_510 (Y κ) b) = k) * (coreArithmeticDef_1986 z.1 z.2 *
    (CoreArithmeticCatNs A PolynomialRingsNs2010 _ _ _ _ _ Y * IsCoreArithmeticEqZeroPred28 measurableDef_2 em _ _ Y))

lemma core_arithmetic_eq_lem_500 (z z' : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F) (h : (fun q => z (coreArithmeticDef_582 q)) = fun q => z' (coreArithmeticDef_582 q)) :
    (∀ j, core_arithmetic_le_lem_14 measurableDef_2 em e z (j, .inl (.inl true)) = core_arithmetic_le_lem_14 measurableDef_2 em e z' (j, .inl (.inl true))) ∧
    ∀ c j, z (.inl (.inr (.inr (c, j)))) = z' (.inl (.inr (.inr (c, j)))) ∧
      z (.inr (.inr (c, j))) = z' (.inr (.inr (c, j))) := by
  have H := congrFun h
  refine ⟨fun j => ?_, fun c j => ⟨H (.inr (.inr (.inl (c, j)))), H (.inr (.inr (.inr (c, j))))⟩⟩
  rcases j with ⟨_ | r, j⟩ | κ
  · exact H (.inl (.inl (j, .inl true)))
  · exact H (.inl (.inr (j, .inl r)))
  · exact H (.inr (.inl κ))

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
