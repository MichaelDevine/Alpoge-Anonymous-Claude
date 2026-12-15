import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.ConvexMeasure.MatrixLinearNs370ProductsConvexMeasureEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CoreArithmeticNs1022
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {η : ℝ} {l : ℝ≥0} {n : ℕ}

theorem IsConvexMeasureEqZeroPred14 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (L : WittSubspaceNs138 D η l) (i : Fin n) :
    ConvexMeasureStruct116 (fun A : towerBound → ZMod (p ^ n) => zmodDef_76 η l • (L.G (n - i)).up n A) ∧
      Le (fun A : towerBound → ZMod (p ^ n) => zmodDef_76 η l • (L.G (n - i)).up n A) fun A => zmodDef_76 η l • IsMvpolyPolyIdealEqZeroPred12 W A := by
  obtain ⟨convex_measure_eq_lem_1910, -, le, -⟩ := CoreArithmeticNs3170.zmod_lt_lem_36 h (L.good (n - i)) (Nat.sub_le n i)
  exact ⟨⟨fun g E hE => by rw [smul_comm, convex_measure_eq_lem_1910.eqv g E hE], fun E hE => (convex_measure_eq_lem_1910.coreArithmeticDef_824 E hE).smul _⟩, le.smul _⟩

theorem core_arithmetic_eq_lem_13862 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (L : WittSubspaceNs138 D η l) : Eqv (IsConvexMeasureLePred18 L n) := fun g E hE => by
  rw [IsConvexMeasureLePred18, IsConvexMeasureLePred18, abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun i _ => (IsConvexMeasureEqZeroPred14 h L i).1.eqv g _ (((convex_measure_iff_lem_316 (E := fun i ω => E ω i)).1 hE).1 i)

theorem convex_measure_le_lem_4068 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (L : WittSubspaceNs138 D η l) : Le (IsConvexMeasureLePred18 L n) fun E => zmodDef_76 η l • IsMvpolyPolyIdealEqZeroPred12 W E :=
    fun E E' hE => by
  have absDef_100 : MatrixLinearNs1134 fun ω (i : Fin n) => (E ω i, E' ω i) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (Equiv.arrowProdEquivProdArrow _ _ _).symm
  obtain ⟨deriv_norm_eventually_lem, ind⟩ := (convex_measure_iff_lem_316 (E := fun i ω => (E ω i, E' ω i))).1 absDef_100
  have one := fun i => convex_measure_iff_lem_102.1 (deriv_norm_eventually_lem i)
  have IsSumEqZeroPred6 := fun i => ConvexMeasureNs506.shift (one i).1 (one i).2.2 (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 (fun ω => E' ω i))
  beta_reduce
  rw [convex_measure_eq_lem_6542 (W := W) (e := fun i ω => E' ω i) (convex_measure_iff_lem_102.1 hE).2.1 Finset.univ (Z := E')
    fun ω ω' => by simp [funext_iff]]
  have split : ∀ A : towerBound → Fin n → ZMod (p ^ n), (∀ i, MatrixLinearNs1134 (fun ω => A ω i) ∧ Indep (fun ω => A ω i) (fun ω => E' ω i) ∧
      IsConvexMeasureEqPred184 (fun ω => A ω i) fun ω => (E ω i, E' ω i)) →
      IsConvexMeasureLePred18 L n A ⊞₂ zmodDef_76 η l • core_arithmetic_prop_lem_1546 Finset.univ (fun i => IsMvpolyPolyIdealEqZeroPred12 W fun ω => E' ω i) =
        core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin n => zmodDef_76 η l • (L.G (n - i)).up n (fun ω => A ω i) ⊞₂ zmodDef_76 η l • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E' ω i :=
    fun A hA => by
    have hx := fun i => (IsConvexMeasureEqZeroPred14 h L i).1.eqv.polynomial_rings_exists_lem (hA i).1
    have hV := fun i => convex_measure_eq_lem_6708 (W := W) (one i).2.1.1
    refine convex_measure_eq_lem_5348 ind (fun i => ⟨(IsConvexMeasureEqZeroPred14 h L i).1.coreArithmeticDef_824 _ (hA i).1, (hx i).mono (hA i).2.2⟩)
      (fun i => ⟨convex_measure_eq_lem_3042 (one i).2.1.1, (hV i).mono (ConvexMeasureNs506.inj_eq_lem_156 _ _)⟩) (fun i => ?_) _
    exact (convex_measure_eq_lem_350 (hA i).2.1 ((IsConvexMeasureEqZeroPred14 h L i).1.coreArithmeticDef_824 _ (hA i).1) (hx i) (hV i)).2 (convex_measure_eq_lem_3042 (one i).2.1.1)
  rw [split (fun ω => E ω + E' ω) fun i => ⟨(IsSumEqZeroPred6 i).1, (IsSumEqZeroPred6 i).2, fun _ _ e => by
      simp only [Prod.mk.injEq] at e; simp only [Pi.add_apply, e.1, e.2]⟩,
    split E fun i => ⟨(one i).1, (one i).2.2, ConvexMeasureNs506.convex_measure_eq_lem_7102 _ _⟩]
  exact convex_measure_eq_lem_5068 fun i _ => convex_measure_eq_lem_4232 (IsConvexMeasureEqZeroPred14 h L i).1.eqv (IsConvexMeasureEqZeroPred14 h L i).2 (one i).1 (one i).2.2 id

end CoreArithmeticNs1022

theorem core_arithmetic_eq_lem_5684 : CoreArithmeticNs1022 := by
  intro p _ _ W _ n l θ R t J η D L q _ ch I _ h _ _ hI E hE hind
  have names : IsConvexMeasureEqPred184 (fun ω (i : Fin n) => ch.X i ω) (IsPrimeLePred116 I) := fun ω ω' e => funext fun i => by
    have := congrFun e ⟨ch.name i, hI i i.2⟩
    show ((ω (ch.name i) : ℕ) : ZMod (q i)) = ((ω' (ch.name i) : ℕ) : ZMod (q i))
    rw [show ω (ch.name i) = ω' (ch.name i) from this]
  refine (dist_eq_zero.2 ?_).le
  exact convex_measure_eq_lem_4232 (CoreArithmeticNs1022.core_arithmetic_eq_lem_13862 h L) (CoreArithmeticNs1022.convex_measure_le_lem_4068 h L) hE (hind.mono (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 E) names)
    fun z i => (((z i).val : ℤ) : ZMod (p ^ n))

end Arithmetic2.E.CoreArithmeticNs4020
