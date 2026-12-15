import Proofs.CoreArithmetic.GModWittSubspaceNs122
import Proofs.ConvexMeasure.GPrimePrimeZmodStruct
import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureMeasurablePart2
import Proofs.MatrixLinear.ConvexMeasureNs1770ArtinGalois1574Part2
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354Part2
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.G
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (ArtinGaloisNs2300 absZmodDef_16 zmodDef_136 artinGaloisDef_1050 artinGaloisDef_1574 matrix_linear_prop_of_mvpoly_poly_lem_16 polynomial_rings_eq_lem_2610 ConvexMeasureSitesNs polynomial_rings_prop_of_mvpoly_poly_lem_412 InjSurjStruct ConvexMeasureNs1122 CoreArithmeticNs1034 measurable_abs_eq_lem)

namespace ConvexMeasureFiniteNs

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CoreArithmeticExtendNs4 L] (C : ConvexMeasureNs992 Ω L) {F : B → Set Ω}

theorem convex_measure_mem_of_measurable_lem_4 (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.prop_fld_1436
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.measurable_eq_fld _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

theorem convex_measure_mem_of_measurable_lem_6 (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.measurable_le_lem_26
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.measurable_eq_fld_2 _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

theorem abs_iff_of_measurable_lem_4 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, convex_measure_mem_of_measurable_lem_4 C hF]
  simp

theorem abs_iff_of_measurable_lem (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, convex_measure_mem_of_measurable_lem_6 C hF]
  simp
end Finite

section WittSubspaceWeightsNs4
variable {B : Type} [Fintype B] [DecidableEq B] (β : B) (ω : ConvexMeasureSitesNs B)

theorem convex_measure_eq_lem_3914 : matrix_linear_prop_of_mvpoly_poly_lem_16 (Pi.single β 1) (Pi.single β 1) ω = polynomial_rings_eq_lem_2610 ω β := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, polynomial_rings_eq_lem_2610, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

theorem sum_eq_lem_242 : matrix_linear_prop_of_mvpoly_poly_lem_16 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Pi.single_apply, apply_ite NNReal.toReal]

theorem measurable_abs_sum_le_lem_2 : matrix_linear_prop_of_mvpoly_poly_lem_16 0 1 ω = ∑ β, (ω β).2 := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16]

theorem measurable_abs_le_lem_8 (a : ℝ) : MeasurableSet {ω : ConvexMeasureSitesNs B | a ≤ polynomial_rings_eq_lem_2610 ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_abs_eq_lem)
theorem measurable_abs_le_lem_24 : MeasurableSet {ω : ConvexMeasureSitesNs B | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
end WittSubspaceWeightsNs4

section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem card_eq_lem_102 (hι : Nonempty ι) (h_lin_indep_not_hyp : ∀ l, 0 < dep l) : Nonempty (WittSubspaceNs122 dep) :=
  ⟨⟨(hι.some, 0), h_lin_indep_not_hyp hι.some⟩⟩

theorem card_le_lem_1030 (T : Finset ι) : absDef dep T = (InjSurjStruct dep T).card := by
  unfold absDef InjSurjStruct WittSubspaceNs122.core_arithmetic_mem_lem_6
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem convex_measure_le_lem_3488 {L : Type} [Lattice L] (s : CoreArithmeticNs3364) {V : Type} [Zero V] (f : CoreArithmeticModNs dep V → L)
    (hB : Nonempty (WittSubspaceNs122 dep)) (S : L) :
    S ≤ (CoreArithmeticNs3364.M dep s (V := V)).eval f ↔ ∀ β, S ≤ (CoreArithmeticNs3364.coreArithmeticDef_504 dep s β).eval f := by
  have hmem : ∀ β : WittSubspaceNs122 dep, β ∈ (Finset.univ : Finset (WittSubspaceNs122 dep)).toList :=
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  unfold CoreArithmeticNs3364.M
  split
  next h =>
    have := hmem hB.some
    rw [h] at this
    exact absurd this List.not_mem_nil
  next β₀ l h =>
    rw [ArtinGaloisJoinNs.core_arithmetic_iff_lem_1002]
    simp only [List.forall_mem_map]
    constructor
    · rintro ⟨h0, hl⟩ β
      have hβ := hmem β
      rw [h] at hβ
      rcases List.mem_cons.1 hβ with rfl | hβ
      exacts [h0, hl β hβ]
    · intro H
      exact ⟨H β₀, fun β _ => H β⟩
end Blocks

section Atoms
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {κ : ℝ}

omit [Fact p.Prime] in
theorem convex_measure_eq_of_zmod_lem_38 (y : ι → ZMod (p ^ n)) (E : MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)) :
    matrix_linear_exists_lem dep y E = absZmodDef_16 (fun β : WittSubspaceNs122 dep => ((y β.1.1).val : ℤ)) E := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  funext ⟨β, b⟩
  cases b
  · show E (β, false) + y β.1.1 • E (β, true) = E (β, false) + (((y β.1.1).val : ℤ) : ZMod (p ^ n)) • E (β, true)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rfl

theorem weighted_homog_sum_iff_lem (s t : WittSubspaceNs122 dep → ℝ≥0) : wt dep (n := n) s t = zmodDef_136 n (artinGaloisDef_1574 dep) s t := rfl

variable {E : MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)} (d : ArtinGaloisNs2300 ζ κ (artinGaloisDef_1574 dep) E) (σ : ℝ)

include d in
theorem convex_measure_eq_of_zmod_lem_106 (x : CoreArithmeticModNs dep (ι → ZMod (p ^ n))) : primeZmodDef_38 ζ E σ x =
    d.polynomial_rings_eq_lem_2166.Y (fun β => ((x.y β.1.1).val : ℤ)) x.s x.t (x.β * σ) := by
  unfold primeZmodDef_38
  rw [convex_measure_eq_of_zmod_lem_38, weighted_homog_sum_iff_lem]
  rfl

theorem abs_le_lem_1722 (s t : WittSubspaceNs122 dep → ℝ≥0) (c : ℝ) :
    primeZmodDef_38 ζ E σ ⟨0, s, t, c⟩ = d.polynomial_rings_eq_lem_2166.C.cell {ω | c * σ ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 s t ω} := by
  rw [convex_measure_eq_of_zmod_lem_106 d, ← d.polynomial_rings_eq_lem_2166.matrix_lt_lem_96]
  congr 1
  funext β
  simp

theorem abs_le_lem_1664 (β : WittSubspaceNs122 dep) (α : ℝ) :
    primeZmodDef_38 ζ E σ (CoreArithmeticNs3364.convex_measure_eq_lem_7024 dep β α) = d.polynomial_rings_eq_lem_2166.C.cell {ω | α * σ ≤ polynomial_rings_eq_lem_2610 ω β} := by
  simp only [CoreArithmeticNs3364.convex_measure_eq_lem_7024, abs_le_lem_1722 d, convex_measure_eq_lem_3914]

theorem abs_le_lem_1256 (β : WittSubspaceNs122 dep) :
    primeZmodDef_38 ζ E σ ⟨0, 0, Pi.single β 1, 0⟩ = d.polynomial_rings_eq_lem_2166.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [abs_le_lem_1722 d, sum_eq_lem_242, zero_mul]

variable {σ} {s : CoreArithmeticNs3364} {P : ConvexMeasureNs1122} (hB : Nonempty (WittSubspaceNs122 dep)) (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hB hA in
theorem zmod_eq_lem_286 : (CoreArithmeticNs3364.M dep s (V := ι → ZMod (p ^ n))).eval (primeZmodDef_38 ζ E σ) = d.polynomial_rings_eq_lem_2166.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := abs_iff_of_measurable_lem_4 d.polynomial_rings_eq_lem_2166.C (S := S) fun β => (measurable_abs_le_lem_8 (B := WittSubspaceNs122 dep) β P.A).inter (measurable_abs_le_lem_24 β)
  simp only [d.polynomial_rings_eq_lem_2166.C.measurable_eq_fld _ _ (measurable_abs_le_lem_8 _ _) (measurable_abs_le_lem_24 _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  rw [convex_measure_le_lem_3488 s _ hB]
  simp only [CoreArithmeticNs3364.coreArithmeticDef_504, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, le_inf_iff, abs_le_lem_1664 d, abs_le_lem_1256 d, hA]

include hB hA hN hΔ
theorem measurable_abs_zmod_exists_lem : (CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → ZMod (p ^ n))).eval (primeZmodDef_38 ζ E σ) = d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P := by
  have h_measurable_hyp_92 : MeasurableSet {ω : ConvexMeasureSitesNs (WittSubspaceNs122 dep) | ∃ β, P.A + P.Δ ≤ polynomial_rings_eq_lem_2610 ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurable_abs_le_lem_8 β _
  have h_measurable_hyp_46 : MeasurableSet {ω : ConvexMeasureSitesNs (WittSubspaceNs122 dep) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : primeZmodDef_38 ζ E σ (CoreArithmeticNs3364.core_arithmetic_prop_lem_2 dep s 1 1) = d.polynomial_rings_eq_lem_2166.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [CoreArithmeticNs3364.core_arithmetic_prop_lem_2, abs_le_lem_1722 d, one_mul, hN]
    congr 1
    ext ω
    simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [CoreArithmeticNs3364.CoreArithmeticNs16, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, zmod_eq_lem_286 d hB hA, CoreArithmeticNs1034.CoreArithmeticNs16, ConvexMeasureNs1122.IsAbsSumExistsPred4,
    d.polynomial_rings_eq_lem_2166.C.measurable_eq_fld _ _ P.measurable_eq_lem_112 (h_measurable_hyp_92.union h_measurable_hyp_46), d.polynomial_rings_eq_lem_2166.C.measurable_eq_fld_2 _ _ h_measurable_hyp_92 h_measurable_hyp_46]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (abs_iff_of_measurable_lem d.polynomial_rings_eq_lem_2166.C fun β => measurable_abs_le_lem_8 (B := WittSubspaceNs122 dep) β (P.A + P.Δ)).symm)
  simp only [ArtinGaloisJoinNs.core_arithmetic_iff_lem_1010, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836,
    abs_le_lem_1664 d, cut, scale]

theorem card_eq_of_zmod_lem_24 (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ) :
    (CoreArithmeticNs3364.S dep s (.t z T θ)).eval (primeZmodDef_38 ζ E σ) =
      d.polynomial_rings_eq_lem_2166.M P ⊓ d.polynomial_rings_eq_lem_2166.Y (fun β => ((z β.1.1).val : ℤ)) (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T)) 0
        ((InjSurjStruct dep T).card * P.A - θ * P.N) ⊔ d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P := by
  have weight : (fun β : WittSubspaceNs122 dep => if WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ T then (1 : ℝ≥0) else 0) = polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, InjSurjStruct, WittSubspaceNs122.core_arithmetic_mem_lem_6, h]
  have scale : (absDef dep T * s.A - θ * s.N) * σ = (InjSurjStruct dep T).card * P.A - θ * P.N := by
    rw [card_le_lem_1030, hA, hN]; ring
  simp only [CoreArithmeticNs3364.S, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, zmod_eq_lem_286 d hB hA, measurable_abs_zmod_exists_lem d hB hA hN hΔ, convex_measure_eq_of_zmod_lem_106 d,
    CoreArithmeticNs3364.sum_ne_zero_of_abs_lem, weight, scale]

theorem convex_measure_prop_lem_432 (ω : ι → ℝ≥0) (γ : ℝ) :
    (CoreArithmeticNs3364.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (primeZmodDef_38 ζ E σ) =
      d.polynomial_rings_eq_lem_2166.M P ⊓ d.polynomial_rings_eq_lem_2166.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.polynomial_rings_eq_lem_2166.CoreArithmeticNs16 P := by
  simp only [CoreArithmeticNs3364.S, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, zmod_eq_lem_286 d hB hA, measurable_abs_zmod_exists_lem d hB hA hN hΔ, CoreArithmeticNs3364.core_arithmetic_prop_lem_2,
    abs_le_lem_1722 d, d.polynomial_rings_eq_lem_2166.matrix_lt_lem_96, WittSubspaceNs122.core_arithmetic_mem_lem_6, hN, mul_assoc]

end Atoms

section Mirror
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {n : ℕ}

theorem zmod_eq_lem_426 {m : ℕ} (hm : m ≤ n) (y : ℤ) : (((y : ZMod (p ^ n)).val : ℤ)) ≡ y [ZMOD (p : ℤ) ^ m] := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold Int.ModEq
  rw [ZMod.val_intCast]
  push_cast
  exact Int.emod_emod_of_dvd y (pow_dvd_pow _ hm)

theorem zmod_eq_lem_72 (h_lin_indep_not_hyp : ∀ l, dep l ≤ n) (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ) :
    MatrixLinearNs1650.WittSubspaceNs1048.submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1650.WittSubspaceNs1048.wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y) w θ =
      MatrixLinearNs1650.WittSubspaceNs1048.submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p)
        (MatrixLinearNs1650.WittSubspaceNs1048.wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ :=
  MatrixLinearNs1650.WittSubspaceNs1048.witt_subspace_eq_of_witt_lem_68 fun l _ =>
    MatrixLinearNs1650.WittSubspaceNs1048.witt_eq_lem_16 (zmod_eq_lem_426 (h_lin_indep_not_hyp l) _).symm

variable (p dep) {V : Type} (N : ℝ)
theorem zmod_eq_lem_104 (h_lin_indep_not_hyp : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (a : CoreArithmeticNs2806 ι V) :
    submoduleAbsDef_8 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) a = submoduleAbsDef_8 p dep N y a := by
  cases a with
  | t z T θ =>
    exact congrArg (MatrixLinearNs1650.WittSubspaceNs1048.poly_deriv_ne_zero_of_inf_place_finrank_lem p dep _ N)
      (MatrixLinearNs1650.WittSubspaceNs1048.witt_subspace_eq_of_witt_lem_68 fun l _ =>
        MatrixLinearNs1650.WittSubspaceNs1048.witt_eq_lem_16 (zmod_eq_lem_426 (h_lin_indep_not_hyp l) _))
  | c ω γ => rfl

theorem zmod_eq_lem_1046 (h_lin_indep_not_hyp : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    IsConvexMeasureLePred102 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) x x' = IsConvexMeasureLePred102 p dep N y x x' := by
  have e : submoduleAbsDef_8 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) = submoduleAbsDef_8 p dep N y :=
    funext (zmod_eq_lem_104 p dep N h_lin_indep_not_hyp y)
  rw [IsConvexMeasureLePred102, IsConvexMeasureLePred102, e]
end Mirror

end ConvexMeasureFiniteNs

theorem convex_measure_eq_lem_5864 : PrimeZmodStruct :=
  ⟨fun d => ConvexMeasureFiniteNs.zmod_eq_lem_286 d, fun d => ConvexMeasureFiniteNs.measurable_abs_zmod_exists_lem d, fun d => ConvexMeasureFiniteNs.card_eq_of_zmod_lem_24 d,
    fun d => ConvexMeasureFiniteNs.convex_measure_prop_lem_432 d, ConvexMeasureFiniteNs.zmod_eq_lem_72⟩
end Arithmetic2.G
