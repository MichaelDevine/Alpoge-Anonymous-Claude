module

public import Proofs.CoreArithmetic.CoreArithmeticNs12MatrixLinearNs2168Part2
public import Proofs.WittSubspace.WittSubspaceNs408ActionSubmodulePrimeEq
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2
public import Proofs.MatrixLinear.MatrixLinearNs370DigitsZmodZmodPart2

@[expose] public section

open Filter
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace CoreArithmeticNs1596

open WittSubspaceActionNs

theorem core_arithmetic_prop_of_prime_lem_38 {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} (h : SchemesCurvesNs400) {x y : W.M.F} {c : ℝ}
    (hn : MatrixLinearExpansionNs x y c) : MatrixLinearExpansionNs (h • x) (h • y) c :=
  (convex_measure_iff_lem_46 (W.prop_fld_1460 h)).2 hn


theorem core_arithmetic_prop_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : SchemesCurvesNs400} {g : MatrixLinearNs806 p m} {i k c : ℕ} {w : WittSubspaceAbstractNs p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) (hgi : g.1 (convexMeasureDef_40 k) i = 0)
    (h_step_hyp_11634 : convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m)) = polynomial_rings_iff_lem_218 ι (g.1 (convexMeasureDef_40 k))) :
    let a : IsSubmoduleIffPred42 p m := (p : ZMod (p ^ (m + 1))) ^ c • convexMeasureDef_40 k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι a) = polynomial_rings_iff_lem_218 ι (g.1 a) := by
  intro a
  have core_arithmetic_exists_lem_758 : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm core_arithmetic_exists_lem_758), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact submodule_prime_eq_zero_lem hH (off 0 (Ne.symm core_arithmetic_exists_lem_758))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, polynomial_rings_iff_lem_218, MatrixLinearNs370.norm_eq_lem_112]
    funext ω
    have e := congrFun h_step_hyp_11634 ω
    simp only [convex_measure_eq_lem_1760, Function.comp_apply, polynomial_rings_iff_lem_218] at e ⊢
    rw [e]

end CoreArithmeticNs1596

open CoreArithmeticNs1596 WittSubspaceActionNs in
theorem core_arithmetic_eq_lem_19894 : CoreArithmeticNs1596 := by
  intro lim IsCombinatoricsGraphIffPred16 h_step_hyp_34282 hz h_step_hyp_46434 p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs matrix_linear_eq_zero_lem_1390 hw0 hwi hg0 hH
    h_cont_hyp_126 h_step_hyp_20834 hfix
  obtain ⟨u, hu, huw⟩ := IsCombinatoricsGraphIffPred16 p m w
  have IsCardAbsSumLePred2 : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 ι l.1) = polynomial_rings_iff_lem_218 ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact core_arithmetic_prop_of_prime_lem_16 hw0 hwi hk hH (h_cont_hyp_126 k hk).1 (h_cont_hyp_126 k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have h_ne_zero_hyp_660 : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (IsCardAbsSumLePred2 y hy).2.2.1
  have hc' : (wittTeichmullerDef_2 u').IsAbsEqPred2 (m + 1) (wittSubspaceDef_1040 g w) :=
    core_arithmetic_prop_of_prime_lem_2 (witt_subspace_eq_lem_34 (witt_subspace_eq_lem_416 g u)) (witt_subspace_prop_lem_582 g huw)
  have step : ∀ E, h • artin_galois_eq_lem_1890 hφ (X.a s • X.tensorPower E (wittSubspaceDef_346 E u)) = artin_galois_eq_lem_1890 hφ (X.a s • X.tensorPower E (wittSubspaceDef_346 E u')) :=
    fun E => by
      have e := h_step_hyp_34282 hz h_step_hyp_46434 p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E (wittSubspaceDef_346 E u) hs matrix_linear_eq_zero_lem_1390
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact IsCardAbsSumLePred2 y hy) h_step_hyp_20834 hfix
      rw [e]
      simp [u', wittSubspaceDef_346, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (IsCardAbsSumLePred2 l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (wittSubspaceDef_1040 g w) h_ne_zero_hyp_660 hc'
  have t₁ : IsPrimeEventuallyPred8 p (fun E => artin_galois_eq_lem_1890 hφ (X.a s • X.tensorPower E (wittSubspaceDef_346 E u'))) (h • artin_galois_eq_lem_1890 hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact core_arithmetic_prop_of_prime_lem_38 h ((convex_measure_iff_lem_46 hφ).2 (hE.smul _))⟩
  have t₂ : IsPrimeEventuallyPred8 p (fun E => artin_galois_eq_lem_1890 hφ (X.a s • X.tensorPower E (wittSubspaceDef_346 E u')))
      (artin_galois_eq_lem_1890 hφ (X.a s • O.pt (wittSubspaceDef_1040 g w))) :=
    ⟨c₂, h₂.mono fun E hE => (convex_measure_iff_lem_46 hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
