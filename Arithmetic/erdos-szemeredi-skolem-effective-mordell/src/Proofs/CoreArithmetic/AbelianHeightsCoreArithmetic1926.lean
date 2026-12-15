module
public import Proofs.SchemesCurves.AbelianHeightsMvpolyPoly72
public import Proofs.WittSubspace.AbelianHeightsDimensionWittSubspaceLe
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearExistsPart3
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_prop_lem_1926 (hN : PolynomialRingsNs28.MvpolyPolyIdealStruct144) (hN2 : PolynomialRingsNs28.IdealSubmodulePrimeStruct)
    (hB : PolynomialRingsNs28.IsIdealPrimeInjNePred) (h_step_hyp_37434 : PolynomialRingsNs28.IsIdealExistsPred46) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : CoreArithmeticNs422 g c M) (hF : ∀ g' ≤ g, IsMatrixLinearEqPred200 g' M) : ∃ T : PolynomialRingsNs1592 g M, T.IdealMvpolyPolyStruct4 := by
  obtain ⟨hfin, matrix_linear_mem_lem_1702, hgr, -, log_height_finrank_le_lem_62⟩ := hF g le_rfl
  have h_integral_hyp_2 := combinatorics_graph_prop_lem_790 hL hF
  obtain ⟨P⟩ := witt_subspace_nonempty_lem_4 hN hfin hgr
  obtain ⟨σ₀, n₂, h_step_hyp_41162, hn₂, h₀, h₂', hreg⟩ :=
    P.matrix_linear_prop_of_ideal_prime_lem_10 hN2 h_integral_hyp_2 (PolynomialRingsNs1208.ideal_prime_le_lem_2 hB hg hL hF P)
  exact P.MvpolyPolyMatrixStruct28 h_step_hyp_37434 hL.nat_deg_exists_lem_2 hL.core_arithmetic_le_lem_490 hfin matrix_linear_mem_lem_1702 log_height_finrank_le_lem_62 h_integral_hyp_2 σ₀ n₂ h_step_hyp_41162 hn₂ h₀ h₂' hreg

theorem core_arithmetic_nonempty_lem_8 (hN : PolynomialRingsNs28.MvpolyPolyIdealStruct144) (hN2 : PolynomialRingsNs28.IdealSubmodulePrimeStruct)
    (hB : PolynomialRingsNs28.IsIdealPrimeInjNePred) (h_step_hyp_37434 : PolynomialRingsNs28.IsIdealExistsPred46) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : CoreArithmeticNs422 g c M) (hF : ∀ g' ≤ g, IsMatrixLinearEqPred200 g' M) : Nonempty (PolynomialRingsNs1592 g M) :=
  let ⟨T, _⟩ := core_arithmetic_prop_lem_1926 hN hN2 hB h_step_hyp_37434 hg hL hF
  ⟨T⟩

theorem core_arithmetic_prop_lem_1276 (hN : PolynomialRingsNs28.MvpolyPolyIdealStruct144) (hN2 : PolynomialRingsNs28.IdealSubmodulePrimeStruct)
    (hB : PolynomialRingsNs28.IsIdealPrimeInjNePred) (h_step_hyp_37434 : PolynomialRingsNs28.IsIdealExistsPred46) (hr : IsMatrixLinearExistsPred10) (hf : IsMatrixLinearExistsPred362) :
    IsWittSubspaceExistsPred302 := by
  intro g hg
  obtain ⟨c, M₁, hL⟩ := core_arithmetic_le_lem_1884 hr g
  choose M₂ hM₂ using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup M₂), fun M hM hle h4 => ?_⟩
  refine core_arithmetic_nonempty_lem_8 hN hN2 hB h_step_hyp_37434 hg (hL M (le_trans (le_max_left _ _) hle) hM h4)
    fun g' hg' => hM₂ g' M hM ?_ h4
  exact le_trans (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))) (le_trans (le_max_right _ _) hle)

end Arithmetic2.AbelianHeights
