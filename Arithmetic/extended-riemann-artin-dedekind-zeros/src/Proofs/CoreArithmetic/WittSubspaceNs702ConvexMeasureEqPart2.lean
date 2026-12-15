module

public import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticEqPart15
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2898ComputableEq18Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650MatrixLinearEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370SumMem1968Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs1738

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem convex_measure_eq_lem_5384 {E E' : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.complex_analytic_eq_lem_98 n E) x) (hx' : Cone (S.complex_analytic_eq_lem_98 n E) x') (hy : Cone (S.complex_analytic_eq_lem_98 n E') y)
    (hy' : Cone (S.complex_analytic_eq_lem_98 n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := convex_measure_iff_lem_102.1 hE
  have sub := (S.abs_prop_lem_10 h₁).2
  have sub' := (S.abs_prop_lem_10 h₂).2
  exact (convex_measure_eq_lem_7626 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem convex_measure_le_lem_3572 (hγ : CombinatoricsGraphNs812 p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : CoreArithmeticNs2898.PolynomialRingsNs1658 κ (S.poly_eq_lem_2 γ n a) (S.poly_eq_lem_2 γ n b)) (s' : CoreArithmeticNs2898.PolynomialRingsNs1658 κ (S.poly_eq_lem_2 γ n a') (S.poly_eq_lem_2 γ n b')) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 κ (S.poly_eq_lem_2 γ n (a + a')) (S.poly_eq_lem_2 γ n (b + b')) := fun E E' hE => by
  have h_exp_le_hyp_114 := CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE κ
  obtain ⟨h₁, h₂, -⟩ := convex_measure_iff_lem_102.1 hE
  have h₃ := (convex_measure_iff_lem_102.1 h_exp_le_hyp_114).1
  have m := fun {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) => S.core_arithmetic_eq_lem_3954 hγ hE
  rw [S.core_arithmetic_eq_lem_24700 hγ h₃, S.core_arithmetic_eq_lem_24700 hγ h₁, S.core_arithmetic_eq_lem_24700 hγ h₂, convex_measure_eq_lem_5384 S h_exp_le_hyp_114 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    convex_measure_eq_lem_5384 S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem zmod_prop_lem_18 (hγ : CombinatoricsGraphNs812 p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, core_arithmetic_eq_of_matrix_lem_476 a (k + i) ≤ core_arithmetic_eq_of_matrix_lem_476 b k) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ i * χ) (S.poly_eq_lem_2 γ n a) (S.poly_eq_lem_2 γ n b) := by
  have single : ∀ (j : Fin n) t E, MatrixLinearNs1134 E →
      S.poly_eq_lem_2 γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.core_arithmetic_eq_lem_2704 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine CoreArithmeticNs2898.combinatorics_graph_prop_lem_924 (ι := Unit) i
    (P := fun A B => CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ i * χ) (S.poly_eq_lem_2 γ n fun k => A ((), k))
      (S.poly_eq_lem_2 γ n fun k => B ((), k)))
    (fun A B A' B' s s' => convex_measure_le_lem_3572 S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.complex_analytic_eq_zero_of_diff_lem γ _).trans (S.complex_analytic_eq_zero_of_diff_lem γ _).symm)
  · have gen := (S.zmod_prop_lem_66 hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.convex_measure_eq_zero_lem_32 hγ hE]
    exact (S.complex_analytic_eq_zero_of_diff_lem γ E).trans (CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 t).symm
  · exact ((S.zmod_prop_lem_66 hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem convex_measure_eq_lem_3516 (hγ : CombinatoricsGraphNs812 p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.polynomial_rings_mem_lem_2 γ n E a = (S.poly_eq_lem_2 γ n (fun j => a (α, j)) (E α) ⊞₂ S.poly_eq_lem_2 γ n (fun j => a (β, j)) (E β)) ⊞₂
      core_arithmetic_prop_lem_1546 ((Finset.univ.erase α).erase β) fun δ => S.poly_eq_lem_2 γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 hE
  flat.convex_measure_eq_lem_4176 (u := fun δ => S.poly_eq_lem_2 γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.core_arithmetic_eq_lem_3954 hγ ((convex_measure_iff_lem_316.1 hE).1 δ) _)

end CoreArithmeticNs1738

theorem core_arithmetic_eq_lem_18662 : CoreArithmeticNs1738 := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := convex_measure_eq_of_measurable_lem_10 (p := p) hU.measurableSet hI
  have matrix_eq_lem_724 : MatrixLinearNs1134 fun ω δ => Function.update E α (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using CoreArithmeticNs2898.matrix_linear_eq_lem_8256 hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [CoreArithmeticNs1738.convex_measure_eq_lem_3516 S hγ matrix_eq_lem_724 e, CoreArithmeticNs1738.convex_measure_eq_lem_3516 S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, CoreArithmeticNs1738.zmod_prop_lem_18 S hγ i χ hl _ _ (CoreArithmeticNs2898.prime_integral_eq_lem hE e)]
  refine congrArg _ (convex_measure_eq_lem_5068 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
