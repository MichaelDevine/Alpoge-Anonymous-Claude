import Proofs.CoreArithmetic.PCoreArithmeticLe

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.P
open MatrixLinearNs2372 Matrix Complex
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080)
variable {g M : ℕ} {w w' : complexAnalyticDef_90 g → ℝ} {f f' : complexAnalyticDef_90 g → ℂ} {n n' a b c : ℤ} {F F' : complexAnalyticDef_90 g → ArtinGaloisNs1088 g} {v : complexAnalyticDef_90 g}

namespace EuclideanPlaneR2

def CombinatoricsGraphNs978 (n a b : ℤ) (F : complexAnalyticDef_90 g → ArtinGaloisNs1088 g) : Prop :=
  ∀ i j, WittSubspaceNs282 (fun v => (polynomial_rings_eq_lem_2 g : ℝ) ^ n * ((polynomialRingsDef_766 v i i ^ 2) ^ a * (polynomialRingsDef_766 v j j ^ 2) ^ b)) fun v => F v i j

theorem CombinatoricsGraphNs978.T (h : CombinatoricsGraphNs978 n a b F) : CombinatoricsGraphNs978 n b a fun v => (F v)ᵀ := fun i j => by
  simpa only [transpose_apply, mul_comm (_ ^ a)] using h j i

variable (tm : TM)
include tm

theorem mono (h : WittSubspaceNs282 w f) (l : ∀ v ∈ ConvexMeasureNs1340 g, w v ≤ w' v) : WittSubspaceNs282 w' f := ((tm g w w' f f).2.2.1 h).1 l
theorem congr (h : WittSubspaceNs282 w f) (e : ∀ v ∈ ConvexMeasureNs1340 g, f v = f' v) : WittSubspaceNs282 w f' := ((tm g w w f f').2.2.1 h).2.1 e
theorem add (h : WittSubspaceNs282 w f) (h' : WittSubspaceNs282 w' f') : WittSubspaceNs282 (fun v => w v + w' v) fun v => f v + f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').1
theorem mul (h : WittSubspaceNs282 w f) (h' : WittSubspaceNs282 w' f') : WittSubspaceNs282 (fun v => 2 * (w v * w' v)) fun v => f v * f' v :=
  (((tm g w w' f f').2.2.1 h).2.2.1 h').2
theorem const (z : ℂ) : WittSubspaceNs282 (fun _ : complexAnalyticDef_90 g => ‖z‖) fun _ => z := (tm g 0 0 0 0).1 z
omit tm in
theorem mvpoly_poly_eq_lem_14 (h : WittSubspaceNs282 w f) : WittSubspaceNs282 w fun v => -f v := fun v core_arithmetic_eq_lem_15176 =>
  ⟨(h v core_arithmetic_eq_lem_15176).1.neg, (norm_neg _).trans_le (h v core_arithmetic_eq_lem_15176).2.1, fun Δ => by simpa [fderiv_fun_neg] using (h v core_arithmetic_eq_lem_15176).2.2 Δ⟩
theorem core_arithmetic_prop_lem_8 {ι : Type} (s : Finset ι) {G : ι → complexAnalyticDef_90 g → ℂ} (h : ∀ i, WittSubspaceNs282 w (G i)) :
    WittSubspaceNs282 (fun v => s.card * w v) fun v => ∑ i ∈ s, G i v := by
  induction s using Finset.cons_induction_on with
  | empty => simpa using const (g := g) tm 0
  | cons i s hi ih => exact congr tm (mono tm (add tm (h i) ih) fun v _ => by
      rw [Finset.card_cons]; push_cast; linarith) fun v _ => by rw [Finset.sum_cons]

theorem CombinatoricsGraphNs978.matrix_linear_eq_lem_192 {κ : ℝ} (hκ : κ ≤ polynomial_rings_eq_lem_2 g) (h : ∀ i j, WittSubspaceNs282 (fun v => κ * ((polynomial_rings_eq_lem_2 g : ℝ) ^ n * ((polynomialRingsDef_766 v i i ^ 2) ^ a *
    (polynomialRingsDef_766 v j j ^ 2) ^ b))) fun v => F v i j) (l : n + 1 ≤ n' := by norm_num) : CombinatoricsGraphNs978 n' a b F := fun i j =>
  mono tm (h i j) fun v _ => by
    have := (combinatorics_graph_le_lem_1456 g).2
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (zpow_le_zpow_right₀ (by linarith) l)) (by positivity)
    rw [zpow_add_one₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hκ (by positivity)
theorem CombinatoricsGraphNs978.le (h : CombinatoricsGraphNs978 n a b F) (l : n + 1 ≤ n' := by norm_num) : CombinatoricsGraphNs978 n' a b F :=
  .matrix_linear_eq_lem_192 tm (κ := 1) (by linarith [(combinatorics_graph_le_lem_1456 g).2]) (fun i j => by simpa only [one_mul] using h i j) l
theorem CombinatoricsGraphNs978.add (h : CombinatoricsGraphNs978 n a b F) (h' : CombinatoricsGraphNs978 n a b F') (l : n + 1 ≤ n' := by norm_num) : CombinatoricsGraphNs978 n' a b fun v => F v + F' v :=
  .matrix_linear_eq_lem_192 tm (κ := 2) (by linarith [(combinatorics_graph_le_lem_1456 g).2]) (fun i j => mono tm (EuclideanPlaneR2.add tm (h i j) (h' i j)) fun _ _ =>
    (two_mul _).ge) l
theorem CombinatoricsGraphNs978.core_arithmetic_prop_lem_12 (h : CombinatoricsGraphNs978 n a b F) (h' : CombinatoricsGraphNs978 n a b F') (l : n + 1 ≤ n' := by norm_num) : CombinatoricsGraphNs978 n' a b fun v => F v - F' v := by
  simpa only [sub_eq_add_neg] using h.add tm (F' := fun v => -F' v) (fun i j => mvpoly_poly_eq_lem_14 (h' i j)) l
theorem CombinatoricsGraphNs978.mul {b' m : ℤ} (h : CombinatoricsGraphNs978 n a b F) (h' : CombinatoricsGraphNs978 n' b' c F') (l : n + n' + 1 ≤ m := by norm_num)
    (e : b + b' = 0 := by norm_num) : CombinatoricsGraphNs978 m a c fun v => F v * F' v :=
  .matrix_linear_eq_lem_192 tm (combinatorics_graph_le_lem_1456 g).1 (fun i j => mono tm (core_arithmetic_prop_lem_8 tm Finset.univ fun k => mono tm (EuclideanPlaneR2.mul tm (h i k) (h' k j))
    (w' := fun v => 2 * ((polynomial_rings_eq_lem_2 g : ℝ) ^ (n + n') * ((polynomialRingsDef_766 v i i ^ 2) ^ a * (polynomialRingsDef_766 v j j ^ 2) ^ c))) fun v core_arithmetic_eq_lem_15176 => by
      have := (combinatorics_graph_le_lem_1456 g).2
      rw [mul_mul_mul_comm, ← zpow_add₀ (by positivity), mul_assoc, ← mul_assoc (_ ^ b),
        ← zpow_add₀ (pow_pos (core_arithmetic_le_lem_3516 core_arithmetic_eq_lem_15176 k).1 2).ne', e, zpow_zero, one_mul]) fun v _ => by
      rw [Finset.card_fin, ← mul_assoc, mul_comm _ (2 : ℝ)]) l
theorem CombinatoricsGraphNs978.up (h : CombinatoricsGraphNs978 n a b F) : CombinatoricsGraphNs978 (n + 2) a (b + 1) F := fun i j => mono tm (h i j) fun v core_arithmetic_eq_lem_15176 => by
  have := (combinatorics_graph_le_lem_1456 g).2
  rw [zpow_add₀ (by positivity), zpow_add_one₀ (pow_pos (core_arithmetic_le_lem_3516 core_arithmetic_eq_lem_15176 j).1 2).ne', ← mul_assoc (_ ^ a), mul_mul_mul_comm]
  exact le_mul_of_one_le_right (by positivity) (core_arithmetic_le_lem_3516 core_arithmetic_eq_lem_15176 j).2
theorem CombinatoricsGraphNs978.up' (h : CombinatoricsGraphNs978 n a b F) : CombinatoricsGraphNs978 (n + 2) (a + 1) b F := (h.T.up tm).T

end EuclideanPlaneR2
end CoreArithmeticNs1418.P
