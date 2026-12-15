import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1934
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.WittSubspace.KAbs16
import Proofs.MatrixLinear.MatrixLinearNs2118CoreArithmeticIff

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188
open PureShimura PureShimuraBounds.K Matrix MvPolynomial PureShimura.PolynomialRingsNs1568.K PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
open CoreArithmeticNs3740 (CoreArithmeticStepNs2)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_856 {κ : Type} {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (t : ℂ) (x : κ → ℂ) : eval (t • x) P = t ^ j * eval x P :=
  W.ArtinGaloisNs3004.artin_galois_le_lem_3452 (RingHom.id ℂ) h t x
theorem IsSubmoduleIffPred : IsFinrankPrimeValExistsPred := fun Y κ _ S s d R b n l h => by
  classical
  choose t t0 ta using fun y : S => (h y y.2).2
  obtain ⟨x, hx⟩ : ∃ x : S → κ → ℂ, ∀ y, x y = t y • s y := ⟨_, fun _ => rfl⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card κ) 0 := ⟨n⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) d 0 := ⟨l⟩
  have : ∀ y, LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 b) (x y) 0 := fun y => ⟨fun i => hx y ▸ ta y i.1⟩
  have k : IsArtinGaloisEqPred1512 (A 1 R) fun p : κ → ℂ => ∀ j : ℕ, j ≤ d → ∀ c : CoreArithmeticNs2062 κ d → ℂ, (∀ m, c m ≠ 0 → Finsupp.weight 1 (mvpolyPolyDef_182 m) = j) →
      (∀ y, eval (x y) (combinatorics_graph_eq_lem_5482 c) = 0) → eval p (combinatorics_graph_eq_lem_5482 c) = 0 := polynomial_rings_prop_of_abs_lem_6 b
  intro _ p _ p' e H j hj P hP v
  have q := mvpoly_poly_coeff_mem_lem_2 (hP.totalDegree_le.trans hj)
  refine q ▸ k () p () p' e (fun j hj c u v => ?_) j hj _ (fun m a => hP a) fun y => ?_
  · have hc : (combinatorics_graph_eq_lem_5482 c).IsHomogeneous j := fun μ a => by
      obtain ⟨m, rfl⟩ : μ ∈ Set.range (mvpolyPolyDef_182 : CoreArithmeticNs2062 κ d → _) := by_contra fun z => a (mvpoly_poly_coeff_eq_zero_lem_10 c z)
      exact u m (coeff_eq_zero_lem_318 c m ▸ a)
    refine H j hj _ hc fun y hy => ?_
    have := v ⟨y, hy⟩
    rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_856 hc] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (t0 _))
  · rw [q, hx, polynomial_rings_eq_of_mvpoly_poly_lem_856 hP, v y y.2, mul_zero]

variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {k j : ℕ} {κ : Type} {s : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ}
theorem mvpoly_poly_abs_mem_lem_8 (h : ∀ i, CoreArithmeticStepNs2 D Γ 1 k (s · i)) {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous j) : CoreArithmeticStepNs2 D Γ 1 (k * j) fun y => eval (s y) P := by
  refine core_arithmetic_iff_lem_556.2 ⟨?_, fun γ hγ y hy => ?_⟩
  · clear hP
    induction P using MvPolynomial.induction_on with
    | C r => simpa using (show (fun _ => r) ∈ D.IsNormAbsExistsPred8 from (CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).algebraMap_mem _)
    | add p q hp hq => simp only [map_add]; exact (CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).add_mem hp hq
    | mul_X p o hp => simp only [map_mul, eval_X]; exact (CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).mul_mem hp (core_arithmetic_iff_lem_556.1 (h o)).1
  · rw [show s (arithmeticAction γ y) = D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) y ^ k • s y from funext fun i => (core_arithmetic_iff_lem_556.1 (h i)).2 γ hγ y hy, polynomial_rings_eq_of_mvpoly_poly_lem_856 hP, pow_mul]
theorem schemes_curves_eq_zero_of_diff_on_diff_lem (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : D.ComplexAnalyticNs154 f) (h' : D.ComplexAnalyticNs154 g) (e : ∀ y ∈ D.X, f y * g y = 0) :
    (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, g y = 0 := by
  obtain ⟨β, hβ⟩ := (matrix_linear_le_of_matrix_lem_2 D).1
  obtain ⟨cd, c⟩ := PolynomialRingsNs1568.K.ex matrix_linear_le_of_matrix_lem_2 hβ
  exact c.schemes_curves_eq_zero_of_diff_on_diff_lem h h' e
theorem polynomial_rings_eq_lem_4330 : IsPolynomialRingsEqPred1456 := fun matrix_linear_le_of_matrix_lem_2 artin_galois_eq_lem_4524 D Γ k κ _ s Δ d R S matrixLinearDef_1608 b n l hd fs matrixDetMatrixDef_20 ind ap core_arithmetic_eq_lem_9302 => by
  have H := artin_galois_eq_lem_4524 (W.deriv_eq_zero_lem D) (Δ * (k + 1) ^ W.deriv_eq_zero_lem D) _ κ D.X s
    (fun j j' P P' a a' e => schemes_curves_eq_zero_of_diff_on_diff_lem matrix_linear_le_of_matrix_lem_2 (mvpoly_poly_abs_mem_lem_8 fs a).1.1 (mvpoly_poly_abs_mem_lem_8 fs a').1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy))
    (fun j m P a i => (matrixDetMatrixDef_20 (k * j) m (fun y i => eval (s y) (P i)) (fun i => mvpoly_poly_abs_mem_lem_8 fs (a i)) i).trans (by
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _))) ind
  intro _ p _ p' e z
  exact H p' fun j hj P hP v => IsSubmoduleIffPred _ κ S s d R b n l ap () p () p' e
    (fun j hj P hP v => z j P hP (core_arithmetic_eq_lem_9302 j hj _ (mvpoly_poly_abs_mem_lem_8 fs hP) v)) j (hj.trans hd) P hP fun y hy => v y (matrixLinearDef_1608 hy)

end PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188
