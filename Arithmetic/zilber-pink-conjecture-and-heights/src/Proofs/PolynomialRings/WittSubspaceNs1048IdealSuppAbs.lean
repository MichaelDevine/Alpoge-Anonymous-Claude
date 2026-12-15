module
public import Proofs.MatrixLinear.WittSubspaceNs1048CommWittSubspaceFacPart2
import Proofs.MatrixLinear.MatrixLinearSaturationNsRingWittSubspaceEqPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

variable (p) in
def IsIdealSuppAbsExistsPred (c : ℝ) (Q : CoreArithmeticNs16 K dep) : Ideal (CoreArithmeticNs16 K dep) :=
  Ideal.span {x | ∃ I : CombinatoricsGraphNs4 dep, deg_ne_lem p 1 I ≤ c ∧ x = D p K I Q}

theorem supp_abs_exists_lem_2 [CharP K p] [Infinite K] {y : ConvexMeasureNs106 dep} (hy : y.1.2 + 1 = dep y.1.1)
    (hy0 : y.1.2 ≠ 0)
    {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ submoduleAbsDef_16 p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ IsIdealSuppAbsExistsPred p 1 Q ∧
      Q₁ ∈ supported K {u : ConvexMeasureNs106 dep | u ≠ y} := by
  open MatrixLinearSaturationNs in
  obtain ⟨x, hx, hxp⟩ := polynomial_rings_ne_zero_lem_2 (p := p) (K := K) hy hy0
  have hdx : deg_ne_lem p 1 (Finsupp.single x 1) = val_iff_lem_160 p x := by simp [polynomial_rings_eq_lem_1690]
  let T := conj K y (D p K (Finsupp.single x 1))
  have hT : CoreArithmeticNs1322 T := matrix_linear_prop_lem_410 hy x
  have h_prime_mem_hyp_6 (g : Polynomial (MatrixLinearNs2764 K y)) : T^[p] g = Polynomial.derivative g := by
    rw [← mvpoly_poly_deriv_eq_lem_186 g, matrix_linear_eq_lem_9446, hxp, mvpoly_poly_deriv_eq_lem_212]
  have core_arithmetic_le_of_exp_norm_lem (i : ℕ) : T^[i] (θ K y Q) = θ K y ((D p K (Finsupp.single x 1) ^ i) Q) :=
    matrix_linear_eq_lem_9446 _ i Q
  have core_arithmetic_eq_zero_lem_46 : θ K y Q ≠ 0 := fun h => hQ (by simpa [h] using (mvpoly_poly_abs_eq_lem_4 (y := y) Q).symm)
  have IsPolyCoeffNatDegLePred6 : ((θ K y Q).natDegree : ℝ) ≤ γ := by
    obtain ⟨a, ha⟩ := support_nonempty.2 fun h =>
      core_arithmetic_eq_zero_lem_46 (Polynomial.leadingCoeff_eq_zero.1 (ZeroMemClass.coe_eq_zero.1 h))
    have h1 := supp_iff_lem_32.1 (coeff_mem_lem_10 hγ (θ K y Q).natDegree) a ha
    have h2 := witt_subspace_le_lem_98 (p := p) (ω := 1) (fun _ => zero_le_one) a
    simp only [h1, Pi.one_apply, prime_eq_lem_236 hy, one_mul, mul_one] at h2
    linarith
  have hlt : (θ K y Q).natDegree < p := by exact_mod_cast IsPolyCoeffNatDegLePred6.trans_lt hp
  haveI : CharP (MatrixLinearNs2764 K y) p := charP_of_injective_algebraMap' K p
  refine ⟨((Matrix.of fun i k : Fin ((θ K y Q).natDegree + 1) => (T^[i] (θ K y Q)).coeff k).det :
    CoreArithmeticNs16 K dep), ∑ i : Fin ((θ K y Q).natDegree + 1), (γ - i * val_iff_lem_160 p x - i), fun h =>
    hT.det_ne_zero_of_fin_place_matrix_lem h_prime_mem_hyp_6 core_arithmetic_eq_zero_lem_46 hlt (ZeroMemClass.coe_eq_zero.1 h), ?_, ?_, ?_, Subtype.property _⟩
  · rw [← Subalgebra.coe_val, AlgHom.map_det]
    refine det_sum_mem_of_matrix_lem (c := fun k => (k : ℝ)) fun i k => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Subalgebra.coe_val, core_arithmetic_le_of_exp_norm_lem]
    convert coeff_mem_lem_10 (y := y) (matrix_linear_mem_lem_1808 hγ (Finsupp.single x 1) i) k using 2
    simp [hdx, prime_eq_lem_236 hy]
  · have h_le_hyp_8336 : 0 ≤ γ := (Nat.cast_nonneg _).trans IsPolyCoeffNatDegLePred6
    refine (Finset.sum_le_card_nsmul _ _ γ fun i _ => ?_).trans ?_
    · nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), (witt_subspace_le_lem_354 (p := p) x).le]
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_8336
  · obtain ⟨g, hg⟩ := matrix_det_eq_of_nat_deg_lem fun i : Fin ((θ K y Q).natDegree + 1) =>
      hT.matrix_coeff_nat_deg_le_lem_2 (θ K y Q) i
    have he := congrArg (ε K y) hg
    rw [mvpoly_poly_eq_lem_1474, map_sum] at he
    rw [he]
    refine Ideal.sum_mem _ fun i _ => ?_
    simp only [map_smul, core_arithmetic_le_of_exp_norm_lem, mvpoly_poly_abs_eq_lem_4]
    refine Ideal.mul_mem_left _ _ (ideal_abs_exists_lem_30 _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := by exact_mod_cast (Nat.lt_succ_iff.1 i.2).trans hlt.le
    rw [hdx]
    nlinarith [(witt_subspace_le_lem_354 (p := p) x).le]

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
