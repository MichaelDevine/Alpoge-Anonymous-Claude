module
public import Proofs.MatrixLinear.WittSubspaceNs1048CommWittSubspaceFac
import Proofs.MatrixLinear.MatrixLinearSaturationNsRingWittSubspaceEq

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

variable (p) in
def IsIdealSuppAbsExistsPred (c : ℝ) (Q : CoreArithmeticNs16 K dep) : Ideal (CoreArithmeticNs16 K dep) := Ideal.span {x | ∃ I : CombinatoricsGraphNs4 dep, deg_ne_lem p 1 I ≤ c ∧ x = D p K I Q}

theorem supp_abs_exists_lem_2 [CharP K p] [Infinite K] {y : ConvexMeasureNs106 dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleAbsDef_16 p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ submoduleAbsDef_16 p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ IsIdealSuppAbsExistsPred p 1 Q ∧
      Q₁ ∈ supported K {u : ConvexMeasureNs106 dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := MatrixLinearSaturationNs.polynomial_rings_ne_zero_lem_2 (p := p) (K := K) hy hy0
  set E := D p K (Finsupp.single x 1) with hE
  set f := MatrixLinearSaturationNs.θ K y Q with hf
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hQ (by rw [← MatrixLinearSaturationNs.mvpoly_poly_abs_eq_lem_4 (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * val_iff_lem_160 p y = 1 := by rw [MatrixLinearSaturationNs.prime_eq_lem_236 hy, Pi.one_apply, one_mul]
  have hdx : deg_ne_lem p 1 (Finsupp.single x 1) = val_iff_lem_160 p x := by
    rw [MatrixLinearSaturationNs.polynomial_rings_eq_lem_1690, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : CoreArithmeticNs16 K dep) ≠ 0 := fun h =>
      core_arithmetic_eq_zero_lem_46 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := supp_iff_lem_32.1 (MatrixLinearSaturationNs.coeff_mem_lem_10 hγ f.natDegree) a ha
    have h2 := witt_subspace_le_lem_98 (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have core_arithmetic_prop_of_abs_lem_6 : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (MatrixLinearSaturationNs.MatrixLinearNs2764 K y) p := charP_of_injective_algebraMap (algebraMap K (MatrixLinearSaturationNs.MatrixLinearNs2764 K y)).injective p
  have h_eq_hyp_6180 : MatrixLinearSaturationNs.CoreArithmeticNs1322 (MatrixLinearSaturationNs.conj K y E) := MatrixLinearSaturationNs.matrix_linear_prop_lem_410 hy x
  have witt_subspace_prop_of_mvpoly_poly_lem_138 (g : Polynomial (MatrixLinearSaturationNs.MatrixLinearNs2764 K y)) : (MatrixLinearSaturationNs.conj K y E)^[p] g = Polynomial.derivative g := by
    rw [← MatrixLinearSaturationNs.mvpoly_poly_deriv_eq_lem_186 g, MatrixLinearSaturationNs.matrix_linear_eq_lem_9446, hxp, MatrixLinearSaturationNs.mvpoly_poly_deriv_eq_lem_212]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((MatrixLinearSaturationNs.conj K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : MatrixLinearSaturationNs.MatrixLinearNs2764 K y), ∑ i : Fin (f.natDegree + 1), (γ - i * val_iff_lem_160 p x - i), ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => h_eq_hyp_6180.det_ne_zero_of_fin_place_matrix_lem witt_subspace_prop_of_mvpoly_poly_lem_138 core_arithmetic_eq_zero_lem_46 core_arithmetic_prop_of_abs_lem_6 (Subtype.ext h)
  · have diff_det_eq_of_matrix_lem_6 : ((M.det : MatrixLinearSaturationNs.MatrixLinearNs2764 K y) : CoreArithmeticNs16 K dep) = ((MatrixLinearSaturationNs.MatrixLinearNs2764 K y).val.mapMatrix M).det :=
      AlgHom.map_det (MatrixLinearSaturationNs.MatrixLinearNs2764 K y).val M
    rw [diff_det_eq_of_matrix_lem_6]
    refine MatrixLinearSaturationNs.det_sum_mem_of_matrix_lem (c := fun k => (k : ℝ)) fun i k => ?_
    have := MatrixLinearSaturationNs.coeff_mem_lem_10 (y := y) (MatrixLinearSaturationNs.matrix_linear_mem_lem_1808 hγ (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← MatrixLinearSaturationNs.matrix_linear_eq_lem_9446] at this
  · have h_le_hyp_8336 : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * val_iff_lem_160 p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (witt_subspace_le_lem_354 (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := MatrixLinearSaturationNs.matrix_det_eq_of_nat_deg_lem fun i : Fin (f.natDegree + 1) => h_eq_hyp_6180.matrix_coeff_nat_deg_le_lem_2 f i
    rw [← MatrixLinearSaturationNs.mvpoly_poly_eq_lem_1474, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, MatrixLinearSaturationNs.matrix_linear_eq_lem_9446, MatrixLinearSaturationNs.mvpoly_poly_abs_eq_lem_4]
    refine Ideal.mul_mem_left _ _ (MatrixLinearSaturationNs.ideal_abs_exists_lem_30 _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans core_arithmetic_prop_of_abs_lem_6.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (witt_subspace_le_lem_354 x).le

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
