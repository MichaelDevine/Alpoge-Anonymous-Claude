import Proofs.CoreArithmetic.MatrixLinearNs1270PolyExistsPred2
import Proofs.MatrixLinear.MatrixLinearNs812FinrankIff
import Proofs.CoreArithmetic.CoreArithmeticNs170CoreArithmeticIff
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs812
open Matrix MatrixLinearNs642.B Module
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 IsMultiplicativeSpectrumPoint PolynomialRingsNs660 absDef_314 artinGaloisDef_132 combinatoricsGraphDef_32 toR TensorLiouvilleNs68)
open CoreArithmeticNs170 in
theorem core_arithmetic_prop_of_tendsto_lem_2 (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (m0 : MatrixLinearNs14) (k : K) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) {D D' : PolynomialRingsNs280} {T : MatrixLinearNs1490 D} {T' : MatrixLinearNs1490 D'} {σ U α y u y₁ v}
    (pa : Pair T T') (r : PolynomialRingsNs756 D D' U α y y₁) (m : T.SchemesCurvesNs244 σ y y u) (m' : T'.SchemesCurvesNs244 σ y₁ y₁ v) : IsMatrixMatrixExistsPred14 u v U α α := by
  obtain ⟨E, e, P, h, i, co⟩ := pa
  obtain ⟨g1, -, coreArithmeticDef_2204⟩ := complex_analytic_eq_lem_166 D D' E e h
  obtain ⟨G, g⟩ := g1 U α
  obtain ⟨u', w, -⟩ := (m0 D T σ y y u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ y₁ y₁ v m').1
  have mp := (i σ _ _ fun N => matrixLinearDef_486 e (u N) (v N)).2 ⟨y, y, u, y₁, y₁, v, m, m', rfl, rfl, fun _ _ => artin_galois_eq_lem_6518⟩
  have c := ArtinGaloisNs1886.matrix_linear_prop_lem_760 linear_recurrence_eq_lem_228 core_arithmetic_le_lem_6338 m0 k matrix_linear_le_lem_368 co mp (((coreArithmeticDef_2204 U α G g).2.2 y y₁).2 r)
  rw [matrix_linear_iff_lem_410 (P.wf _ _ _ _ mp).2.2.2.1, polynomial_rings_eq_lem_3518] at c
  refine (matrix_linear_iff_lem_916 w.c w'.c).2 fun z a => And.right (a := artinGaloisDef_8 u *ᵥ z ∈ matrixLinearDef_1608 U) ?_
  rw [← core_arithmetic_iff_lem_832 g, ← abs_eq_lem_874]
  exact c _ ((core_arithmetic_iff_lem_832 g).2 ⟨a, rfl⟩)

theorem artin_galois_eq_lem_3092 (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (m0 : MatrixLinearNs14) (k : K) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) (sp : IsMatrixLinearExistsPred538) (matrix_linear_le_lem_2338 : IsPolynomialRingsExistsPred170) (mvpolyPolyIdealDef_138 : MatrixLinearNs1270) : MatrixLinearNs1270.IsCoreArithmeticEqPred2504 := by
  rintro S D g U ρ σ y u τ v ⟨r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, r, val_fld_864, prop_fld_2136⟩ m m' c
  obtain ⟨E, _, π, s⟩ := sp g
  obtain ⟨b, rfl, h⟩ := matrix_linear_exists_lem_520 s
  obtain ⟨T, t, ex⟩ := matrix_linear_le_lem_2338 g E _ π s
  obtain ⟨w, submodule_eq_lem_196, a⟩ := ex σ τ τ v m' c
  obtain ⟨l, hl⟩ := (core_arithmetic_le_lem_14 ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.lin_indep_inj_eq_lem_2)
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin E.n) (Fin D.n) ℚ, ∀ x ∈ U, core_arithmetic_le_lem_14 ℚ b (α *ᵥ x) = ρ x := ⟨LinearMap.toMatrix' (l ∘ₗ ρ), fun x p => by
    obtain ⟨z, q⟩ := h.matrix_linear_exists_lem_398 (matrix_linear_le_lem_1950 x p).1
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, ← q]
    exact congrArg _ (LinearMap.congr_fun hl z)⟩
  have e' : ∀ z ∈ matrixLinearDef_666 U, core_arithmetic_le_lem_14 ℝ b (submoduleMatrixMatrixDef_2 α *ᵥ z) = r z := fun z => matrix_linear_eq_lem_8380 (f := core_arithmetic_le_lem_14 ℝ b ∘ₗ (submoduleMatrixMatrixDef_2 α).mulVecLin) fun x p => by
    rw [val_fld_864, ← e x p, inj_eq_lem_406, matrix_eq_lem_522]; rfl
  obtain ⟨d, A₀, B₀, d0, eA, eB, q⟩ := core_arithmetic_prop_of_tendsto_lem_2 linear_recurrence_eq_lem_228 core_arithmetic_le_lem_6338 m0 k matrix_linear_le_lem_368 complex_analytic_eq_lem_166 (α := α) (mvpolyPolyIdealDef_138 g E _ π s T t D _)
    ⟨r1, h.bij.1 r2, fun x p => ⟨fun x' p' => h.lin_indep_inj_eq_lem_2 (by rw [h.matrix_linear_le_of_matrix_lem_2, e x p, e x' p', e _ (r1.1.2.1 x p x' p'), (matrix_linear_le_lem_1950 x p).2 x' p']),
      h.lin_indep_inj_eq_lem_2 (smul_right_injective _ (two_ne_zero (α := ℝ)) (by
        have o : matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 U := Submodule.subset_span ⟨x, p, rfl⟩
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [e' _ (r1.1.2.2 x p), ← prop_fld_2136 _ o, h.matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_522, e' _ o, h.artinGaloisDef_132 τ r2, smul_sub, smul_mul_assoc, mul_smul_comm]))⟩⟩ m submodule_eq_lem_196
  obtain ⟨u', wf, -⟩ := (m0 D (matrixLinearDef_1564 (S.C D)) σ y y u m).1
  refine ⟨d, d0, fun N o x x' A B p p' z hA hB => ?_⟩
  · refine MatrixLinearNs2372.PolynomialRingsNs244.polynomial_rings_dvd_lem_58 (a N o (A₀ *ᵥ x) A _ (by rw [hA, matrix_linear_eq_of_matrix_lem_368 eA, map_smul, e _ p]) (matrix_linear_eq_lem_8846 _))
      (MatrixLinearNs2372.PolynomialRingsNs244.matrix_linear_prop_of_matrix_lem_262 ?_ (MatrixLinearNs2372.PolynomialRingsNs244.polynomial_rings_eq_lem_5264 _ _))
    obtain rfl : B = core_arithmetic_le_lem_14 ℤ b (B₀ *ᵥ x') := core_arithmetic_exists_lem_626 (by rw [hB, matrix_linear_eq_lem_8846, matrix_linear_eq_of_matrix_lem_368 eB, map_smul, e _ p'])
    have j : ∀ i, (N : ℤ) ∣ (w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x') i := fun i => by
      rw [show w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x' = (w N * A₀ - B₀ * u N) *ᵥ x + B₀ *ᵥ ((u N - u (d * N)) *ᵥ x + (u (d * N) *ᵥ x - x')) by
        simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]; abel]
      refine dvd_add (q N o x p i) (Finset.dvd_sum (s := Finset.univ) (f := fun j => B₀ i j * _) fun j _ => Dvd.dvd.mul_left ?_ _)
      exact dvd_add (Finset.dvd_sum (s := Finset.univ) (f := fun l => (u N - u (d * N)) j l * x l) fun l _ =>
        ((wf.core_arithmetic_ne_zero_lem_468 N _ (Nat.mul_pos d0 o) (Dvd.intro_left _ rfl)).1 j l).mul_right _)
        ((Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)).trans (z j))
    intro i i'
    rw [← map_sub, witt_subspace_eq_lem_3044, Matrix.sum_apply]
    exact Finset.dvd_sum fun l _ => (j l).mul_right _

end PureShimura.MatrixLinearNs806.MatrixLinearNs812
