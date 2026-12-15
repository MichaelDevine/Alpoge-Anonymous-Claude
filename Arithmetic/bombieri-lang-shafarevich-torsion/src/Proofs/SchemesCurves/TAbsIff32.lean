import Proofs.CoreArithmetic.CoreArithmeticNs2794MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs410SumProdEq
import Proofs.WittSubspace.TAbelianHeightsNs22
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182
import Proofs.MatrixLinear.KArtinGaloisEq

namespace SchemesCurvesNs286.T

open CategoryTheory AlgebraicGeometry Matrix ArtinGaloisNs790 CoreArithmeticNs1168.K PolynomialRingsNs410 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {B : SchemesCurvesNs602 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ SchemesCurvesNs36.ArtinGaloisNs1088 B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}

theorem abs_iff_lem_32 {x : V (Fin g)} : x ∈ CoreArithmeticNs1946 g ↔ ∃ l, x = polynomial_rings_ne_zero_of_matrix_abs_lem l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]⟩

def IsSchemesCurvesIffPred24 (g : ℕ) : PolynomialRingsStruct384 (Fin g) →+ V (Fin g) := AddMonoidHom.mk' linear_recurrence_eq_of_computable_lem fun a b => by ext <;> simp [linear_recurrence_eq_of_computable_lem]

theorem schemes_curves_iff_lem_218 {n : ℕ} {a : PolynomialRingsStruct384 (Fin g)} : n • linear_recurrence_eq_of_computable_lem a ∈ CoreArithmeticNs1946 g ↔ n • a ∈ MatrixLinearNs2444 _ := by
  rw [CoreArithmeticNs2794.core_arithmetic_iff_lem_564, ← abs_iff_lem_32]
  exact iff_of_eq (congrArg _ (map_nsmul (IsSchemesCurvesIffPred24 g) n a).symm)

theorem schemes_curves_iff_lem_238 {a : PolynomialRingsStruct384 (Fin g)} : linear_recurrence_eq_of_computable_lem a ∈ CoreArithmeticNs1946 g ↔ a ∈ MatrixLinearNs2444 _ := by simpa using schemes_curves_iff_lem_218 (n := 1)

theorem schemes_curves_exists_lem_32 {n : ℕ} (hn : n ≠ 0) {x : V (Fin g)} (h : n • x ∈ CoreArithmeticNs1946 g) : ∃ a, linear_recurrence_eq_of_computable_lem a = x := by
  obtain ⟨l, hl⟩ := abs_iff_lem_32.1 h
  exact CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem schemes_curves_mem_lem_298 {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l ∈ CoreArithmeticNs1946 g, U l ∈ CoreArithmeticNs1946 g) :
    ∃ U' : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g), (∀ a, linear_recurrence_eq_of_computable_lem (U' a) = U (linear_recurrence_eq_of_computable_lem a)) ∧ ∀ l ∈ MatrixLinearNs2444 _, U' l ∈ MatrixLinearNs2444 _ := by
  choose f hf using fun a : PolynomialRingsStruct384 (Fin g) => show ∃ b, IsSchemesCurvesIffPred24 g b = U (IsSchemesCurvesIffPred24 g a) by
    obtain ⟨m, m0, hm⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    exact schemes_curves_exists_lem_32 m0 (map_nsmul U m _ ▸ h _ (schemes_curves_iff_lem_218.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => CoreArithmeticNs2794.inj_eq_lem_52 (show IsSchemesCurvesIffPred24 g _ = IsSchemesCurvesIffPred24 g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => schemes_curves_iff_lem_238.1 ?_⟩
  exact (congrArg (· ∈ CoreArithmeticNs1946 g) (hf l)).mpr (h _ (schemes_curves_iff_lem_238.2 hl))

open CoreArithmeticNs2794 in
theorem schemes_curves_eq_lem_2934 (h : MatrixLinearNs1282 Ω) {n : ℕ} (hn : n ≠ 0) {U : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ MatrixLinearNs2444 _ → U a - a ∈ MatrixLinearNs2444 _) {a : PolynomialRingsStruct384 (Fin g)} (ha : n • a ∈ MatrixLinearNs2444 _) :
    CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (U a)) = CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := core_arithmetic_eq_lem_23332 ha hμ
  have := (polynomial_rings_eq_lem_4538 h one_ne_zero).convex_measure_exists_lem_240 ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + IsMatrixSumEqPred2 a ((2 * n) • l) = 2 * (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [IsMatrixSumEqPred2, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), PolynomialRingsNs1402.torus_fourier_ne_zero_lem, one_mul]

end SchemesCurvesNs286.T
