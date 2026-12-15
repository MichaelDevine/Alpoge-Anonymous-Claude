import Proofs.CoreArithmetic.ArtinGaloisNs2270MvpolyPolyCard
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.ArtinGalois.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
namespace PureShimuraBounds.ArtinGaloisNs2270
open PureShimura
variable {D : PolynomialRingsNs280} {R j k : ℕ} {z : ℂ}
theorem IsMatrixLinearLePred {P : ℕ → Prop} (h : ∃ c ≤ A j (A k R), P c) {i : ℕ} (e : j + k ≤ i := by decide) : ∃ c ≤ A i R, P c :=
  h.imp fun _ h => ⟨up (h.1.trans_eq core_arithmetic_le_lem_2860) e, h.2⟩
theorem mvpoly_poly_le_of_submodule_lem {P : ℕ → Prop} (h : ∃ c ≤ A j R, P c) (e : j ≤ k := by decide) : ∃ c ≤ A k R, P c := h.imp fun _ h => ⟨up h.1 e, h.2⟩
theorem convexMeasureDef_642 {P : ℕ → Prop} (h : ∃ c ≤ R, P c) : ∃ c ≤ A k R, P c := h.imp fun _ h => ⟨IsIdealAbsExistsPred h.1, h.2⟩
theorem core_arithmetic_eq_lem_17296 {R' : ℕ} (h : PolynomialRingsNs410 R z) (e : R ≤ R') : PolynomialRingsNs410 R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans e, fun i => (h.2.2.1 i).trans (by exact_mod_cast e), h.2.2.2⟩
theorem det_le_lem_40 (B : ContainsSpecialLinear R) (h : MatrixLinearNs466 D R) : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ A 6 R := (det_le_lem_42 h.2).trans
  (core_arithmetic_le_lem_90 B (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B (IsIdealAbsExistsPred h.1)) (tensorPower B (core_arithmetic_le_lem_90 B (IsIdealAbsExistsPred h.1) (core_arithmetic_le_lem_90 B (IsIdealAbsExistsPred h.1) (core_arithmetic_le_lem_90 B (IsIdealAbsExistsPred le_rfl) (IsIdealAbsExistsPred le_rfl)))) (IsIdealAbsExistsPred h.1)))
end PureShimuraBounds.ArtinGaloisNs2270
