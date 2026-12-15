import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.ArtinGalois.CLinearRecurrenceLe
set_option autoImplicit false
namespace UniformPoints2.CoreArithmeticNs3826.C
open Set UniformBounds UniformPoints2.C
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)

theorem matrix_linear_iff_lem_1256 (matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4) (fin : UniformBounds.IsMvpolyPolyMatrixEventuallyPred) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (rel : UniformBounds.MvpolyPolyStruct108) : UniformPoints2.C.IsAbsIffPred34 := by
  intro k K _ _ _ _ h_step_hyp_36402 σ _ _ z D polynomial_rings_iff_lem_218
  classical
  have mem : ∀ μ m g, g ∈ submoduleAbsDef_18 D μ m ↔ MatrixLinearNs556 D μ m (fun _ => 1) g := fun μ m g => by
    obtain ⟨U, hU⟩ := (matrix_linear_eq_lem_10120 k K h_step_hyp_36402 σ z D polynomial_rings_iff_lem_218 μ m fun _ => 1).1
    exact ⟨fun h => (hU g).1 (Submodule.span_le.2 (fun a p => (hU a).2 p) h), fun h => Submodule.subset_span h⟩
  refine ⟨fun μ m => ⟨mem μ m, fun ⟨T, hT⟩ => ?_, fun p g h O o π u => ?_, fun p n a => ⟨p, linear_recurrence_le_lem polynomial_rings_iff_lem_218.tb n a⟩⟩, fun ι _ b w polynomial_rings_lt_lem_158 => ⟨?_, fun h i => (mem _ _ _).2 fun O o => ?_⟩,
    fun F τ _ _ _ _ _ _ y D' f => ?_⟩
  · obtain ⟨δ, δ0, c, n, ν, h⟩ := fin k K h_step_hyp_36402 σ z D polynomial_rings_iff_lem_218 _ fun i => (T.equivFin.symm i : K)
    refine artin_galois_prop_of_abs_lem (((Submodule.fg_span ((finite_range z).insert 1)).pow _).mul (Submodule.fg_span (finite_range ν))) (pow_ne_zero _ δ0) fun g p => h m m g fun O o => ?_
    exact (((matrix_linear_eq_lem_10120 k K h_step_hyp_36402 σ z D polynomial_rings_iff_lem_218 μ m fun _ => 1).2.2 g ((mem _ _ _).1 p)).2.2 _ (fun i => (T.equivFin.symm i : K))
      (fun O o q => hT O o fun t a => by simpa using q (T.equivFin ⟨t, a⟩)) O o).mono (one_mul _).le
  · obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (ex m (p O))
    rw [e, pow_add, ← mul_assoc, mul_comm]
    exact ((mem _ _ _).1 h O o π u).smul (by rw [mul_one, map_pow]; exact pow_le_one' u.2.1.le d)
  · refine ⟨((finite_range z).union (finite_range b)).toFinset, fun O _ h => max_eq_left (Nat.sInf_le ⟨one_pos, fun i π _ => ⟨z, fun j => h _ (by simp), ?_⟩⟩)⟩
    rw [ceilDiv_one, Nat.sub_self, pow_zero, mul_one, IsDerivExistsPred14, show (Matrix.of fun a c => D a (z c)) = 1 from Matrix.ext fun a c => (polynomial_rings_iff_lem_218.dual a c).trans Matrix.one_apply.symm,
      Matrix.det_one, map_one, one_pow, mul_one]
    exact (O.valuation_le_one_iff _).2 (h _ (by simp))
  · have q := Nat.sInf_mem (s := {r | 0 < r ∧ ∀ i, UniformPoints2.P.MatrixLinearNs298 D (fun _ => r) O w (b i) 1}) ⟨w, polynomial_rings_lt_lem_158, fun i => h i O o⟩
    rw [coreArithmeticDef_2492, max_eq_right q.1]
    exact q.2 i
  · obtain ⟨z', e, tb, rfl, h⟩ := ext polynomial_rings_iff_lem_218.tb f.tb
    obtain ⟨⟨E, artinGaloisDef_1418, -⟩, r⟩ := matrixLinearDef_1116 k K h_step_hyp_36402 σ z' tb
    obtain ⟨ConvexMeasureNs1902, matrix_eq_zero_lem_168⟩ := r z D polynomial_rings_iff_lem_218
    exact ⟨(IsDerivExistsPred14 D z')⁻¹, inv_ne_zero ConvexMeasureNs1902, fun O o m g γ => ((rel k F K σ τ z' E D' e artinGaloisDef_1418 f h).2 O o m _ γ).symm.trans
      (exists_congr fun u => and_congr_right fun _ => by rw [matrix_eq_zero_lem_168 E artinGaloisDef_1418 u]; exact matrix_linear_eq_of_mvpoly_poly_lem_4 O ConvexMeasureNs1902 g _ γ m)⟩

end UniformPoints2.CoreArithmeticNs3826.C
