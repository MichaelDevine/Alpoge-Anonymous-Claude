import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Frame k F}

@[simp] theorem core_arithmetic_eq_lem_21132 (f h : F) : mvpoly_poly_val_exists_lem X f h = f * X.D h := rfl

theorem core_arithmetic_prop_lem_3708 {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : ConvexMeasureNs256 d a) (f : F) :
    ConvexMeasureNs256 d (a + mvpoly_poly_val_exists_lem X f) := fun c => by simp [ha c]

theorem matrix_linear_prop_lem_6 {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : ConvexMeasureNs256 d a) (u : k) :
    ConvexMeasureNs256 (u • d) (algebraMap k F u • a) := fun c => by
  rw [Derivation.smul_apply, ha c, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

theorem sum_mem_lem_34 {α : Type} (D : Finset α) (m : ℤ) (P : α) :
    (∑ x ∈ D, Finsupp.single x m) P = if P ∈ D then m else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

variable [MatrixLinearNs232 k F]

theorem artin_galois_iff_lem_136 (cl : LinearRecurrenceNs64) {n : ℤ} {E : SchemesCurvesNs8 k F} {q : F} :
    q ∈ X.R n E ↔ ∀ P : Place k F, P.suppSumProdDef (-E P - n * X.K P) q := by
  rw [Frame.R, cl.val_fld_2362]
  refine forall_congr' fun P => ?_
  rw [show -((n • X.K + E) P) = -E P - n * X.K P by simp; ring]

theorem combinatorics_graph_prop_lem_968 (cl : LinearRecurrenceNs64) {P : Place k F} {n : ℤ} {f : F} (c : k) (h : P.suppSumProdDef n f) : P.suppSumProdDef n (c • f) := by
  simpa [Algebra.smul_def] using P.matrix_linear_le_lem_176 cl.val_eq_lem_308 (P.artin_galois_eq_lem_1500 cl.val_fld_270 c) h

theorem CoreArithmeticNs524.add (cl : LinearRecurrenceNs64) {a a' : Derivation ℤ F F} {D : Finset (Place k F)} {z : Place k F → F} {N : ℕ}
    (h : CoreArithmeticNs524 a D z N) (h' : CoreArithmeticNs524 a' D z N) : CoreArithmeticNs524 (a + a') D z N :=
  ⟨fun P hP => ⟨(h.1 P hP).1, cl.artinGaloisDef_482 k F P _ _ _ (h.1 P hP).2 (h'.1 P hP).2⟩,
    fun P hP => cl.artinGaloisDef_482 k F P _ _ _ (h.2 P hP) (h'.2 P hP)⟩

theorem CoreArithmeticNs524.smul (cl : LinearRecurrenceNs64) {a : Derivation ℤ F F} {D : Finset (Place k F)} {z : Place k F → F} {N : ℕ}
    (h : CoreArithmeticNs524 a D z N) (u : k) : CoreArithmeticNs524 (algebraMap k F u • a) D z N :=
  ⟨fun P hP => ⟨(h.1 P hP).1, by simpa [Algebra.smul_def] using combinatorics_graph_prop_lem_968 cl u (h.1 P hP).2⟩,
    fun P hP => by simpa [Algebra.smul_def] using combinatorics_graph_prop_lem_968 cl u (h.2 P hP)⟩

theorem core_arithmetic_iff_lem_416 (co : IsMatrixLinearIffPred34) {P : Place k F} {z : F} (hz : P.nat_deg_exists_lem z = 1) (i : ℤ) (w : F) :
    P.suppSumProdDef (i + X.K P) w ↔ P.suppSumProdDef i (w * X.D z) := by
  simpa using (co k F X P z hz).2.2.2.2.2.2.2.2.1 (-1) i w

theorem sum_iff_lem_6 (cl : LinearRecurrenceNs64) (co : IsMatrixLinearIffPred34) {D : Finset (Place k F)} {z : Place k F → F} {N : ℕ}
    (hz : ∀ P ∈ D, P.nat_deg_exists_lem (z P) = 1) (w : F) :
    CoreArithmeticNs524 (mvpoly_poly_val_exists_lem X w) D z N ↔ w ∈ X.R (-1) (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) := by
  rw [artin_galois_iff_lem_136 cl]
  simp only [sum_mem_lem_34, CoreArithmeticNs524, core_arithmetic_eq_lem_21132]
  refine ⟨fun h P => ?_, fun h => ⟨fun P hP => ⟨hz P hP, ?_⟩, fun P hP => ?_⟩⟩
  · split_ifs with hP
    · simpa using (core_arithmetic_iff_lem_416 co (hz P hP) _ w).2 (h.1 P hP).2
    · simpa using (core_arithmetic_iff_lem_416 co (P.matrix_linear_exists_lem_1188 cl.val_fld_3306) _ w).2 (h.2 P hP)
  · exact (core_arithmetic_iff_lem_416 co (hz P hP) _ w).1 (by simpa [hP] using h P)
  · exact (core_arithmetic_iff_lem_416 co (P.matrix_linear_exists_lem_1188 cl.val_fld_3306) _ w).1 (by simpa [hP] using h P)

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
