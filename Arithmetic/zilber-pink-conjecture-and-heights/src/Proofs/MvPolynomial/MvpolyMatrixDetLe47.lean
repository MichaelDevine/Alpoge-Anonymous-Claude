import Proofs.MvPolynomial.MvpolyMatrixDet203
import Proofs.Matrix.MatrixTraceComplexDefs

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace aux_sym_4729.aux_sym_6445.AuxNs3854
open aux_sym_6671 aux_sym_4729.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : aux_sym_6058 Z) {P : MvPolynomial σ ℂ}
theorem aux_le_lem_670 {D : AuxStruct54} (s : aux_sym_2788 D Z) : (aux_sym_9261 D.L ℤ).det.natAbs ≤ A 1 Z := by
  have : aux_sym_9112 (aux_sym_4813 s.1) D.L 0 := ⟨s.2.1⟩
  have := ((AuxNs366.aux_sym_1298 _ _ (aux_lem_7231 (K.aux_sym_13 (K := ℂ) (aux_sym_4813 s.1) 99 (b := (aux_sym_9261 D.L ℂ).det) (by decide) ()) (aux_le_lem_1210 s.1 99))).2.2.2.2.2.2 (aux_sym_9261 D.L ℤ).det
    ((Int.cast_det (aux_sym_9261 D.L ℤ)).symm.trans (Rat.cast_intCast _).symm)).2
  rw [Rat.num_intCast, Int.abs_eq_natAbs] at this
  exact Int.ofNat_le.1 this
theorem aux_lem_460 {q : ℚ} (h : aux_sym_1701 Z q) : q.den ∣ Z.factorial :=
  Nat.dvd_factorial q.den_pos ((AuxNs366.aux_sym_1298 _ _ (K.P.aux_sym_2284 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl).1
theorem aux_lem_10304 (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) {D : AuxStruct54} {α y} (s : aux_sym_2788 D Z) (a : D.AuxNs199 D α) (q : AuxNs4330 Z α) (c : aux_sym_1951 D Z y) :
    aux_sym_1951 D (A 1 Z) (W.aux_sym_816 α y) := by
  obtain ⟨-, -, e, b, -⟩ := aux_sym_6849 D D _ _ y a (L.aux_lem_4423 (aux_sym_10256 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩).2.2.2.2.1)
  exact ⟨((aux_sym_1033 D).2.1 _ (a.2.2.2 y c.1.1)).2 ((congrArg (D.aux_sym_5355 · _) b).trans (e.trans (((aux_sym_1033 D).2.1 y c.1.1).1 c.1))),
    AuxNs2714.aux_sym_192 s.1 s.2.1.1 (fun x => K.P.aux_sym_2284 (Rat.castHom ℝ) (q x.1 x.2.1)) c.2⟩
end aux_sym_4729.aux_sym_6445.AuxNs3854
