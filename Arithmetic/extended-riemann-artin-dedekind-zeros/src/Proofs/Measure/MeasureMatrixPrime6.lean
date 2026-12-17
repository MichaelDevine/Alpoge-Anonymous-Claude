module
public import Proofs.Measure.MeasurePrimeFilter13
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.WittVector.WittMatrixDet25

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs3775
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

def auxDef_5832 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (N : ℕ → AuxNs5727 M) (p D : ℕ) (t : Kˣ) : ℕ → (aux_sym_340 M)ˣ
  | 0 => 1
  | j + 1 => (N j).tor p D t ^ j * auxDef_5832 N p D t j

def matrixPrimeDef_2 {p : ℕ} [Fact p.Prime] (r : ℕ) (t : AuxNs265 p) (j : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) (AuxNs265 p) :=
  Matrix.of fun i l => if (l : ℕ) < j then t ^ (l : ℕ) * matrixDef_314 r (1 : AuxNs265 p) i l else matrixDef_314 r (1 : AuxNs265 p) i l

theorem aux_eq_lem_12871 {K : Type} [Field K] {M M' : aux_sym_3844.{0} K} {Φ : M.toAuxStruct26.Hom M'.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ)
    (N : ℕ → AuxNs5727 M) (p D : ℕ) (t : Kˣ) (j : ℕ) :
    Units.map (algHomDef_149 Φ).toMonoidHom (auxDef_5832 N p D t j) = auxDef_5832 (fun l => (N l).map h) p D t j := by
  induction j with
  | zero => simp [auxDef_5832]
  | succ j ih =>
    simp only [auxDef_5832, map_mul, map_pow, ih]
    rw [AuxNs5727.aux_eq_lem_6581 (N j) h p D t]

end aux_sym_10207.AuxNs829.AuxNs3775
