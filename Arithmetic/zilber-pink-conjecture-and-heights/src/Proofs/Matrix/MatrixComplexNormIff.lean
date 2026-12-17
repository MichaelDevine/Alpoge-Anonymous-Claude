import Proofs.Matrix.MatrixDetSubmodule19
import Proofs.Matrix.MatrixRingHomComplex5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : AuxStruct54} {y b : aux_sym_3583 D.n ℝ} {w : aux_sym_3583 D.n ℂ}

theorem aux_iff_lem_705 (h : y ∈ aux_sym_8060 D.L) : D.aux_sym_68 y *ᵥ w = w ↔ D.aux_sym_905 y *ᵥ w = I • w := ⟨fun e => by
  have := aux_sym_10408.wt (aux_lem_30361 h) (v := w) (aux_eq_lem_15987 D y ▸ e :)
  rw [aux_decl_427, smul_mulVec, ← AuxStruct54.aux_sym_905] at this
  linear_combination (norm := module) -I • this + I_mul_I • D.aux_sym_905 y *ᵥ w, fun e => (aux_lem_21281 e).2⟩
theorem aux_eq_lem_8586 (h : y ∈ aux_sym_8060 D.L) (e : D.pm y *ᵥ w = w) : D.aux_sym_905 y *ᵥ w = -I • w := by
  have : aux_decl_427 D.L (aux_sym_135 y) *ᵥ D.pm y *ᵥ w = D.pm y *ᵥ w := by rw [mulVec_mulVec, aux_eq_lem_16556, aux_eq_lem_1232 (aux_lem_30361 h)]
  rw [e, aux_decl_427, smul_mulVec, ← AuxStruct54.aux_sym_905] at this
  linear_combination (norm := module) -I • this + I_mul_I • D.aux_sym_905 y *ᵥ w
theorem aux_eq_lem_3078 (e : D.aux_sym_905 y *ᵥ w = -I • w) : aux_sym_8204 D.L y (fun i => (w i).re) ∧ Lie.aux_sym_6817 D.L y (fun i => (w i).re) = w := by
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = aux_sym_135 u + I • aux_sym_135 v := ⟨fun i => (w i).re, fun i => (w i).im, funext fun i => by
    simp [aux_sym_135, mul_comm I]⟩
  rw [mulVec_add, mulVec_smul, aux_eq_lem_7300, aux_eq_lem_7300] at e
  have a : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [aux_sym_135] using congrArg re (congrFun e i)
  have c : ad D.L ℝ y *ᵥ v = -u := funext fun i => by simpa [aux_sym_135] using congrArg im (congrFun e i)
  rw [show (fun i => ((aux_sym_135 u + I • aux_sym_135 v) i).re) = u from funext fun i => by simp [aux_sym_135], aux_iff_lem_1984, Lie.aux_sym_6817, Lie.aux_sym_1028, a]
  exact ⟨c, rfl⟩

end aux_sym_6671.L
