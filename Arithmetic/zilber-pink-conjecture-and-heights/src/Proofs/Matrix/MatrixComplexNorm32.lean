import Proofs.MvPolynomial.MvpolyMatrixDet218
import Proofs.Polynomial.PolyMatrixComplex5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.Ab.H
export aux_sym_6671.aux_sym_7303 (aux_sym_1830 AuxNs173 finrankSubmoduleComplexDef_6 AuxNs188 aux_sym_10453 auxDef_3761 auxDef_502 traceSubmoduleDef auxDef_388 submoduleRingHomComplexDef_3 aux_sym_9070 AuxNs223 AuxNs2654 complexDef_293 auxDef_12252 auxDef_8730 auxDef_6616 AuxStruct302 auxDef_1129 detDef_6 auxDef_12462 linIndepComplexDef_14)
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_11009 AuxNs173 aux_sym_1830)
open aux_sym_10665 (aux_sym_364)
open aux_sym_9078 (aux_sym_3628 AuxNs196 AuxNs1460)
open NormedSpace (exp)
section
variable {κ κ' : Type} {β β' : ℝ} {x : κ → ℂ} {x' : κ' → ℂ}
theorem aux_lem_8397 (h : AuxNs173 β x) (k : ℕ) (l : k * β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j ^ k) : AuxNs173 β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨n, s ^ k, pow_ne_zero _ s0, fun i => (e i).elim fun j q => by rw [q, ← mul_pow]; exact aux_sym_7303.P.mono (aux_sym_7303.P.pow (a j) k) l⟩
theorem of_complex_lem_642 (h : AuxNs173 β x) (l : β ≤ β') {x' : κ → ℂ} {c c' : ℂ} (c0 : c ≠ 0) (c1 : c' ≠ 0) (e : ∀ i, c * x i = c' * x' i) : AuxNs173 β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨fun z => h.1 (funext fun i => (mul_eq_zero.1 ((e i).trans (by simp [z]))).resolve_left c0), s / c * c',
    mul_ne_zero (div_ne_zero s0 c0) c1, fun i => by rw [mul_assoc, ← e, ← mul_assoc, div_mul_cancel₀ _ c0]; exact aux_sym_7303.P.mono (a i) l⟩
end
variable {D H : AuxStruct54} {l l' : aux_sym_5046 D.n ℚ} {y z : aux_sym_3583 D.n ℝ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : aux_sym_5527 D.n}
  {t : aux_sym_5046 D.n ℚ} {B B' : ℕ}

end aux_sym_6671.aux_sym_6529.Ab.H
