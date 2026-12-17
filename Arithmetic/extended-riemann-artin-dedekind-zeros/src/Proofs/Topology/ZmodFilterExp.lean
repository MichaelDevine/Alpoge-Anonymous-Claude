module
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.General.ExpLogSqrt5

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.Filter aux_sym_10207.AuxNs77

variable {w : aux_sym_9833.AuxNs1686}

def expDef_50 (h η : ℝ) (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) (kl aux_sym_2565 : ℕ) : aux_sym_6503 where
  β := h * Real.exp (-(kl * η))
  η := η
  K := kl + aux_sym_2565
  fld_2271 := mul_pos hh (Real.exp_pos _)
  fld_2681 := hη
  fld_1681 := aux_sym_600

def zmodNnrealFinsetDef_7 {κ m : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) :
    AuxStruct302 w (AuxStruct196 κ m → ZMod N) :=
  AuxStruct302.smul ((5 * m : ℝ≥0)⁻¹)
    (push (aux_sym_254 (Equiv.prodComm (AuxStruct196 κ m → ZMod N) ↥𝓔) (AuxNs207.aux_lem_18682 _)
      (nnreal_aux (5 * m : ℝ≥0) Prod.fst (aux_sym_2578 (w := w) 𝓔 N ϖ R))))

def zmodNnrealFinsetDef_8 {κ m : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) (qs : ℕ) [NeZero qs] :
    AuxStruct302 w (AuxStruct196 κ m → ZMod qs) :=
  aux_decl_105 1 (fun _ => qs) (zmodNnrealFinsetDef_7 (w := w) 𝓔 N ϖ R)

def aux_sym_10859 {κ m : ℕ} (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) (qs q' : ℕ) [NeZero qs]
    [NeZero q'] : AuxStruct302 w (AuxStruct196 κ m → ZMod qs) :=
  AuxStruct302.smul 5 (zmod_nnreal_aux_2 (1 / 5) (fun _ => q') (zmodNnrealFinsetDef_8 (w := w) 𝓔 N ϖ R qs))

end aux_sym_10207.Base
