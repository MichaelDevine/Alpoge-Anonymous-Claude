module

public import Proofs.Measure.MeasureGaloisNumberField61

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}

namespace AuxNs3919

variable (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105)

def finsetDef_254 (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) : AuxStruct101.w.W.M.F :=
  haveI := AuxStruct101.fld_337
  aux_sym_4518 Finset.univ fun ν : Fin AuxStruct101.N => R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S (.inl ν))) AuxStruct101.q (X (.inl ν))

def finsetDef_433 (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) : AuxStruct101.w.W.M.F :=
  haveI := AuxStruct101.fld_337
  aux_sym_4518 Finset.univ fun bi : Fin AuxStruct101.I × Fin R.aux_decl_444 => R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S (.inr bi))) AuxStruct101.q (X (.inr bi))

def aux_sym_8669 (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q') :
    aux_sym_1797 → (R.AuxStruct203 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) :=
  fun o k => R.auxDef_7638 X aux_sym_7894 k o

def aux_sym_5670 (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q') :
    aux_sym_1797 → (Fin AuxStruct101.I → aux_sym_8728 AuxStruct101.w.D (Q ^ R.r')) × (R.AuxStruct203 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) :=
  fun o => ((fun b => zmodDef_268 (AuxStruct101.w.aux_decl_33 1) (Q ^ R.r') (AuxStruct101.w.algHomDef_175 1 (aux_sym_7894 b) o)), fun k => R.auxDef_7638 X aux_sym_7894 k o)

def aux_sym_4404 : ℝ := (AuxStruct101.x * (1 + aux_sym_153 R.fld_382 R.supp))⁻¹

def aux_sym_2682 : ℝ := min (aux_sym_4404 R) (AuxStruct101.x ^ (-14 : ℝ))

end AuxNs3919


end aux_sym_10207
