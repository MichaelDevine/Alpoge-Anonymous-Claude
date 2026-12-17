module

public import Proofs.Measure.MeasureGaloisNumberField39

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs4336
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : AuxNs3964 L}

def u₀ (F : E.AuxNs1635) : E.w.W.M.F :=
  E.finsetDef_88 (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j)

def aux_sym_6227 (F : E.AuxNs1635) : E.w.W.M.F := (E.A)⁻¹ • finsetDef_253 F

theorem aux_lem_68 (F : E.AuxNs1635) : F.u = E.A • u₀ F := rfl

theorem aux_ne_zero_lem_157 (E : AuxNs3964 L) : E.A ≠ 0 := by
  have hb : 0 < E.g.β := E.g.fld_2271
  have aux_sym_5944 : (0 : ℝ) < E.Z := by linarith [E.aux_sym_5516]
  intro h
  have h' := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  simp only [AuxNs3964.A, NNReal.coe_zero, Real.coe_toNNReal _ (mul_pos hb aux_sym_5944).le] at h'
  exact (mul_pos hb aux_sym_5944).ne' h'

theorem aux_eq_lem_5840 (F : E.AuxNs1635) : E.A • (u₀ F ⊞₂ aux_sym_6227 F) = F.u ⊞₂ finsetDef_253 F := by
  rw [aux_sym_10020.aux_sym_7451, aux_sym_6227, smul_smul, mul_inv_cancel₀ (aux_ne_zero_lem_157 E), one_smul, aux_lem_68]

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs4336

end
