module
public import Proofs.Measure.MeasurePrimeExpDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs4137

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

def auxDef_8470 : aux_sym_6449 Unit Empty (Fin 2) := (Equiv.sumEmpty _ _).trans (Equiv.punitProd _)

variable {Pl h_step_43816 σ : Type} (e : aux_sym_6449 Pl h_step_43816 σ)

def auxDef_1851 (π : Pl) (i : Fin 2) : σ := e (Sum.inl (π, i))

theorem aux_injective_lem_196 (π : Pl) : Function.Injective (auxDef_1851 e π) := fun i j hij => by
  have h := e.injective hij
  simpa using h

def nnrealFinsetIUnionDef (g : aux_sym_6503) (m l L : ℕ) : ℕ → ℝ → ℝ≥0 := aux_sym_9833.aux_sym_55 m (⋃ i ∈ Finset.Ico l (l + L), g.aux_sym_2084 i)

theorem of_nnreal_lem_155 [Fintype σ] {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ}
    {N Q : σ → ℕ} {H : ℝ} (h : AuxNs5511 c sc g e st m l L q₀ N Q H) (π : Pl) :
    AuxNs5511 c sc g auxDef_8470 (fun i => st (auxDef_1851 e π i)) m l L q₀ (fun i => N (auxDef_1851 e π i))
      (fun i => Q (auxDef_1851 e π i)) H where
  prime := h.prime
  aux_sym_8688 := h.aux_sym_8688
  aux_sym_6851 := h.aux_sym_6851
  aux_sym_8665 := h.aux_sym_8665
  depth := h.depth
  aux_sym_3831 := fun _ => h.aux_sym_3831 _
  le_one := fun _ => h.le_one _
  tiles := fun _ => h.tiles _
  supp := fun _ => h.supp _
  aux_sym_3472 := fun _ m μ => h.aux_sym_3472 π m μ
  aux_sym_3267 := fun _ => h.aux_sym_3267 _
  fld_374 := fun _ => h.fld_374 _
  log_fld_21 := fun _ => h.log_fld_21 _
  fld_2502 := fun _ => h.fld_2502 π
  fld_981 := fun _ => h.fld_981 _
  aux_sym_6723 := h.aux_sym_6723
  log_fld_53 := h.log_fld_53
  card_le := by
    have hc := Fintype.card_le_of_injective _ (aux_injective_lem_196 e π)
    calc (Fintype.card (Fin 2) : ℝ) ≤ Fintype.card σ := by exact_mod_cast hc
      _ ≤ _ := h.card_le

end aux_sym_10207.AuxNs124.AuxNs4137
