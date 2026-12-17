module
public import Proofs.Measure.MeasureZmodPrimeLe83
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Topology.PrimeTendstoEventuallyEq4
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureLinIndepZmodEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs4250
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

theorem eq_of_zmod_lem_349 (E : aux_sym_1797 → ZMod (p ^ n)) : aux_sym_27 p n ∘ E = E := by
  funext ω
  simp [aux_sym_27]

theorem aux_sym_34.of_zmod_lem_55 {E : aux_sym_1797 → ZMod (p ^ n)} (ha : AuxNs5949 n a) (hE : AuxNs2909 E) : aux_sym_34 E (zmodPrimeNnrealDef_6 S n a E) := by
  have h := (aux_eq_lem_12799 S ha le_rfl hE).1
  rwa [eq_of_zmod_lem_349] at h

theorem of_zmod_lem_227 (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    auxDef_10189 (aux_sym_4010 E₁ E₂ v) (aux_sym_352 E₁ E₂) := by
  intro ω ω' h
  simp only [aux_sym_352, Prod.mk.injEq] at h
  cases v with
  | infty => simp [aux_sym_4010, h.2]
  | coe s => simp [aux_sym_4010, h.1, h.2]

theorem of_zmod_lem_171 (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    auxDef_10189 (aux_sym_8286 (p := p) E₁ E₂ v) (aux_sym_352 E₁ E₂) := by
  intro ω ω' h
  simp only [aux_sym_352, Prod.mk.injEq] at h
  cases v with
  | infty => simp [aux_sym_8286, h.1]
  | coe s => simp [aux_sym_8286, h.2]

theorem aux_sym_34.of_zmod_lem_104 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (v : OnePoint (ZMod p)) : aux_sym_34 (aux_sym_352 E₁ E₂) (zmodNnrealDef_14 S n a c E₁ E₂ v) := by
  have hl := (aux_lem_14401 (p := p) hE v).1
  exact AuxNs5947.aux_sym_459 ((aux_sym_34.of_zmod_lem_55 S ha hl.aux_decl_90).mono (of_zmod_lem_227 E₁ E₂ v))
    ((aux_sym_34.of_zmod_lem_55 S hc hl.snd).mono (of_zmod_lem_171 E₁ E₂ v))

end aux_sym_9833.Cone.AuxNs4250
