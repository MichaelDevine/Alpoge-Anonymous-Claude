import Proofs.IntermediateField.IntermediateFieldValuationMatrix11

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def AuxNs860 (φ : aux_sym_3292 L t → ℝ) (r : ℝ) : Prop := AuxNs46 φ ∧ aux_sym_181 φ = r

namespace AuxNs860

variable (h : GaloisFinrankAlgHomStruct L t) {φ ψ : aux_sym_3292 L t → ℝ} {r r' : ℝ}
include h

theorem aux_sym_256 : AuxNs860 (fun _ : aux_sym_3292 L t => 0) 0 := ⟨aux_lem_23833, h.fld_1035.aux_sym_256⟩

theorem add (a : AuxNs860 φ r) (a' : AuxNs860 ψ r') : AuxNs860 (fun b => φ b + ψ b) (r + r') :=
  ⟨h.map₂ (· + ·) _ _ (by simp) a.1 a'.1, (h.fld_1035.add _ _ a.1 a'.1).trans (by rw [a.2, a'.2])⟩

theorem aux_lem_188 (c : ℝ) (a : AuxNs860 φ r) : AuxNs860 (fun b => c * φ b) (c * r) :=
  ⟨h.map₂ (fun x _ => c * x) _ _ (by simp) a.1 a.1, (h.fld_1035.smul c _ a.1).trans (by rw [a.2])⟩

theorem aux_lem_602 (c : ℝ) (a : AuxNs860 φ r) : AuxNs860 (fun b => φ b * c) (r * c) := by
  simpa only [mul_comm] using a.aux_lem_188 h c

theorem aux_sym_191 (a : AuxNs860 φ r) : AuxNs860 (fun b => -φ b) (-r) := by simpa using a.aux_lem_188 h (-1)

theorem aux_sym_60 (a : AuxNs860 φ r) (a' : AuxNs860 ψ r') : AuxNs860 (fun b => φ b - ψ b) (r - r') := by
  simpa only [sub_eq_add_neg] using a.add h (a'.aux_sym_191 h)

theorem aux_sym_39 {J : Type} (s : Finset J) {φ : J → aux_sym_3292 L t → ℝ} {r : J → ℝ} (a : ∀ j ∈ s, AuxNs860 (φ j) (r j)) :
    AuxNs860 (fun b => ∑ j ∈ s, φ j b) (∑ j ∈ s, r j) := by
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_256 h
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (a j (Finset.mem_insert_self _ _)).add h (ih fun i hi => a i (Finset.mem_insert_of_mem hi))

theorem le (a : AuxNs860 φ r) (a' : AuxNs860 ψ r') (hle : ∀ b, φ b ≤ ψ b) : r ≤ r' :=
  a.2 ▸ a'.2 ▸ h.fld_1035.mono h.both a.1 a'.1 hle

end AuxNs860

variable {F ι : Type} [Field F] [Algebra Ω F] [AuxNs699 Ω F] [Fintype ι] {s : ι → F}

theorem aux_lem_25423 (hF : AuxStruct302) (ht : AuxNs311 L t) (hs : s ≠ 0) (x : aux_sym_9762 Ω F) :
    AuxNs860 (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_decl_367 s x b.1)) (-aux_decl_372 L s t x) :=
  ⟨((hF L Ω F t ht ι s hs).1 x).2.2.2.2.1, by simp [aux_decl_372]⟩

theorem aux_lem_4155 (k : AuxStruct41) (hN : aux_sym_183) (ht : AuxNs311 L t) (hs : s ≠ 0) {σ : F} (h0 : σ ≠ 0)
    (hσ : σ ∈ aux_sym_2217 Ω (aux_sym_6598 Ω s)) :
    AuxNs860 (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_sym_2135 s 1 b.1 σ)) (aux_sym_6081 (fun b : aux_sym_3292 L t => aux_sym_2135 s 1 b.1) σ) :=
  ⟨((k.fld_761.degree L Ω t ht F F F).line _ _ σ (hN L Ω F t ht ι s hs 1) (by simpa using hσ) h0).1, rfl⟩

end aux_sym_5167.AuxNs6225.Inter
