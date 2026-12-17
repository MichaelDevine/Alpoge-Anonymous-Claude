module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs15

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs4
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}

theorem dist_le_lem_156 (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p) (m : 𝓞 L) (aux_sym_1617 : D.aux_sym_7877.τ • m ∈ D.F)
    (hm0 : p.1.ι (D.aux_sym_7877.τ • m) = 0) (hh : Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2)
    (V₀ V₁ : aux_sym_1797 → 𝓞 L) (h_step_47763 : Loc V₀) (hV₁ : Loc V₁)
    (h₀ : aux_sym_297 (fun o => V₀ o ≠ D.aux_sym_7877.V none o) ≤ sc.τ / 4)
    (h₁ : aux_sym_297 (fun o => V₁ o ≠ D.aux_sym_7877.V none o + m * D.aux_sym_7877.V (some (.inr ())) o) ≤ sc.τ / 4) (x x' : w.W.M.F)
    (hx : w.AuxNs6522 sc D.aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (D.aux_sym_7877.U γ)) x)
    (hx' : w.AuxNs6522 sc D.aux_sym_7877.a (fun α => α.elim V₁ fun γ => w.algHomDef_175 1 (D.aux_sym_7877.U γ)) x') :
    dist (w.auxDef_6224 p x') (w.auxDef_6224 p x) ≤ 2 * D.aux_sym_2174 := by
  have hz : p.1.ι (D.aux_sym_7877.τ • m) = p.1.ι (D.aux_sym_7877.τ • D.ul D.c₀) := by
    rw [hm0, D.fld_1501, _root_.smul_zero, map_zero]
  have h_step_18726 : p.1.ι (D.aux_sym_7877.τ • (0 : 𝓞 L)) = p.1.ι (D.aux_sym_7877.τ • D.ul D.c₀) := by
    rw [D.fld_1501]
  have hum : ∀ v', D.aux_sym_7877.τ • m ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    exact D.cur.fld_2816 v' (h ▸ aux_sym_1617)
  have hu0 : ∀ v', D.aux_sym_7877.τ • (0 : 𝓞 L) ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    rw [_root_.smul_zero] at h
    have h1 := (D.cur.fld_2414 v').2
    have h2 : D.cur.cN v' = 0 := by exact_mod_cast h.symm
    omega
  have aux_sym_8602 : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]
    positivity
  have e₁ := D.dist_le_of_number_field_log_lem m hum hh D.c₀ hz V₁ hV₁ h₁ x' hx'
  have e₀ := D.dist_le_of_number_field_log_lem 0 hu0 aux_sym_8602 D.c₀ h_step_18726 V₀ h_step_47763 (by simpa using h₀) x hx
  calc dist (w.auxDef_6224 p x') (w.auxDef_6224 p x)
      ≤ dist (D.auxDef_261.aux_sym_347 (D.aux_sym_283 D.c₀)) (w.auxDef_6224 p x') + dist (D.auxDef_261.aux_sym_347 (D.aux_sym_283 D.c₀)) (w.auxDef_6224 p x) :=
        dist_triangle_left _ _ _
    _ ≤ D.aux_sym_2174 + D.aux_sym_2174 := add_le_add e₁ e₀
    _ = 2 * D.aux_sym_2174 := by ring

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs4
