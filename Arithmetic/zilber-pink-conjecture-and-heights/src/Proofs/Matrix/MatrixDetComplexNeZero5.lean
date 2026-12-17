import Proofs.Matrix.MatrixComplexNorm14

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.P
open aux_sym_9078 Matrix Complex
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
variable {g M : ℕ} {w w' : complexDef_360 g → ℝ} {f f' : complexDef_360 g → ℂ} {n n' a b c : ℤ} {F F' : complexDef_360 g → aux_sym_3628 g} {v : complexDef_360 g}

namespace AuxNs119

variable (tm : TM)
include tm

theorem aux_sym_97 {D H Ψ : complexDef_360 g → aux_sym_3628 g} (hD : aux_sym_9930 (-15) 0 (-1) D) (hH : aux_sym_9930 (-14) (-1) (-1) H) (hΨ : aux_sym_9930 (-15) 0 0 Ψ) :
    (∀ v ∈ aux_sym_6687 g, (1 + D v).det ≠ 0) ∧ ∀ i j, aux_sym_2464 (fun _ => 4) fun v : complexDef_360 g =>
      ((fromBlocks 1 (sym v) 0 1 : AuxNs196 g ℂ) * (fromBlocks 1 0 (H v) 1 : AuxNs196 g ℂ) *
        (fromBlocks (1 + D v)⁻¹ 0 0 (1 + D v)ᵀ : AuxNs196 g ℂ) * (fromBlocks 1 (-(sym v + Ψ v)) 0 1 : AuxNs196 g ℂ)) i j := by
  have N := (aux_le_lem_5009 g).2
  obtain ⟨d, A⟩ := (tm g 0 0 0 0).2.2.2 D fun i j => by simpa using ((hD.up tm).le tm : aux_sym_9930 (-1) 0 0 D) i j
  have A' : aux_sym_9930 1 0 0 fun v => (1 + D v)⁻¹ := fun i j => mono tm (A i j) fun _ _ => by
    simpa using show (2 : ℝ) ≤ aux_sym_6 g by linarith
  have τ : aux_sym_9930 3 0 1 (sym (g := g)) := .aux_sym_302 tm (n := 2) (κ := 3) (by linarith) fun i j => by
    simpa [zpow_ofNat, mul_assoc] using (tm g 0 0 0 0).2.1 i j
  have σ : aux_sym_9930 4 1 0 fun v => sym v + Ψ v :=
    .add tm (n := 3) (fun i j => by simpa only [transpose_apply, aux_lem_21318 _ i j] using τ.T i j) ((hΨ.up' tm).le tm)
  have R : aux_sym_9930 (-8) 0 0 _ := A'.mul tm (hD.mul tm σ : aux_sym_9930 (-10) 0 0 _)
  have U : aux_sym_9930 (-10) 0 (-1) _ := τ.mul tm hH
  have H' : aux_sym_9930 (-10) 0 0 H := (hH.up tm).up' tm
  have c₁ : aux_sym_9930 0 0 0 _ := (U.up tm).mul tm A'
  have c₂ : aux_sym_9930 0 0 0 _ := (((τ.mul tm hD.T : aux_sym_9930 (-4) 0 0 _).aux_sym_60 tm (hΨ.le tm) : aux_sym_9930 (-3) 0 0 _).aux_sym_60 tm (U.mul tm σ) :
    aux_sym_9930 (-2) 0 0 _).add tm ((R.le tm : aux_sym_9930 (-3) 0 0 _).add tm ((U.up tm).mul tm R))
  have c₃ : aux_sym_9930 0 0 0 _ := H'.mul tm A'
  have c₄ : aux_sym_9930 0 0 0 _ := (((hD.T.up' tm).le tm : aux_sym_9930 (-7) 0 0 _).aux_sym_60 tm ((hH.mul tm σ : aux_sym_9930 (-9) (-1) 0 _).up' tm) :
    aux_sym_9930 (-1) 0 0 _).add tm (H'.mul tm R)
  have e : ∀ v ∈ aux_sym_6687 g, ∀ S, (1 + D v)⁻¹ * S = S - (1 + D v)⁻¹ * (D v * S) := fun v aux_sym_6589 S => by
    rw [eq_sub_iff_add_eq, ← Matrix.mul_add, ← one_add_mul, nonsing_inv_mul_cancel_left _ _ (Ne.isUnit (d v aux_sym_6589))]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  refine ⟨d, ?_⟩
  rintro (i | i) (j | j)
  · exact congr tm (mono tm (add tm (A i j) (c₁ i j)) fun _ _ => by norm_num) fun v _ => by
      rw [fromBlocks_apply₁₁, one_add_mul, Matrix.add_apply]
  · refine congr tm (mono tm (c₂ i j) fun _ _ => by norm_num) fun v aux_sym_6589 => ?_
    rw [fromBlocks_apply₁₂]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (1 + _), e v aux_sym_6589 (_ + _), transpose_add, transpose_one]
    noncomm_ring
  · exact mono tm (c₃ i j) fun _ _ => by norm_num
  · refine congr tm (mono tm (add tm (const tm ((1 : aux_sym_3628 g) i j)) (c₄ i j)) fun _ _ => by
      rw [one_apply]; split_ifs <;> norm_num) fun v aux_sym_6589 => ?_
    rw [fromBlocks_apply₂₂, ← Matrix.add_apply]
    refine Matrix.ext_iff.2 ?_ i j
    rw [Matrix.mul_neg, Matrix.mul_assoc (H v) _ (_ + _), e v aux_sym_6589 (_ + _), transpose_add, transpose_one]
    noncomm_ring

end AuxNs119
end aux_sym_3620.P
