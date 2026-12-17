import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266

noncomputable section

def auxDef_1228 : ℝ := 10 ^ 1800

def auxDef_8749 : ℝ := 180

def auxDef_674 : Prop := weierstrassNumberFieldFinrankDef_64 auxDef_1228 auxDef_8749

def weierstrassNumberFieldFinrankDef_43 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → numberFieldFinrankDef_51 A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ weierstrassEvalDef W → weierstrassAlgHomDef_3 W N →
        (N : ℝ) ≤ 6 * auxDef_1228 ^ 2 * (2 * auxDef_8749 * (aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) ^ (aux_sym_5336 + 2)) ^ (2 * auxDef_8749)

theorem aux_lem_8582 (hA : weierstrassNumberFieldFinrankDef_67) (hIE : auxDef_674) : weierstrassNumberFieldFinrankDef_43 := by
  intro A B hA1 hU K _ _ W _ N aux_sym_7610 hs
  exact hA A B auxDef_1228 auxDef_8749 hA1 hU (by unfold auxDef_1228; exact one_le_pow₀ (by norm_num)) (by unfold auxDef_8749; norm_num) hIE K W N aux_sym_7610 hs

end

end aux_sym_8266
