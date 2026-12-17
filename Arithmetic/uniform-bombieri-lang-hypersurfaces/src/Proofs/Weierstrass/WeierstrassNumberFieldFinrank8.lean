import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassNumberFieldFinrank5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266

noncomputable section

def numberFieldFinrankDef_59 (D : ℕ) (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ D → ∀ (t : F), t ≠ 0 → t ≠ 1 →
    aux_decl_372 t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + numberFieldFinrankLogDef_59 F t + numberFieldFinrankLogDef_31 F)

def weierstrassNumberFieldFinrankDef_70 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], numberFieldFinrankDef_59 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), weierstrassAlgHomDef_3 W N →
        N ≤ aux_sym_2312 A B (Module.finrank ℚ K) ^ aux_sym_5336 ∨
          aux_decl_372 W.j ≤ (aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) ^ aux_sym_5336 * Real.log (6 * N)

def weierstrassNumberFieldFinrankDef_24 : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → 1 ≤ c → 1 ≤ κ → weierstrassNumberFieldFinrankDef_64 c κ →
    ∀ (K : Type) [Field K] [NumberField K], numberFieldFinrankDef_59 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), ¬ weierstrassEvalDef W → weierstrassAlgHomDef_3 W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) ^ (aux_sym_5336 + 2)) ^ (2 * κ)

def weierstrassNumberFieldFinrankDef_66 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], numberFieldFinrankDef_59 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), ¬ weierstrassEvalDef W → weierstrassAlgHomDef_3 W N →
        (N : ℝ) ≤ 6 * auxDef_1228 ^ 2 * (2 * auxDef_8749 * (aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) ^ (aux_sym_5336 + 2)) ^ (2 * auxDef_8749)

theorem aux_lem_6388 {A : ℝ} {B : ℕ} (h : numberFieldFinrankDef_51 A B) (D : ℕ) : numberFieldFinrankDef_59 D A B :=
  fun F _ _ _ t h0 h1 => h F t h0 h1

theorem aux_lem_31660 (h : weierstrassNumberFieldFinrankDef_70) : weierstrassNumberFieldFinrankDef_32 := by
  intro A B hA hU K _ _ W _ N hs
  exact h A B hA K (aux_lem_6388 hU _) W N hs

theorem aux_lem_29934 (h : weierstrassNumberFieldFinrankDef_24) : weierstrassNumberFieldFinrankDef_67 := by
  intro A B c κ hA hU hc hκ hIE K _ _ W _ N aux_sym_7610 hs
  exact h A B c κ hA hc hκ hIE K (aux_lem_6388 hU _) W N aux_sym_7610 hs

theorem aux_lem_12113 (h : weierstrassNumberFieldFinrankDef_66) : weierstrassNumberFieldFinrankDef_43 := by
  intro A B hA hU K _ _ W _ N aux_sym_7610 hs
  exact h A B hA K (aux_lem_6388 hU _) W N aux_sym_7610 hs

end

end aux_sym_8266
