import Proofs.NumberField.NumberFieldPlaceMatrixDefs3

noncomputable section

namespace aux_sym_5167.AuxNs6225

open Module AuxNs6291 NumberField AuxNs5946 AuxNs9
open scoped Classical

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k) (N : ℕ)

def auxDef_6023 (Q : aux_sym_9762 k K) : Prop := Q.aux_decl_218 0 X.x ∧ ∃ (i j : Fin s) (l : ℕ), l ≤ N ∧ Q.val X.x = b i + l * (b j - b i)

def iSupDef_4 (w : ℕ) (f : Fin r → K) : ℝ := ⨆ Q : {Q : Fin r → aux_sym_9762 k K // ∀ j, auxDef_6023 X b N (Q j)}, det_aux v X b w f Q.1

end

def aux_sym_3661 {K : Type} [Field K] [Algebra aux_sym_7787 K] (X : Frame aux_sym_7787 K) {s : ℕ} (b : Fin s → aux_sym_7787) (g N : ℕ) (V : ℝ) :
    Prop := ∃ (f : Fin g → K) (Z : Finset aux_sym_7787), LinearIndependent aux_sym_7787 f ∧ Submodule.span aux_sym_7787 (.range f) = X.R 1 0 ∧
  numberFieldDef_25 fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, AuxStruct101 E a) →
    finrank ℚ E * V ≤ T.aux_sym_134 fun v => -Real.log (iSupDef_4 v X b N 1 f)

def numberFieldMvpolyDef_16 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] (C : AuxNs1909 F K n), aux_sym_2928 aux_sym_7787 K = g →
    ∃ (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      aux_sym_270 C g n₀ n₁ N₀ X b e A₀ ∧ aux_sym_3661 X b g ((N₀ + 1) ^ 2) V ∧
      ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → aux_sym_7787), AuxNs4866 p b u → ∀ ε > 0,
        numberFieldFinrankFinsetDef_5 g n₀ n₁ N₀ m X b e u ε (V + ε * (C.H + 1) + A m s n' p ε)

def numberFieldPlaceMatrixDef_39 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ (d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A : ℝ,
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K]
    (C : AuxNs1909 F K n), finrank ℚ F ≤ d → aux_sym_2928 aux_sym_7787 K = g → ∃ (Y : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (V : ℝ),
      AuxStruct207 C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ aux_sym_3661 Y b g ((N₀ + 1) ^ 2) V ∧ numberFieldDef_25 fun E _ _ _ =>
        ∀ (X : Frame aux_sym_7787 K) (R : FinitePlace F →₀ ℕ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          AuxStruct101 F ≤ AuxStruct101 E → C.AuxNs243 F X.x → (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, auxDef_2616 C X g l ν ∧ 3 * ν ≤ R l) →
          LinearIndependent aux_sym_7787 f → Submodule.span aux_sym_7787 (.range f) = X.R m 0 → norm_aux C X m f γ γ' →
            aux_sym_10069 γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * aux_sym_225 l) + (2 * g - 2 + ε) * aux_decl_142 F) / finrank ℚ F + ε * C.H) + A)

end aux_sym_5167.AuxNs6225
