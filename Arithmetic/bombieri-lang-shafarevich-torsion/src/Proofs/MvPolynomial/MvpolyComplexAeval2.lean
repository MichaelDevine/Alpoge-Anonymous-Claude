import Proofs.MvPolynomial.MvpolyComplex5
import Proofs.General.AuxLemmas98
import Proofs.Measure.MeasureMvpolyIdeal

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.P
open MvPolynomial aux_sym_10583 AuxNs5946 aux_sym_10601.W
def aux_decl_752 (P : ∀ {N d : ℕ}, AuxNs1847 ℂ N d → Set (Fin (N + 1) → ℂ) → ∀ W : aux_sym_7815, W.V → Prop) : Prop := ∀ N d (f : AuxNs1847 ℂ N d) Y W O a b x, 2 ≤ d → AuxNs4790 Y → dim Y ≤ N →
  A.complexAevalEvalDef f Y W O a b x → (∀ e (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e → aeval x Q = 0 → Q = 0) → P f Y W O
def mvpolyComplexAevalDef_11 : Prop := ∀ N d (f : AuxNs1847 ℂ N d) Y W O a b x, 2 ≤ d → AuxNs4790 Y → A.complexAevalEvalDef f Y W O a b x →
  (∃ (e : ℕ) (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e ∧ aeval x Q = 0 ∧ Q ≠ 0) → f.auxDef_8280 Y
def auxDef_11650 : Prop := aux_decl_752 fun f _ W _ => f.AuxNs294 → auxDef_62 (⊥ : W.F) ⊤
def auxDef_12245 : Prop := aux_decl_752 fun f _ W _ => f.mvpolyDef_97 → auxDef_1317 (⊥ : W.F) ⊤
def auxDef_9574 : Prop := aux_decl_752 fun _ _ W O => ¬ aux_sym_305 O (⊥ : W.F) ⊤
def complexDef_430 : Prop := ∀ (A : aux_sym_10601.A.aux_sym_6599) N d (f : AuxNs1847 ℂ N d) Y, 2 ≤ d → AuxNs4790 Y → auxDef_7163 f.aux_decl_996 Y → aux_sym_10601.A.complexDef_386 A f Y

theorem aux_sym_168 (m : auxDef_12347) (ex : A.complexDef_108) (wl : A.complexDef_322) (wo : A.complexDef_654) (tr : mvpolyComplexAevalDef_11) (aux_sym_4537 : auxDef_11650) (aux_sym_5985 : auxDef_12245) (st : auxDef_9574) (aux_sym_10448 : complexDef_430) : complexDef_253 := by
  intro N d f hd p u Y y n D
  obtain ⟨A, -⟩ := ex
  obtain ⟨W, O, a, b, x, w⟩ := wl N d f Y hd y
  by_contra t
  have g : ∀ e (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e → aeval x Q = 0 → Q = 0 := fun e Q h z =>
    by_contra fun q => t (tr N d f Y W O a b x hd y w ⟨e, Q, h, z, q⟩)
  exact st N d f Y W O a b x hd y n w g (m A W O (wo A N d f Y W O a b x hd y (aux_sym_10448 A N d f Y hd y D) w)
    (aux_sym_4537 N d f Y W O a b x hd y n w g p) (aux_sym_5985 N d f Y W O a b x hd y n w g u))

end aux_sym_10601.P
