import Proofs.Matrix.MatrixRingHomComplex14
import Proofs.MvPolynomial.MvpolyMatrixSubmodule79

set_option autoImplicit false
noncomputable section
namespace AuxNs5875
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 MvPolynomial
open aux_sym_4729 (aux_sym_2788)
open AuxNs1671.J (aux_sym_4775)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def auxDef_10299 {g : ℕ} (r : ℕ) (B B' : AuxNs6218 g) (B₂ : AuxNs6218 (g + g)) (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n) {E₂ : AuxStruct54}
    (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (c : ℕ) : Prop := ∀ G : aux_sym_5898 E₂.n, ∃ U : aux_sym_5898 B₂.E.n,
  (∀ N y, E₂.aux_sym_5787 G y → E₂.AuxNs313 G N → ∃ N' ≤ (N + 2) ^ c, B₂.E.AuxNs313 U N') ∧
    ∀ 𝔥 (x : B.P r) (x' : B'.P r), aux_sym_7570 (B := B₂) (𝔥, U) (aux_sym_2832.aux_sym_2836 x.1 x'.1, aux_sym_2902.aux_sym_297 e x.2 x'.2) ↔ AuxNs21 B B' e₂ 𝔥 G x x'
def auxDef_4554 : Prop := ∀ g r (B B' : AuxNs6218 g) (B₂ : AuxNs6218 (g + g)) e (E₂ : AuxStruct54) e₂ R, aux_sym_2902.auxDef_688 (E := B₂.D) e → aux_sym_2902.auxDef_688 (E := E₂) e₂ → g ≤ R →
  aux_sym_8460 B R → aux_sym_8460 B' R → aux_sym_8460 B₂ R → aux_sym_2788 E₂ R → auxDef_10299 r B B' B₂ e e₂ (F R)
def auxDef_2594 : Prop := ∀ F S, aux_sym_703 F S → auxDef_4554 (aux_sym_4729.aux_sym_8270 F)
def mvpolyComplexDistDef_9 : Prop := aux_sym_7508 S 6 fun g M a _ R => ∀ (B₂ : AuxNs6218 (g + g)) (e₂ : Fin a.B.D.n ⊕ Fin a.B.D.n ≃ Fin B₂.D.n) (s : a.B.P a.r), aux_sym_2902.auxDef_688 e₂ →
  aux_sym_8460 B₂ R → AuxNs893.auxDef_5027 s.1 → aux_sym_4729.aux_sym_6687 a.B.D R s.2 → ∀ (e : ℕ) (β : Type) (N : ℕ) (T : Finset (a.B.P a.r)) (l : a.B.P a.r → B₂.L (a.r + a.r))
  (f : β → MvPolynomial (aux_sym_2832.aux_sym_3063 g a.r M × Fin ((S.C a.B.D).r M)) ℂ), 0 < e → e ≤ R → 1 ≤ N → (∀ k, aux_sym_3620.AuxNs781 Set.univ R (f k)) →
  (∀ p ∈ T, AuxNs893.auxDef_5027 p.1 ∧ aux_sym_4729.aux_sym_6687 a.B.D R p.2 ∧ aux_sym_7570 (l p) (aux_sym_4775 e₂ s p) ∧ aux_sym_1601 (l p) N ∧
    ∀ k, eval (aux_sym_2838 (aux_sym_2832.co M) ((S.C a.B.D).θ M) p) (f k) = 0) →
  F R * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ x : ℂ → a.B.P a.r, AuxNs4853 x ∧ x 0 = p ∧ aux_sym_4775 e₂ s p ∈ aux_sym_179 (l p') (aux_sym_4775 e₂ s p') ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ k, eval (aux_sym_2838 (aux_sym_2832.co M) ((S.C a.B.D).θ M) (x t)) (f k) = 0) ∧
    ∀ k, aux_sym_5787 k (aux_sym_4775 e₂ s p) → (∀ t ∈ Metric.ball (0 : ℂ) 1, aux_sym_4775 e₂ s (x t) ∈ aux_sym_179 k (aux_sym_4775 e₂ s p)) →
      aux_sym_9078.mvpolyComplexDistDef_12 (1 + aux_sym_5355 (k ⊓ l p') (aux_sym_4775 e₂ s p)) fun t => aux_decl_368 (x t)
def auxDef_10580 : Prop := aux_sym_10509 (fun F S => auxDef_566 F ∧ auxDef_4554 F ∧ auxDef_13299 F S ∧ mvpolyComplexDistDef_9 F S) finsetCardDef_3
end AuxNs5875
