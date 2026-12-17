import Proofs.MvPolynomial.MvpolyComplexDist
import Proofs.MvPolynomial.MvpolyMatrixTrace12
import Proofs.MvPolynomial.MvpolyMatrixDet192
import Proofs.MvPolynomial.MvpolyMatrixTrace17
import Proofs.MvPolynomial.MvpolyMatrixComplex74
import Proofs.Matrix.MatrixTraceSubmodule14

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.C
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 MvPolynomial
open aux_sym_4729 (A aux_sym_6058 aux_sym_2788 AuxNs4330 aux_sym_6687 AuxStruct114 aux_decl_957 aux_sym_8270)
open aux_sym_4729.AuxNs475 (V aux_sym_8115)
open aux_sym_9078 (aux_sym_3628)
open aux_sym_3620 (aux_sym_5576 aux_sym_6304 aux_sym_10302)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def cardListDef_3 : Prop := ∀ g r a M b R, aux_sym_3620.aux_sym_8606 (g + 1) M b → b ≤ R → g + r + a ≤ R → ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
  (L : List (AuxNs6402.aux_sym_6047 I)) (Y : (I → ℝ) → aux_sym_3628 (g + r)) (z : (I → ℝ) → V a) (s : aux_sym_10302 I), Fintype.card I ≤ A 9 R ∧ aux_sym_6304 L 20 (A 9 R) ∧
  aux_sym_4729.AuxNs475.AuxNs4441.AuxStruct50 L z (A 9 R) ∧ (Function.Injective fun t => (Y t, z t)) ∧ (∀ t, Y t ∈ aux_sym_2832.aux_sym_10858 g r ∧ s t ≠ 0) ∧
  (∀ p, AuxNs893.auxDef_5027 p → ∀ w ∈ aux_sym_8115 a, ∃ t, Y t = p ∧ z t = w) ∧ (∀ i j, aux_sym_5576 L (A 9 R) fun t => Y t i j) ∧
  ∀ k, aux_sym_5576 L (A 9 R) fun t => s t * aux_sym_2832.co M (Y t) k
def auxDef_232 {g : ℕ} (r M : ℕ) (B : AuxNs6218 g) {κ : Type} (θ : aux_sym_3583 B.D.n ℝ → κ → ℂ) (𝔉 : aux_sym_3583 B.D.n ℝ → Prop) (n c : ℕ) : Prop :=
  ∀ (e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ) (T : Finset (B.P r)) (v : B.P r → ι → ℤ) (f : β → MvPolynomial (aux_sym_2832.aux_sym_3063 g r M × κ) ℂ)
    (Q : L → MvPolynomial (ι ⊕ aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n) ℂ), 0 < e → e ≤ n → Fintype.card ι ≤ n → 1 ≤ Y →
    (∀ k, aux_sym_3620.AuxNs781 Set.univ n (f k)) → (∀ l, (Q l).totalDegree ≤ n) →
    (∀ p ∈ T, AuxNs893.auxDef_5027 p.1 ∧ 𝔉 p.2 ∧ (∀ k, eval (aux_sym_2838 (aux_sym_2832.co M) θ p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (aux_decl_368 p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
    c * Y ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ (x : ℂ → B.P r) (d : ℂ → ι → ℂ), AuxNs4853 x ∧ aux_sym_9078.aux_sym_8435 d ∧ x 0 = p ∧
      (d 0 = fun i => (v p' i : ℂ)) ∧ aux_sym_9078.mvpolyComplexDistDef_12 1 d ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1,
        (∀ k, eval (aux_sym_2838 (aux_sym_2832.co M) θ (x t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (aux_decl_368 (x t))) (Q l) = 0
def auxDef_3761 : Prop := ∀ g r (B : AuxNs6218 g) (μ : ℕ × ℕ), ∃ (L : Type) (Q : L → MvPolynomial (AuxNs1671.N.aux_sym_6119 B r ⊕ aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n) ℂ),
  (∀ l, (Q l).totalDegree ≤ (μ.1 + μ.2 + 2) * 3) ∧ ∀ d, ∀ x ∈ B.X r, (∀ l, eval (Sum.elim d (aux_decl_368 x)) (Q l) = 0) ↔ AuxNs1671.N.aux_sym_3505 μ d x
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def auxDef_8680 : Prop := ∀ g M, AuxNs893.AuxNs34 6 g M → ∀ r (B : AuxNs6218 g) R, AuxNs893.aux_sym_9622 g r M R → aux_sym_2788 B.D R → auxDef_232 r M B ((S.C B.D).θ M) (aux_sym_6687 B.D R) R (F R)
def auxDef_9317 : Prop := (∀ (D D' E : AuxStruct54) e R y y', aux_sym_2902.auxDef_688 (E := E) e → aux_sym_2788 D R → aux_sym_2788 D' R → aux_sym_6687 D R y → aux_sym_6687 D' R y' → aux_sym_6687 E (F R) (aux_sym_2902.aux_sym_297 e y y')) ∧
  ∀ g (D : AuxStruct54) ρ π R (τ : aux_sym_3628 g), aux_sym_2902.linearMapSumDef_7 D ρ π → g ≤ R → aux_sym_2788 D R → (∀ i, AuxNs4330 R (ρ (Pi.single i 1))) → aux_sym_9078.AuxNs143 (1 / R) τ →
    aux_sym_6687 D (F R) (π τ)
def auxDef_9702 : Prop := ∀ g r (B : AuxNs6218 g) R, g + r ≤ R → aux_sym_8460 B R → ∀ (N : ℕ) (l : B.L r) p, 1 ≤ N → aux_sym_2832.auxDef_12497 (1 / R) p.1 → aux_sym_6687 B.D R p.2 →
  aux_sym_7570 l p → aux_sym_1601 l N → ∃ v, AuxNs1671.N.AuxStruct249 l (F R * N ^ F R) v
def auxDef_12119 : Prop := aux_sym_2832.traceSubmoduleComplexDef_2 → aux_sym_6671.F.aux_sym_3740 → AuxStruct114 F → aux_sym_4729.auxDef_12687 F → auxDef_9317 F → auxDef_9702 (aux_sym_8270 F)
def auxDef_11170 : Prop := cardListDef_3 → aux_decl_957 F → aux_sym_4729.AuxNs475.auxDef_4500 F → aux_sym_4729.AuxNs3530.auxDef_4023 F S → auxDef_8680 (aux_sym_8270 F) S
def aux_decl_950 : Prop := auxDef_3761 → AuxStruct114 F → auxDef_8680 F S → auxDef_9317 F → auxDef_9702 F → auxDef_13299 (aux_sym_8270 F) S ∧ mvpolyComplexDistDef_9 (aux_sym_8270 F) S
end AuxNs5875.C
