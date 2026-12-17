import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomPrime2
import Proofs.Polynomial.PolyMatrixDet101
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix Polynomial AuxStruct54
open aux_sym_7836 (AuxNs5604 aux_sym_3395 Eqv AuxNs34 aux_sym_3308)
open AuxNs2521 (aux_sym_8606 aux_sym_10453)
open AuxNs2424 (aux_sym_7783)
open Top (aux_sym_6424)
open aux_sym_4504 (AuxNs6081 AuxNs742)
variable (D : AuxStruct54)
variable {D}
section
variable {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] (e : aux_sym_4504.aux_sym_6649 D C p)
end
def matrixDetRingHomDef_12 : Prop := aux_sym_4504.AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => ∀ M, ∀ a ∈ e.𝒜 M, ∀ (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R),
  IsUnit (x (Matrix.of fun i j => a.d i (f j)).det) → (∀ j, x (f j) ∈ e.ι.range) → ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x
def auxDef_13807 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 D)) (aux_sym_4729.Y.aux_sym_326 2) aux_sym_4729.Y.aux_sym_10453 fun (k : aux_sym_6424) => FiniteDimensional ℚ k ∧ ∀ 𝔱 x δ₀, AuxNs6081 D 𝔱 x → AuxNs163 D 𝔱 δ₀ → ∃ N, 0 < N ∧
  ∀ q (w : AuxNs5604 q) u, ¬ q ∣ N → One w (k ⊔ IntermediateField.adjoin ℚ (aux_sym_638 δ₀)) → (S.C D).AuxNs1714 w.σ x x u → ∃ ψ, AuxNs742 D 𝔱 ψ ∧
    (∀ M, 0 < M → M.Coprime q → Eqv q M ψ (aux_sym_3395 (u M))) ∧ ∀ (z : aux_sym_3583 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (Complex.I • aux_sym_135 x) *ᵥ z = (k : ℂ) • z → AuxNs6498.aux_decl_38 ψ *ᵥ z = a • z → w.ν a = w.ν q ^ k
def auxDef_4961 : Prop := auxDef_10135 → auxDef_13919 → detNormAevalDef → auxDef_1748 → auxDef_11381 → ∀ S, aux_sym_4504.primeComplexDef_17 S → auxDef_13807 S
def auxDef_5534 : Prop := aux_sym_2902.aux_sym_67 → aux_sym_2902.aux_sym_3388 → auxDef_10135 → auxDef_13919 → detNormAevalDef → auxDef_5734 → auxDef_1748 → polyCoprimeComplexDef → ∀ S, auxDef_13807 S → aux_sym_4504.complexDef_660 S
def auxDef_5429 : Prop := detNormAevalDef → polyDetPrimeDef → primeDef_11 → aux_sym_4504.primeDef_62
variable (C : D.AuxNs171) (l : ℕ) [Fact l.Prime]
end aux_sym_6671.AuxNs5964
