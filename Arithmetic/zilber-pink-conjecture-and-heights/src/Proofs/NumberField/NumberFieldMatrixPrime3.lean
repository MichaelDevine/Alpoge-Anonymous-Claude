import Proofs.MvPolynomial.MvpolyMatrixFinrank22
import Proofs.Matrix.MatrixDetFinrank23
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix25
import Proofs.Matrix.MatrixComplexNorm39
import Proofs.Galois.GaloisNumberFieldFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_4729.AuxNs4961 NumberField
open aux_sym_6671.aux_sym_7836 (AuxNs5604)
variable (S : aux_sym_10109) (D : AuxStruct54) (R : ℕ)
def auxDef_602 := aux_sym_2926 fun h : aux_sym_2639.auxDef_13383 S ∧ aux_sym_10278.AuxNs363 D => h.1 D h.2
def auxDef_4929 := aux_sym_2926 fun h : aux_sym_2639.auxDef_3701 ∧ aux_sym_10278.AuxNs363 D => h.1 D h.2
def auxDef_13668 (k : ℕ) := aux_sym_2926 fun h : H.AuxNs6120 ∧ ∀ i, D.AuxStruct153 3 k fun y => (S.C D).θ 3 y i => h.1 D _ k h.2
def primeComplexDef_13 : Prop := ∃ (g : AuxStruct292 D (S.C D)) (ζ : ℂ), aux_sym_4881 R g ∧ aux_sym_1701 R ζ ∧
  ∀ (p : ℕ) [Fact p.Prime] (v : AuxNs5604 p), R < p → AuxNs2424.aux_sym_7783 v → v.σ ζ = ζ → ∃ e : aux_sym_6649 D (S.C D) p, e.v = v ∧ e.toAuxStruct292 = g
structure AuxStruct101 : Prop where
  abs : auxDef_150 R
  env : primeComplexDef_13 S D R
  aux_sym_9820 : aux_sym_1701 R ((S.C D).ζ 3)
  aux_sym_2442 : aux_sym_10278.AuxNs363 D → (∃ c ≤ R, auxDef_602 S D c) ∧ (∃ c ≤ R, auxDef_4929 D c) ∧ (∃ c ≤ R, AuxNs301.logDef_101 S D c) ∧
    ∀ k, (∀ i, D.AuxStruct153 3 k fun y => (S.C D).θ 3 y i) → ∃ ζ, aux_sym_1701 R ζ ∧ auxDef_13668 S D k ζ
def auxDef_3123 : Prop := GaloisNumberFieldNs65.AuxNs4553 → ∀ S D R (r₀ : ℕ) [Fact r₀.Prime], Top.auxDef_13952 D → AuxStruct101 S D R → 2 < r₀ → r₀ ≤ R → AuxStruct21 S D (ack 8 R) r₀

def auxDef_13128 : Prop := ∀ (s : AuxStruct242) R, aux_sym_6058 R → aux_sym_270 s.s.L R → ∀ a, ∃ c ≤ A 9 R, aux_sym_2926 (fun h : aux_sym_5162.matrixComplexCoeffDef_3 => h s a) c
def auxDef_2702 : Prop := ∀ (s : AuxStruct242) R, aux_sym_6058 R → aux_sym_270 s.s.L R → ∃ c ≤ A 9 R, ∃ r ≤ A 9 R, aux_sym_3268 (fun h : aux_sym_5162.complexDef_83 => h s) c r
def auxDef_8282 : Prop := ∀ d J R, aux_sym_6058 R → d ≤ R → J ≤ R → ∃ c ≤ A 9 R, aux_sym_2926 (fun h : aux_sym_5162.auxDef_12685 => h d J) c
def auxDef_10556 : Prop := ∀ n R, aux_sym_6058 R → n ≤ R → ∃ c ≤ A 9 R, aux_sym_2926 (fun h : aux_sym_5162.intermediateFieldNumberFieldFinrankDef_30 => h n) c
def auxDef_14203 : Prop := ∀ n l (H : aux_sym_7836.AuxNs4060 n l) (σ : aux_sym_5566.Std H) R, aux_sym_6058 R → aux_sym_270 H.L R → ∃ N ≤ A 9 R, aux_sym_2926 (fun h : aux_sym_10863 => h n l H σ) N
def auxDef_2190 : Prop := ∀ S D R (a : Top.auxDef_13952 D) (b : Lie.AuxNs46 D.L), AuxStruct101 S D R → ∃ c ≤ A 30 R, aux_sym_2926 (fun h : aux_sym_2880 S => h D a b) c

end aux_sym_4729.AuxNs5718
