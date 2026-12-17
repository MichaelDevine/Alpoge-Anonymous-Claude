import Proofs.Matrix.MatrixTraceSubmodule9
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.Valuation.ValuationAlgHomSubring2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open Module
open scoped NNReal Classical

section AuxStruct209
variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F) {r : ℕ}

def aux_decl_138 (n : ℤ) (z : F) (P : aux_sym_9762 k F) (i : ℤ) (q : F) : k := P.aux_decl_4 z i (q / X.D z ^ n)

def aux_decl_27 (n : ℤ) (a : Derivation ℤ F F) (q : F) : F := a q + n * X.D (a X.x) * q

def aux_sym_31 (f : F) : Derivation ℤ F F := f • X.D.restrictScalars ℤ

def AuxNs1001 (a : Derivation ℤ F F) (D : Finset (aux_sym_9762 k F)) (z : aux_sym_9762 k F → F) (N : ℕ) : Prop :=
  (∀ P ∈ D, P.aux_sym_61 (z P) = 1 ∧ P.aux_decl_218 (1 - N) (a (z P))) ∧ ∀ P ∉ D, P.aux_decl_218 0 (a P.aux_sym_350)

def AuxNs157 (n : ℤ) (P : aux_sym_9762 k F) (z : F) (e : ℕ → F) : Prop :=
  ∀ j : ℕ, e j ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧ ∀ i, aux_decl_138 X n z P (aux_sym_6568 i) (e j) = if i = j then 1 else 0

def derivationFinsetDef_7 (n : ℤ) (a : Derivation ℤ F F) (D : Finset (aux_sym_9762 k F)) (z : aux_sym_9762 k F → F) (N : ℕ)
    (e : aux_sym_9762 k F → ℕ → F) (q : Fin r → F) (τ : k) : Prop :=
  matrixTraceFinsetDef (fun P => aux_decl_138 X n (z P) P) (aux_decl_27 X n a) n (fun P => P.aux_decl_4 (z P) 1 (a (z P))) D N e q τ

def AuxNs346 (n : ℤ) (a : Derivation ℤ F F) (D : Finset (aux_sym_9762 k F)) (z : aux_sym_9762 k F → F) (N : ℕ) (q : Fin r → F)
    (τ : k) : Prop := ∃ e, (∀ P ∈ D, AuxNs157 X n P (z P) (e P)) ∧ derivationFinsetDef_7 X n a D z N e q τ

end AuxStruct209

section AuxNs6813
variable {L ι : Type} [Field L] (S : AuxNs5357 L) {r : ℕ}

def auxDef_10302 (n : ℤ) (f q : ∀ i, S.K i) : ∀ i, S.K i := fun i => aux_decl_27 (S.X i) n (aux_sym_31 (S.X i) (f i)) (q i)

def auxDef_5497 (n : ℤ) (z : ∀ β : S.aux_sym_10325, S.K β.1) (β : S.aux_sym_10325) (i : ℤ) (q : ∀ i, S.K i) : L :=
  aux_decl_138 (S.X β.1) n (z β) β.2 i (q β.1)

def aux_sym_10202 (f : ∀ i, S.K i) (z : ∀ β : S.aux_sym_10325, S.K β.1) (β : S.aux_sym_10325) : L := β.2.aux_decl_4 (z β) 1 (f β.1 * (S.X β.1).D (z β))

def finsetDef_255 (π : ι → S.aux_sym_10325) (D : Finset ι) : Prop :=
  Set.InjOn π D ∧ (∀ x ∈ D, π x ∉ S.aux_decl_114) ∧ ∀ i, ∃ x ∈ D, (π x).1 = i

def finsetDef_30 (f : ∀ i, S.K i) (π : ι → S.aux_sym_10325) (D : Finset ι) (z : ∀ β : S.aux_sym_10325, S.K β.1) (N : ℕ) : Prop :=
  ∀ β : S.aux_sym_10325, β.2.aux_sym_61 (z β) = 1 ∧
    β.2.aux_decl_218 (if β ∈ D.image π then 1 - N else if β ∈ S.aux_decl_114 then 1 else 0) (f β.1 * (S.X β.1).D (z β))

def finsuppDef_40 (n : ℤ) (β : S.aux_sym_10325) (z : ∀ β : S.aux_sym_10325, S.K β.1) (e : ℕ → ∀ i, S.K i) : Prop :=
  ∀ j : ℕ, e j ∈ S.aux_sym_4509 n (Pi.single β.1 (Finsupp.single β.2 ((j : ℤ) + 1))) ∧
    ∀ i, auxDef_5497 S n z β (aux_sym_6568 i) (e j) = if i = j then 1 else 0

def finsetDef_237 (n : ℤ) (f : ∀ i, S.K i) (π : ι → S.aux_sym_10325) (D : Finset ι) (z : ∀ β : S.aux_sym_10325, S.K β.1) (N : ℕ)
    (e : ι → ℕ → ∀ i, S.K i) (q : Fin r → ∀ i, S.K i) (τ : L) : Prop :=
  matrixTraceFinsetDef (fun x => auxDef_5497 S n z (π x)) (auxDef_10302 S n f) n (fun x => aux_sym_10202 S f z (π x)) D N e q τ

end AuxNs6813

section Model
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : AuxNs5357 L} (M : AuxStruct121 Ω F S)

def aux_sym_5619 (x : aux_sym_9762 Ω F) : F := M.par (M.sp x) - algebraMap Ω F (x.val (M.par (M.sp x)))

def auxDef_12100 (β : S.aux_sym_10325) : S.K β.1 := M.red β.1 (M.par β)

def derivationDef_133 (a : Derivation ℤ F F) (i : S.ι) : S.K i := M.red i (a (M.z i))

def algHomDef_222 (β : S.aux_sym_10325) (c : Ω) : Prop := M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F c

def auxDef_14007 (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) : Prop := ∀ c, b (d c) ≤ b c

variable (L) in
def Flat (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) : Prop := ∀ c : L, b (d (algebraMap L Ω c)) < 1

structure Integral (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F) (D : Finset (aux_sym_9762 Ω F))
    (N : ℕ) : Prop where
  log : auxDef_14007 b d
  lift : AuxNs1031 d a
  marks : finsetDef_255 S M.sp D
  aux_sym_889 : AuxNs1001 a D (aux_sym_5619 M) N
  size : ∀ i, M.v i (a (M.z i)) ≤ 1

def aux_sym_7087 (b : Valuation Ω ℝ≥0) (c : Ω) (l : L) : Prop := b (c - algebraMap L Ω l) < 1

def algHomDef_189 {t : Ω} (b : aux_sym_3292 L t) (τ : Ω) (ρ : ℚ) : Prop := (aux_sym_6360 (b.1 t) = -1 → b.1 (-t * τ - ρ) < 1) ∧
  ∀ c : L, aux_sym_6360 (b.1 (t - algebraMap L Ω c)) = 1 → b.1 ((t - algebraMap L Ω c) * τ - ρ) < 1

end Model

def aux_sym_9420 (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F], Frame k F → Prop) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F), p k F X

end aux_sym_5167.AuxNs6291.AuxNs253
