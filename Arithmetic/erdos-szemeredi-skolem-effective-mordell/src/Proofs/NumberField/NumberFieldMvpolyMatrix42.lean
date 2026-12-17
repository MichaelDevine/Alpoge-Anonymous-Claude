import Proofs.General.AuxModule12
import Proofs.Matrix.MatrixComplexDeriv14

namespace AuxNs4304

open AuxNs2092.K MvPolynomial NumberField Height Module Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def aux_sym_1156 (M : ℕ) (Ω : Matrix ν ν ℂ) (b : aux_sym_6119 ν M) : ℂ := aux_sym_4578 Ω (aux_sym_283 b)

noncomputable def aux_sym_3864 (Ω : Matrix ν ν ℂ) (a : V ν) (j : Option ν) : ℂ :=
  ∑' l : ν → ℤ, j.elim 1 (fun i => (l i : ℂ) + a.1 i) *
    ex ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ aux_sym_822 a.2)

noncomputable def aux_sym_288 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) : Matrix (aux_sym_6119 ν N) (Option ν) ℂ :=
  of fun b j => ex (sym (aux_sym_283 b) a) * aux_sym_3864 Ω (a + aux_sym_283 b) j

noncomputable def aux_sym_296 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (b : aux_sym_6119 ν N) : ℂ := aux_sym_288 N Ω a b none

noncomputable def aux_decl_207 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (I : Option ν → aux_sym_6119 ν N) : ℂ :=
  ((aux_sym_288 N Ω a).submatrix I id).det

noncomputable def aux_decl_185 (M : ℕ) (l : (ν → ℤ) × (ν → ℤ)) : V ν := (M : ℝ)⁻¹ • aux_sym_5846 l

end

def AuxNs352 {L ι : Type} [Field L] (i : L →+* ℂ) (y : ι → L) (v : ι → ℂ) : Prop := ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ y)

structure AuxNs4635 (g M : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  i : L →+* ℂ
  y : aux_sym_6119 (Fin g) M → L
  aux_sym_5808 : aux_sym_4990 Ω
  root : ∃ ζ, i ζ = ex (1 / M ^ 2)
  aux_sym_8965 : AuxNs352 i y (aux_sym_1156 M Ω)

def AuxNs1855 (g M : ℕ) (C : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : AuxNs4635 g M L),
  logHeight z.y ≤ C (finrank ℚ L) * (1 + Real.log |(discr L : ℝ)|)

def auxDef_7746 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop := ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ AuxNs1855 g (M g) (C g)

def matrixComplexDef_2 (g N : ℕ) : Prop := ∀ Ω : Matrix (Fin g) (Fin g) ℂ, aux_sym_4990 Ω → ∀ a, aux_decl_207 N Ω a ≠ 0

def numberFieldDef_87 (g N M c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : AuxNs4635 g M L) l w,
  AuxNs352 z.i w (aux_decl_207 N z.Ω (aux_decl_185 M l)) → (g + 2) * logHeight z.y ≤ logHeight w + c * finrank ℚ L

def auxDef_749 : Prop := ∀ g, ∃ N ≠ 0, 8 ∣ N ∧ matrixComplexDef_2 g N ∧ ∀ M ≠ 0, N ∣ M → ∃ c, numberFieldDef_87 g N M c

def computableDef_57 : Prop := ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℕ), Computable N ∧ Computable₂ c ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ matrixComplexDef_2 g (N g) ∧ ∀ M ≠ 0, N g ∣ M → numberFieldDef_87 g (N g) M (c g M)

def mvpolyMatrixComplexDef_36 : Prop := ∀ (g N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Q : MvPolynomial (aux_sym_6119 (Fin g) N) ℂ), aux_sym_4990 Ω →
  Q.IsHomogeneous k → (∀ a, eval (aux_sym_296 N Ω a) Q = 0) →
    ∀ a j, ∑ b, eval (aux_sym_296 N Ω a) (pderiv b Q) * aux_sym_288 N Ω a b j = 0

def numberFieldDef_16 : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : AuxNs4635 g M L), M ≠ 0 → N ∣ M →
  ∀ l, ∃ x, AuxNs352 z.i x (aux_sym_296 N z.Ω (aux_decl_185 M l)) ∧ logHeight x ≤ logHeight z.y

def AuxNs2320 : Prop := ∀ (g N M k r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (S : Finset (MvPolynomial (Fin r × aux_sym_6119 (Fin g) N) ℂ)), aux_sym_4990 Ω → Even N → M ≠ 0 → N * k.factorial ∣ M →
  ∑ H ∈ S, H.totalDegree ≤ k →
  (∀ H ∈ S, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
    ∃ a : Fin r → V (Fin g), eval (fun v => aux_sym_296 N Ω (a v.1) v.2) H ≠ 0) →
  ∃ l : Fin r → _, ∀ H ∈ S, eval (fun v => aux_sym_296 N Ω (aux_decl_185 M (l v.1)) v.2) H ≠ 0

def AuxNs1574 (k : ℕ → ℕ → ℕ) : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : AuxNs4635 g M L),
  Even N → matrixComplexDef_2 g N → M ≠ 0 → N * (k g N).factorial ∣ M →
  ∃ (f : Option (Fin g) → aux_sym_6119 (Fin g) N) (d : ℕ) (ρ : aux_sym_6119 (Fin g) N → (Fin d → Option (Option (Fin g))) → L), d ≤ k g N ∧
    (∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (aux_sym_296 N z.Ω a ∘ f) Q = 0) → Q = 0) ∧
    logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ k g N * (logHeight z.y + finrank ℚ L) ∧
    ∀ b ∉ Set.range f, let Q : MvPolynomial _ ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f)
      (∀ a, eval (aux_sym_296 N z.Ω a) Q = 0) ∧ ∃ a, eval (aux_sym_296 N z.Ω a) (pderiv b Q) ≠ 0

def AuxNs279 : Prop := ∀ (e : ℕ → ℕ) (k : ℕ → ℕ → ℕ), ∃ m r : ℕ → ℕ → ℕ,
  (Computable e → Computable₂ k → Computable₂ m ∧ Computable₂ r) ∧ ∀ C, AuxNs2565.AuxNs2475 e C → mvpolyMatrixComplexDef_36 →
    numberFieldDef_16 → AuxNs2320 → AuxNs1574 k → ∀ g N c, N ≠ 0 → Even N → matrixComplexDef_2 g N →
      numberFieldDef_87 g N (N * (m g N + 1)) c →
        AuxNs1855 g (N * (m g N + 1)) fun d => r g N * (c + 1) * d + ∑ n ∈ Finset.range (r g N), C n d

def auxDef_255 : Prop := ∀ e C, AuxNs2565.AuxNs2475 e C →
  (∃ M C', auxDef_7746 M C' ∧ (Computable₂ C → ∀ g, Computable (C' g))) ∧
    (Computable e → Computable₂ C → ∃ M C', Computable M ∧ Computable₂ C' ∧ auxDef_7746 M C')

end AuxNs4304
