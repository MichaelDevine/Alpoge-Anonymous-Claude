import Proofs.Submodule.FinrankSubmoduleLinearMapDefs

namespace aux_sym_5167.AuxNs6225.aux_sym_25

open Module

def AuxNs366 (p : ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N],
    AuxNs4519 K W N → Prop) : Prop := ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N]
  [Module ℚ N] (Z : AuxNs4519 K W N), Z.AuxNs263 → p K W N Z

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N] (Z : AuxNs4519 K W N)

def aux_sym_92 (s : ℝ) (A A' : Submodule K W) : ℝ := Z.B Z.H (Z.c A' - Z.c A) + s * Z.B Z.f (Z.c A' - Z.c A)

noncomputable def aux_sym_8326 (A A' : Submodule K W) : ℝ :=
  aux_sym_332 A A' * (Z.ch A' - Z.ch A) - Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)

def q (D : N) : ℝ := Z.B Z.H D ^ 2 - Z.B Z.H Z.H * Z.B D D

def AuxNs73 : Prop := AuxNs366 fun _ _ N _ _ _ _ _ Z => 0 < Z.B Z.f Z.H ∧
  (∀ s : ℝ, 0 ≤ s → ∀ D, (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤ (Z.B Z.H D + s * Z.B Z.f D) ^ 2) ∧
  (∀ P D, 0 < Z.B P P → 0 < Z.B Z.f P → 0 < Z.B D D → 0 ≤ Z.B P D → 0 < Z.B Z.f D) ∧
  ∀ (m : ℕ) (D : Fin m → N) (b : Fin m → ℝ), (∀ i, 0 ≤ b i ∧ q Z (D i) ≤ b i ^ 2) → q Z (∑ i, D i) ≤ (∑ i, b i) ^ 2

def auxDef_2642 : Prop := AuxNs366 fun _ _ _ _ _ _ _ _ Z => ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → ∀ A A', A ≤ A' →
  aux_sym_332 A A' ≤ r → (∀ A'', A ≤ A'' → A'' ≤ A' → aux_sym_332 A A' * aux_sym_92 Z s A A'' ≤ aux_sym_332 A A'' * aux_sym_92 Z s A A' + δ) →
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * aux_sym_8326 Z A A' ≤ C * δ ^ 2

def AuxNs5869 : Prop := AuxNs366 fun _ _ _ _ _ _ _ _ Z => ∀ A, A ≠ ⊤ → ∀ η : ℝ, 0 < η → ∃ (A₁ : Submodule _ _) (μ : ℝ), A < A₁ ∧
  aux_sym_92 Z 0 A A₁ = μ * aux_sym_332 A A₁ ∧ -η ≤ μ ∧ (∀ A'', A ≤ A'' → aux_sym_92 Z 0 A A'' ≤ (μ + η) * aux_sym_332 A A'') ∧
  (∀ A'', A₁ ≤ A'' → aux_sym_92 Z 0 A₁ A'' ≤ (μ + η) * aux_sym_332 A₁ A'') ∧ Z.B Z.H Z.H * aux_sym_8326 Z A A₁ ≤ η

def AuxNs215 : Prop := AuxNs366 fun _ _ _ _ _ _ _ _ Z => ∀ (A : Submodule _ _) (a : ℝ),
  (∀ A'', A ≤ A'' → aux_sym_92 Z 0 A A'' ≤ a * aux_sym_332 A A'') → Z.B Z.H Z.H * (Z.ch ⊤ - Z.ch A) ≤ a * aux_sym_92 Z 0 A ⊤

def AuxNs96 : Prop := AuxNs366 fun K W _ _ _ _ _ _ Z => ∀ (Q : Submodule K W) (a : ℝ), finrank K Q = 2 → ∃ C : ℝ, 0 < C ∧
  ∀ X, 0 ≤ Z.B X X → |Z.B Z.H X| ≤ a → ∀ m : ℕ, 0 < m → ∀ l : Fin m → Submodule K W,
    (∀ i, l i ≤ Q ∧ finrank K (l i) = 1) → ∀ E, E = (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X → Z.aux_sym_7037 E →
      -C ≤ Z.B E E ∧ Z.B Z.H E ≤ C

def AuxNs1909 : Prop := AuxNs366 fun K W _ _ _ _ _ _ Z => ∀ Q : Submodule K W, finrank K Q = 2 → 0 < Z.B (Z.c Q) (Z.c Q) →
  0 ≤ Z.B Z.H (Z.c Q) → 3 * Z.ch Q ≤ Z.B (Z.c Q) (Z.c Q)

def AuxNs1440 : Prop := AuxNs73
def auxDef_1225 : Prop := AuxNs73 → auxDef_2642
def auxDef_2660 : Prop := auxDef_2642 → AuxNs5869
def AuxNs4973 : Prop := AuxNs73 → AuxNs5869 → AuxNs215
def auxDef_13391 : Prop := AuxNs73 → AuxNs96
def auxDef_5345 : Prop := AuxNs73 → AuxNs96 → AuxNs1909
def AuxNs5878 : Prop := AuxNs73 → AuxNs5869 → AuxNs215 → AuxNs1909 → auxDef_11553

end aux_sym_5167.AuxNs6225.aux_sym_25
