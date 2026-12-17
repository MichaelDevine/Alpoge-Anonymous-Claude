import Mathlib

namespace aux_sym_5167.AuxNs6225

open Module

structure AuxNs4519 (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N] where
  B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ
  f : N
  H : N
  aux_sym_7037 : N → Prop
  c : Submodule K W → N
  ch : Submodule K W → ℝ

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

noncomputable def aux_sym_332 (A A' : Submodule K W) : ℝ := (finrank K A' : ℝ) - finrank K A

structure AuxNs4519.AuxNs263 (Z : AuxNs4519 K W N) : Prop where
  fin : Module.Finite K W
  symm : ∀ D D', Z.B D D' = Z.B D' D
  iso : Z.B Z.f Z.f = 0
  rat : ∀ D, ∃ q : ℚ, Z.B Z.f D = q
  aux_sym_5093 : ∀ D, Z.B Z.f D = 0 → Z.B D D ≤ 0
  zero : Z.aux_sym_7037 0
  add : ∀ D D', Z.aux_sym_7037 D → Z.aux_sym_7037 D' → Z.aux_sym_7037 (D + D')
  smul : ∀ (q : ℚ) D, 0 ≤ q → Z.aux_sym_7037 D → Z.aux_sym_7037 (q • D)
  aux_sym_3640 : ∀ D, Z.aux_sym_7037 D → 0 ≤ Z.B Z.f D ∧ 0 ≤ Z.B Z.H D
  aux_sym_5331 : 0 < Z.B Z.H Z.H ∧ 0 ≤ Z.B Z.f Z.H
  bot : Z.c ⊥ = 0 ∧ Z.ch ⊥ = 0
  step : ∀ A A', A ≤ A' → aux_sym_332 A A' = 1 → Z.ch A' - Z.ch A = Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)
  bound : ∃ C : ℝ, ∀ A, Z.B Z.f (Z.c A) ≤ C
  fld_2291 : ∀ A A', A ≤ A' → (∀ A'', A ≤ A'' → A'' ≤ A' →
    aux_sym_332 A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ aux_sym_332 A A'' * Z.B Z.f (Z.c A' - Z.c A)) →
      aux_sym_332 A A' * (Z.ch A' - Z.ch A) ≤ Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)
  two : ∀ (Q : Submodule K W) X, finrank K Q = 2 → 0 < Z.B Z.f X → Z.B (Z.c Q) (Z.c Q) - 2 * Z.ch Q < 12 * Z.B X X →
    ∃ m : ℕ, 0 < m ∧ ∃ l : Fin m → Submodule K W, (∀ i, l i ≤ Q ∧ finrank K (l i) = 1) ∧
      (Z.aux_sym_7037 (∑ i, Z.c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • Z.c Q - X)) ∨
        Z.aux_sym_7037 (∑ i, Z.c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • Z.c Q + X)))
  line : ∀ (l : Submodule K W) P, finrank K l = 1 → Z.aux_sym_7037 (Z.c l - P) → 0 < Z.B Z.f P → Z.B P P ≤ 0
  pos : ∀ A, Z.B Z.H (Z.c A) ≤ Z.B Z.H (Z.c ⊤)

def auxDef_11553 : Prop := ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]
  (Z : AuxNs4519 K W N), Z.AuxNs263 → 3 * Z.ch ⊤ * Z.B Z.H Z.H ≤ Z.B Z.H (Z.c ⊤) ^ 2

end aux_sym_5167.AuxNs6225
