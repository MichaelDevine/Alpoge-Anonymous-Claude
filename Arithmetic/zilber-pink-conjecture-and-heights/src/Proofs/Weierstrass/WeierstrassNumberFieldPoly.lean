import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266

open NumberField IsDedekindDomain Height Polynomial WeierstrassCurve.Affine

noncomputable section

abbrev aux_decl_372 {F : Type*} [Field F] [CharZero F] (t : F) : ℝ := absLogHeight₁ t

def numberFieldIdealProdDef_2 (F : Type*) [Field F] [NumberField F] (x : F) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    if v.valuation F x ≠ 1 ∨ v.valuation F (1 - x) ≠ 1 then (Ideal.absNorm v.asIdeal : ℝ) else 1

def numberFieldFinrankLogDef_59 (F : Type*) [Field F] [NumberField F] (t : F) : ℝ :=
  Real.log (numberFieldIdealProdDef_2 F t) / (Module.finrank ℚ F : ℝ)

def numberFieldFinrankLogDef_31 (F : Type*) [Field F] [NumberField F] : ℝ :=
  Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ)

def numberFieldFinrankDef_51 (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    aux_decl_372 t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + numberFieldFinrankLogDef_59 F t + numberFieldFinrankLogDef_31 F)

noncomputable instance h_step_36458 (K : Type) [Field K] : DecidableEq (AlgebraicClosure K) :=
  Classical.decEq _

abbrev aux_sym_3628 {K : Type} [Field K] (W : WeierstrassCurve K) : Type :=
  (W.toAffine⁄(AlgebraicClosure K)).Point

abbrev aux_sym_7594 {K : Type} [Field K] (W : WeierstrassCurve K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : aux_sym_3628 W →+ aux_sym_3628 W :=
  Point.map (W' := W.toAffine) (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)

def weierstrassAlgHomDef_3 {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) : Prop :=
  ∃ T : aux_sym_3628 W, addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, aux_sym_7594 W σ T ∈ AddSubgroup.zmultiples T

def weierstrassEvalDef {K : Type} [Field K] (W : WeierstrassCurve K) : Prop :=
  ∃ φ : aux_sym_3628 W →+ aux_sym_3628 W, (∀ n : ℤ, ∃ P : aux_sym_3628 W, φ P ≠ n • P) ∧
    ∃ a b : (AlgebraicClosure K)[X], b ≠ 0 ∧
      ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
        b.eval x ≠ 0 → ∃ (y' : AlgebraicClosure K)
          (h' : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular (a.eval x / b.eval x) y'),
          φ (Point.some x y h) = Point.some (a.eval x / b.eval x) y' h'

def weierstrassNumberFieldFinrankDef_64 (c κ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
    ¬ weierstrassEvalDef W → weierstrassAlgHomDef_3 W N →
      (N : ℝ) ≤ c * ((Module.finrank ℚ K : ℝ) * (1 + aux_decl_372 W.j)) ^ κ

def aux_sym_2312 (A : ℝ) (B : ℕ) (d : ℕ) : ℕ := ⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊

def aux_sym_5336 : ℕ := 10 ^ 53

def weierstrassNumberFieldFinrankDef_32 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → numberFieldFinrankDef_51 A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      weierstrassAlgHomDef_3 W N →
        N ≤ aux_sym_2312 A B (Module.finrank ℚ K) ^ aux_sym_5336 ∨
          aux_decl_372 W.j ≤ (aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) ^ aux_sym_5336 * Real.log (6 * N)

def weierstrassNumberFieldFinrankDef_67 : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → numberFieldFinrankDef_51 A B → 1 ≤ c → 1 ≤ κ → weierstrassNumberFieldFinrankDef_64 c κ →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ weierstrassEvalDef W → weierstrassAlgHomDef_3 W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) ^ (aux_sym_5336 + 2)) ^ (2 * κ)

theorem of_weierstrass_lem_10 {K : Type} [Field K] (W : WeierstrassCurve K) : weierstrassAlgHomDef_3 W 1 :=
  ⟨0, addOrderOf_zero, fun σ => by simp⟩

theorem aux_le_lem_10062 {A : ℝ} (hA : 1 ≤ A) (B : ℕ) {d : ℕ} (hd : 1 ≤ d) : 1024 ≤ aux_sym_2312 A B d := by
  unfold aux_sym_2312
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have aux_sym_10106 : (1 : ℝ) ≤ 6 * (d : ℝ) := by linarith
  have h1 : (1 : ℝ) ≤ (6 * (d : ℝ)) ^ (B + 4) := one_le_pow₀ aux_sym_10106
  have h2 : (1024 : ℝ) ≤ 1024 * A * (6 * (d : ℝ)) ^ (B + 4) := by nlinarith
  have h3 : ((1024 : ℕ) : ℝ) ≤ (⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊ : ℝ) :=
    le_trans (by norm_num) (le_trans h2 (Nat.le_ceil _))
  exact_mod_cast h3

end

end aux_sym_8266
