module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly10

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def matrixDetZmodDef_5 (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 2 => Fintype.piFinset fun _ : Fin 2 =>
    Finset.Icc (-(T : ℤ)) T).filter
    fun M => (Matrix.of M).det = 1 ∧ (Matrix.of M).map (Int.cast : ℤ → ZMod p) = g).card

def matrixZmodPrimeDef_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : SL(2, ZMod p)) (T : ℕ), p ^ 12 ≤ T → 2 ^ 800 ≤ T →
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤
      matrixDetZmodDef_5 p (g : Matrix (Fin 2) (Fin 2) (ZMod p)) T

noncomputable def aux_sym_6391 (k : ℝ) (F : ℍ → ℂ) (ζ : ℍ) : ℝ := ‖F ζ‖ * ζ.im ^ k

noncomputable def complexDef_263 : ℍ := ⟨3 / 2 * Complex.I, by simp⟩

noncomputable def expLogDef_6 (k T : ℝ) (M n : ℕ) : ℝ :=
  100 * Real.exp 4 * k * T ^ 2 * (2 * Real.log T + 5) / (M * n)

def complexDistExpDef : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (red : SL(2, ℤ) →* G) (F : G → ℍ → ℂ) (k T : ℝ) (M : ℕ),
    (∀ g, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F g)) → (∀ g, IsBoundedAtImInfty (F g)) → 0 ≤ k → 1 ≤ T →
    0 < M →
    (∀ g (γ : SL(2, ℤ)) z, aux_sym_6391 k (F g) (γ • z) = aux_sym_6391 k (F (g * red γ)) z) →
    (∀ h : G, ∃ t : Finset SL(2, ℤ), M ≤ t.card ∧ ∀ γ ∈ t, red γ = h ∧ ∀ i j, |(γ i j : ℝ)| ≤ T) →
    ∃ w ∈ Metric.ball complexDef_263 (1 / 5), ∀ g (ζ : ℍ),
      aux_sym_6391 k (F g) ζ ^ Fintype.card G ≤ (∏ g', aux_sym_6391 k (F g') w) *
        Real.exp (Fintype.card G * (k * |Real.log ζ.im| + expLogDef_6 k T M (Fintype.card G)))

end AuxNs3019
