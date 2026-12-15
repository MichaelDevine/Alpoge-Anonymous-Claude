module
public import Proofs.AbelianHeights.Siegel
public import Proofs.WittSubspace.WittSubspaceNs1048MapsConvexMeasureNs106Part2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Height Module

structure Cone where
  θ : Type
  η : Type
  Φ : Type
  A : Type
  [val_fld_632 : Fintype θ]
  [val_fld_2348 : Fintype η]
  [val_fld_4082 : Fintype Φ]
  [coreArithmeticDef_1330 : Fintype A]
  [prop_fld_2294 : DecidableEq θ]
  [val_fld_6522 : DecidableEq η]
  wt : η → ℕ
  I : Ideal (MvPolynomial (θ ⊕ η) ℤ)
  IsMatrixLinearIffPred80 : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I
  k₁ : ℕ
  W : Φ → MvPolynomial (θ ⊕ η) ℤ
  weighted_homog_eq_fld : ∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) k₁
  bound : A → Finset (θ ⊕ η)
  eqn : ∀ α, bound α → MvPolynomial (θ ⊕ η) ℤ
  abs_mem_lem_180 : ∀ α i, eqn α i ∈ I
  Δ : A → MvPolynomial (θ ⊕ η) ℤ
  weighted_homog_exists_fld : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) m
  matrix_det_dvd_fld : ∀ α, (Matrix.of fun i j : bound α => pderiv (j : θ ⊕ η) (eqn α i)).det ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (eqn α))

attribute [instance] Cone.val_fld_632 Cone.val_fld_2348 Cone.val_fld_4082 Cone.coreArithmeticDef_1330 Cone.prop_fld_2294 Cone.val_fld_6522

namespace Cone

variable (𝒞 : Cone)

def mvpolyPolyIdealDef : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt

def IsWittSubspacePropPred52 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) S) : Prop :=
  (∀ G ∈ 𝒞.I, aeval x G = 0) ∧ ∃ α, IsUnit ((aeval x (𝒞.Δ α)).coeff 0)

def depth : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 2) fun _ => 1

def IsWeightedHomogPrimeTotDegExistsPred (g e b : ℕ) : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∀ x : Fin d → ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) (MatrixLinearNs370.AlgClosureLoc6 p), (∀ j, 𝒞.IsWittSubspacePropPred52 (x j)) →
      ∃ P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth,
        (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.mvpolyPolyIdealDef v.1.1 * p ^ v.1.2) (p * e + b) ∧
          (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
        (∀ j, ∃ f, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (x j) (P f) ≠ 0) ∧
        ∀ (S : Type) [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) S),
          𝒞.IsWittSubspacePropPred52 y →
          (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ y (P f) =
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ y (P f')) ∧
          ∀ f (t : WittVector p S), t.coeff 0 = 1 →
            ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t ^ 𝒞.mvpolyPolyIdealDef l * y l) (P f) =
              ev (MatrixLinearNs370.AlgClosureLoc6 p) _ y (P f)

def matrixDef_90 {g M : ℕ} (val_fld_4770 : 𝒞.θ ≃ CoreArithmeticNs3768 g M) (value : 𝒞.η → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : 𝒞.θ ⊕ 𝒞.η → ℂ :=
  Sum.elim (fun a => matrixDef_668 M τ (val_fld_4770 a)) value

def CoreArithmeticNs218 (g M : ℕ) : Prop :=
  𝒞.k₁ = abelianHeightsDef_282 g ∧
    ∃ (val_fld_4770 : 𝒞.θ ≃ CoreArithmeticNs3768 g M) (val_fld_2292 : 𝒞.Φ ≃ Frame g M)
      (value : 𝒞.η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        (∀ G ∈ 𝒞.I, aeval (𝒞.matrixDef_90 val_fld_4770 (fun y => value y τ) τ) G = 0) ∧
        (∃ α, aeval (𝒞.matrixDef_90 val_fld_4770 (fun y => value y τ) τ) (𝒞.Δ α) ≠ 0) ∧
        (∃ f, aeval (𝒞.matrixDef_90 val_fld_4770 (fun y => value y τ) τ) (𝒞.W f) ≠ 0) ∧
        ∀ f, aeval (𝒞.matrixDef_90 val_fld_4770 (fun y => value y τ) τ) (𝒞.W f) = c * matrixDetMatrixDef_8 M τ (val_fld_2292 f)

end Cone

def IsWittSubspaceExistsPred146 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ (𝒞 : Cone) (b : ℕ), 𝒞.CoreArithmeticNs218 g M ∧ 𝒞.IsWeightedHomogPrimeTotDegExistsPred g (g * abelianHeightsDef_282 g - 2) b

end Arithmetic2.AbelianHeights
