import Proofs.PolynomialRings.EAuxiliaryConstant

namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

def IsCoreArithmeticLePred384 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848), T.MatrixLinearNs126 → ∀ k' : ℕ, T.k ≤ k' → ∀ r ∈ T.rules,
  r.S.CoreArithmeticNs186 (Arithmetic2.CoreArithmeticNs2806.ConvexMeasureSitesNs2 k') ∧ (r.K T.o).CoreArithmeticNs186 (Arithmetic2.CoreArithmeticNs2806.ConvexMeasureSitesNs2 k') ∧ absDef_456 (r.K T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.CoreArithmeticNs186 (Arithmetic2.CoreArithmeticNs2806.ConvexMeasureSitesNs2 k') ∧ absDef_456 f.P ≤ T.k ∧
    (ArtinGaloisJoinNs.atom (Arithmetic2.CoreArithmeticNs2806.t r.z {f.ϖ} r.θ) : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)).CoreArithmeticNs186 (Arithmetic2.CoreArithmeticNs2806.ConvexMeasureSitesNs2 k')

def IsCoreArithmeticLePred30 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.MatrixLinearNs126 → 1 ≤ Q → 0 < J → Arithmetic2.E.CoprimeLogStruct T Q J q y e → ∀ v l, 0 ≤ Arithmetic2.artinGaloisDef (y v l) / J ∧ Arithmetic2.artinGaloisDef (y v l) / J ≤ 3

def IsCoreArithmeticLePred140 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (Q Q' : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  Q ≤ Q' → 0 ≤ J → Arithmetic2.E.CoprimeLogStruct T Q' J q y e → Arithmetic2.E.CoprimeLogStruct T Q J q y e

def AbsStruct80 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R D l₀ η e : ℝ),
  0 < l₀ → 0 ≤ η → (∀ f ∈ pl, 0 ≤ c f) → |R - l₀ * D| ≤ η * l₀ →
  (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
    ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀)

def CoreArithmeticStruct434 : Prop := ∀ {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ),
  pl.length ≤ k → 0 ≤ b → (∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) → 0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b

def IsAbsLePred150 : Prop := ∀ (k F m : ℕ) (C γ l₀ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * l₀ → 0 ≤ C → C ≤ k * (3 * k) →
  0 ≤ γ → γ ≤ k → (|C - γ| + 2 * C) * (1 / ((20 * k ^ 4 : ℕ) : ℝ)) + 1 / (m : ℝ) / l₀ ≤ 1 / (k : ℝ)

def IsCoreArithmeticLePred8 : Prop := ∀ (k F m : ℕ) (A convexMeasureDef_132 : ℝ), 1 ≤ k → m = 2 * k * F → A ≤ F → convexMeasureDef_132 ≤ 1 → 1 ≤ F * convexMeasureDef_132 →
  k + 1 ≤ 20 * k ^ 4 ∧ k ≤ m ∧ A ≤ m ∧ 1 ≤ (m : ℝ) * convexMeasureDef_132

def IsCoreArithmeticLePred372 : Prop := ∀ (k F m p : ℕ) (convexMeasureDef_132 σ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * convexMeasureDef_132 → convexMeasureDef_132 ≤ 1 → (m : ℝ) ≤ σ →
  σ ^ 3 ≤ p → (k : ℝ) ≤ convexMeasureDef_132 * σ ∧ (convexMeasureDef_132 * σ) ^ 3 ≤ p ∧ k < p ∧ (F : ℝ) ≤ σ

def IsComputableMonoEqPred : Prop := ∀ MatrixLinearNs1232 FP : ℕ → ℕ, Computable MatrixLinearNs1232 → Computable FP → Monotone MatrixLinearNs1232 → Monotone FP →
  Computable (fun k => FP (2 * k * MatrixLinearNs1232 (20 * k ^ 4)) + 1) ∧ Monotone (fun k => FP (2 * k * MatrixLinearNs1232 (20 * k ^ 4)) + 1)

end Arithmetic2.E.CoreArithmeticNs2322
