import Proofs.WittSubspace.ExplicitBoundsMatrixDet90
import Proofs.WittSubspace.WittSubspaceNs424ConvexMeasurePermPart2

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs106
open AbcStatement NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [val_fld_2024 : Fintype σ]
  [val_fld_3148 : DecidableEq σ]
  [val_fld_2118 : Fintype ν]
  [val_fld_5534 : DecidableEq ν]
  [val_fld_3364 : Fintype B]
  [val_fld_5244 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.val_fld_2024 System.val_fld_3148 System.val_fld_2118 System.val_fld_5534 System.val_fld_3364
    System.val_fld_5244

namespace System
variable (S : System)

def IsDerivSumMatrixEqZeroPred {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) : Prop :=
  (∀ i, aeval x (S.ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧
    ∀ s i, ∑ l, v s l * aeval x (pderiv l (S.ρ i)) = 0

def wittSubspaceDef_430 {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) :
    {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} → F :=
  fun I => (Matrix.of fun s t => v s (I.1 t)).det

def abelianHeightsDef_622 {F : Type} [Field F] [NumberField F] (ε : ℝ) (C : ℕ → ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, WittSubspaceNs424.logHeightDef S.β x (S.β (.inl s)) + ε * ∑ b, WittSubspaceNs424.logHeightDef S.β x b +
    C (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def Exceptional {F : Type} [Field F] (e : ℕ) (x : S.σ ⊕ S.ν → F) : Prop :=
  ∃ H : MvPolynomial S.σ ℤ, H ≠ 0 ∧ WittSubspaceNs424.ConvexMeasurePermNs (S.β ∘ Sum.inl) e H ∧ aeval (x ∘ Sum.inl) H = 0

def ConvexMeasureNs48 (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.IsDerivSumMatrixEqZeroPred x v → S.Exceptional e x ∨ logHeight (S.wittSubspaceDef_430 v) ≤ S.abelianHeightsDef_622 ε C x

def IsWittSubspaceEqPred1426 (lead : S.B → S.σ) : Prop := ∀ s, S.β (.inl (lead (S.β (.inl s)))) = S.β (.inl s)

def IsWittSubspaceNeZeroPred2 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) : Prop :=
  (∀ s, x (.inl s) ≠ 0) ∧ ∀ s, x (.inl (lead (S.β (.inl s)))) = 1

def AbelianHeightsNs86 (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.IsDerivSumMatrixEqZeroPred x v → S.IsWittSubspaceNeZeroPred2 lead x →
      S.Exceptional e x ∨ logHeight (S.wittSubspaceDef_430 v) ≤ S.abelianHeightsDef_622 ε C x

abbrev WittSubspaceNs64 (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

abbrev Frame : Type := (S.B → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) × (S.σ → Fin 3)

def absDef_554 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (k : S.Frame)
    (t : S.WittSubspaceNs64 lead) : F :=
  x (k.2.1 t) / x (k.1 (S.β (.inl t))) + ((k.2.2 t : ℕ) : F)

def wittSubspaceDef_992 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (k : S.Frame) : F :=
  (Matrix.of fun s t : S.WittSubspaceNs64 lead =>
    (v s.1 (k.2.1 t) * x (k.1 (S.β (.inl t.1))) - x (k.2.1 t) * v s.1 (k.1 (S.β (.inl t.1)))) /
      x (k.1 (S.β (.inl t.1))) ^ 2 / S.absDef_554 lead x k t).det

structure ArtinGaloisNs80 (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  polynomial_rings_prop_of_matrix_det_lem_8 : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  polynomial_rings_eq_lem_5546 : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.WittSubspaceNs64 lead
  dual : ∀ j s, P.deriv_sum_eq_of_coeff_lem j (X (.inl s)) = if (free j).1 = s then 1 else 0

def ArtinGaloisNs80.artinGaloisDef_22 {S : System} {lead : S.B → S.σ} (M : S.ArtinGaloisNs80 lead) (l : S.σ ⊕ S.ν) :
    Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

def MatrixLinearNs32 (lead : S.B → S.σ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → S.ArtinGaloisNs80 lead), ∀ G : (j : Fin k) → Finset (M j).P.K,
    ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ WittSubspaceNs424.ConvexMeasurePermNs (S.β ∘ Sum.inl) e H ∧
      ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
        S.IsDerivSumMatrixEqZeroPred x v → S.IsWittSubspaceNeZeroPred2 lead x → aeval (x ∘ Sum.inl) H ≠ 0 →
        ∃ (j : Fin k) (z : Arithmetic2.V.CoreArithmeticNs62 (M j).P.K F), (∀ g ∈ G j, g ∈ z.A) ∧
          (∀ q : ℚ, (q : (M j).P.K) ∈ z.A) ∧ ∀ l, ∃ h : (M j).X l ∈ z.A, z.φ ⟨_, h⟩ = x l

end System

open ExplicitBounds.PolynomialRingsNs106.System

def IsWittSubspaceExistsPred52 : Prop :=
  (∀ S : System, ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ), S.ConvexMeasureNs48 ε e C) → WittSubspaceNs424.PolynomialRingsNs106

def IsWittSubspaceExistsPred12 : Prop := ∀ (S : System) (ε : ℝ), 0 < ε →
  (∀ lead, S.IsWittSubspaceEqPred1426 lead → ∃ (e : ℕ) (C : ℕ → ℝ), S.AbelianHeightsNs86 lead ε e C) →
    ∃ (e : ℕ) (C : ℕ → ℝ), S.ConvexMeasureNs48 ε e C

def _root_.Arithmetic2.V.PolynomialRingsNs106.IsWittSubspaceEqZeroPred10 : Prop := ∀ (S : System) (F : Type) [Field F]
    (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F),
  S.IsDerivSumMatrixEqZeroPred x v → ∀ l, (∀ s, S.β (.inl s) ≠ S.β l) → x l = 0

def MatrixLinearNs1894 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead →
  ∃ (k : ℕ) (M : Fin k → S.ArtinGaloisNs80 lead), ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.IsDerivSumMatrixEqZeroPred x v → S.IsWittSubspaceNeZeroPred2 lead x →
    ∃ (j : Fin k) (φ : Algebra.adjoin ℚ (Set.range (M j).X) →ₐ[ℚ] F),
      ∀ l, φ ((M j).artinGaloisDef_22 l) = x l

def IsNormExistsPred66 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead →
  ∀ (M : S.ArtinGaloisNs80 lead) (G : Finset M.P.K),
    ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ WittSubspaceNs424.ConvexMeasurePermNs (S.β ∘ Sum.inl) e H ∧
      ∀ (F : Type) [Field F] [NumberField F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F),
        aeval (fun s => φ (M.artinGaloisDef_22 (.inl s))) H ≠ 0 →
          ∃ z : Arithmetic2.V.CoreArithmeticNs62 M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧
          (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧ ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.artinGaloisDef_22 l)

def IsWittSubspaceEqPred1328 : Prop := MatrixLinearNs1894 → IsNormExistsPred66 →
  ∀ (S : System) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead → S.MatrixLinearNs32 lead

def IsInfPlaceFinPlaceLogHeightExistsPred4 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.IsDerivSumMatrixEqZeroPred x v → S.IsWittSubspaceNeZeroPred2 lead x →
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.wittSubspaceDef_992 lead x v (a w) ≠ 0 ∧ ∀ t, S.absDef_554 lead x (a w) t ≠ 0) ∧
      (∀ w, S.wittSubspaceDef_992 lead x v (b w) ≠ 0 ∧ ∀ t, S.absDef_554 lead x (b w) t ≠ 0) ∧
      logHeight (S.wittSubspaceDef_430 v) ≤
        Arithmetic2.V.infPlaceFinPlaceDef_4 (S.wittSubspaceDef_992 lead x v) (S.absDef_554 lead x) a b +
        ∑ s, WittSubspaceNs424.logHeightDef S.β x (S.β (.inl s)) + c * finrank ℚ F

def LogHeightSumStruct4 : Prop := ∀ (ι B F : Type) [Fintype ι] [Fintype B] [DecidableEq B] [Field F]
    [NumberField F] (β : ι → B) (x : ι → F) (m : ℕ) (y : Fin (m + 1) → F),
  y 0 = 1 → (∀ j, y j = 1 ∨ ∃ l, y j = x l) → (∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) →
    logHeight y ≤ ∑ b, WittSubspaceNs424.logHeightDef β x b

end ExplicitBounds.PolynomialRingsNs106
