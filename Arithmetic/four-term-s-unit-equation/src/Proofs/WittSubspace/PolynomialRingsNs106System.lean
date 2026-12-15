module
public import Proofs.WittSubspace.WittSubspaceNs424ConvexMeasurePerm
public import Proofs.WittSubspace.VAbelianHeights608

@[expose] public section

noncomputable section
namespace Arithmetic2.V.PolynomialRingsNs106
open WittSubspaceNs424 AbcStatement NumberField Height MvPolynomial Module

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

attribute [instance] System.val_fld_2024 System.val_fld_3148 System.val_fld_2118 System.val_fld_5534 System.val_fld_3364 System.val_fld_5244

namespace System
variable (S : System)

def MatrixLinearNs104 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) : Prop :=
  (∀ i, aeval x (S.ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (S.ρ i)) = 0

def wittSubspaceDef_430 {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) :
    {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} → F :=
  fun I => (Matrix.of fun s t => v s (I.1 t)).det

def rhs {F : Type} [Field F] [NumberField F] (ε : ℝ) (C : ℕ → ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, logHeightDef S.β x (S.β (.inl s)) + ε * ∑ b, logHeightDef S.β x b +
    C (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def Exceptional {F : Type} [Field F] (e : ℕ) (x : S.σ ⊕ S.ν → F) : Prop :=
  ∃ H : MvPolynomial S.σ ℤ, H ≠ 0 ∧ ConvexMeasurePermNs (S.β ∘ Sum.inl) e H ∧ aeval (x ∘ Sum.inl) H = 0

def ConvexMeasureNs48 (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.MatrixLinearNs104 x v →
    S.Exceptional e x ∨ logHeight (S.wittSubspaceDef_430 v) ≤ S.rhs ε C x

def IsWittSubspaceEqPred1426 (lead : S.B → S.σ) : Prop := ∀ s, S.β (.inl (lead (S.β (.inl s)))) = S.β (.inl s)

def IsWittSubspaceNeZeroPred14 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) : Prop :=
  (∀ s, x (.inl s) ≠ 0) ∧ ∀ s, x (.inl (lead (S.β (.inl s)))) = 1

def AbelianHeightsNs86 (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.MatrixLinearNs104 x v →
    S.IsWittSubspaceNeZeroPred14 lead x → S.Exceptional e x ∨ logHeight (S.wittSubspaceDef_430 v) ≤ S.rhs ε C x

abbrev WittSubspaceNs64 (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

abbrev Frame : Type := (S.B → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) × (S.σ → Fin 3)

def wittSubspaceDef_840 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (k : S.Frame) (t : S.WittSubspaceNs64 lead) : F :=
  x (k.2.1 t) / x (k.1 (S.β (.inl t))) + ((k.2.2 t : ℕ) : F)

def wittSubspaceDef_178 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (k : S.Frame) : F :=
  (Matrix.of fun s t : S.WittSubspaceNs64 lead =>
    (v s.1 (k.2.1 t) * x (k.1 (S.β (.inl t.1))) - x (k.2.1 t) * v s.1 (k.1 (S.β (.inl t.1)))) /
      x (k.1 (S.β (.inl t.1))) ^ 2 / S.wittSubspaceDef_840 lead x k t).det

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

def ArtinGaloisNs80.gen {S : System} {lead : S.B → S.σ} (M : S.ArtinGaloisNs80 lead) (l : S.σ ⊕ S.ν) : Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

def MatrixLinearNs32 (lead : S.B → S.σ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → S.ArtinGaloisNs80 lead), ∀ G : (j : Fin k) → Finset (M j).P.K, ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ),
    H ≠ 0 ∧ ConvexMeasurePermNs (S.β ∘ Sum.inl) e H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
      (v : S.σ → S.σ ⊕ S.ν → F), S.MatrixLinearNs104 x v → S.IsWittSubspaceNeZeroPred14 lead x → aeval (x ∘ Sum.inl) H ≠ 0 →
      ∃ (j : Fin k) (z : CoreArithmeticNs62 (M j).P.K F), (∀ g ∈ G j, g ∈ z.A) ∧ (∀ q : ℚ, (q : (M j).P.K) ∈ z.A) ∧
        ∀ l, ∃ h : (M j).X l ∈ z.A, z.φ ⟨_, h⟩ = x l

end System

open System

def PolynomialRingsNs246 : Prop :=
  (∀ S : System, ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ), S.ConvexMeasureNs48 ε e C) → PolynomialRingsNs106

def ConvexMeasureNs1516 : Prop := ∀ (S : System) (ε : ℝ), 0 < ε →
  (∀ lead, S.IsWittSubspaceEqPred1426 lead → ∃ (e : ℕ) (C : ℕ → ℝ), S.AbelianHeightsNs86 lead ε e C) → ∃ (e : ℕ) (C : ℕ → ℝ), S.ConvexMeasureNs48 ε e C

def IsWittSubspaceEqZeroPred10 : Prop := ∀ (S : System) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
  S.MatrixLinearNs104 x v → ∀ l, (∀ s, S.β (.inl s) ≠ S.β l) → x l = 0

def MatrixLinearNs1894 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead →
  ∃ (k : ℕ) (M : Fin k → S.ArtinGaloisNs80 lead), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.MatrixLinearNs104 x v → S.IsWittSubspaceNeZeroPred14 lead x →
    ∃ (j : Fin k) (φ : Algebra.adjoin ℚ (Set.range (M j).X) →ₐ[ℚ] F), ∀ l, φ ((M j).gen l) = x l

def ArtinGaloisNs346 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead → ∀ (M : S.ArtinGaloisNs80 lead) (G : Finset M.P.K),
  ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ ConvexMeasurePermNs (S.β ∘ Sum.inl) e H ∧
    ∀ (F : Type) [Field F] [NumberField F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F),
      aeval (fun s => φ (M.gen (.inl s))) H ≠ 0 → ∃ z : CoreArithmeticNs62 M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧
        (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧ ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.gen l)

def IsWittSubspaceEqPred258 : Prop := MatrixLinearNs1894 → ArtinGaloisNs346 → ∀ (S : System) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead → S.MatrixLinearNs32 lead

def IsInfPlaceFinPlaceLogHeightExistsPred4 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.MatrixLinearNs104 x v →
    S.IsWittSubspaceNeZeroPred14 lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.wittSubspaceDef_178 lead x v (a w) ≠ 0 ∧ ∀ t, S.wittSubspaceDef_840 lead x (a w) t ≠ 0) ∧
      (∀ w, S.wittSubspaceDef_178 lead x v (b w) ≠ 0 ∧ ∀ t, S.wittSubspaceDef_840 lead x (b w) t ≠ 0) ∧
      logHeight (S.wittSubspaceDef_430 v) ≤ infPlaceFinPlaceDef_4 (S.wittSubspaceDef_178 lead x v) (S.wittSubspaceDef_840 lead x) a b +
        ∑ s, logHeightDef S.β x (S.β (.inl s)) + c * finrank ℚ F

def IsInfPlaceFinPlaceFinrankExistsPred2 : Prop := ∀ (S : System) (lead : S.B → S.σ) (M : S.ArtinGaloisNs80 lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : CoreArithmeticNs62 M.P.K F), S.MatrixLinearNs104 x v → S.IsWittSubspaceNeZeroPred14 lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.wittSubspaceDef_178 lead x v (a w) ≠ 0 ∧ ∀ t, S.wittSubspaceDef_840 lead x (a w) t ≠ 0) →
        (∀ w, S.wittSubspaceDef_178 lead x v (b w) ≠ 0 ∧ ∀ t, S.wittSubspaceDef_840 lead x (b w) t ≠ 0) →
        infPlaceFinPlaceDef_4 (S.wittSubspaceDef_178 lead x v) (S.wittSubspaceDef_840 lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + C * (1 + Real.log |(discr F : ℝ)|)

def IsWittSubspaceEqPred114 : Prop := IsLogHeightDiscrFinrankExistsPred12 Set.univ (fun C L => C * (1 + L)) → IsInfPlaceFinPlaceFinrankExistsPred2

def LogHeightSumStruct4 : Prop := ∀ (ι B F : Type) [Fintype ι] [Fintype B] [DecidableEq B] [Field F] [NumberField F]
  (β : ι → B) (x : ι → F) (m : ℕ) (y : Fin (m + 1) → F), y 0 = 1 → (∀ j, y j = 1 ∨ ∃ l, y j = x l) →
    (∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) → logHeight y ≤ ∑ b, logHeightDef β x b

def IsWittSubspaceExistsPred120 : Prop := (∀ (S : System) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead → S.MatrixLinearNs32 lead) → IsInfPlaceFinPlaceLogHeightExistsPred4 →
  IsInfPlaceFinPlaceFinrankExistsPred2 → LogHeightSumStruct4 → IsWittSubspaceEqZeroPred10 →
    ∀ (S : System) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead → ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ),
      S.AbelianHeightsNs86 lead ε e C

theorem witt_subspace_prop_lem_326 (abelian_heights_prop_lem_146 : IsWittSubspaceExistsPred298) (dual : AbelianHeightsStruct214) (contraction : CoreArithmeticNs220) (gate : IsWittSubspaceEqPred664)
    (core_arithmetic_eq_lem_18102 : AbelianHeightsNs386) (absDef_402 : PolynomialRingsNs246) (normal : ConvexMeasureNs1516) (euler : IsWittSubspaceEqZeroPred10)
    (components : MatrixLinearNs1894) (exit : ArtinGaloisNs346) (covering : IsWittSubspaceEqPred258) (card_le_lem_860 : IsInfPlaceFinPlaceLogHeightExistsPred4)
    (frames : IsWittSubspaceEqPred114) (matrixDef_584 : LogHeightSumStruct4) (bound : IsWittSubspaceExistsPred120) : PolynomialRingsNs106 :=
  absDef_402 fun S ε hε => normal S ε hε fun lead hl =>
    bound (covering components exit) card_le_lem_860 (frames (core_arithmetic_eq_lem_18102 dual contraction _ (gate abelian_heights_prop_lem_146))) matrixDef_584 euler
      S lead hl ε hε

end Arithmetic2.V.PolynomialRingsNs106
