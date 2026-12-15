import Proofs.AbelianHeights.AbelianHeightsStateNsStateSubmoduleMem284
import Proofs.WittSubspace.PolynomialRingsNs106System

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs
open WittSubspaceNs424 AbcStatement NumberField Height MvPolynomial Module V V.PolynomialRingsNs106

def logHeightSubmoduleDetDef (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) : ℝ :=
  logHeight fun p : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} =>
    abelianHeightsDef_496 Λ x v p.1.1 p.1.2

def IsWittSubspacePropPred30 (S : System) (Λ : Set (S.σ ⊕ S.ν)) (𝒟 : Set ℕ) (a b : ℕ) (ε : ℝ)
    (good : ∀ (F : Type) [Field F], (S.σ ⊕ S.ν → F) → Prop) : Prop :=
  ∃ (e : ℕ) (C : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    finrank ℚ F ∈ 𝒟 → (∀ l ∈ Λ, x l ≠ 0) → S.MatrixLinearNs104 x v → good F x → S.Exceptional e x ∨
      logHeightSubmoduleDetDef S Λ x v ≤ ∑ s, logHeightDef S.β x (S.β (.inl s)) + ε * ∑ k, logHeightDef S.β x k + IsMvpolyPolyFinPlaceExistsPred2 S.β Λ x +
        a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|)

def IsWittSubspaceExistsPred64 : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ),
  (∀ S Λ, ∀ ε > (0 : ℝ), IsWittSubspacePropPred30 S Λ 𝒟 a b ε fun _ _ _ => True) →
    ∃ e C, IsMvpolyPolyFinrankNeZeroPred2 True 𝒟 e (fun n d => a + b * C n d) C

def WittSubspaceNs292 : Prop := ∀ (S : System) Λ 𝒟 a b, ∀ ε > (0 : ℝ),
  (∀ lead, S.IsWittSubspaceEqPred1426 lead → IsWittSubspacePropPred30 S Λ 𝒟 a b ε fun _ _ x => S.IsWittSubspaceNeZeroPred14 lead x) →
    IsWittSubspacePropPred30 S Λ 𝒟 a b ε fun _ _ _ => True

def IsInfPlaceFinPlaceExistsPred8 : Prop := ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), (∀ l ∈ Λ, x l ≠ 0) →
    S.MatrixLinearNs104 x v → S.IsWittSubspaceNeZeroPred14 lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.wittSubspaceDef_178 lead x v (a w) ≠ 0 ∧ ∀ t, S.wittSubspaceDef_840 lead x (a w) t ≠ 0) ∧
      (∀ w, S.wittSubspaceDef_178 lead x v (b w) ≠ 0 ∧ ∀ t, S.wittSubspaceDef_840 lead x (b w) t ≠ 0) ∧
      logHeightSubmoduleDetDef S Λ x v ≤ infPlaceFinPlaceDef_4 (S.wittSubspaceDef_178 lead x v) (S.wittSubspaceDef_840 lead x) a b +
        ∑ s, logHeightDef S.β x (S.β (.inl s)) + IsMvpolyPolyFinPlaceExistsPred2 S.β Λ x + c * finrank ℚ F

def IsInfPlaceFinrankExistsPred (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (M : S.ArtinGaloisNs80 lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : CoreArithmeticNs62 M.P.K F), S.MatrixLinearNs104 x v → S.IsWittSubspaceNeZeroPred14 lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.wittSubspaceDef_178 lead x v (a w) ≠ 0 ∧ ∀ t, S.wittSubspaceDef_840 lead x (a w) t ≠ 0) →
        (∀ w, S.wittSubspaceDef_178 lead x v (b w) ≠ 0 ∧ ∀ t, S.wittSubspaceDef_840 lead x (b w) t ≠ 0) →
        infPlaceFinPlaceDef_4 (S.wittSubspaceDef_178 lead x v) (S.wittSubspaceDef_840 lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + err C (Real.log |(discr F : ℝ)|)

def IsWittSubspaceEqPred598 : Prop := ∀ 𝒟 err, IsLogHeightDiscrFinrankExistsPred12 𝒟 err → IsInfPlaceFinrankExistsPred 𝒟 err

def IsWittSubspaceEqPred986 : Prop := (∀ (S : System) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead → S.MatrixLinearNs32 lead) →
  IsInfPlaceFinPlaceExistsPred8 → LogHeightSumStruct4 → IsWittSubspaceEqZeroPred10 → ∀ (𝒟 : Set ℕ) (a b : ℕ),
    IsInfPlaceFinrankExistsPred 𝒟 (fun C L => a * L + C * (1 + b * L)) → ∀ (S : System) Λ, ∀ ε > (0 : ℝ), ∀ lead, S.IsWittSubspaceEqPred1426 lead →
      IsWittSubspacePropPred30 S Λ 𝒟 a b ε fun _ _ x => S.IsWittSubspaceNeZeroPred14 lead x

def IsWittSubspaceExistsPred122 : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ), IsLogHeightDiscrFinrankExistsPred12 𝒟 (fun C L => a * L + C * (1 + b * L)) →
  ∃ e C, IsMvpolyPolyFinrankNeZeroPred2 True 𝒟 e (fun n d => a + b * C n d) C

theorem witt_subspace_prop_lem_714 (absDef_402 : IsWittSubspaceExistsPred64) (normal : WittSubspaceNs292) (card_le_lem_860 : IsInfPlaceFinPlaceExistsPred8)
    (frames : IsWittSubspaceEqPred598) (bound : IsWittSubspaceEqPred986)
    (covering : ∀ (S : System) (lead : S.B → S.σ), S.IsWittSubspaceEqPred1426 lead → S.MatrixLinearNs32 lead) (matrixDef_584 : LogHeightSumStruct4)
    (euler : IsWittSubspaceEqZeroPred10) : IsWittSubspaceExistsPred122 := fun 𝒟 a b h =>
  absDef_402 𝒟 a b fun S Λ ε hε => normal S Λ 𝒟 a b ε hε fun lead hl =>
    bound covering card_le_lem_860 matrixDef_584 euler 𝒟 a b (frames _ _ h) S Λ ε hε lead hl

def ExplicitInequalities : Prop := ∀ combinatoricsGraphDef_72 𝒟 e B C, IsMvpolyPolyFinrankNeZeroPred2 combinatoricsGraphDef_72 𝒟 e B C →
  IsMvpolyPolyLogHeightExistsPred44 combinatoricsGraphDef_72 𝒟 (MatrixLinearNs108 e) (lift e B) (lift e C) ∧ IsMvpolyPolyLogHeightNeZeroPred4 combinatoricsGraphDef_72 𝒟 (MatrixLinearNs108 e) (lift e B) (lift e C)

theorem core_arithmetic_prop_lem_1362 (named : ExplicitInequalities) (matrix_linear_dvd_of_ideal_prime_lem : IsWittSubspaceExistsPred122) (h : IsLogHeightDiscrFinrankExistsPred12 Set.univ fun C L => C * (1 + L)) :
    AbelianHeightsStateNs.Uniform2 := by
  obtain ⟨e, C, hG⟩ := matrix_linear_dvd_of_ideal_prime_lem Set.univ 0 1 (by simpa using h)
  have hG' : IsMvpolyPolyFinrankNeZeroPred2 True Set.univ e C C := by simpa using hG
  exact ⟨_, _, named _ _ _ _ _ hG'⟩

theorem core_arithmetic_prop_lem_1570 (named : ExplicitInequalities) (matrix_linear_dvd_of_ideal_prime_lem : IsWittSubspaceExistsPred122) (h : ∀ d, IsLogHeightDiscrFinrankExistsPred12 {d} fun C L => L + C) : MatrixLinearNs1664 := by
  intro d
  obtain ⟨e, C, hG⟩ := matrix_linear_dvd_of_ideal_prime_lem {d} 1 0 (by simpa using h d)
  have hG' : IsMvpolyPolyFinrankNeZeroPred2 True {d} e (fun _ _ => 1) C := by simpa using hG
  have one : lift e (fun _ _ => 1) = fun _ _ => 1 := by
    funext n d'
    exact Finset.sup_const ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ 1
  exact ⟨_, _, one ▸ named _ _ _ _ _ hG'⟩

theorem core_arithmetic_eq_lem_15276 (named : ExplicitInequalities) (plain : AbelianHeightsNs578) (comp : ComputableBounds) (h : IsComputableExistsPred134) :
    PolynomialRingsNs966 :=
  let ⟨e, C, he, hC, hG⟩ := h
  ⟨_, _, (comp e C he hC).1, (comp e C he hC).2, named _ _ _ _ _ (plain e C hG)⟩

theorem witt_subspace_prop_lem_52 (named : ExplicitInequalities) {e B : ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (h : IsMvpolyPolyFinrankNeZeroPred2 True Set.univ e (fun n _ => B n) C) : AllDegreesForm := by
  have free : lift e (fun n _ => B n) = fun n _ => lift e (fun n _ => B n) n 0 := by
    funext n d
    simp only [lift, abelianHeightsDef_348]
  have hN := named _ _ _ _ _ h
  rw [free] at hN
  exact ⟨MatrixLinearNs108 e, fun n => lift e (fun n _ => B n) n 0, lift e C, hN⟩

end Arithmetic2.AbelianHeightsStateNs
