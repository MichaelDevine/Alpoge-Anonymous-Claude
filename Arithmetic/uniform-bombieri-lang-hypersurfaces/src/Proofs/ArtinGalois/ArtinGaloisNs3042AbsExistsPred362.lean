import Proofs.ArtinGalois.ArtinGaloisNs3042ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs3042TowerConstants
import Proofs.ArtinGalois.ArtinGaloisNs3042MatrixLinearNs24
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs ENNReal
noncomputable section

def IsAbsExistsPred362 : Prop := ∀ (S : WittSubspaceNs1120 ArtinGaloisStruct462) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω] (T : ArtinGaloisNs1476 S Ω),
  (∀ β, ArtinGaloisNs1422 {u | ¬ T.CoreArithmeticNs82 u β}) ∨ ∃ s E m β, T.MvpolyPolyAbsStruct20 s E m β
def IsArtinGaloisExistsPred182 : Prop := ∀ t, ∃ C : ℕ, ∀ (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x) (σ : CoreArithmeticNs3364) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω]
  (T : TowerConstants S x σ Ω), S.ConvexMeasureNs58 x → T.t = t → ∀ (u n : ℕ) (ι : Type) [Fintype ι] (a : ι → Ω), (∀ i, a i ∈ T.A u n) →
    σ.artinGaloisDef_1432 (T.e.val ∘ a) ≤ C * n * σ.artinGaloisDef_1432 (T.e.val ∘ T.w u)
def ArtinGaloisNs88 : Prop := ∀ (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x) (σ : CoreArithmeticNs3364) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω]
  (T : TowerConstants S x σ Ω), S.ConvexMeasureNs58 x → (∀ β, ArtinGaloisNs1422 {u | ¬ T.CoreArithmeticNs82 u β}) → ∀ (l : ℕ) (ε : ℝ≥0∞), ε ≠ 0 →
    ArtinGaloisNs1422 {u | ¬ σ.coreArithmeticDef_72.mass {q | ∃ τ : Ω ≃ₐ[ArtinGaloisStruct462] Ω, (∀ a ∈ T.ConvexMeasureNs736 u, τ a = a) ∧ ∃ a ∈ linear_recurrence_le_lem (τ ∘ T.w (u + l)),
      T.e.val a ∉ σ.coreArithmeticDef_72.CoreArithmeticNs1252 q} ≤ ε * σ.artinGaloisDef_1432 (T.e.val ∘ T.w u)}
def IsValAbsExistsPred2 : Prop := ∀ (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x) (D), S.ConvexMeasureNs58 x → S.ArtinGaloisNs28 D → Hom D → ¬ S.MatrixLinearNs2246 D → ∃ (i₁ : ℕ) (c : ℝ≥0∞), c ≠ 0 ∧
  ∀ (σ : CoreArithmeticNs3364) (n : σ.I → ℕ), σ.SchemesCurvesNs522 S.d n →
    (∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.abelian_heights_le_lem_94 S x n) P = 0 → P ∈ S.I) → c * σ.artinGaloisDef_1432 (σ.abelian_heights_le_lem_94 S x n) ≤
      σ.coreArithmeticDef_72.mass {q | ∃ i ≤ i₁, ∀ P ∈ D, (σ.coreArithmeticDef_72.O q).valuation (aeval (S.matrix_linear_exists_lem_20^[i] (σ.abelian_heights_le_lem_94 S x n)) P) < 1}
def IsArtinGaloisExistsPred212 : Prop := ∀ (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x) (σ : CoreArithmeticNs3364) (n : σ.I → ℕ) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω]
  (e : σ.ArtinGaloisNs1088 Ω) (y y' : ℤ → S.ι → Ω), S.ConvexMeasureNs58 x → σ.SchemesCurvesNs522 S.d n → S.IsIdealEqPred10 y → S.IsIdealEqPred10 y' → (∃ a, y a = y' a) →
  (∀ b i, y b i ∈ e.O ∧ e.val (y b i) = σ.abelian_heights_le_lem_94 S x (fun j => (n j - b).toNat) i) →
  (∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.abelian_heights_le_lem_94 S x n) P = 0 → P ∈ S.I) →
  (∀ b, ∀ a ∈ linear_recurrence_le_lem (y' b), σ.ConvexMeasurePermNs (e.val a)) → S.MatrixLinearNs2836 y y'
def ValStruct2 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : ArtinGaloisNs1976 k), S.ArtinGaloisNs2378 → ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
  [IsAlgClosed Ω] (y y' : ℤ → S.ι → Ω) (O : ValuationSubring Ω) (z : ℤ → S.ι → k) (π : ℕ), S.PolynomialRingsNs34 y y' → Over k O →
  0 < π → (∀ b, z (b + π) = z b) → S.IsMvpolyPolyIdealExistsPred130 (z 0) →
  (∀ b i, O.valuation (y b i - algebraMap k Ω (z b i)) < 1 ∧ O.valuation (y' b i - algebraMap k Ω (z b i)) < 1) → y = y'
def PolynomialRingsNs6 : Prop := ∀ (S : WittSubspaceNs1120 ArtinGaloisStruct462) (x), S.ConvexMeasureNs58 x → ∃ m : ℕ, 0 < m ∧ ∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω]
  (y y' : ℤ → S.ι → Ω) (O : ValuationSubring Ω) (p : ℕ), p.Prime → ¬ p ∣ m → O.valuation (p : Ω) < 1 → S.PolynomialRingsNs34 y y' →
  (∀ b, ∃ n, ∀ i, O.valuation (y b i - algebraMap ArtinGaloisStruct462 Ω (S.matrix_linear_exists_lem_20^[n] x i)) < 1 ∧
    O.valuation (y' b i - algebraMap ArtinGaloisStruct462 Ω (S.matrix_linear_exists_lem_20^[n] x i)) < 1) → y = y'
def IsMvpolyPolyNcardExistsPred6 : Prop := ∀ (K : IntermediateField ℚ ArtinGaloisStruct462) [FiniteDimensional ℚ K] (O : ValuationSubring ArtinGaloisStruct462), O ≠ ⊤ →
  ∀ (ι : Type) [Fintype ι] (G : ι → MvPolynomial ι ArtinGaloisStruct462) (ζ : ℤ → ι → ArtinGaloisStruct462) (N : ℕ → ℕ),
  (∀ i α, (G i).coeff α ∈ K ∧ (G i).coeff α ∈ O) → (∀ b i, eval (ζ b) (G i) = ζ (b + 1) i) →
  (∀ i, ζ 0 i ∈ K ∧ ζ 0 i ∈ O) → (∀ b i, O.valuation (ζ b i - ζ 0 i) < 1) →
  (∀ b : ℕ, {z | ∃ ρ : ArtinGaloisStruct462 ≃ₐ[K] ArtinGaloisStruct462, (∀ a ∈ O, O.valuation (ρ a - a) < 1) ∧ z = ρ ∘ ζ (-b)}.ncard ≤ N b) →
  (∀ c r : ℕ, ∃ b, c * N (r * b) < 2 ^ b) → ∀ H : MvPolynomial ι ArtinGaloisStruct462, {j : ℕ | eval (ζ j) H = 0}.Infinite →
    ∃ a b : ℕ, 0 < b ∧ ∀ j : ℕ, eval (ζ (a + b * j : ℕ)) H = 0

def IsArtinGaloisEqPred1304 : Prop := ArtinGaloisNs3144 → IsArtinGaloisExistsPred182 → MatrixLinearNs24 → ArtinGaloisNs88
def IsArtinGaloisEqPred1166 : Prop := ArtinGaloisNs3144 → IsArtinGaloisExistsPred182
def IsArtinGaloisEqPred818 : Prop := ArtinGaloisNs3144 → IsValAbsExistsPred2
def IsArtinGaloisEqPred1288 : Prop := ArtinGaloisNs3144 → IsAbsExistsPred362 → ArtinGaloisNs88 → IsValAbsExistsPred2 → IsArtinGaloisExistsPred212
def IsArtinGaloisEqPred796 : Prop := ValStruct2 → PolynomialRingsNs6
def IsArtinGaloisEqPred1346 : Prop := IsAbsExistsPred362 → ArtinGaloisNs88 → IsArtinGaloisExistsPred212 → PolynomialRingsNs6 → IsMvpolyPolyNcardExistsPred6 → ∀ S : WittSubspaceNs1120 ArtinGaloisStruct462, S.IsAbsEqZeroPred28
def IsArtinGaloisEqPred1086 : Prop := (∀ S : WittSubspaceNs1120 ArtinGaloisStruct462, S.IsAbsEqZeroPred28) → Full

theorem artin_galois_prop_lem_1100 (hV : ArtinGaloisNs3144) (c : IsAbsExistsPred362) (s : MatrixLinearNs24) (a : IsArtinGaloisEqPred1166) (p : IsArtinGaloisEqPred1304) (w : IsArtinGaloisEqPred818) (x : IsArtinGaloisEqPred1288) (z : ValStruct2)
    (r : IsArtinGaloisEqPred796) (l : IsMvpolyPolyNcardExistsPred6) (t : IsArtinGaloisEqPred1346) (f : IsArtinGaloisEqPred1086) : Full :=
  f (t c (p hV (a hV) s) (x hV c (p hV (a hV) s) (w hV)) (r z) l)

end
end ArtinGaloisNs3042
