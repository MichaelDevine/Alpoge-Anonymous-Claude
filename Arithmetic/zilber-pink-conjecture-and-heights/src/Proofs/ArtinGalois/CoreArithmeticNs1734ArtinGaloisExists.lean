import Proofs.ArtinGalois.CoreArithmeticNs1734ComplexAnalyticNs18
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs494
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs Eqv matrixMatrixDef_106 CoreArithmeticNs3878)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p}
def IsArtinGaloisExistsPred382 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 14)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ C _ _} e _ => ∀ y u, CoreArithmeticNs1450.CoreArithmeticNs3170 C e.v y → C.SchemesCurvesNs244 e.v.σ y y u →
  ∃ E b γ, MatrixLinearNs2860 u γ ∧ ComplexAnalyticNs18 (⟨y, 1, E⟩ : ArtinGaloisNs1088 e) b γ
def IsArtinGaloisIffPred130 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 14)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e c => ∀ (P : ArtinGaloisNs1088 e) b γ, ComplexAnalyticNs18 P b γ → IsCoreArithmeticExistsPred90 P γ ∧
  (∀ η j, AbelianHeightsNs16 P η j → (∀ η' j', AbelianHeightsNs16 P η' j' → AbelianHeightsNs16 P (η * η') (j * j') ∧ (η = η' ↔ j = j')) ∧ (η * γ = γ * η →
    j ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring ∧ j.map e.σ = j ∧ j * b = b * j ∧ ∃ m, 0 < m ∧ m ≤ p ^ c ∧ MatrixLinearNs2128 P γ (η ^ m) (j ^ m))) ∧
  ∀ η ∈ e.IsAbsExistsPred234, PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 η) → ∃ j, AbelianHeightsNs16 P η j
def IsArtinGaloisEqPred1062 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 15)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => ∀ (P : ArtinGaloisNs1088 e) b γ, ComplexAnalyticNs18 P b γ → ∀ q, CoreArithmeticNs3092 (γ.map (· q))
def IsArtinGaloisEqPred1220 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 36)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => ∀ (P : ArtinGaloisNs1088 e) b γ, ComplexAnalyticNs18 P b γ → CoreArithmeticNs3092 b ∧ ∀ η j, MatrixLinearNs2128 P γ η j → CoreArithmeticNs3092 j
def IsAbsExistsPred148 : Prop := ∀ D : PolynomialRingsNs280, PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 D) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => ∀ y ∈ D.X, ∀ (t : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ), (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 →
  ∃ θ, ∃ N ≤ (B + 2) ^ c, CoreArithmeticNs1748 D t θ N
def IsPrimeCoprimeExistsPred : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 16)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D C p _} e c => ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (P : ArtinGaloisNs1088 e) b γ u, 2 < q.1.1 → ComplexAnalyticNs18 P b γ →
  C.SchemesCurvesNs244 e.v.σ P.y P.y u → MatrixLinearNs2860 u γ → CoreArithmeticNs1450.CoreArithmeticNs3798 D q.1.1 P.y → MatrixLinearNs774 q.1.1 (u q.1.1) 1 →
  (∃ η ∈ e.IsAbsExistsPred234, PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 η) ∧ η * γ = γ * η ∧ ArtinGaloisNs1004 D q η) ∧ ∀ t θ N, Nat.Coprime N p → CoreArithmeticNs1748 D t θ N →
    ad D.L ℝ P.y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 → CoreArithmeticNs1450.MatrixLinearNs2330 q.1.1 u t → ∃ η ∈ e.IsAbsExistsPred234, PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 η) ∧ η * γ = γ * η ∧ ArtinGaloisNs1004 D q η ∧
      η *ᵥ coreArithmeticDef_2748 p (submoduleDef_248 t) = coreArithmeticDef_2748 p (submoduleDef_248 t) ∧ CoreArithmeticNs1372 ((q.1.1 * N) ^ (q.1.1 * N * p) ^ c) η ∧ ∃ j, CoreArithmeticNs2324 ((q.1.1 * N) ^ j) η
def IsArtinGaloisExistsPred492 : Prop := CoreArithmeticNs3716 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => ∀ (b : CoreArithmeticNs1920 e.s.N e.K) (s : Finset (CoreArithmeticNs1920 e.s.N e.K)), b ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ → CoreArithmeticNs3092 b → b.map e.σ = b →
  (∀ j ∈ s, j ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring ∧ CoreArithmeticNs3092 j ∧ j.map e.σ = j ∧ j * b = b * j ∧ (∀ j' ∈ s, j * j' = j' * j) ∧
    ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) → ∃ ϱ, e.WittSubspaceNs24 ⊤ ϱ ∧ e.LinearRecurrenceNs20 ϱ b ∧ ∀ j ∈ s, e.LinearRecurrenceNs20 ϱ j
def IsArtinGaloisExistsPred440 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 14)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ _ p _} e c => ∀ c₀ Y, IsCoreArithmeticEqPred2136 e c₀ Y → ∀ Λ P b γ ϱ (B : ℕ), ComplexAnalyticNs18 P b γ → e.artinGaloisDef_1172 Λ e.μ b 1 → e.WittSubspaceNs24 Λ ϱ →
  e.LinearRecurrenceNs20 ϱ b → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ f h₁ Q Z Δ, bitonicNetworkValid Y c Λ P b γ ϱ (c * (B + 1)) f h₁ Q Z Δ
def IsFinrankCoprimeExistsPred : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 11)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => ∀ (Z : ArtinGaloisNs1088 e) c x h η j q, ArtinGaloisNs1958 Z c x h → Lie.MatrixLinearNs34 e.H.L h → η ∈ e.IsAbsExistsPred234 →
  j ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ → Eq (Z.core_arithmetic_eq_lem_134 η) (Z.matrix_linear_exists_lem j) →
  ArtinGaloisNs1004 D q η → ∃ 𝔱 δ d, LinearRecurrenceNs158 D 𝔱 Z.y ∧ LinearRecurrenceNs20 D 𝔱 δ ∧ Nat.Coprime d p ∧ CoreArithmeticNs3762.ArtinGaloisNs3002 D D d δ ∧ matrix_linear_prop_lem_860 p δ * Z.a = Z.a * η ∧
    e.C j * Z.E = Z.E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ ∧ (∀ a, δ *ᵥ a = a → a ∈ 𝔱) ∧ D.n ≤ ((η - 1).map (· q)).rank + Module.finrank ℚ 𝔱 ∧
    (∀ g ∈ e.IsAbsExistsPred234, g * η = η * g → ∀ a ∈ 𝔱, (Z.a * g) *ᵥ Z.a⁻¹ *ᵥ coreArithmeticDef_2748 p a = coreArithmeticDef_2748 p a) ∧
    ∀ ϱ, e.WittSubspaceNs24 ⊤ ϱ → e.LinearRecurrenceNs20 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) ∧
      ∀ j' ∈ MatrixLinearNs1452.G e.H ⊤ ⊤, j'.map e.σ = j' → j' * j = j * j' → e.LinearRecurrenceNs20 ϱ j'
def IsDiscrFinrankLogExistsPred4 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → Lie.ConvexMeasureNs18 D.L → ∀ (g : CoreArithmeticNs3436 D (S.C D)) (ζ : ℂ), IsAlgebraic ℚ ζ → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 ζ)))) (PureShimuraBounds.Y.convex_measure_le_lem_54 14) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) =>
  ∀ y k η U t (B : ℕ), (S.C D).ArtinGaloisNs846 k y →
  (S.C D).PolynomialRingsNs56 k y η → GeneralPosition D U t y → D.SchemesCurvesNs30 U B → (∀ i, |t i| ≤ B) → ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁),
    0 < r ∧ ζ ∈ k₁ ∧ Real.log r ≤ (Module.finrank ℚ k + η + B + 2) ^ c ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧ ∀ (p : ℕ) [Fact p.Prime] (e : ConvexMeasureNs1330 D (S.C D) p), e.toCoreArithmeticNs3436 = g → ¬ p ∣ r →
      (∀ a ∈ k₁, e.v.σ a = a) → CoreArithmeticNs1450.CoreArithmeticNs3170 (S.C D) e.v y ∧ ∀ (P : ArtinGaloisNs1088 e) b γ, P.y = y → ComplexAnalyticNs18 P b γ →
        ∃ E b' Λ, ComplexAnalyticNs18 (⟨y, 1, E⟩ : ArtinGaloisNs1088 e) b' γ ∧ IsMvpolyPolyMatrixExistsPred106 U t Λ (⟨y, 1, E⟩ : ArtinGaloisNs1088 e)
def IsSubmoduleExistsPred56 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 18)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => ∀ U t Λ (P : ArtinGaloisNs1088 e) b γ η j ϱ, GeneralPosition D U t P.y → IsMvpolyPolyMatrixExistsPred106 U t Λ P → ComplexAnalyticNs18 P b γ → MatrixLinearNs2128 P γ η j →
  η *ᵥ coreArithmeticDef_2748 p (submoduleDef_248 t) = coreArithmeticDef_2748 p (submoduleDef_248 t) → (∀ a ∈ U, η *ᵥ coreArithmeticDef_2748 p a ∈ Submodule.span (PolynomialRingsNs402 p) (coreArithmeticDef_2748 p '' (U : Set (IsPolynomialRingsEqPred490 D.n ℚ)))) →
  e.WittSubspaceNs24 ⊤ ϱ → e.LinearRecurrenceNs20 ϱ b → e.LinearRecurrenceNs20 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) →
  (∃ k ∈ MatrixLinearNs1452.G e.H Λ e.W.toSubring, b = k * e.H.tensorPower e.μ e.ϖ) ∧ ∃ h_step_hyp_29182, e.WittSubspaceNs24 Λ h_step_hyp_29182 ∧ ∀ g, e.LinearRecurrenceNs20 ϱ g → e.LinearRecurrenceNs20 h_step_hyp_29182 g
def IsArtinGaloisExistsPred222 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {_ C _ _} e _ => ∀ j, ∃ a, CoreArithmeticNs2000 C e.v j a
def IsPrimeLtPred2 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → Lie.ConvexMeasureNs18 D.L → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 D)) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (p : ℕ) [Fact p.Prime] (v : ArtinGaloisNs2550 p) j, c < p →
  CoreArithmeticNs2000 (S.C D) v j ((j * p + 2) ^ c)
def IsCoprimeExistsPred40 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 19)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D C p _} e c => ∀ c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a, 0 < c₀ → 0 < c₁ → IsCoreArithmeticEqPred2136 e c₀ Y →
  GeneralPosition D U t P.y → IsMvpolyPolyMatrixExistsPred106 U t Λ P →
  ComplexAnalyticNs18 P b γ → (∃ k ∈ MatrixLinearNs1452.G e.H Λ e.W.toSubring, b = k * e.H.tensorPower e.μ e.ϖ) → bitonicNetworkValid Y c₁ Λ P b γ ϱ N f h₁ Q Z Δ → CoreArithmeticNs2000 C e.v (2 * N) a →
  ∃ x ∈ D.submoduleAbsDef U P.y, ∃ (w : ℕ → matrixLinearDef_768 D.n) (w' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (E : ArtinGaloisNs1316 e), w' ∈ matrix_linear_exists_lem_1216 D p 3 ∧ MatrixLinearNs2860 (fun M => (w M).1) w' ∧
    CombinatoricsGraphNs820 (p ^ (2 * N)) ⟨x, w'⁻¹, E⟩ Z ∧ ∀ M, ConvexMeasureSitesNs p M → (w M ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, matrixMatrixDef_106 (w M).1 *ᵥ a ∈ U) ∧
      ∀ E', (c₀ * c₁ * (a + 1) * p ^ (N + 1)) ^ c ≤ E' →
        PolynomialRingsNs1684.CoreArithmeticNs24 C e.v E' M P.y (arithmeticAction (w M) x) ∧ PolynomialRingsNs1684.CoreArithmeticNs24 C e.v E' M (arithmeticAction (w M) x) P.y
end PureShimura.CoreArithmeticNs1734
