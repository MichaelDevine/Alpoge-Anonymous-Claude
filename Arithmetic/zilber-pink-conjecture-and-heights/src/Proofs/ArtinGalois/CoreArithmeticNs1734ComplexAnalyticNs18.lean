import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2324

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs Eqv matrixMatrixDef_106 CoreArithmeticNs3878)

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p}
def ComplexAnalyticNs18 (P : ArtinGaloisNs1088 e) (b : CoreArithmeticNs1920 e.s.N e.K) (γ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) : Prop :=
  P.a = 1 ∧ (∃ h ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring, IsUnit h ∧ CoreArithmeticNs3732 e.H e.μ h ∧ MatrixLinearNs2044 P h b) ∧ b.map e.σ = b ∧ γ ∈ matrix_linear_exists_lem_1216 D p 3 ∧
    CoreArithmeticNs3204 e.v.σ P (P.core_arithmetic_eq_lem_134 γ) ∧ ∃ k ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring, b = k * e.H.tensorPower e.μ e.ϖ
def CoreArithmeticNs3092 {n : ℕ} {F : Type} [Field F] (g : CoreArithmeticNs1920 n F) : Prop := (minpoly F g).Separable
def MatrixLinearNs2128 (P : ArtinGaloisNs1088 e) (γ η : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (j : CoreArithmeticNs1920 e.s.N e.K) : Prop := AbelianHeightsNs16 P η j ∧ η * γ = γ * η ∧
  ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1
def coreArithmeticDef_2748 {n : ℕ} (p : ℕ) (a : IsPolynomialRingsEqPred490 n ℚ) : IsPolynomialRingsEqPred490 n (PolynomialRingsNs402 p) := fun i _ => (a i : ℚ_[_])
def ArtinGaloisNs1004 (D : PolynomialRingsNs280) (q : {q : Nat.Primes // q.1 ≠ p}) (η : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) : Prop := ∀ m : ℕ, 0 < m → ∀ a b,
  (η ^ m).map (· q) *ᵥ a = a → (η ^ m).map (· q) *ᵥ b = b → ad D.L _ a *ᵥ b = 0
def CoreArithmeticNs1372 {n : ℕ} (N : ℕ) (η : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)) : Prop := 0 < N ∧ ∃ d : ℕ, 0 < d ∧ ∀ k, IsNormLePred52 1 ((d : PolynomialRingsNs402 p) • ((N : PolynomialRingsNs402 p) • η) ^ k) 0
def IsConvexMeasureEqPred2 : Prop := IsPrimePrimeExistsPred fun {_ C _ _} e _ => ∀ y u, CoreArithmeticNs1450.CoreArithmeticNs3170 C e.v y → C.SchemesCurvesNs244 e.v.σ y y u →
  ∃ E b γ, MatrixLinearNs2860 u γ ∧ ComplexAnalyticNs18 (⟨y, 1, E⟩ : ArtinGaloisNs1088 e) b γ
def MvpolyPolyAnalyticStruct4 : Prop := IsPrimePrimeExistsPred fun {_ _ p _} e c => ∀ (P : ArtinGaloisNs1088 e) b γ, ComplexAnalyticNs18 P b γ → IsCoreArithmeticExistsPred90 P γ ∧
  (∀ η j, AbelianHeightsNs16 P η j → (∀ η' j', AbelianHeightsNs16 P η' j' → AbelianHeightsNs16 P (η * η') (j * j') ∧ (η = η' ↔ j = j')) ∧ (η * γ = γ * η →
    j ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring ∧ j.map e.σ = j ∧ j * b = b * j ∧ ∃ m, 0 < m ∧ m ≤ p ^ c ∧ MatrixLinearNs2128 P γ (η ^ m) (j ^ m))) ∧
  ∀ η ∈ e.IsAbsExistsPred234, PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 η) → ∃ j, AbelianHeightsNs16 P η j
def IsArtinGaloisEqPred930 : Prop := IsPrimePrimeExistsPred fun e _ => ∀ (P : ArtinGaloisNs1088 e) b γ, ComplexAnalyticNs18 P b γ → ∀ q, CoreArithmeticNs3092 (γ.map (· q))
def IsArtinGaloisEqPred1918 : Prop := IsPrimePrimeExistsPred fun e _ => ∀ (P : ArtinGaloisNs1088 e) b γ, ComplexAnalyticNs18 P b γ → CoreArithmeticNs3092 b ∧ ∀ η j, MatrixLinearNs2128 P γ η j → CoreArithmeticNs3092 j
def CoreArithmeticNs1748 (D : PolynomialRingsNs280) (t : IsPolynomialRingsEqPred490 D.n ℤ) (θ : CoreArithmeticNs1920 D.n ℚ) (N : ℕ) : Prop := CoreArithmeticNs3762.ArtinGaloisNs3002 D D N θ ∧ θ ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 t)} ∧
  ∀ m : ℕ, 0 < m → ad D.L ℚ (submoduleDef_248 t) ∈ Algebra.adjoin ℚ {θ ^ m} ∧ ∀ a, θ ^ m *ᵥ a = a ↔ ad D.L ℚ (submoduleDef_248 t) *ᵥ a = 0
def IsAbsExistsPred252 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y ∈ D.X, ∀ (t : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ), (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 →
  ∃ θ, ∃ N ≤ (B + 2) ^ c, CoreArithmeticNs1748 D t θ N
def CoreArithmeticNs1448 : Prop := IsPrimePrimeExistsPred fun {D C p _} e c => ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (P : ArtinGaloisNs1088 e) b γ u, 2 < q.1.1 → ComplexAnalyticNs18 P b γ →
  C.SchemesCurvesNs244 e.v.σ P.y P.y u → MatrixLinearNs2860 u γ → CoreArithmeticNs1450.CoreArithmeticNs3798 D q.1.1 P.y → MatrixLinearNs774 q.1.1 (u q.1.1) 1 →
  (∃ η ∈ e.IsAbsExistsPred234, PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 η) ∧ η * γ = γ * η ∧ ArtinGaloisNs1004 D q η) ∧ ∀ t θ N, Nat.Coprime N p → CoreArithmeticNs1748 D t θ N →
    ad D.L ℝ P.y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 → CoreArithmeticNs1450.MatrixLinearNs2330 q.1.1 u t → ∃ η ∈ e.IsAbsExistsPred234, PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 η) ∧ η * γ = γ * η ∧ ArtinGaloisNs1004 D q η ∧
      η *ᵥ coreArithmeticDef_2748 p (submoduleDef_248 t) = coreArithmeticDef_2748 p (submoduleDef_248 t) ∧ CoreArithmeticNs1372 ((q.1.1 * N) ^ (q.1.1 * N * p) ^ c) η ∧ ∃ j, CoreArithmeticNs2324 ((q.1.1 * N) ^ j) η
def IsFinrankNcardAbsLePred8 : Prop := IsMatrixLinearPropPred30 fun e _ => ∀ (b : CoreArithmeticNs1920 e.s.N e.K) (s : Finset (CoreArithmeticNs1920 e.s.N e.K)), b ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ → CoreArithmeticNs3092 b → b.map e.σ = b →
  (∀ j ∈ s, j ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring ∧ CoreArithmeticNs3092 j ∧ j.map e.σ = j ∧ j * b = b * j ∧ (∀ j' ∈ s, j * j' = j' * j) ∧
    ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) → ∃ ϱ, e.WittSubspaceNs24 ⊤ ϱ ∧ e.LinearRecurrenceNs20 ϱ b ∧ ∀ j ∈ s, e.LinearRecurrenceNs20 ϱ j
structure bitonicNetworkValid (Y : ℕ → ArtinGaloisNs1088 e → CoreArithmeticNs1920 e.s.N e.K → ArtinGaloisNs1088 e → Prop) (c : ℕ) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l) (P : ArtinGaloisNs1088 e) (b : CoreArithmeticNs1920 e.s.N e.K)
    (γ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (ϱ : CoreArithmeticNs1920 e.s.N ℂ) (N f : ℕ) (h₁ : CoreArithmeticNs1920 e.s.N e.K) (Q Z : ArtinGaloisNs1088 e) (Δ : ArtinGaloisNs88 Λ Q) : Prop where
  y : Y N P h₁ Q ∧ e.artinGaloisDef_1172 Λ e.μ b h₁
  on : Z.a ∈ matrix_linear_exists_lem_1216 D p 3 ∧ ∃ ev g, Δ.ArtinGaloisNs2186 (p ^ (-1 / c : ℝ)) Z ev g
  unit : ∃ c x h, ArtinGaloisNs1958 Z c x h ∧ Lie.MatrixLinearNs34 e.H.L h
  fix : ∀ η j, MatrixLinearNs2128 P γ η j → e.LinearRecurrenceNs20 ϱ j → Eq (Z.core_arithmetic_eq_lem_134 η) (Z.matrix_linear_exists_lem j)
  frob : 0 < f ∧ f ≤ p ^ c ∧ f ∣ PolynomialRingsNs1684.val_iff_lem_160 c p ∧ ∀ i, ∃ u u', C.SchemesCurvesNs244 (e.v.σ ^ (f * i)) Z.y Z.y u ∧ MatrixLinearNs2860 u u' ∧
    u' * Z.a = Z.a * γ ^ (f * i)
def IsMonoExistsPred8 : Prop := IsPrimePrimeExistsPred fun {_ _ p _} e c => ∀ c₀ Y, IsCoreArithmeticEqPred2136 e c₀ Y → ∀ Λ P b γ ϱ (B : ℕ), ComplexAnalyticNs18 P b γ → e.artinGaloisDef_1172 Λ e.μ b 1 → e.WittSubspaceNs24 Λ ϱ →
  e.LinearRecurrenceNs20 ϱ b → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ f h₁ Q Z Δ, bitonicNetworkValid Y c Λ P b γ ϱ (c * (B + 1)) f h₁ Q Z Δ
def IsPolynomialRingsExistsPred454 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ (Z : ArtinGaloisNs1088 e) c x h η j q, ArtinGaloisNs1958 Z c x h → Lie.MatrixLinearNs34 e.H.L h → η ∈ e.IsAbsExistsPred234 →
  j ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ → Eq (Z.core_arithmetic_eq_lem_134 η) (Z.matrix_linear_exists_lem j) →
  ArtinGaloisNs1004 D q η → ∃ 𝔱 δ d, LinearRecurrenceNs158 D 𝔱 Z.y ∧ LinearRecurrenceNs20 D 𝔱 δ ∧ Nat.Coprime d p ∧ CoreArithmeticNs3762.ArtinGaloisNs3002 D D d δ ∧ matrix_linear_prop_lem_860 p δ * Z.a = Z.a * η ∧
    e.C j * Z.E = Z.E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ ∧ (∀ a, δ *ᵥ a = a → a ∈ 𝔱) ∧ D.n ≤ ((η - 1).map (· q)).rank + Module.finrank ℚ 𝔱 ∧
    (∀ g ∈ e.IsAbsExistsPred234, g * η = η * g → ∀ a ∈ 𝔱, (Z.a * g) *ᵥ Z.a⁻¹ *ᵥ coreArithmeticDef_2748 p a = coreArithmeticDef_2748 p a) ∧
    ∀ ϱ, e.WittSubspaceNs24 ⊤ ϱ → e.LinearRecurrenceNs20 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) ∧
      ∀ j' ∈ MatrixLinearNs1452.G e.H ⊤ ⊤, j'.map e.σ = j' → j' * j = j * j' → e.LinearRecurrenceNs20 ϱ j'

def convexMeasureDef_320 (D : PolynomialRingsNs280) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Set (IsPolynomialRingsEqPred490 D.n ℂ) := {a | ad D.L ℂ (fun i => (t i : ℂ)) *ᵥ a = 0 ∧
  ∀ x ∈ D.submoduleAbsDef U y, D.pm x *ᵥ a ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 U : Set (IsPolynomialRingsEqPred490 D.n ℝ)))}
def IsMvpolyPolyMatrixExistsPred106 (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l) (P : ArtinGaloisNs1088 e) : Prop :=
  P.E.mulVec '' convexMeasureDef_320 D U t P.y = {a | ∀ i, a i ≠ 0 → e.H.wt i ∈ Λ}
def GeneralPosition (D : PolynomialRingsNs280) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := D.ConvexMeasureNs1540 U y ∧ submoduleDef_248 t ∈ U ∧
  (∀ a ∈ U, ad D.L ℚ (submoduleDef_248 t) *ᵥ a = 0) ∧ (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (submoduleDef_248 t) *ᵥ b = 0 →
    ad D.L ℚ a *ᵥ b = 0) ∧ ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U
def IsArtinGaloisEqPred1066 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → Lie.ConvexMeasureNs18 D.L → ∀ (g : CoreArithmeticNs3436 D (S.C D)) (ζ : ℂ), IsAlgebraic ℚ ζ → ∃ c : ℕ,
  ∀ y k η U t (B : ℕ), (S.C D).ArtinGaloisNs846 k y →
  (S.C D).PolynomialRingsNs56 k y η → GeneralPosition D U t y → D.SchemesCurvesNs30 U B → (∀ i, |t i| ≤ B) → ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁),
    0 < r ∧ ζ ∈ k₁ ∧ Real.log r ≤ (Module.finrank ℚ k + η + B + 2) ^ c ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧ ∀ (p : ℕ) [Fact p.Prime] (e : ConvexMeasureNs1330 D (S.C D) p), e.toCoreArithmeticNs3436 = g → ¬ p ∣ r →
      (∀ a ∈ k₁, e.v.σ a = a) → CoreArithmeticNs1450.CoreArithmeticNs3170 (S.C D) e.v y ∧ ∀ (P : ArtinGaloisNs1088 e) b γ, P.y = y → ComplexAnalyticNs18 P b γ →
        ∃ E b' Λ, ComplexAnalyticNs18 (⟨y, 1, E⟩ : ArtinGaloisNs1088 e) b' γ ∧ IsMvpolyPolyMatrixExistsPred106 U t Λ (⟨y, 1, E⟩ : ArtinGaloisNs1088 e)
def IsSubmoduleExistsPred108 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => ∀ U t Λ (P : ArtinGaloisNs1088 e) b γ η j ϱ, GeneralPosition D U t P.y → IsMvpolyPolyMatrixExistsPred106 U t Λ P → ComplexAnalyticNs18 P b γ → MatrixLinearNs2128 P γ η j →
  η *ᵥ coreArithmeticDef_2748 p (submoduleDef_248 t) = coreArithmeticDef_2748 p (submoduleDef_248 t) → (∀ a ∈ U, η *ᵥ coreArithmeticDef_2748 p a ∈ Submodule.span (PolynomialRingsNs402 p) (coreArithmeticDef_2748 p '' (U : Set (IsPolynomialRingsEqPred490 D.n ℚ)))) →
  e.WittSubspaceNs24 ⊤ ϱ → e.LinearRecurrenceNs20 ϱ b → e.LinearRecurrenceNs20 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) →
  (∃ k ∈ MatrixLinearNs1452.G e.H Λ e.W.toSubring, b = k * e.H.tensorPower e.μ e.ϖ) ∧ ∃ h_step_hyp_29182, e.WittSubspaceNs24 Λ h_step_hyp_29182 ∧ ∀ g, e.LinearRecurrenceNs20 ϱ g → e.LinearRecurrenceNs20 h_step_hyp_29182 g
def CoreArithmeticNs2000 (C : D.LinearRecurrenceNs6) (v : ArtinGaloisNs2550 p) (j a : ℕ) : Prop := ∃ k : ℕ, (∀ i, D.ArtinGaloisNs1316 3 k fun y => C.θ 3 y i) ∧ ∀ α, CoreArithmeticNs3762.ArtinGaloisNs3002 D D (p ^ j) α →
  ∀ y ∈ D.X, ∀ y' ∈ D.X, PolynomialRingsNs1684.val_iff_lem_8 C v (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α y) * (v.ν (D.detDef_26 (CoreArithmeticNs3762.coeff_deg_sum_mem_lem α) y') ^ k * PolynomialRingsNs1684.val_iff_lem_8 C v y') ≤
    p ^ a * (PolynomialRingsNs1684.val_iff_lem_8 C v (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α y') * (v.ν (D.detDef_26 (CoreArithmeticNs3762.coeff_deg_sum_mem_lem α) y) ^ k * PolynomialRingsNs1684.val_iff_lem_8 C v y))
def IsConvexMeasureEventuallyPred14 : Prop := IsPrimePrimeExistsPred fun {_ C _ _} e _ => ∀ j, ∃ a, CoreArithmeticNs2000 C e.v j a
def MatrixLinearNs796 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → Lie.ConvexMeasureNs18 D.L → ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (v : ArtinGaloisNs2550 p) j, c < p →
  CoreArithmeticNs2000 (S.C D) v j ((j * p + 2) ^ c)
def IsContNormAbsExistsPred : Prop := IsPrimePrimeExistsPred fun {D C p _} e c => ∀ c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a, 0 < c₀ → 0 < c₁ → IsCoreArithmeticEqPred2136 e c₀ Y →
  GeneralPosition D U t P.y → IsMvpolyPolyMatrixExistsPred106 U t Λ P →
  ComplexAnalyticNs18 P b γ → (∃ k ∈ MatrixLinearNs1452.G e.H Λ e.W.toSubring, b = k * e.H.tensorPower e.μ e.ϖ) → bitonicNetworkValid Y c₁ Λ P b γ ϱ N f h₁ Q Z Δ → CoreArithmeticNs2000 C e.v (2 * N) a →
  ∃ x ∈ D.submoduleAbsDef U P.y, ∃ (w : ℕ → matrixLinearDef_768 D.n) (w' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)) (E : ArtinGaloisNs1316 e), w' ∈ matrix_linear_exists_lem_1216 D p 3 ∧ MatrixLinearNs2860 (fun M => (w M).1) w' ∧
    CombinatoricsGraphNs820 (p ^ (2 * N)) ⟨x, w'⁻¹, E⟩ Z ∧ ∀ M, ConvexMeasureSitesNs p M → (w M ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, matrixMatrixDef_106 (w M).1 *ᵥ a ∈ U) ∧
      ∀ E', (c₀ * c₁ * (a + 1) * p ^ (N + 1)) ^ c ≤ E' →
        PolynomialRingsNs1684.CoreArithmeticNs24 C e.v E' M P.y (arithmeticAction (w M) x) ∧ PolynomialRingsNs1684.CoreArithmeticNs24 C e.v E' M (arithmeticAction (w M) x) P.y

end PureShimura.CoreArithmeticNs1734
