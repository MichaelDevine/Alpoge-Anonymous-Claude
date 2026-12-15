import Proofs.AbelianHeights.CanonicalHeightsGround
import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspace174
import Proofs.AbelianHeights.DualMatrixSumIff
import Proofs.AbelianHeights.NeronSchemesCurvesNs466
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights
open CategoryTheory AlgebraicGeometry ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Module Additive NumberField
open Arithmetic2.AbelianHeights (AbelianVariety AbelianHeightsNs168)
open Arithmetic2.AbelianHeights.AbelianVariety (sectionValue)
def IsAbelianHeightsEqPred502 : Prop := IsMatrixLinearEqPred658 fun {h _} _ x _ _ => CutOutInWeight (CoreArithmeticNs2522.wittSubspaceDef_174 h 4) x
def IsAbelianHeightsLtPred12 : Prop := IsSubmoduleLtPred2 fun _ W ε θ => ∀ R H, 0 < R → Even R → ArtinGaloisNs2104 (polynomialRingsDef_1212 4 ε θ) H → Arithmetic2.AbelianHeights.Dual.IsLogHeightFinrankExistsPred6 W R (2 * H)
variable {K : Ground} {A : AbelianVariety K} {m : ℕ}
abbrev IsIntegralExistsPred (A : AbelianVariety K) : SchemesCurvesNs602 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
abbrev CoreArithmeticNs1034 (A : AbelianVariety K) : Type := SchemesCurvesNs36.CoreArithmeticNs1034 (IsIntegralExistsPred A)
abbrev InjTypeclass (A : AbelianVariety K) : Type := A.toOver ⟶ A.toOver
abbrev MatrixLinearNs2280 (g h : ℕ) : Type := PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h)
abbrev IsMvpolyPolyComputableExistsPred (h : ℕ) : Type := V (Fin h) ⧸ CoreArithmeticNs1946 h
def up (A : AbelianVariety K) : WittSubspaceNs42 A →+ CoreArithmeticNs1034 A := SchemesCurvesNs36.ArtinGaloisNs1088.map (IsIntegralExistsPred A) (i := RingHom.id K) (algebraMap K Q) (RingHom.comp_id _)
def galois_mem_lem_4 {k : ArtinGaloisNs220} (l : K ≤ k) (s : Q ≃ₐ[k] Q) : CoreArithmeticNs92 K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, l m⟩⟩
def SchemesCurvesNs954 (c : AbelianHeightsNs2 A m) (y : CoreArithmeticNs1034 A → Fin m → Q) : Prop := ∀ P : CoreArithmeticNs1034 A, ∃ j, IsSumExistsPred2 (A := A) (i := algebraMap K Q) P (c.U j) ∧
  y P = fun i => sectionValue P.artinGaloisDef_16 _ (c.s j i)
def push (f : A.toOver ⟶ A.toOver) (P : CoreArithmeticNs1034 A) : CoreArithmeticNs1034 A := ofMul (P.hom ≫ f)
def PolynomialRingsNs712 {e : Q →+* ℂ} {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ CoreArithmeticNs2664 (IsIntegralExistsPred A) e) (Λ : AddSubgroup (Fin g → ℂ))
    (u : AddSubgroup ((Fin g → ℂ) × CoreArithmeticNs1034 A)) : Prop := (∀ a, convex_measure_exists_lem_240 Ω a ∈ Λ ↔ j a = 0) ∧
  ∀ a P, (convex_measure_exists_lem_240 Ω a, P) ∈ u ↔ j a = SchemesCurvesNs36.ArtinGaloisNs1088.map (IsIntegralExistsPred A) e rfl P
structure CoreArithmeticNs40 (c : AbelianHeightsNs2 A m) (e : Q →+* ℂ) (y : CoreArithmeticNs1034 A → Fin m → Q) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
    (j : V (Fin A.dim) →+ CoreArithmeticNs2664 (IsIntegralExistsPred A) e) (Λ : AddSubgroup (Fin A.dim → ℂ)) (u : AddSubgroup ((Fin A.dim → ℂ) × CoreArithmeticNs1034 A)) : Prop where
  mvpolyPolySuppDef_10 : SchemesCurvesNs954 c y
  tr : SchemesCurvesNs116 (IsIntegralExistsPred A) Ω j
  matrixLinearDef_1292 : PolynomialRingsNs712 Ω j Λ u
  base : Base Λ u
  mvpolyPolyDef_720 : ∃ H ϑ, MatrixLinearNs948 Λ H ϑ ∧ (∀ a b, (coreArithmeticDef_20 H (convex_measure_exists_lem_240 Ω a) (convex_measure_exists_lem_240 Ω b)).im = sym a b) ∧ (∀ z, ϑ z ≠ 0) ∧
    (∀ z P, (z, P) ∈ u → ∃ κ : ℂ, ϑ z = κ • (e ∘ y P)) ∧ (∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ) ∧
    ∀ z (κ : ℂ) η, ϑ z = κ • (e ∘ η) → ∃ P, (z, P) ∈ u
def ConvexMeasureNs106 (P : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ}, AbelianHeightsNs2 A m → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (m : ℕ) (c : AbelianHeightsNs2 A m), P c
def IsInjExistsPred36 : Prop := ConvexMeasureNs106 fun {K _ A _} c => (∃ y, SchemesCurvesNs954 c y) ∧ Function.Injective (up A) ∧ ∀ y, SchemesCurvesNs954 c y → (∀ P, y P ≠ 0) ∧
  (∀ P P', ConvexMeasureNs1122 (y P) (y P') → P = P') ∧ (∀ (s : CoreArithmeticNs92 K) P, ConvexMeasureNs1122 (y (s • P)) (s.1 ∘ y P)) ∧ (∀ P, ht (y (up A P)) = c.height_2 P) ∧
  ∀ S : Set (WittSubspaceNs42 A), (∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ S, IsSumExistsPred2 P O) → ∀ P, P ∈ core_arithmetic_eq_lem_154 y (up A '' S)
def IsAbelianHeightsExistsPred80 : Prop := ConvexMeasureNs106 fun c => ∀ e, ∃ y Ω j Λ u, CoreArithmeticNs40 c e y Ω j Λ u
structure CoreArithmeticNs1540 (c : AbelianHeightsNs2 A m) where
  (e : Q →+* ℂ) (ε : ℚ → Q) (M k : AlgClosureLoc10) (X : Ab M e ε (Fin A.dim)) (y : CoreArithmeticNs1034 A → Fin m → Q) (j : V (Fin A.dim) →+ CoreArithmeticNs2664 (IsIntegralExistsPred A) e)
  (Λ : AddSubgroup (Fin A.dim → ℂ)) (u : AddSubgroup ((Fin A.dim → ℂ) × CoreArithmeticNs1034 A)) (π : PolynomialRingsStruct384 (Fin A.dim) →+ CoreArithmeticNs1034 A)
  (W : Matrix (Fin (8 * A.dim)) (Fin (8 * A.dim)) ℂ) (φ : Fin 8 → PolynomialRingsStruct384 (Fin (8 * A.dim)) →ₗ[ℚ] PolynomialRingsStruct384 (Fin A.dim)) (l : ℕ) (κ : ℂ)
  (θ : PolynomialRingsStruct384 (Fin (8 * A.dim)) → Q)
  sum_exists_of_lin_indep_lem : NumberField M
  emb : CoreArithmeticNs40 c e y X.Ω j Λ u
  matrix_linear_eq_lem_6810 : ∀ a, SchemesCurvesNs36.ArtinGaloisNs1088.map (IsIntegralExistsPred A) e rfl (π a) = j (linear_recurrence_eq_of_computable_lem a)
  un : CoreArithmeticNs1252 X π W φ l
  wittSubspaceDef_454 : Arithmetic2.AbelianHeights.Dual.IsMatrixSumIffPred2 π.ker φ
  finrankDef_12 : MatrixLinearNs1644 e W κ ε θ
  le : K ≤ k
  fd : FiniteDimensional ℚ k ∧ finrank ℚ k ≤ absDef_436 1 A.dim * finrank ℚ K
  fix : ∀ (s : Q ≃ₐ[k] Q) (P : CoreArithmeticNs1034 A), 8 • P = 0 → galois_mem_lem_4 le s • P = P
  law : ConvexMeasureSitesNs k ε θ fun s N U => ∀ a, N • a ∈ MatrixLinearNs2444 _ → ∀ i, galois_mem_lem_4 le s • π (φ i a) = π (φ i (U a))
def IsAbelianHeightsEqPred454 : Prop := ConvexMeasureNs106 fun c => Nonempty (CoreArithmeticNs1540 c)
def IsMatrixLinearEqPred320 (P : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ} {c : AbelianHeightsNs2 A m}, CoreArithmeticNs1540 c → Prop) : Prop :=
  ConvexMeasureNs106 fun c => ∀ s : CoreArithmeticNs1540 c, P s
variable {c : AbelianHeightsNs2 A m}
def CoreArithmeticNs1540.Hom (s : CoreArithmeticNs1540 c) : Set (PolynomialRingsStruct384 (Fin A.dim) →ₗ[ℚ] PolynomialRingsStruct384 (Fin (8 * A.dim))) := {ψ | IsMatrixMatrixExistsPred6 s.X.Ω s.W ψ ∧ ∀ a, s.π a = 0 → ψ a ∈ MatrixLinearNs2444 _}
def IsSumExistsPred130 : Prop := IsMatrixLinearEqPred320 fun {_ _ A _ _} s => ∃ ψ : Fin 8 → MatrixLinearNs2280 A.dim (8 * A.dim), (∀ i, ψ i ∈ s.Hom ∧ CoreArithmeticNs930 s.X.Ω s.W 1 (ψ i)) ∧ (∀ b, b = ∑ i, ψ i (s.φ i b)) ∧
  (∀ a, ψ 4 a ∈ MatrixLinearNs2444 _ → s.π a = 0) ∧ (∀ C y, CoreArithmeticNs930 s.W s.W C y → CoreArithmeticNs930 s.X.Ω s.W C (y ∘ₗ ψ 4)) ∧
  ∀ (f : InjTypeclass A) i, IsMonHom f → ∃ (a : MatrixLinearNs2280 A.dim A.dim) (y : MatrixLinearNs2280 (8 * A.dim) (8 * A.dim)), IsMatrixMatrixExistsPred6 s.X.Ω s.X.Ω a ∧ (∀ b, push f (s.π b) = s.π (a b)) ∧ IsMatrixMatrixExistsPred6 s.W s.W y ∧
    (∀ b ∈ MatrixLinearNs2444 _, y b ∈ MatrixLinearNs2444 _) ∧ y ∘ₗ ψ 4 = s.l • (ψ i ∘ₗ a)
def IsMvpolyPolyMemPred14 : Prop := IsMatrixLinearEqPred320 fun s => ∀ ψ ∈ s.Hom, ∀ (γ : Q ≃ₐ[s.k] Q) a a', galois_mem_lem_4 s.le γ • s.π a = s.π a' →
  ConvexMeasureNs1122 (polynomialRingsDef_1212 4 s.ε s.θ (ψ a')) (γ ∘ polynomialRingsDef_1212 4 s.ε s.θ (ψ a))
def IsArtinGaloisIffPred72 (P : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ} {c : AbelianHeightsNs2 A m} (_ : CoreArithmeticNs1540 c) {T : Type}
    [AddCommGroup T], (T → MatrixLinearNs1568 (Fin (8 * A.dim)) 4 → Q) → (PolynomialRingsStruct384 (Fin (8 * A.dim)) →+ T) → (T →+ IsMvpolyPolyComputableExistsPred (8 * A.dim)) → Prop) : Prop :=
  IsMatrixLinearEqPred320 fun s => ∀ (T : Type) [AddCommGroup T] x τ ρ, PolynomialRingsNs1702 (T := T) s.e s.W x τ ρ → P s x τ ρ
def CoreArithmeticNs146 (s : CoreArithmeticNs1540 c) {T : Type} [AddCommGroup T] (ρ : T →+ IsMvpolyPolyComputableExistsPred (8 * A.dim)) (ψ : MatrixLinearNs2280 A.dim (8 * A.dim)) (f : CoreArithmeticNs1034 A →+ T) : Prop :=
  ∀ N : Matrix _ _ ℂ, (∀ a, convex_measure_exists_lem_240 s.W (linear_recurrence_eq_of_computable_lem (ψ a)) = N *ᵥ convex_measure_exists_lem_240 s.X.Ω (linear_recurrence_eq_of_computable_lem a)) → ∀ z P (b : V (Fin (8 * A.dim))), (z, P) ∈ s.u → convex_measure_exists_lem_240 s.W b = N *ᵥ z → ρ (f P) = b
def ComplexAnalyticStruct : Prop := IsArtinGaloisIffPred72 fun {_ _ A _ _} s T _ x τ ρ => ∃ F : MatrixLinearNs2280 A.dim (8 * A.dim) → CoreArithmeticNs1034 A →+ T, (∀ ψ ∈ s.Hom, CoreArithmeticNs146 s ρ ψ (F ψ) ∧ MatrixLinearNs2330 s.y (x ∘ F ψ) ∧
    (∀ a, F ψ (s.π a) = τ (ψ a)) ∧ ((∀ a, ψ a ∈ MatrixLinearNs2444 _ → s.π a = 0) → Function.Injective (F ψ)) ∧
    (∀ ψ' ∈ s.Hom, F (ψ - ψ') = F ψ - F ψ') ∧ ∀ (f : InjTypeclass A) (a : MatrixLinearNs2280 A.dim A.dim), IsMonHom f → ψ ∘ₗ a ∈ s.Hom → (∀ b, push f (s.π b) = s.π (a b)) →
      ∀ P, F (ψ ∘ₗ a) P = F ψ (push f P))
def IsMatrixLinearNeZeroPred52 : Prop := IsArtinGaloisIffPred72 fun s _ _ x _ ρ => ∀ ψ ∈ s.Hom, ∀ f (C : ℕ), CoreArithmeticNs146 s ρ ψ f → CoreArithmeticNs930 s.X.Ω s.W C ψ →
  ∀ P, coeff_sum_mem_lem_80 (ht ∘ x) (f P) ≤ (16 * C + 1) * coeff_sum_mem_lem_80 (ht ∘ s.y) P
def IsMatrixExistsPred226 : Prop := IsMatrixLinearEqPred320 fun {K _ A _ _} s => ∀ f : A.toOver ⟶ A.toOver, IsMonHom f → (∀ P P', push f (P + P') = push f P + push f P') ∧
  (∀ (γ : CoreArithmeticNs92 K) P, push f (γ • P) = γ • push f P) ∧ (∀ P : WittSubspaceNs42 A, up A (ofMul (toMul P ≫ f)) = push f (up A P)) ∧
  ∃ N : Matrix _ _ ℂ, ∀ z P, (z, P) ∈ s.u → (N *ᵥ z, push f P) ∈ s.u
def PolynomialRingsNs1888 : Prop := IsMatrixLinearEqPred320 fun {_ _ A _ _} s => ∀ S : Set (WittSubspaceNs42 A), CoreArithmeticNs18 S → ∀ p n : ℕ, p.Prime → ¬ p ∣ n → ∀ P : CoreArithmeticNs1034 A, n • P = 0 →
  P ∈ AddSubgroup.closure {P' | ∃ (f : InjTypeclass A) (b : CoreArithmeticNs1034 A) (n' : ℕ), IsMonHom f ∧ b ∈ core_arithmetic_eq_lem_154 s.y (AddSubgroup.closure (up A '' S)) ∧ ¬ p ∣ n' ∧ n' • b = 0 ∧
    P' = push f b}
def core_arithmetic_le_lem (g d B : ℕ) : ℕ := (B + 2 * d) ^ ack 8 g
def IsArtinGaloisExistsPred554 : Prop := IsArtinGaloisIffPred72 fun {_ _ A _ _} s _ _ x τ _ => A.dim ≠ 0 →
  MatrixLinearNs2322 s.k (ack 5 A.dim) (CoreArithmeticNs2522.wittSubspaceDef_174 (8 * A.dim) 4) x (polynomialRingsDef_1212 4 s.ε s.θ) τ
def IsAbelianHeightsEqPred958 : Prop := IsMatrixLinearEqPred320 fun {_ _ A _ c} s => CoreArithmeticNs2110 c.height_2 ∧ ∀ P, c.abelianHeightsDef_12 P = coeff_sum_mem_lem_80 (ht ∘ s.y) (up A P)
def MvpolyPolyAnalyticStruct4 : Prop := IsArtinGaloisIffPred72 fun {_ _ A _ c} s _ _ x _ ρ => ∀ ψ ∈ s.Hom, ∀ f C, CoreArithmeticNs146 s ρ ψ f → CoreArithmeticNs930 s.X.Ω s.W C ψ → ∀ P : WittSubspaceNs42 A,
  ArtinGaloisNs2824 s.k (x (f (up A P))) ∧ coeff_sum_mem_lem_80 (ht ∘ x) (f (up A P)) ≤ (16 * C + 1) * c.abelianHeightsDef_12 P
def MvpolyPolyStruct118 : Prop := IsMatrixLinearEqPred320 fun {K _ A _ c} s => A.dim ≠ 0 → ∀ B (t : ℝ), Lw (ack 5 A.dim) (absDef_436 1 A.dim * finrank ℚ K) B →
  CoreArithmeticNs18 {P | c.abelianHeightsDef_12 P ≤ t} → 1 ≤ core_arithmetic_le_lem A.dim (finrank ℚ K) B * t ∧ ArtinGaloisNs2104 (polynomialRingsDef_1212 4 s.ε s.θ) (core_arithmetic_le_lem A.dim (finrank ℚ K) B * t)
def IsFinrankNcardAbsLePred : Prop := MatrixLinearNs2554.ConvexMeasurePermNs → ConvexMeasureNs106 fun {K _ A _} c =>
  {P | (ack 11 (A.dim + finrank ℚ K) : ℕ) * c.abelianHeightsDef_12 P ≤ 1}.encard ≤ (ack 11 (A.dim + finrank ℚ K) : ℕ)
def IsPrimeSpectrumIdealNormIdealExistsPred42 : Prop := IsMatrixLinearEqPred320 fun {K _ A _ c} s => A.dim ≠ 0 → ∀ t H : ℝ, 0 ≤ t → CoreArithmeticNs18 {P | c.abelianHeightsDef_12 P ≤ t} → ArtinGaloisNs2104 (polynomialRingsDef_1212 4 s.ε s.θ) H →
  ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ core_arithmetic_le_lem A.dim (finrank ℚ K) 0 * (H + t + 1)
def IsAbelianHeightsNeZeroPred32 : Prop := IsMatrixLinearEqPred320 fun {K _ A _ _} s => A.dim ≠ 0 → ∀ H, ArtinGaloisNs2104 (polynomialRingsDef_1212 4 s.ε s.θ) H → ∀ ω : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim,
  ω.Regular2 → Arithmetic2.AbelianHeights.Neron.IsAbelianHeightsEqPred10 ω (H + (ack 31 A.dim : ℕ))
def IsPrimeSpectrumIdealNormIdealLePred8 : Prop := ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (H H' : ℝ), (H ≤ H' → Below A H → Below A H') ∧
  ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), 1 ≤ H → (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) → ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H → H' ≤ H →
    (∀ ω : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim, ω.Regular2 → Arithmetic2.AbelianHeights.Neron.IsAbelianHeightsEqPred10 ω H') → Below A H
def IsAbelianHeightsNeZeroPred38 : Prop := ∀ (K : Ground) (A : AbelianVariety K) (S S' : Set (WittSubspaceNs42 A)) (N : ℕ), N ≠ 0 →
  (∀ P ∈ S, N • P ∈ AddSubgroup.closure S') → CoreArithmeticNs18 S → CoreArithmeticNs18 S'
def CoreArithmeticNs938 : Prop := ∀ g d, 4 * ack 11 (g + d) ^ 3 + ack 31 g * ack 11 (g + d) ≤ ack 32 (g + d) ∧
  core_arithmetic_le_lem g d (ack 7 (ack 5 g + absDef_436 1 g * d)) ≤ ack 11 (g + d)
def IsAbelianHeightsEqPred394 : Prop := IsLogHeightFinrankNcardExistsPred
def IsAbelianHeightsExistsPred90 : Prop := ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), (∃ m, Nonempty (AbelianHeightsNs2 A m)) ∧
  ∃ ω : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim, ω.Regular2

end CanonicalHeights
