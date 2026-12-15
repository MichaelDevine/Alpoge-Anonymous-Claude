module
public import Proofs.MatrixLinear.MatrixLinearNs12PolynomialRingsEq
public import Proofs.ArtinGalois.CoreArithmeticNs144DefsLePred10
public import Proofs.WittSubspace.ArtinGaloisNs60Frames2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs
open NumberField Module AbcStatement Filter Matrix Height

def IsPolyFinrankTendstoEventuallyPred : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (d : ℕ) (h_step_hyp_10182 : MatrixLinearNs2800 U J fun _ => ℚ) (𝔸 : MatrixLinearNs2800 U J F), Tendsto J U atTop →
    (∀ i, finrank ℚ (F i) = d) → ∃ j : h_step_hyp_10182.L →+* 𝔸.L, (∀ y, ∀ᶠ i in U, 𝔸.val i (j y) = (h_step_hyp_10182.val i y : ℚ)) ∧
      ∀ x : 𝔸.L, ∃ g : Polynomial h_step_hyp_10182.L, g.Monic ∧ g.eval₂ j x = 0

structure DiscrLogAbsStruct (P : Pair) (𝒰 : ArtinGaloisNs60.Frames2 P) (d : ℕ) (ε : ℝ) : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : MatrixLinearNs2800 U J F
  ι : P.K →+* 𝔸.L
  abs_le_lem_2164 : ∀ᶠ i in U, ∃ a b, ε * J i + Real.log |(discr (F i) : ℝ)| <
    infPlaceFinPlaceDef_4 (fun β => 𝔸.val i (ι (P.matrixDetDef_90 (𝒰.u β)))) (fun β k => 𝔸.val i (ι (𝒰.u β k))) a b

attribute [instance] DiscrLogAbsStruct.field DiscrLogAbsStruct.numberField

def IsWittSubspaceEqPred154 : Prop := ∀ (P : Pair) (𝒰 : ArtinGaloisNs60.Frames2 P) (d : ℕ), ∀ ε > (0 : ℝ), IsEmpty (DiscrLogAbsStruct P 𝒰 d ε)

structure TowerConstants (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ) where
  κ : IntermediateField ℚ K
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  core_arithmetic_prop_lem_1492 : Algebra.IsAlgebraic K K₁
  D : Fin s → Derivation ℚ K₁ K₁
  vertical : ∀ a, ∀ x ∈ κ, D a (algebraMap K K₁ x) = 0
  dual : ∀ a b, D a (algebraMap K K₁ (T b)) = if a = b then 1 else 0

def IsSumExistsPred144 {F Φ τ : Type} [Field F] [Fintype Φ] (ℓ : τ → F) (m : Φ → τ → F) (Q : Φ → F → Prop) : Prop :=
  ∃ γ : Φ → F, (∀ a, ℓ a = ∑ φ, γ φ * m φ a) ∧ ∀ φ, Q φ (γ φ)

def ArtinGaloisNs134 {F Φ τ : Type} [Field F] [NumberField F] [Fintype Φ] (N : ℕ) (x : F) (ℓ : τ → F) (f : Φ → F)
    (m : Φ → τ → F) : Prop :=
  (∀ v : InfinitePlace F, IsSumExistsPred144 ℓ m fun _ γ => v γ ≤ N) ∧ ∀ w : FinitePlace F,
    IsSumExistsPred144 ℓ m fun φ γ => w (N * γ) ≤ 1 ∧ (w (N : F) = 1 → w x = 1 → w (f φ) = 1 ∨ w γ < 1)

def WittSubspaceStruct30 : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ)
  (𝒯 : TowerConstants K K₁ s) (u : Finset K₁), ∃ (Φ : Finset K) (G : Finset K₁) (N : ℕ), 0 < N ∧ (∀ f ∈ Φ, f ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ x ∈ u,
      ArtinGaloisNs134 N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap K K₁ f) / algebraMap K K₁ f)

def MatrixLinearNs710 : Prop := ∀ (P : Pair) (𝒰 : ArtinGaloisNs60.Frames2 P) (K K₁ : Type) [Field K] [CharZero K] [Field K₁]
  [CharZero K₁] [Algebra K K₁] (s : ℕ) (𝒯 : TowerConstants K K₁ s) (ι : P.K →+* K₁),
    ∃ (n : ℕ) (B : Type) (_ : Fintype B) (t : Fin n → K₁) (u : B → Fin n → K₁) (A : B → Matrix (Fin n) (Fin n) K₁)
      (S : Finset K) (G : Finset K₁) (N : ℕ), LinearIndependent K₁ (fun k a => 𝒯.D a (t k)) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u β k ≠ 0 ∧ ∀ a, 𝒯.D a (u β k) / u β k = ∑ l, 𝒯.D a (t l) * A β l k) ∧
      (∀ c ∈ S, c ∈ 𝒯.κ) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        ∃ a' b', infPlaceFinPlaceDef_4 (fun β => z.val (ι (P.matrixDetDef_90 (𝒰.u β)))) (fun β k => z.val (ι (𝒰.u β k))) a b ≤
          infPlaceFinPlaceDef_4 (fun β => z.val (A β).det) (fun β k => z.val (u β k)) a' b' +
            finrank ℚ F * (N + ∑ c ∈ S, ht (z.val (algebraMap K K₁ c)))

def IsPadicNormPadicValExpExistsPred {Φ τ : Type} (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ) (m : Φ → τ → ℚ) : Prop :=
  (∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ) ∧ ∀ q : Nat.Primes, ∃ ρ : τ → ℚ, (q ∈ E → ρ = 0) ∧
    (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ φ a, padicNorm q (m φ a - padicValRat q (f φ) * ρ a) ≤ 1

def ArtinGaloisValuesNs6 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K) (E : ℕ → Finset Nat.Primes) (η : ℝ),
  (∀ f ∈ Φ, f ≠ 0) → 0 < η → (∀ᶠ i in 𝒮.U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * 𝒮.J i) →
    ∃ e : Matrix (Fin X.s) (Fin X.s) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ᶠ i in 𝒮.U, IsPadicNormPadicValExpExistsPred (E i) (2 * η * 𝒮.J i)
      (fun f : Φ => 𝒮.𝔸.val i (X.ι f)) fun (f : Φ) a => 𝒮.𝔸.val i ((e *ᵥ X.primeDef_174 X.D f) a)

def WittSubspaceNs912 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ (q : FinitePlace F → Nat.Primes) (n : FinitePlace F → ℕ),
    (∀ w, 0 < n w ∧ (∀ x : ℚ, w (x : F) = ((padicNorm (q w) x : ℚ) : ℝ) ^ n w) ∧
      Ideal.absNorm w.maximalIdeal.asIdeal ≤ (q w : ℕ) ^ n w ∧
      ∀ x : F, w x < 1 → w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ∧
    ∀ S : Finset (FinitePlace F), ∑ w ∈ S, (n w * Real.log (q w : ℕ) -
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ Real.log |(discr F : ℝ)|

def CombinatoricsGraphNs708 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
  (ρ g : Fin n → F) (R : ℝ), IsNonarchimedean w → 1 ≤ R → (∀ a k, w (A a k) ≤ 1) → (∀ a k, w (ρ a * g k) ≤ R) →
    w (A + vecMulVec ρ g).det ≤ R

def InfPlaceFinPlaceMatrixStruct4 : Prop := ∀ n N M : ℕ, 0 < N → ∃ C : ℝ, ∀ (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), Fintype.card Φ ≤ M → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → IsPadicNormPadicValExpExistsPred E Λ f m →
    (∀ β k, ArtinGaloisNs134 N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, infPlaceFinPlaceDef_4 j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + C)

def PolynomialRingsNs1948 : Prop := ∀ (𝒮 : MatrixLinearNs708) (L : Type) [Field L] [CharZero L] (j : 𝒮.𝔸.L →+* L) (K₀ : Type) [Field K₀]
  [CharZero K₀] (ι : K₀ →+* L), (⊤ : IntermediateField ℚ K₀).FG →
    (∀ x : L, ∃ g : Polynomial 𝒮.𝔸.L, g.Monic ∧ g.eval₂ j x = 0) →
    ∃ (X : MatrixLinearNs598 𝒮) (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : TowerConstants X.K K₁ X.s)
      (ι₀ : K₀ →+* K₁) (ι₁ : K₁ →+* L), 𝒯.κ = X.κ ∧ ι₁.comp ι₀ = ι ∧ ι₁.comp (algebraMap X.K K₁) = j.comp X.ι ∧
      ∀ a f, 𝒯.D a (algebraMap X.K K₁ f) = algebraMap X.K K₁ (X.D a f)

def WittSubspaceNs794 : Prop := WittSubspaceNs58.IsLogLePred30 → WittSubspaceNs58.SchemesCurvesNs258 → IsPolyFinrankTendstoEventuallyPred
def ArtinGaloisPointsNs : Prop := CoreArithmeticNs144.ArtinGaloisStruct244 → WittSubspaceStruct30
def SchemesCurvesNs486 : Prop := AbelianHeightsStruct214 → MatrixLinearNs2526.PolynomialRingsStruct226 → WittSubspaceNs58.PolynomialRingsStruct110 → CoreArithmeticNs220 →
  ArtinGaloisNs60.IsFinrankExistsPred114 → MatrixLinearNs710
def IsWittSubspaceEqPred1056 : Prop :=
  WittSubspaceNs58.SchemesCurvesNs258 → MatrixLinearNs2526.PolynomialRingsStruct226 → MatrixLinearNs12.IsWittSubspaceLePred → IsMatrixLinearEqPred282 → ArtinGaloisValuesNs6
def MatrixLinearNs1388 : Prop := WittSubspaceNs912 → CombinatoricsGraphNs708 → InfPlaceFinPlaceMatrixStruct4
def ArtinGaloisNs494 : Prop := AbelianHeightsStruct214 → MatrixLinearNs2526.PolynomialRingsStruct226 → IsAbsExistsPred228 → PolynomialRingsNs1948
def MatrixLinearNs2448 : Prop := IsTendstoEqPred8 → WittSubspaceNs58.SchemesCurvesNs258 → WittSubspaceNs58.IsPolynomialRingsEventuallyPred16 → IsPolyFinrankTendstoEventuallyPred → PolynomialRingsNs1948 →
  MatrixLinearNs710 → WittSubspaceStruct30 → ArtinGaloisValuesNs6 → InfPlaceFinPlaceMatrixStruct4 → IsWittSubspaceEqPred154
def AbelianHeightsNs200 : Prop := IsTendstoEqPred8 → WittSubspaceNs58.SchemesCurvesNs258 → ArtinGaloisNs60.SumStruct46 → ArtinGaloisNs60.WittSubspaceNs512 →
  ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4 → IsWittSubspaceEqPred154 → ∀ d, IsLogHeightDiscrFinrankExistsPred12 {d} fun C L => L + C

theorem witt_subspace_prop_lem_710 (dual : AbelianHeightsStruct214) (ext : MatrixLinearNs2526.PolynomialRingsStruct226) (contraction : CoreArithmeticNs220)
    (artin_galois_iff_of_mvpoly_poly_lem_72 : IsWittSubspaceEqPred1230) (schemeDef_56 : IsTendstoEqPred8) (deriv_sum_eq_of_analytic_lem : IsAbsExistsPred228) (free : IsMatrixLinearEqPred282)
    (matrixDef_584 : WittSubspaceNs58.IsLogLePred30) (values : WittSubspaceNs58.SchemesCurvesNs258) (points : WittSubspaceNs58.IsPolynomialRingsEventuallyPred16)
    (constants : WittSubspaceNs58.PolynomialRingsStruct110) (adjoin : MatrixLinearNs12.IsWittSubspaceLePred) (bound : CoreArithmeticNs144.ArtinGaloisStruct244)
    (compare : ArtinGaloisNs60.IsFinrankExistsPred114) (nat_deg_ne_zero_of_coeff_lem : ArtinGaloisNs60.SumStruct46) (coordinate : ArtinGaloisNs60.WittSubspaceNs512)
    (le : ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4) (card_le_lem_860 : WittSubspaceNs912) (rankOne : CombinatoricsGraphNs708) (core_arithmetic_prop_lem_1492 : WittSubspaceNs794)
    (expansion : ArtinGaloisPointsNs) (val_fld_1488 : SchemesCurvesNs486) (pole : IsWittSubspaceEqPred1056) (sum : MatrixLinearNs1388)
    (tower : ArtinGaloisNs494) (contradiction : MatrixLinearNs2448) (frames : AbelianHeightsNs200) : IsAbelianHeightsExistsPred258 :=
  artin_galois_iff_of_mvpoly_poly_lem_72 (frames schemeDef_56 values nat_deg_ne_zero_of_coeff_lem coordinate le
    (contradiction schemeDef_56 values points (core_arithmetic_prop_lem_1492 matrixDef_584 values) (tower dual ext deriv_sum_eq_of_analytic_lem)
      (val_fld_1488 dual ext constants contraction compare) (expansion bound) (pole values ext adjoin free)
      (sum card_le_lem_860 rankOne)))

end Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs
