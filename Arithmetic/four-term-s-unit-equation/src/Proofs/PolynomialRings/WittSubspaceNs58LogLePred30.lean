module
public import Proofs.MatrixLinear.MatrixLinearNs1664MatrixLinearNs2800
public import Proofs.PolynomialRings.MatrixLinearNs2526DefsPolynomialRingsMem

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
open NumberField Module AbcStatement Filter MvPolynomial

def IsLogLePred30 : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧ ∀ x y : F,
    0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧ ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def SchemesCurvesNs258 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : MatrixLinearNs2800 U J F), (∀ q : ℚ, ∀ᶠ i in U, 𝔸.val i q = q) ∧ (∀ x, ∀ᶠ i in U, 𝔸.val i (-x) = -𝔸.val i x) ∧
    (∀ x, ∀ᶠ i in U, 𝔸.val i x⁻¹ = (𝔸.val i x)⁻¹) ∧ (∀ x, x ≠ 0 → ∀ᶠ i in U, 𝔸.val i x ≠ 0) ∧
    (∀ x y, (∀ᶠ i in U, 𝔸.val i x = 𝔸.val i y) → x = y) ∧
    (∀ (τ : Type) (t : Finset τ) (v : τ → 𝔸.L), ∀ᶠ i in U,
      𝔸.val i (∑ k ∈ t, v k) = ∑ k ∈ t, 𝔸.val i (v k) ∧ 𝔸.val i (∏ k ∈ t, v k) = ∏ k ∈ t, 𝔸.val i (v k)) ∧
    (∀ (τ : Type) (v : τ → 𝔸.L) (f : MvPolynomial τ ℤ), ∀ᶠ i in U,
      𝔸.val i (aeval v f) = aeval (fun k => 𝔸.val i (v k)) f) ∧
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (M : Matrix τ τ 𝔸.L), ∀ᶠ i in U,
      𝔸.val i M.det = (M.map (𝔸.val i)).det

def IsTendstoIffPred : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : MatrixLinearNs2800 U J F), Tendsto J U atTop → ∃ κ : IntermediateField ℚ 𝔸.L, ∀ x, x ∈ κ ↔ 𝔸.ArtinGaloisNs60 x

def IsPolynomialRingsEventuallyPred16 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : MatrixLinearNs2800 U J F) (K : Type) [Field K] (ι : K →+* 𝔸.L) (G : Finset K),
    ∀ᶠ i in U, ∃ z : CoreArithmeticNs62 K (F i), ∀ g ∈ G, g ∈ z.A ∧ z.val g = 𝔸.val i (ι g)

def IsMvpolyPolyTendstoEventuallyPred : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (𝔸 : MatrixLinearNs2800 U J F) (K : Type) [Field K] [CharZero K] (ι : K →+* 𝔸.L)
  (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K), Tendsto J U atTop → (∀ y, 𝔸.ArtinGaloisNs60 y → ∃ x ∈ κ, ι x = y) →
    AlgebraicIndependent κ T → ∀ e : ℕ, ∃ c > (0 : ℝ), ∀ᶠ i in U, ∀ H : MvPolynomial (Fin s) (F i),
      H.totalDegree ≤ e → (∀ α, ht (H.coeff α) ≤ c * J i) → eval (fun k => 𝔸.val i (ι (T k))) H = 0 → H = 0

def PolynomialRingsStruct90 : Prop := ∀ (L : Type) [Field L] [CharZero L] (κ : IntermediateField ℚ L) (y : Finset L),
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : K →+* L) (κ' : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
    (∀ x, x ∈ κ' ↔ ι x ∈ κ) ∧ (⊤ : IntermediateField κ' K).FG ∧ IsTranscendenceBasis κ' T ∧
      ι.fieldRange = Subfield.closure ((κ : Set L) ∪ y)

def SumStruct56 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → MatrixLinearNs2526.TorusFourierNs6 κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def PolynomialRingsStruct110 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (τ : Type) [Finite τ] (y : τ → K), IsTranscendenceBasis κ T →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (j : K₀ →+* K) (inf_place_fld_8 : IntermediateField ℚ K₀) (T₀ : Fin s → K₀)
      (y₀ : τ → K₀), inf_place_fld_8.FG ∧ (⊤ : IntermediateField inf_place_fld_8 K₀).FG ∧ IsTranscendenceBasis inf_place_fld_8 T₀ ∧ j ∘ T₀ = T ∧ j ∘ y₀ = y ∧
        ∀ x ∈ inf_place_fld_8, j x ∈ κ

def PolynomialRingsStruct144 : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K] (j : K₀ →+* K)
  (inf_place_fld_8 : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀) (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis inf_place_fld_8 T₀ → (∀ x ∈ inf_place_fld_8, j x ∈ κ) → MatrixLinearNs2526.TorusFourierNs6 inf_place_fld_8 D₀ T₀ →
    MatrixLinearNs2526.TorusFourierNs6 κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def IsFinPlaceIdealNormIdealExistsPred2 : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = padicNormAbsPrimeDef (some (e w)) x

open Classical in
def LogPrimeSumStruct : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ), (∀ β k, u β k ≠ 0) →
  ∀ b : Option Nat.Primes → B, ∃ a b', infPlaceFinPlaceDef_4 j u a b' = ∑ᶠ w, (Real.log (padicNormAbsPrimeDef w (j (b w))) -
    w.elim 0 fun q => if ∃ k, padicNormAbsPrimeDef w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def IsPolynomialRingsEqPred20 : Prop := IsLogLePred30 → IsTendstoEqPred8
def IsPolynomialRingsEqPred1644 : Prop := IsLogLePred30 → SchemesCurvesNs258 → IsTendstoIffPred
def IsPolynomialRingsEqPred1542 : Prop := SchemesCurvesNs258 → IsPolynomialRingsEventuallyPred16
def IsPolynomialRingsEqPred754 : Prop := SchemesCurvesNs258 → IsMvpolyPolyTendstoEventuallyPred
def IsPolynomialRingsEqPred278 : Prop := MatrixLinearNs2526.PolynomialRingsStruct226 → SumStruct56 ∧ PolynomialRingsStruct144
def IsPolynomialRingsEqPred1058 : Prop := AbelianHeightsStruct214 → IsTendstoIffPred → PolynomialRingsStruct90 → SumStruct56 → IsAbsExistsPred228
def IsPolynomialRingsEqPred566 : Prop := IsFinPlaceIdealNormIdealExistsPred2 → LogPrimeSumStruct
def IsPolynomialRingsEqPred1574 : Prop :=
  SchemesCurvesNs258 → IsPolynomialRingsEventuallyPred16 → IsMvpolyPolyTendstoEventuallyPred → PolynomialRingsStruct110 → PolynomialRingsStruct144 → LogPrimeSumStruct → IsMatrixLinearEqPred1928

theorem polynomial_rings_prop_lem_234 (dual : AbelianHeightsStruct214) (ext : MatrixLinearNs2526.PolynomialRingsStruct226) (height : IsLogLePred30) (value : SchemesCurvesNs258)
    (generated : PolynomialRingsStruct90) (constants : PolynomialRingsStruct110) (IsDisjointAbsPrimeEventuallyPred : IsFinPlaceIdealNormIdealExistsPred2) (schemeDef_56 : IsPolynomialRingsEqPred20)
    (witt_subspace_prop_of_exp_tot_deg_lem : IsPolynomialRingsEqPred1644) (points : IsPolynomialRingsEqPred1542) (relation : IsPolynomialRingsEqPred754) (val_fld_500 : IsPolynomialRingsEqPred278)
    (deriv_sum_eq_of_analytic_lem : IsPolynomialRingsEqPred1058) (sum : IsPolynomialRingsEqPred566) (gate : IsPolynomialRingsEqPred1574) :
    IsTendstoEqPred8 ∧ IsAbsExistsPred228 ∧ IsMatrixLinearEqPred1928 :=
  ⟨schemeDef_56 height, deriv_sum_eq_of_analytic_lem dual (witt_subspace_prop_of_exp_tot_deg_lem height value) generated (val_fld_500 ext).1,
    gate value (points value) (relation value) constants (val_fld_500 ext).2 (sum IsDisjointAbsPrimeEventuallyPred)⟩

end Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
