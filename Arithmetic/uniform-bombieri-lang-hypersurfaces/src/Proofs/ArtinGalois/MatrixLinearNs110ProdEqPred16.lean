import Proofs.ArtinGalois.MilnorWoodMatrixLinear1496
import Proofs.ArtinGalois.AbelianHeightsGaloisIdealDiscr

noncomputable section

open NumberField Height Module Polynomial

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

def IsProdEqPred16 {R K : Type} [CommRing R] [Field K] [Algebra R K] (f : R[X]) {d : ℕ} (α : Fin d → K) : Prop :=
  f.map (algebraMap R K) = C (algebraMap R K f.leadingCoeff) * ∏ i, (X - C (α i))

def core_arithmetic_eq_lem_70 {K : Type} [Field K] {d : ℕ} (w : AbsoluteValue K ℝ) (α : Fin d → K) : ℝ :=
  ⨆ p : Fin d × Fin d, w (α p.1 - α p.2)

def InjSurjStruct {F : Type} (L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (S : Set (FinitePlace F)) : Set (FinitePlace L) :=
  {v | ∃ w ∈ S, v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal}

def DiscrNatDegProdStruct : Prop := ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] [FaithfulSMul R K]
  (f : R[X]) (d : ℕ) (α : Fin d → K), f ≠ 0 → IsProdEqPred16 f α → f.natDegree = d ∧ algebraMap R K f.discr =
    algebraMap R K f.leadingCoeff ^ (2 * d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

def LogHeightFinrankStruct28 : Prop := ∀ (F E ι : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Finite ι] (x : ι → F), logHeight (algebraMap F E ∘ x) = finrank F E * logHeight x

def FinPlaceInjStruct4 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (S T : Set (FinitePlace F)),
    0 ≤ primeSum S ∧ (T.Finite → S ⊆ T → primeSum S ≤ primeSum T)) ∧
  (∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (y : Fin d → F), Function.Injective y → (IsFinPlaceAbsExistsPred y).Finite) ∧
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    InjSurjStruct L (Set.univ : Set (FinitePlace F)) = Set.univ ∧ (∀ S : Set (FinitePlace F), S.Finite → (InjSurjStruct L S).Finite) ∧
    ∀ (w : FinitePlace F) (v : FinitePlace L), v ∈ InjSurjStruct L {w} → ∀ x : F,
      (v (algebraMap F L x) ≤ 1 ↔ w x ≤ 1) ∧ (v (algebraMap F L x) = 1 ↔ w x = 1)) ∧
  ∀ m : ℤ, m ≠ 0 → {w : FinitePlace ℚ | w m < 1}.Finite ∧ primeSum {w : FinitePlace ℚ | w m < 1} = Real.log (sum_mem_of_ideal_lem_10 m)

def FinPlaceGaloisIdealStruct2 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (S : Set (FinitePlace F)), S.Finite →
  (∀ w ∉ S, Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal) →
    Real.log |(NumberField.discr L : ℝ)| + primeSum (InjSurjStruct L S) ≤
      finrank F L * (Real.log |(NumberField.discr F : ℝ)| + primeSum S) + finrank ℚ L * Real.log (finrank F L)

def InjAbsStruct2 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (d : ℕ)
  (f : F[X]) (α : Fin d → L), f ≠ 0 → IsProdEqPred16 f α → Function.Injective α → {w | ¬ ArtinGaloisNs3078 f w}.Finite ∧
    ∀ w, ArtinGaloisNs3078 f w → ∃ a b : F, a ≠ 0 ∧ ∀ v ∈ InjSurjStruct L {w}, ∀ i, v ((α i - algebraMap F L b) / algebraMap F L a) ≤ 1 ∧
      ∀ j, i ≠ j → v ((α i - α j) / algebraMap F L a) = 1

def FinPlaceGaloisIdealStruct : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (d : ℕ) (β : Fin d → L) (w : FinitePlace F), IntermediateField.adjoin F (Set.range β) = ⊤ →
  (∀ (σ : L ≃ₐ[F] L) i, σ (β i) ∈ Set.range β) →
  (∀ v ∈ InjSurjStruct L {w}, ∀ i, v (β i) ≤ 1 ∧ ∀ j, i ≠ j → v (β i - β j) = 1) →
    Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal

def DiscrPrimeStruct4 : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (f : ℤ[X]) (d : ℕ) (α : Fin d → K),
  IsNonarchimedean w → 2 ≤ d → f ≠ 0 → IsProdEqPred16 f α →
    w f.discr ≤ core_arithmetic_eq_lem_70 w α ^ (d * (d - 1)) ∧ w f.discr ≤ (w f.leadingCoeff * core_arithmetic_eq_lem_70 w α) ^ 2 ∧
      ∀ l : ℕ, l.Prime → w l < 1 → w (d * f.leadingCoeff) = 1 → core_arithmetic_eq_lem_70 w α < 1 → w f.discr ≤ w l ^ (d - 1)

def IsFinPlaceDiscrNatDegExistsPred : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (f : ℤ[X]) (N : ℕ) (q : ℚ), f.natDegree = d →
  f.discr ≠ 0 → 0 < N → q ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (α : Fin d → K) (w : FinitePlace K),
    IsProdEqPred16 f α → w (q : K) ≤ core_arithmetic_eq_lem_70 w.1 α ^ N) → ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ,
      ‖α - β‖ ≤ B * sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹

def IsTendstoCoeffNormIffPred : Prop :=
  (∀ m : ℤ, 1 ≤ sum_mem_of_ideal_lem_10 m ∧ (m ≠ 0 → sum_mem_of_ideal_lem_10 m ≤ |(m : ℝ)|) ∧ ∀ m' : ℤ, sum_mem_of_ideal_lem_10 (m * m') ≤ sum_mem_of_ideal_lem_10 m * sum_mem_of_ideal_lem_10 m') ∧
  ∀ d : ℕ, ∃ c ≥ (1 : ℝ), ∀ f : ℤ[X], f ≠ 0 → f.natDegree = d → 1 ≤ size f ∧ (∀ i, |(f.coeff i : ℝ)| ≤ size f) ∧
    |(f.discr : ℝ)| ≤ c * size f ^ (2 * d - 2) ∧ (∀ α ∈ f.rootSet ℂ, ‖α‖ ≤ c * size f) ∧
    (∀ α : Fin d → ℂ, IsProdEqPred16 f α → |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ ≤ c * size f) ∧
    ∀ x y : ℤ, |(MvPolynomial.eval ![x, y] (f.homogenize d) : ℝ)| ≤ c * size f * max |(x : ℝ)| |(y : ℝ)| ^ d

def IsMvpolyPolyDiscrExistsPred : Prop := ∀ (f : ℤ[X]) (d : ℕ) (x y V : ℤ) (α : Fin d → ℂ), f.natDegree = d → IsProdEqPred16 f α → IsCoprime x y →
  V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 → (V : ℂ) = f.leadingCoeff * ∏ i, (x - α i * y) ∧
    ∃ (g : ℤ[X]) (β : Fin d → ℂ), g.natDegree = d ∧ g.leadingCoeff = V ∧ g.discr = f.discr ∧
      (∀ i, β i ∈ g.rootSet ℂ) ∧ ∀ i j, β i - β j = (α i - α j) / ((x - α i * y) * (x - α j * y))

def IsNormProdExistsPred2 : Prop := ∀ d : ℕ, 2 ≤ d → ∃ c ≥ (0 : ℝ), ∀ (α : Fin d → ℂ) (x y : ℂ), (∀ i, x - α i * y ≠ 0) → ∃ a b,
  max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤ c * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
    (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖

def CoreArithmeticNs502 : Prop := ∀ d : ℕ, ∃ c ≥ (1 : ℝ), ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
    ∃ (f : ℤ[X]) (t : ℕ), t ≤ d ∧ f ≠ 0 ∧ f.natDegree = d ∧ f.discr ≠ 0 ∧ size f ≤ c * L ∧
      ∀ x y : ℤ, MvPolynomial.eval ![x, y - t * x] (f.homogenize d) = MvPolynomial.eval ![x, y] G

def IsArtinGaloisEqPred870 : Prop := AbelianHeights.GaloisIdealFinrankStruct2 → FinPlaceInjStruct4 → FinPlaceGaloisIdealStruct2
def IsArtinGaloisEqPred360 : Prop := DiscrNatDegProdStruct → FinPlaceInjStruct4 → InjAbsStruct2
def IsArtinGaloisEqPred56 : Prop := LogHeightFinrankStruct28 → FinPlaceInjStruct4 → FinPlaceGaloisIdealStruct2 → InjAbsStruct2 → FinPlaceGaloisIdealStruct → PointBounds →
  IsDiscrFinrankLogExistsPred
def IsWittSubspaceEqPred270 : Prop := FinPlaceInjStruct4 → PointBounds → IsInjAbsProdExistsPred
def IsArtinGaloisEqPred2070 : Prop := DiscrNatDegProdStruct → DiscrPrimeStruct4
def IsArtinGaloisEqPred1806 : Prop := DiscrNatDegProdStruct → FinPlaceInjStruct4 → IsDiscrFinrankLogExistsPred → IsFinPlaceDiscrNatDegExistsPred
def IsArtinGaloisEqPred1104 : Prop := DiscrNatDegProdStruct → IsTendstoCoeffNormIffPred
def IsArtinGaloisEqPred302 : Prop := DiscrNatDegProdStruct → IsTendstoCoeffNormIffPred → DiscrPrimeStruct4 → IsFinPlaceDiscrNatDegExistsPred → IsDiscrNatDegNormExistsPred4
def IsArtinGaloisEqPred2024 : Prop := IsTendstoCoeffNormIffPred → IsDiscrNatDegNormExistsPred4 → CombinatoricsGraphNs716
def IsArtinGaloisEqPred1754 : Prop := DiscrNatDegProdStruct → IsMvpolyPolyDiscrExistsPred
def IsArtinGaloisEqPred1254 : Prop := IsTendstoCoeffNormIffPred → IsMvpolyPolyDiscrExistsPred → IsDiscrNatDegNormExistsPred4 → Roth
def IsArtinGaloisEqPred402 : Prop := DiscrNatDegProdStruct → IsTendstoCoeffNormIffPred → IsMvpolyPolyDiscrExistsPred → IsNormProdExistsPred2 → IsDiscrNatDegNormExistsPred4 → IsMvpolyPolyDiscrExistsPred6
def MatrixLinearNs1256 : Prop := DiscrNatDegProdStruct → CoreArithmeticNs502
def IsArtinGaloisEqPred1394 : Prop := IsTendstoCoeffNormIffPred → CoreArithmeticNs502 → IsMvpolyPolyDiscrExistsPred6 → IsLogCoeffNatDegExistsPred

def IsDiscrEqPred : Prop := IsDiscrFinrankLogExistsPred ∧ IsInjAbsProdExistsPred ∧ IsDiscrNatDegNormExistsPred4 ∧ CombinatoricsGraphNs716 ∧ Roth ∧ IsMvpolyPolyDiscrExistsPred6 ∧ IsLogCoeffNatDegExistsPred

theorem artin_galois_prop_of_discr_lem (sumDef_50 : AbelianHeights.GaloisIdealFinrankStruct2) (discr : DiscrNatDegProdStruct) (ext : LogHeightFinrankStruct28)
    (sums : FinPlaceInjStruct4) (core_arithmetic_eq_lem_20108 : IsArtinGaloisEqPred870) (good : IsArtinGaloisEqPred360) (core_arithmetic_eq_lem_11162 : FinPlaceGaloisIdealStruct)
    (divisors : IsArtinGaloisEqPred56) (integers : IsWittSubspaceEqPred270) (loc : IsArtinGaloisEqPred2070) (complex : IsArtinGaloisEqPred1806) (size : IsArtinGaloisEqPred1104)
    (val_fld_4474 : IsArtinGaloisEqPred302) (monic : IsArtinGaloisEqPred2024) (transform : IsArtinGaloisEqPred1754) (core_arithmetic_eq_lem_7474 : IsArtinGaloisEqPred1254) (val_fld_5482 : IsNormProdExistsPred2)
    (val_fld_764 : IsArtinGaloisEqPred402) (wittSubspaceDef_454 : MatrixLinearNs1256) (core_arithmetic_prop_lem_1290 : IsArtinGaloisEqPred1394) (points : PointBounds) : IsDiscrEqPred :=
  have hd := divisors ext sums (core_arithmetic_eq_lem_20108 sumDef_50 sums) (good discr sums) core_arithmetic_eq_lem_11162 points
  have hs := size discr
  have hw := val_fld_4474 discr hs (loc discr) (complex discr sums hd)
  have ht := val_fld_764 discr hs (transform discr) val_fld_5482 hw
  ⟨hd, integers sums points, hw, monic hs hw, core_arithmetic_eq_lem_7474 hs (transform discr) hw, ht, core_arithmetic_prop_lem_1290 hs (wittSubspaceDef_454 discr) ht⟩

end Arithmetic2.MilnorWood.MatrixLinearNs110
