import Proofs.PolynomialRings.GenusConvexMeasureNs78
import Proofs.WittSubspace.MilnorWoodPointedCurve

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.Genus
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def CoreArithmeticNs2430.polynomial_rings_eq_lem_74 (C : CoreArithmeticNs2430 R g) {a : ℕ} (b : Fin a → R) : R⸨X⸩ := C.f a + ∑ h, b h • C.f h

def CoreArithmeticNs2430.IsWittSubspaceExistsPred278 (C : CoreArithmeticNs2430 R g) (S : Finset ℕ) (b : Fin (2 * g) → R) (C' : CoreArithmeticNs2430 R g) : Prop :=
  (∀ h : Fin (2 * g), h.1 ∈ C.card_le_of_prime_lem_16 → b h = 0) ∧ C'.CoreArithmeticModelNs ∧ C'.card_le_of_prime_lem_16 = S ∧
    ∃ Φ, C.MatrixLinearNs62 C' 1 Φ ∧ Φ (C.polynomial_rings_eq_lem_74 b) = single (-(2 * g : ℕ) : ℤ) 1

def CoreArithmeticNs2430.CoreArithmeticNs3540 (C : CoreArithmeticNs2430 R g) (S : Finset ℕ) (b : Fin (2 * g) → R) (C' : CoreArithmeticNs2430 R g) : Prop :=
  C.IsWittSubspaceExistsPred278 S b C' ∧ C'.PolynomialRingsNs74 ∧ IsUnit C'.matrix_linear_eq_lem_128

def CoreArithmeticNs2430.coeff_tot_deg_le_of_abs_lem (C : CoreArithmeticNs2430 R g) (h : ℕ) : R := (C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ))

def CoreArithmeticNs2430.IsPolynomialRingsExistsPred114 (C : CoreArithmeticNs2430 R g) {ι : Type} (C' : ι → CoreArithmeticNs2430 R g) : Prop := (∀ a, ∃ b, C.CoreArithmeticNs3540 (C' a).card_le_of_prime_lem_16 b (C' a)) ∧
  ∀ (L : Type) [Field L] (ρ : R →+* L) S b (D : CoreArithmeticNs2430 L g), (C.map ρ).CoreArithmeticNs3540 S b D → ∃ a, D = (C' a).map ρ

def CoreArithmeticNs2430.CoreArithmeticNs946 (C : CoreArithmeticNs2430 R g) {ι : Type} (δ : ι → R) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  (∃ l, ρ (δ l) ≠ 0) ↔ IsIntegrallyClosed (C.map ρ).ring

def WittSubspaceStruct264 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : CoreArithmeticNs2430 R g), 0 < g → IsUnit (small g : R) → C.CoreArithmeticModelNs →
  (∀ S b C', C.IsWittSubspaceExistsPred278 S b C' → C'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 ∧
    (∀ C'', C.IsWittSubspaceExistsPred278 S b C'' → C'' = C') ∧ ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'),
      (C.map ρ).IsWittSubspaceExistsPred278 S (ρ ∘ b) (C'.map ρ)) ∧
  ∀ C' Φ, C'.CoreArithmeticModelNs → C.MatrixLinearNs62 C' 1 Φ → C'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 → ∃ b, C.IsWittSubspaceExistsPred278 C'.card_le_of_prime_lem_16 b C' ∧
    Φ (C.polynomial_rings_eq_lem_74 b) = single (-(2 * g : ℕ) : ℤ) 1

def MvpolyPolyStruct112 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : CoreArithmeticNs2430 R g) (S : Finset ℕ), 0 < g →
  IsUnit (small g : R) → C.CoreArithmeticModelNs → ∃ (P : Fin (4 * g) → MvPolynomial (Fin (2 * g)) R) (m : MvPolynomial (Fin (2 * g)) R),
    ∀ (R' : Type) [CommRing R'] [Nontrivial R'] (ρ : R →+* R') (b : Fin (2 * g) → R'),
      (∃ C', (C.map ρ).CoreArithmeticNs3540 S b C') ↔ IsUnit (m.eval₂ ρ b) ∧ ∀ i, (P i).eval₂ ρ b = 0

def FinrankSumStruct : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : CoreArithmeticNs2430 R g) (I : Ideal R) (b : Fin (2 * g) → R), 0 < g →
  IsUnit (small g : R) → C.CoreArithmeticModelNs → C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 → I ≤ Ideal.jacobson ⊥ → (∀ h, b h ∈ I) →
  (∀ h : Fin (2 * g), h.1 ∈ C.card_le_of_prime_lem_16 → b h = 0) → ∃ C', C.IsWittSubspaceExistsPred278 C.card_le_of_prime_lem_16 b C' ∧ (∀ j w, C'.c j w - C.c j w ∈ I) ∧
    ∀ h < 2 * g, (2 * g : ℕ) * (C'.coeff_tot_deg_le_of_abs_lem h - C.coeff_tot_deg_le_of_abs_lem h) - ∑ h', b h' * C.derivDef_2 C.top (single (2 * g + 1 : ℤ) 1 *
      C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))) ∈ I ^ 2

def ArtinGaloisNs68 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C C' C'' : CoreArithmeticNs2430 R g) (S : Finset ℕ) (I : Ideal R)
  (b b' : Fin (2 * g) → R), 0 < g → IsUnit (small g : R) → C.CoreArithmeticModelNs → I ^ 2 = ⊥ → (∀ h, b h - b' h ∈ I) →
    C.CoreArithmeticNs3540 S b C' → C.CoreArithmeticNs3540 S b' C'' → b = b'

def DyadicSignedPlaquetteExpansion : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : CoreArithmeticNs2430 R g), 0 < g → IsUnit (small g : R) → C.CoreArithmeticModelNs →
  C.PolynomialRingsNs34 → IsUnit C.matrix_linear_eq_lem_128 ∧ (∃ b C', C.CoreArithmeticNs3540 C.card_le_of_prime_lem_16 b C' ∧ C'.PolynomialRingsNs34) ∧
    ∀ C' Φ, C.PolynomialRingsNs74 → C'.CoreArithmeticModelNs → C'.PolynomialRingsNs74 → C'.card_le_of_prime_lem_16 = C.card_le_of_prime_lem_16 → C.MatrixLinearNs62 C' 1 Φ → C' = C ∧ Φ = AlgEquiv.refl

def WittSubspaceStruct18 : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C : CoreArithmeticNs2430 K g) (μ : Kˣ), C.CoreArithmeticModelNs →
  (∀ C' Φ Ψ, 0 < g → (small g : K) ≠ 0 → C.MatrixLinearNs62 C' μ Φ → C.MatrixLinearNs62 C' μ Ψ → Φ = Ψ) ∧
  (∀ Φ, IsCoeffEqZeroPred6 μ Φ → ∃ C' : CoreArithmeticNs2430 K g, C'.CoreArithmeticModelNs ∧ C'.PolynomialRingsNs34 ∧ C.MatrixLinearNs62 C' μ Φ) ∧ ∀ ι : C.ring →ₐ[K] K⸨X⸩,
    (∀ f, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : K) ^ f.1.order * f.1.leadingCoeff) →
      ∃ Φ, IsCoeffEqZeroPred6 μ Φ ∧ ∀ f, ι f = Φ f.1

def WittSubspaceDegreeNs : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] (g : ℕ)
  (C : CoreArithmeticNs2430 O g), 0 < g → IsUnit (small g : O) → C.CoreArithmeticModelNs → (C.map (residue O)).PolynomialRingsNs34 → ∃ b C', C.CoreArithmeticNs3540 C.card_le_of_prime_lem_16 b C'

def AbelianHeightsNs284 : Prop := ∀ (R K σ τ : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
  [Finite σ] (P : τ → MvPolynomial σ R) (m : MvPolynomial σ R), (∀ b b' : σ → DualNumber K, (∀ i, (b i).fst = (b' i).fst) →
    IsUnit (MvPolynomial.aeval b m) → (∀ i, MvPolynomial.aeval b (P i) = 0 ∧ MvPolynomial.aeval b' (P i) = 0) → b = b') →
  ∃ (Z : Finset (σ → K)) (T : Finset K), (∀ b, b ∈ Z ↔ MvPolynomial.aeval b m ≠ 0 ∧ ∀ i, MvPolynomial.aeval b (P i) = 0) ∧
    ∀ R' : Subalgebra R K, (T : Set K) ⊆ R' → ∀ (L : Type) [Field L] (ρ : R' →+* L) (b : σ → L),
      m.eval₂ (ρ.comp (algebraMap R R')) b ≠ 0 → (∀ i, (P i).eval₂ (ρ.comp (algebraMap R R')) b = 0) →
        ∃ z : σ → R', (fun i => (z i : K)) ∈ Z ∧ b = ρ ∘ z

def WittSubspaceStruct332 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
  (g : ℕ) (C : CoreArithmeticNs2430 R g), 0 < g → IsUnit (small g : R) → C.CoreArithmeticModelNs → ∃ T : Finset K, ∀ R' : Subalgebra R K,
    (T : Set K) ⊆ R' → ∃ (r : ℕ) (C' : Fin r → CoreArithmeticNs2430 R' g), (C.map (algebraMap R R')).IsPolynomialRingsExistsPred114 C'

def IdealInjSurjStruct : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
  (∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (ρ : O →+* O'), Function.Injective ρ ∧
      (maximalIdeal O).map ρ = maximalIdeal O' ∧ Function.Surjective ((residue O').comp ρ)) ∧
  ∀ M : ℕ, ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (ρ : O →+* O'),
    Function.Injective ρ ∧ (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ (M + 1)

def ArtinGaloisNs80 : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : CoreArithmeticNs2430 K g), 0 < g → C.CoreArithmeticModelNs →
  (∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, CoreArithmeticEchelonNs2 j y ∧ ConvexMeasureNs78 (algebraMap O K).range y) →
  (∀ h < 2 * g, ∃ a ≠ (0 : K), ConvexMeasureNs78 (algebraMap O K).range (a • C.f h)) →
    ∃ D : CoreArithmeticNs2430 O g, D.CoreArithmeticModelNs ∧ (D.map (algebraMap O K)).ring = C.ring ∧ (D.map (residue O)).PolynomialRingsNs34

def CoreArithmeticNs2390 : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : CoreArithmeticNs2430 K g) (C' : ι → CoreArithmeticNs2430 K g) (D : CoreArithmeticNs2430 O g) (μ : Kˣ) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), 0 < g →
  IsUnit (small g : O) → C.CoreArithmeticModelNs → C.IsPolynomialRingsExistsPred114 C' → D.CoreArithmeticModelNs → C.MatrixLinearNs62 (D.map (algebraMap O K)) μ Φ →
    ∃ (a : ι) (D' : CoreArithmeticNs2430 O g) (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩), D'.CoreArithmeticModelNs ∧ (C' a).CoreArithmeticNs2712 μ (D'.map (algebraMap O K)) ∧
      D.MatrixLinearNs62 D' 1 Ψ ∧ (D'.map (residue O)).PolynomialRingsNs34

def MatrixLinearNs1498 : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (g : ℕ) (D : CoreArithmeticNs2430 O g), 0 < g → IsUnit (small g : O) →
  D.CoreArithmeticModelNs → (D.map (residue O)).ArtinGaloisNs2700 → ∃ (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩) (y : ℕ → O⸨X⸩), IsCoeffEqZeroPred6 1 Ψ ∧
    CoreArithmeticNs114 g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y ∧
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ConvexMeasureNs78 (maximalIdeal O) (y j - single (-(j : ℤ)) 1)

def IsSubmoduleExistsPred90 : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : CoreArithmeticNs2430 K g) (C' : ι → CoreArithmeticNs2430 K g) (μ : Kˣ), 0 < g → IsUnit (small g : O) → C.CoreArithmeticModelNs →
  C.IsPolynomialRingsExistsPred114 C' → (∃ a, ∀ p ∈ matrixLinearDef_1268 g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∈ (algebraMap O K).range) →
  (∀ a, ∃ p ∈ matrixLinearDef_1268 g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∉ algebraMap O K '' maximalIdeal O) →
    ∃ (a : ι) (D : CoreArithmeticNs2430 O g), D.CoreArithmeticModelNs ∧ (C' a).CoreArithmeticNs2712 μ (D.map (algebraMap O K)) ∧ ¬ (D.map (residue O)).ArtinGaloisNs2700

def WittSubspaceStruct108 : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C : CoreArithmeticNs2430 K g), 0 < g → C.CoreArithmeticModelNs →
  (C.ArtinGaloisNs2700 → ¬ IsIntegrallyClosed C.ring) ∧ ((small g : K) ≠ 0 → C.PolynomialRingsNs74 → (∀ p ∈ matrixLinearDef_1268 g, C.c p.1 p.2 = 0) → C.ArtinGaloisNs2700) ∧
  (∀ C' μ Φ, C.MatrixLinearNs62 C' μ Φ → C.ArtinGaloisNs2700 → C'.ArtinGaloisNs2700) ∧ ∀ (L : Type) [Field L] (ρ : K →+* L), C.ArtinGaloisNs2700 → (C.map ρ).ArtinGaloisNs2700

def MatrixLinearNs602 : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (g a b : ℕ) (C : CoreArithmeticNs2430 L g) (y z : C.ring)
  (F : MvPolynomial (Fin 2) L), C.CoreArithmeticModelNs → 0 < a → 0 < b → a.Coprime b → CoreArithmeticEchelonNs2 a y.1 → CoreArithmeticEchelonNs2 b z.1 →
  IsMvpolyPolySuppEqZeroPred a b y.1 z.1 F → (F.coeff 0 = 0 ↔ ∃ χ : C.ring →ₐ[L] L, χ y = 0 ∧ χ z = 0) ∧ ∀ χ : C.ring →ₐ[L] L,
    (MvPolynomial.eval ![χ y, χ z] (MvPolynomial.pderiv 1 F) ≠ 0 ↔
      (∀ χ' : C.ring →ₐ[L] L, χ' y = χ y → χ' z = χ z → χ' = χ) ∧
        RingHom.ker χ ≤ Ideal.span {y - algebraMap L _ (χ y)} ⊔ RingHom.ker χ ^ 2)

def MatrixLinearNs132 : Prop := ∀ g : ℕ, (∀ (L : Type) [Field L] [IsAlgClosed L] (C : CoreArithmeticNs2430 L g), C.CoreArithmeticModelNs →
    ((IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
      RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2) ∧ (∀ χ : C.ring →ₐ[L] L, ¬ RingHom.ker χ ≤ RingHom.ker χ ^ 2) ∧
    ∀ (a : ℕ) (y : C.ring), y ≠ 0 → y.1.order = -a → {χ : C.ring →ₐ[L] L | χ y = 0}.encard ≤ a)) ∧
  ∀ (R : Type) [CommRing R] (C : CoreArithmeticNs2430 R g), C.CoreArithmeticModelNs → Algebra.Smooth R C.ring →
    ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), IsIntegrallyClosed (C.map ρ).ring

def WittSubspaceStruct294 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (g : ℕ) (C : CoreArithmeticNs2430 R g), 0 < g → IsUnit (small g : R) →
  C.CoreArithmeticModelNs → ∃ (r : ℕ) (δ : Fin r → R), C.CoreArithmeticNs946 δ

def FinPlaceStruct14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  IsPointedCurve g A → ∃ (C : CoreArithmeticNs2430 F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), C.CoreArithmeticModelNs ∧ C.PolynomialRingsNs34 ∧ C.PolynomialRingsNs74 ∧ C.CoreArithmeticNs946 (fun _ : Unit => 1) ∧
    IsCoeffEqZeroPred6 1 Φ ∧ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring ∧ ∀ w : NumberField.FinitePlace F, GoodReduction g A w.1 →
      ∃ (O : Subring F) (D : CoreArithmeticNs2430 O g) (μ : Fˣ) (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.CoreArithmeticModelNs ∧
        D.CoreArithmeticNs946 (fun _ : Unit => 1) ∧ C.MatrixLinearNs62 (D.map O.subtype) μ Ψ

def WittSubspaceStruct316 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (C : CoreArithmeticNs2430 F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (D : CoreArithmeticNs2430 E g) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ), C.CoreArithmeticModelNs →
  IsCoeffEqZeroPred6 1 Φ → A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring → D.CoreArithmeticModelNs → (C.map (algebraMap F E)).MatrixLinearNs62 D 1 Ψ → μ ≠ 0 →
  (∀ j ∈ Set.Icc (2 * g) (4 * g), ∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) → ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v ι μ

end Arithmetic2.MilnorWood.Genus
