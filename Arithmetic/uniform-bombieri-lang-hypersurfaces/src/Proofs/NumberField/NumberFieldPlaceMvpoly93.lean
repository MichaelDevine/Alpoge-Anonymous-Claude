import Proofs.MvPolynomial.MvpolyLaurentMatrix4
import Proofs.NumberField.NumberFieldPlaceLaurent5

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3968
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def AuxStruct209.aux_sym_262 (C : AuxStruct209 R g) {a : ℕ} (b : Fin a → R) : R⸨X⸩ := C.f a + ∑ h, b h • C.f h

def AuxStruct209.finsetDef_398 (C : AuxStruct209 R g) (S : Finset ℕ) (b : Fin (2 * g) → R) (C' : AuxStruct209 R g) : Prop :=
  (∀ h : Fin (2 * g), h.1 ∈ C.aux_sym_7455 → b h = 0) ∧ C'.AuxNs91 ∧ C'.aux_sym_7455 = S ∧
    ∃ Φ, C.AuxNs199 C' 1 Φ ∧ Φ (C.aux_sym_262 b) = single (-(2 * g : ℕ) : ℤ) 1

def AuxStruct209.AuxNs6072 (C : AuxStruct209 R g) (S : Finset ℕ) (b : Fin (2 * g) → R) (C' : AuxStruct209 R g) : Prop :=
  C.finsetDef_398 S b C' ∧ C'.AuxNs285 ∧ IsUnit C'.aux_sym_211

def AuxStruct209.aux_decl_124 (C : AuxStruct209 R g) (h : ℕ) : R := (C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ))

def AuxStruct209.ringHomDef_38 (C : AuxStruct209 R g) {ι : Type} (C' : ι → AuxStruct209 R g) : Prop := (∀ a, ∃ b, C.AuxNs6072 (C' a).aux_sym_7455 b (C' a)) ∧
  ∀ (L : Type) [Field L] (ρ : R →+* L) S b (D : AuxStruct209 L g), (C.map ρ).AuxNs6072 S b D → ∃ a, D = (C' a).map ρ

def AuxStruct209.AuxNs1743 (C : AuxStruct209 R g) {ι : Type} (δ : ι → R) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  (∃ l, ρ (δ l) ≠ 0) ↔ IsIntegrallyClosed (C.map ρ).ring

def ringHomDef_129 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : AuxStruct209 R g), 0 < g → IsUnit (small g : R) → C.AuxNs91 →
  (∀ S b C', C.finsetDef_398 S b C' → C'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 ∧
    (∀ C'', C.finsetDef_398 S b C'' → C'' = C') ∧ ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'),
      (C.map ρ).finsetDef_398 S (ρ ∘ b) (C'.map ρ)) ∧
  ∀ C' Φ, C'.AuxNs91 → C.AuxNs199 C' 1 Φ → C'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 → ∃ b, C.finsetDef_398 C'.aux_sym_7455 b C' ∧
    Φ (C.aux_sym_262 b) = single (-(2 * g : ℕ) : ℤ) 1

def mvpolyRingHomFinsetDef : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : AuxStruct209 R g) (S : Finset ℕ), 0 < g →
  IsUnit (small g : R) → C.AuxNs91 → ∃ (P : Fin (4 * g) → MvPolynomial (Fin (2 * g)) R) (m : MvPolynomial (Fin (2 * g)) R),
    ∀ (R' : Type) [CommRing R'] [Nontrivial R'] (ρ : R →+* R') (b : Fin (2 * g) → R'),
      (∃ C', (C.map ρ).AuxNs6072 S b C') ↔ IsUnit (m.eval₂ ρ b) ∧ ∀ i, (P i).eval₂ ρ b = 0

def sumDef_3 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : AuxStruct209 R g) (I : Ideal R) (b : Fin (2 * g) → R), 0 < g →
  IsUnit (small g : R) → C.AuxNs91 → C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 → I ≤ Ideal.jacobson ⊥ → (∀ h, b h ∈ I) →
  (∀ h : Fin (2 * g), h.1 ∈ C.aux_sym_7455 → b h = 0) → ∃ C', C.finsetDef_398 C.aux_sym_7455 b C' ∧ (∀ j w, C'.c j w - C.c j w ∈ I) ∧
    ∀ h < 2 * g, (2 * g : ℕ) * (C'.aux_decl_124 h - C.aux_decl_124 h) - ∑ h', b h' * C.aux_sym_71 C.top (single (2 * g + 1 : ℤ) 1 *
      C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))) ∈ I ^ 2

def AuxNs324 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C C' C'' : AuxStruct209 R g) (S : Finset ℕ) (I : Ideal R)
  (b b' : Fin (2 * g) → R), 0 < g → IsUnit (small g : R) → C.AuxNs91 → I ^ 2 = ⊥ → (∀ h, b h - b' h ∈ I) →
    C.AuxNs6072 S b C' → C.AuxNs6072 S b' C'' → b = b'

def AuxNs40 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : AuxStruct209 R g), 0 < g → IsUnit (small g : R) → C.AuxNs91 →
  C.AuxNs124 → IsUnit C.aux_sym_211 ∧ (∃ b C', C.AuxNs6072 C.aux_sym_7455 b C' ∧ C'.AuxNs124) ∧
    ∀ C' Φ, C.AuxNs285 → C'.AuxNs91 → C'.AuxNs285 → C'.aux_sym_7455 = C.aux_sym_7455 → C.AuxNs199 C' 1 Φ → C' = C ∧ Φ = AlgEquiv.refl

def laurentAlgHomDef_4 : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C : AuxStruct209 K g) (μ : Kˣ), C.AuxNs91 →
  (∀ C' Φ Ψ, 0 < g → (small g : K) ≠ 0 → C.AuxNs199 C' μ Φ → C.AuxNs199 C' μ Ψ → Φ = Ψ) ∧
  (∀ Φ, auxDef_8378 μ Φ → ∃ C' : AuxStruct209 K g, C'.AuxNs91 ∧ C'.AuxNs124 ∧ C.AuxNs199 C' μ Φ) ∧ ∀ ι : C.ring →ₐ[K] K⸨X⸩,
    (∀ f, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : K) ^ f.1.order * f.1.leadingCoeff) →
      ∃ Φ, auxDef_8378 μ Φ ∧ ∀ f, ι f = Φ f.1

def AuxNs351 : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] (g : ℕ)
  (C : AuxStruct209 O g), 0 < g → IsUnit (small g : O) → C.AuxNs91 → (C.map (residue O)).AuxNs124 → ∃ b C', C.AuxNs6072 C.aux_sym_7455 b C'

def AuxNs3282 : Prop := ∀ (R K σ τ : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
  [Finite σ] (P : τ → MvPolynomial σ R) (m : MvPolynomial σ R), (∀ b b' : σ → DualNumber K, (∀ i, (b i).fst = (b' i).fst) →
    IsUnit (MvPolynomial.aeval b m) → (∀ i, MvPolynomial.aeval b (P i) = 0 ∧ MvPolynomial.aeval b' (P i) = 0) → b = b') →
  ∃ (Z : Finset (σ → K)) (T : Finset K), (∀ b, b ∈ Z ↔ MvPolynomial.aeval b m ≠ 0 ∧ ∀ i, MvPolynomial.aeval b (P i) = 0) ∧
    ∀ R' : Subalgebra R K, (T : Set K) ⊆ R' → ∀ (L : Type) [Field L] (ρ : R' →+* L) (b : σ → L),
      m.eval₂ (ρ.comp (algebraMap R R')) b ≠ 0 → (∀ i, (P i).eval₂ (ρ.comp (algebraMap R R')) b = 0) →
        ∃ z : σ → R', (fun i => (z i : K)) ∈ Z ∧ b = ρ ∘ z

def algHomSubalgebraFinsetDef : Prop := ∀ (R K : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
  (g : ℕ) (C : AuxStruct209 R g), 0 < g → IsUnit (small g : R) → C.AuxNs91 → ∃ T : Finset K, ∀ R' : Subalgebra R K,
    (T : Set K) ⊆ R' → ∃ (r : ℕ) (C' : Fin r → AuxStruct209 R' g), (C.map (algebraMap R R')).ringHomDef_38 C'

def ringHomDef_2 : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
  (∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (ρ : O →+* O'), Function.Injective ρ ∧
      (maximalIdeal O).map ρ = maximalIdeal O' ∧ Function.Surjective ((residue O').comp ρ)) ∧
  ∀ M : ℕ, ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (ρ : O →+* O'),
    Function.Injective ρ ∧ (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ (M + 1)

def AuxNs400 : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : AuxStruct209 K g), 0 < g → C.AuxNs91 →
  (∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, AuxNs2916 j y ∧ AuxNs381 (algebraMap O K).range y) →
  (∀ h < 2 * g, ∃ a ≠ (0 : K), AuxNs381 (algebraMap O K).range (a • C.f h)) →
    ∃ D : AuxStruct209 O g, D.AuxNs91 ∧ (D.map (algebraMap O K)).ring = C.ring ∧ (D.map (residue O)).AuxNs124

def AuxNs4074 : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : AuxStruct209 K g) (C' : ι → AuxStruct209 K g) (D : AuxStruct209 O g) (μ : Kˣ) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), 0 < g →
  IsUnit (small g : O) → C.AuxNs91 → C.ringHomDef_38 C' → D.AuxNs91 → C.AuxNs199 (D.map (algebraMap O K)) μ Φ →
    ∃ (a : ι) (D' : AuxStruct209 O g) (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩), D'.AuxNs91 ∧ (C' a).AuxNs4645 μ (D'.map (algebraMap O K)) ∧
      D.AuxNs199 D' 1 Ψ ∧ (D'.map (residue O)).AuxNs124

def AuxNs3719 : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (g : ℕ) (D : AuxStruct209 O g), 0 < g → IsUnit (small g : O) →
  D.AuxNs91 → (D.map (residue O)).aux_sym_9380 → ∃ (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩) (y : ℕ → O⸨X⸩), auxDef_8378 1 Ψ ∧
    AuxNs232 g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y ∧
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), AuxNs381 (maximalIdeal O) (y j - single (-(j : ℤ)) 1)

def auxDef_10927 : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : AuxStruct209 K g) (C' : ι → AuxStruct209 K g) (μ : Kˣ), 0 < g → IsUnit (small g : O) → C.AuxNs91 →
  C.ringHomDef_38 C' → (∃ a, ∀ p ∈ finsetDef_352 g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∈ (algebraMap O K).range) →
  (∀ a, ∃ p ∈ finsetDef_352 g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∉ algebraMap O K '' maximalIdeal O) →
    ∃ (a : ι) (D : AuxStruct209 O g), D.AuxNs91 ∧ (C' a).AuxNs4645 μ (D.map (algebraMap O K)) ∧ ¬ (D.map (residue O)).aux_sym_9380

def ringHomDef_49 : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C : AuxStruct209 K g), 0 < g → C.AuxNs91 →
  (C.aux_sym_9380 → ¬ IsIntegrallyClosed C.ring) ∧ ((small g : K) ≠ 0 → C.AuxNs285 → (∀ p ∈ finsetDef_352 g, C.c p.1 p.2 = 0) → C.aux_sym_9380) ∧
  (∀ C' μ Φ, C.AuxNs199 C' μ Φ → C.aux_sym_9380 → C'.aux_sym_9380) ∧ ∀ (L : Type) [Field L] (ρ : K →+* L), C.aux_sym_9380 → (C.map ρ).aux_sym_9380

def AuxNs1551 : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (g a b : ℕ) (C : AuxStruct209 L g) (y z : C.ring)
  (F : MvPolynomial (Fin 2) L), C.AuxNs91 → 0 < a → 0 < b → a.Coprime b → AuxNs2916 a y.1 → AuxNs2916 b z.1 →
  auxDef_10224 a b y.1 z.1 F → (F.coeff 0 = 0 ↔ ∃ χ : C.ring →ₐ[L] L, χ y = 0 ∧ χ z = 0) ∧ ∀ χ : C.ring →ₐ[L] L,
    (MvPolynomial.eval ![χ y, χ z] (MvPolynomial.pderiv 1 F) ≠ 0 ↔
      (∀ χ' : C.ring →ₐ[L] L, χ' y = χ y → χ' z = χ z → χ' = χ) ∧
        RingHom.ker χ ≤ Ideal.span {y - algebraMap L _ (χ y)} ⊔ RingHom.ker χ ^ 2)

def AuxNs433 : Prop := ∀ g : ℕ, (∀ (L : Type) [Field L] [IsAlgClosed L] (C : AuxStruct209 L g), C.AuxNs91 →
    ((IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
      RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2) ∧ (∀ χ : C.ring →ₐ[L] L, ¬ RingHom.ker χ ≤ RingHom.ker χ ^ 2) ∧
    ∀ (a : ℕ) (y : C.ring), y ≠ 0 → y.1.order = -a → {χ : C.ring →ₐ[L] L | χ y = 0}.encard ≤ a)) ∧
  ∀ (R : Type) [CommRing R] (C : AuxStruct209 R g), C.AuxNs91 → Algebra.Smooth R C.ring →
    ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), IsIntegrallyClosed (C.map ρ).ring

def auxDef_12485 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (g : ℕ) (C : AuxStruct209 R g), 0 < g → IsUnit (small g : R) →
  C.AuxNs91 → ∃ (r : ℕ) (δ : Fin r → R), C.AuxNs1743 δ

def numberFieldPlaceLaurentDef_13 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  IsPointedCurve2 g A → ∃ (C : AuxStruct209 F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), C.AuxNs91 ∧ C.AuxNs124 ∧ C.AuxNs285 ∧ C.AuxNs1743 (fun _ : Unit => 1) ∧
    auxDef_8378 1 Φ ∧ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring ∧ ∀ w : NumberField.FinitePlace F, AuxNs919 g A w.1 →
      ∃ (O : Subring F) (D : AuxStruct209 O g) (μ : Fˣ) (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.AuxNs91 ∧
        D.AuxNs1743 (fun _ : Unit => 1) ∧ C.AuxNs199 (D.map O.subtype) μ Ψ

def laurentAlgHomSubalgebraDef_4 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (C : AuxStruct209 F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (D : AuxStruct209 E g) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ), C.AuxNs91 →
  auxDef_8378 1 Φ → A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring → D.AuxNs91 → (C.map (algebraMap F E)).AuxNs199 D 1 Ψ → μ ≠ 0 →
  (∀ j ∈ Set.Icc (2 * g) (4 * g), ∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) → ∃ ι : A →ₐ[F] E⸨X⸩, AuxNs2932 g v ι μ

end aux_sym_5167.aux_sym_7962.AuxNs3968
