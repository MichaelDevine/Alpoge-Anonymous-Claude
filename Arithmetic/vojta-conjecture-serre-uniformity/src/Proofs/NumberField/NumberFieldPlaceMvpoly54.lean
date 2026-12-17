import Proofs.NumberField.NumberFieldPlaceMvpoly52

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F

def numberFieldPlaceFinrankDef_74 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (finrank ℚ F : ℝ) * aux_sym_4157.ht ((x : F) / y) + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) =
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (x : F)) (w (y : F)))

def numberFieldPlaceFinrankDef_33 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ μ : 𝓞 F, μ ≠ 0 ∧ a₁ * b = μ * a ∧
    (∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤ aux_sym_4157.ht ((a : F) / b) + aux_sym_7133 F) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, μ}) : ℝ) ≤ finrank ℚ F * aux_sym_7133 F

def numberFieldPlaceFinrankDef_81 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (∀ w : InfinitePlace F, Real.log (max (w (x : F)) (w (y : F))) ≤ aux_sym_4157.ht ((x : F) / y) + aux_sym_7133 F) →
  ∀ w : InfinitePlace F, aux_sym_4157.ht ((x : F) / y) - finrank ℚ F * aux_sym_7133 F ≤ Real.log (max (w (x : F)) (w (y : F)))

def AuxNs5858 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)),
  G ≠ 0 → G.IsHomogeneous q → ∀ (x y : 𝓞 F) (H : ℝ), (∀ w : InfinitePlace F, H ≤ Real.log (max (w (x : F)) (w (y : F)))) →
    ∃ j : ℕ, j ≤ finrank ℚ F + q ∧ auxDef_426 G (-(j : 𝓞 F)) 1 ≠ 0 ∧
      ∀ w : InfinitePlace F, H - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w ((x : F) + j * y))

def AuxNs4181 : Prop := ∀ (R : Type) [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R),
  (∀ q, G.IsHomogeneous q → (aux_sym_4519 j G).IsHomogeneous q) ∧
  (∀ x y : R, auxDef_426 (aux_sym_4519 j G) (x + j * y) y = auxDef_426 G x y) ∧
  auxDef_426 (aux_sym_4519 j G) 0 1 = auxDef_426 G (-j) 1 ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S), map f (aux_sym_4519 j G) = aux_sym_4519 (f j) (map f G)) ∧
  aux_sym_4519 (-j) (aux_sym_4519 j G) = G

def mvpolyDef_58 : Prop := ∀ (K : Type) [Field K] (j : K) (G : MvPolynomial (Fin 2) K),
  Squarefree G → Squarefree (aux_sym_4519 j G)

def numberFieldMvpolyLogDef_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (j : ℕ), G.IsHomogeneous q → 0 ≤ B → (∀ i, aux_sym_2211 (G.coeff i) ≤ B) →
    ∀ i, aux_sym_2211 ((aux_sym_4519 (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (j + 1)) + Real.log (q + 1)

def AuxNs4395 : Prop := ∀ (R : Type) [CommRing R] (q : ℕ) (G : MvPolynomial (Fin 2) R), G.IsHomogeneous q →
  (∀ i, (mvpolyPolyAevalDef_5 G).coeff i =
    if i ≤ q then G.coeff (Finsupp.single 0 (q - i) + Finsupp.single 1 i) else 0) ∧
  ∀ (S : Type) [CommRing S] (f : R →+* S), mvpolyPolyAevalDef_5 (map f G) = (mvpolyPolyAevalDef_5 G).map f

def mvpolyPolyDef_28 : Prop := ∀ (K : Type) [Field K] [CharZero K] (q : ℕ) (G : MvPolynomial (Fin 2) K),
  G.IsHomogeneous q → Squarefree G → auxDef_426 G 0 1 ≠ 0 →
    (mvpolyPolyAevalDef_5 G).natDegree = q ∧ (mvpolyPolyAevalDef_5 G).Separable

def numberFieldPolyAlgHomDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (f : Polynomial (𝓞 F)) (B' : ℝ),
  1 ≤ q → f.natDegree = q → (f.map (algebraMap (𝓞 F) F)).Separable → 0 ≤ B' → (∀ i, aux_sym_2211 (f.coeff i) ≤ B') →
    ∃ (h_step_54303 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_step_54303 ≠ 0 ∧ u * f + w * Polynomial.derivative f = Polynomial.C h_step_54303 ∧
      aux_sym_2211 h_step_54303 ≤ 8 * q ^ 2 * (B' + 1)

def numberFieldFinrankLogDef_116 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * aux_sym_7133 F ∧
    aux_sym_2211 (y * ζ ^ r) ≤ aux_sym_4393 y / finrank ℚ F + r * aux_sym_7133 F ∧
    aux_sym_2211 α ≤ (aux_sym_2211 y - aux_sym_4393 y / finrank ℚ F) / r + finrank ℚ F * aux_sym_7133 F

def AuxNs1212 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (x y : 𝓞 F), y ≠ 0 → auxDef_426 G x y ≠ 0 →
    numberFieldIdealLogDef_5 (Ideal.span {auxDef_426 G x y}) ≤
      finrank ℚ F * mvpolyFinrankIdealDef_2 q G x y + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ)

def AuxNs4851 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (a b a₁ μ : 𝓞 F), G.IsHomogeneous q → b ≠ 0 → μ ≠ 0 → a₁ * b = μ * a →
    mvpolyFinrankIdealDef_2 q G a₁ μ = mvpolyFinrankIdealDef_2 q G a b

def numberFieldMvpolyDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (j : ℕ) (x y : 𝓞 F), mvpolyFinrankIdealDef_2 q (aux_sym_4519 (j : 𝓞 F) G) (x + j * y) y = mvpolyFinrankIdealDef_2 q G x y

def AuxNs1152 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (x y : 𝓞 F), G.IsHomogeneous q → 0 ≤ B → (∀ i, aux_sym_2211 (G.coeff i) ≤ B) →
    aux_sym_2211 (auxDef_426 G x y) ≤ B + Real.log (q + 1) + q * max (aux_sym_2211 x) (aux_sym_2211 y)

def AuxNs1791 : Prop := numberFieldPlaceFinrankDef_88 → numberFieldPlaceFinrankDef_74
def auxDef_2650 : Prop := numberFieldPlaceIdealDef_2 → numberFieldPlaceFinrankDef_74 → numberFieldPlaceFinrankDef_33
def AuxNs1391 : Prop := numberFieldPlaceFinrankDef_74 → numberFieldPlaceFinrankDef_81
def AuxNs5364 : Prop := AuxNs4181 → mvpolyDef_58
def AuxNs2082 : Prop := numberFieldPlaceIdealDef_2 → auxDef_4380 → numberFieldFinrankLogDef_116
def AuxNs3177 : Prop := AuxNs4181 → numberFieldMvpolyDef_2

end aux_sym_5167.AuxNs477
