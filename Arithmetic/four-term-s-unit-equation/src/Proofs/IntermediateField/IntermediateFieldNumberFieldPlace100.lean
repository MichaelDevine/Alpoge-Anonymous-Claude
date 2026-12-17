import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation40
import Proofs.Valuation.ValuationDerivationAlgHom4

noncomputable section
namespace aux_sym_5167.aux_sym_6426.Field
open Classical MvPolynomial aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426.AuxNs3439 IntermediateField NumberField Height Module
open IsDedekindDomain AuxNs1900

section AuxStruct276
def numberFieldPlaceFinrankDef_30 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
    (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ aux_sym_388 (e g) H ∧ aeval x H = 0) ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := logHeight₁ x / finrank ℚ F
def aux_decl_297 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)
def polyCoeffDef_18 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F,
      Polynomial.aeval x (f.map (Int.castRingHom ℚ)) ≠ 0 →
      (((f.map (Int.castRingHom ℚ)).natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * ht x ≤
        (aux_decl_297 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
          v.valuation F (Polynomial.aeval x (f.map (Int.castRingHom ℚ))) < 1) / finrank ℚ F +
        (A f.natDegree H d n : ℝ) * (1 + Real.log |(discr F : ℝ)|)
def numberFieldRingHomDef_12 : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (x : F),
  ht (i x) = ht x
def auxDef_5149 (G : ℕ → ℕ) : Prop := ∀ (m : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E],
  finrank ℚ F * finrank ℚ E ≤ m → ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : F →+* M) (_ : E →+* M),
    numberFieldFinrankDef_93 m (G m * (1 + Real.log |(discr F : ℝ)| + Real.log |(discr E : ℝ)|)) M
end AuxStruct276

def numberFieldExpDef_8 {F : Type} [Field F] [NumberField F] (s : Fin 4 → F) : ℝ := aux_decl_297 fun v : HeightOneSpectrum (𝓞 F) =>
  ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
    WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)
def bound (k n d : ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  5 * k + d * (2 * aux_decl_113 n * ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * aux_sym_8643 G n + 1)).sup fun p =>
    A p.1 (aux_sym_1700 n) p.2 (2 * aux_decl_113 n)) * (1 + G' (d * aux_sym_8643 G n) * (1 + aux_sym_8643 G n)) + (aux_sym_8643 G n + aux_sym_4206 n) ^ 7)
def AuxNs239 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), auxDef_210 s →
    (auxDef_8992 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨ logHeight s ≤ (2 * aux_decl_113 ((e 3 + 3) ^ 3) : ℕ) * numberFieldExpDef_8 s +
      bound (C 3 (finrank ℚ F)) ((e 3 + 3) ^ 3) (finrank ℚ F) G G' A * (1 + Real.log |(discr F : ℝ)|)

section
variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {k : Type} [Field k]
structure Frame (s : Fin 4 → k) (b x y : k) : Prop where
  size : aux_sym_388 n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  aux_sym_4779 : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (aux_sym_378 c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  aux_sym_1139 : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = aux_sym_378 c z x y
  point : auxDef_210 s ∧ (∀ i, s i = b * aux_sym_378 c 1 x y i) ∧ aeval ![x, y] Ψ = 0
def aux_sym_270 : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ ∀ i, |f.coeff i| ≤ aux_sym_1700 n
variable (Φ : MvPolynomial (Fin 2) k) (Q : k → Prop)
def AuxNs295 : Prop := ∀ x y : k, eval ![x, y] Φ = 0 → (eval ![x, y] (pderiv 1 Φ) = 0 ∨ ∃ i, aux_sym_378 c 1 x y i = 0) →
  Polynomial.aeval x f = 0
structure AuxNs445 (L : Type) [Field L] [Algebra k L] (x y : L) : Prop where
  aux_sym_4779 : Irreducible Φ ∧ Φ.totalDegree ≤ n
  inf : ∀ t : Polynomial k, t = aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) →
    t.natDegree = Φ.totalDegree ∧ t.Separable ∧ ∀ i, IsCoprime t (aux_sym_378 c 0 1 Polynomial.X i)
  aux_sym_1139 : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = aux_sym_378 c z x y
  cover : aux_sym_270 n f ∧ AuxNs295 c f Φ
  field : AuxNs699 k L ∧ Transcendental k x ∧ k⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Φ = 0 ∧ auxDef_210 (aux_sym_378 c 1 x y)
def AuxNs1384 {L : Type} [Field L] [Algebra k L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ))
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ aux_sym_9762 k v ∧ (∃ t, aux_sym_9748 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, (cl v).2 = 0 ∨ aux_sym_9748 (v (aux_sym_378 c 1 x y (cl v).1)) = (cl v).2) ∧
  ∑ v ∈ T, 84 / aux_sym_199 (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree
def auxDef_1902 (P : MvPolynomial (Fin 2) k) : Prop := AuxNs149 n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, AuxNs149 n k Q (Polynomial.aeval (X 0) (r j))) ∧
    Φ ∣ P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def AuxNs306 : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => Φ ∣ P
  (∀ P ∈ [π, g, h], auxDef_1902 n f Φ Q P) ∧ (∀ i a j, auxDef_1902 n f Φ Q (E i a j)) ∧ AuxNs149 n k Q A ∧ AuxNs149 n k Q U ∧
  A.totalDegree + 2 * aux_decl_113 n < aux_decl_113 n * f.natDegree ∧ r.Monic ∧ AuxNs149 n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * aux_sym_378 c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (aux_sym_378 c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ aux_decl_113 n * E i a 6) * φ ^ (aux_decl_113 n / aux_sym_199 a) - π ^ (aux_decl_113 n / aux_sym_199 a) * E i a 5)
def mvpolyProdDef_3 (P : MvPolynomial (Fin 2) k → Prop) : Prop := ∃ r ≤ n, ∃ Φ : Fin r → MvPolynomial (Fin 2) k,
  ∏ j, Φ j = map (Int.castRingHom k) Ψ ∧ ∀ j, P (Φ j)
end

def AuxNs3507 (P : ∀ {F : Type} [Field F] [NumberField F], ℕ → MvPolynomial (Fin 2) ℤ → (Fin 4 → Fin 3 → ℤ) →
    (Fin 4 → F) → F → F → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] n Ψ c (s : Fin 4 → F) b x y, Frame n Ψ c s b x y → P n Ψ c s x y

def aux_sym_10349 : Prop := ∀ e C, numberFieldPlaceFinrankDef_30 e C → ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), auxDef_210 s →
  (∃ H : MvPolynomial (Fin 2) ℤ, H ≠ 0 ∧ aux_sym_388 (e 3) H ∧ aeval ![s 1 / s 0, s 2 / s 0] H = 0) ∨
    logHeight s ≤ 5 * numberFieldExpDef_8 s + 5 * C 3 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) + finrank ℚ F * 20
def AuxNs972 : Prop := ∀ (F : Type) [Field F] [NumberField F] m (H : MvPolynomial (Fin 2) ℤ) (s : Fin 4 → F), H ≠ 0 →
  aux_sym_388 m H → aeval ![s 1 / s 0, s 2 / s 0] H = 0 → auxDef_210 s → ∃ Ψ c b x y, Frame ((m + 3) ^ 3) Ψ c s b x y
def AuxNs364 : Prop := AuxNs3507 fun n Ψ c _ _ _ => ∃ f, aux_sym_270 n f ∧ AuxNs295 c f (map (Int.castRingHom ℂ) Ψ)
def AuxStruct11 : Prop := AuxNs3507 fun n Ψ c _ _ _ => ∀ f, aux_sym_270 n f → AuxNs295 c f (map (Int.castRingHom ℂ) Ψ) →
  mvpolyProdDef_3 n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x y : L), AuxNs445 n c f Φ L x y
def AuxNs20 : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  AuxNs445 n c f Φ L x y → AuxNs1384 c f Φ x y ∨ auxDef_8992 fun i => algebraMap L (AlgebraicClosure L) (aux_sym_378 c 1 x y i)
def AuxNs5669 : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  AuxNs445 n c f Φ L x y → AuxNs1384 c f Φ x y → AuxNs306 n c f Φ fun _ => True
def AuxNs5216 : Prop := AuxNs3507 fun {F} _ _ _ Ψ c s _ _ => ∀ (L : Type) [Field L] [CharZero L] (x y : L),
  Transcendental ℚ x → aeval ![x, y] Ψ = 0 → auxDef_8992 (aux_sym_378 c 1 x y) → auxDef_8992 fun i => algebraMap F (AlgebraicClosure F) (s i)
def auxDef_134 : Prop := AuxNs3507 fun n Ψ c _ _ _ => ∀ G f, AuxNs5824 G → aux_sym_270 n f →
  (mvpolyProdDef_3 n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => AuxNs306 n c f Φ fun _ => True) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E), numberFieldFinrankDef_93 (aux_sym_8643 G n) (aux_sym_8643 G n) E ∧
    mvpolyProdDef_3 n Ψ fun Φ : MvPolynomial (Fin 2) E => AuxNs306 n c f Φ fun q => logHeight₁ q ≤ aux_sym_8643 G n
def AuxNs339 : Prop := ∀ n c f (E M : Type) [Field E] [Field M] (i : E →+* M) Φ (Q : E → Prop) (Q' : M → Prop),
  (∀ q, Q q → Q' (i q)) → AuxNs306 n c f Φ Q → AuxNs306 n c f (map i Φ) Q'
def numberFieldFinrankRingHomDef_38 : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (s : Fin 4 → F),
  (∀ k, s k ≠ 0) → numberFieldExpDef_8 (i ∘ s) / finrank ℚ M ≤ numberFieldExpDef_8 s / finrank ℚ F
def AuxNs5498 : Prop := AuxNs3507 fun {F} _ _ n _ c s x y => ∀ (J : ℕ) f Φ, aux_sym_270 n f → eval ![x, y] Φ = 0 →
  (AuxNs306 n c f Φ fun q => ht q ≤ J) → Polynomial.aeval x f ≠ 0 → ht x ≤ (J + aux_sym_4206 n) ^ 3 ∨
    aux_decl_113 n * (aux_decl_297 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
        v.valuation F (Polynomial.aeval x f) < 1) / finrank ℚ F + (aux_decl_113 n + 1) * ht x ≤
      aux_decl_113 n * numberFieldExpDef_8 s / finrank ℚ F + (J + aux_sym_4206 n) ^ 6 + aux_decl_113 n * f.natDegree * ht x
def AuxNs303 : Prop := AuxNs3507 fun {F} _ _ n _ _ s x _ => logHeight s ≤ logHeight₁ x + finrank ℚ F * (3 * n + 2) ∧
  ∀ f, aux_sym_270 n f → Polynomial.aeval x f = 0 → ht x ≤ aux_sym_4206 n

def auxDef_9069 : Prop := auxDef_3405 → auxDef_860 → AuxNs1603.algHomComplexSumDef → AuxNs20
def auxDef_12817 : Prop := ∀ e C G G' A, numberFieldPlaceFinrankDef_30 e C → polyCoeffDef_18 A → AuxNs5824 G → auxDef_5149 G' → numberFieldRingHomDef_12 → aux_sym_10349 → AuxNs972 →
  AuxNs364 → AuxStruct11 → AuxNs20 → AuxNs5669 → AuxNs5216 → auxDef_134 → AuxNs339 → numberFieldFinrankRingHomDef_38 → AuxNs5498 → AuxNs303 → AuxNs239 e C G G' A

end aux_sym_5167.aux_sym_6426.Field
