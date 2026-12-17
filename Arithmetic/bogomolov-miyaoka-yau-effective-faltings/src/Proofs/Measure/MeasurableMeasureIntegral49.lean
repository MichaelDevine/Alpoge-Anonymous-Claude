import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace68
import Proofs.NumberField.NumberFieldPlaceLaurent4

noncomputable section
open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
namespace aux_sym_5167.aux_sym_7962.AuxNs1254
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

section
variable {k K Λ : Type} [Field k] [Field K] [Algebra k K] [CommRing Λ]

def AuxNs168 (g : ℕ) (G : k[X]) : Prop := (2 : k) ≠ 0 ∧ G.Separable ∧ G.natDegree = 2 * g + 2 ∧ IsSquare G.leadingCoeff

def aux_decl_507 (g : ℕ) (G : ℤ[X]) (N : ℤ) : Prop :=
  ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → AuxNs168 g (G.map (Int.castRingHom κ))

def AuxNs1564 (G : k[X]) (x y : K) : Prop := Transcendental k x ∧ y ^ 2 = aeval x G ∧ adjoin k {x, y} = ⊤

def auxDef_1945 (j : K →ₐ[k] k⸨X⸩) (x y : K) (a b : k) : Prop :=
  j x = algebraMap k _ a + HahnSeries.single 1 1 ∧ (j y).order = 0 ∧ (j y).coeff 0 = b ∧ b ≠ 0

def AuxNs3129 (R : Λ) (G : Λ[X]) : Prop := C R ∈ Ideal.span {G, derivative G}

def AuxNs4408 (O : ValuationSubring K) (D : Derivation ℤ K K) (x y η : K) : Prop :=
  ∃ u ∈ Subfield.closure {x, y}, O.valuation η ≤ O.valuation (D u / u)

def aux_sym_127 (p G : ℂ[X]) : ℝ≥0∞ := ∫⁻ z : ℂ, ‖p.eval z‖ₑ ^ 2 / ‖G.eval z‖ₑ

def aux_sym_104 (t : Λ) : Λ[X] :=
  (4 * X ^ 2 - 4 * X + 3) * (C t * (X - 1) ^ 2 + X * (X + 2)) * (C t * ((X - 1) * (X - 3)) + X ^ 2)

def aux_sym_3862 : ℤ[X] := 25 * X ^ 4 + 127 * X ^ 3 + 240 * X ^ 2 + 200 * X + 62
end

def auxDef_12975 (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], k[X] → K → K → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : k[X]) (x y : K), (2 : k) ≠ 0 → G.Separable →
    0 < G.natDegree → AuxNs1564 G x y → P G x y

def polyLaurentAlgHomDef_2 (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], (K →ₐ[k] k⸨X⸩) → k[X] → k[X] → k⸨X⸩ → k → Prop) :
    Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (g : ℕ) (G p : k[X]) (x y : K) (a b : k)
  (j : K →ₐ[k] k⸨X⸩), AuxNs168 g G → AuxNs1564 G x y → auxDef_11259 k K g → auxDef_1945 j x y a b → p.natDegree + 1 ≤ g →
    P j G p (j (aeval x p / y)) (p.eval a / b)

def polyDef_105 : Prop := ∀ (k : Type) [Field k] (G : k[X]),
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (x y : K), AuxNs1564 G x y

def AuxNs285 : Prop := auxDef_12975 fun {k K} _ _ _ _ x y => finrank k⟮x⟯ K = 2 ∧
  (∀ p q : k[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0) ∧ ∀ f : K,
    (∃ p q s : k[X], s ≠ 0 ∧ f * aeval x s = aeval x p + aeval x q * y) ∧
    (IsIntegral (Algebra.adjoin k {x}) f ↔ ∃ p q : k[X], f = aeval x p + aeval x q * y)

def evalDef_15 : Prop := auxDef_12975 fun G x y => ∀ a b, b ≠ 0 → b ^ 2 = G.eval a → ∃ j, auxDef_1945 j x y a b

def polyDef : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (G : k[X]), AuxNs168 g G →
  (reflect (2 * g + 2) G).Separable ∧ 0 < (reflect (2 * g + 2) G).natDegree ∧
    ∀ x y : K, AuxNs1564 G x y → AuxNs1564 (reflect (2 * g + 2) G) x⁻¹ (y / x ^ (g + 1))

def aux_sym_3690 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (G : k[X])
  (x y : K), AuxNs168 g G → AuxNs1564 G x y → auxDef_11259 k K g

def aux_decl_898 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (G : ℤ[X]) (N : ℤ)
  (x y : K) (w : FinitePlace F), aux_decl_507 g G N → w N = 1 → AuxNs1564 (G.map (Int.castRingHom F)) x y → finrankRingHomAlgHomDef K g w.1

def AuxNs328 : Prop := ∀ (k : Type) [Field k], ∃ D : Derivation k k⸨X⸩ k⸨X⸩, ∀ f, D f = LaurentSeries.derivative k f

def AuxNs320 : Prop := ∀ (Λ : Type) [CommRing Λ] (G : Λ[X]) (N : Λ),
  (∀ (κ : Type) [Field κ] (ρ : Λ →+* κ), ρ N ≠ 0 → (G.map ρ).Separable) → ∃ e : ℕ, AuxNs3129 (N ^ e) G

def derivationPolyAlgHomDef_3 : Prop := ∀ (Λ L M : Type) [CommRing Λ] [Field L] [Algebra Λ L] [AddCommGroup M] [Module L M]
  [Module Λ M] [IsScalarTower Λ L M] (D : Derivation Λ L M) (O : ValuationSubring L) (g : ℕ) (G p : Λ[X]) (R : Λ)
  (x y : L), (∀ c, algebraMap Λ L c ∈ O) → G.natDegree ≤ 2 * g + 2 → p.natDegree + 1 ≤ g → AuxNs3129 R G →
  AuxNs3129 R (reflect (2 * g + 2) G) → y ≠ 0 → y ^ 2 = aeval x G → ∃ a ∈ O, ∃ b ∈ O, ∃ u ∈ O, ∃ v ∈ O,
    u ∈ Subfield.closure {x, y} ∧ v ∈ Subfield.closure {x, y} ∧
      (algebraMap Λ L R * aeval x p / y) • D x = a • D u + b • D v

def coeffDef_6 : Prop := polyLaurentAlgHomDef_2 fun j _ _ η c => IsPluriform2 1 (regularOff_2 j) η ∧ η.coeff 0 = c

def AuxNs2278 : Prop := ∀ (U : Set ℂ) (Φ : ℂ → ℂ) (h : ℂ → ℝ≥0∞), IsOpen U → DifferentiableOn ℂ Φ U → Measurable h →
  ∫⁻ T, ∑' z : {z ∈ U | Φ z = T ∧ deriv Φ z ≠ 0}, h z ≤ ∫⁻ z in U, h z * ‖deriv Φ z‖ₑ ^ 2

def AuxNs2470 : Prop := polyLaurentAlgHomDef_2 fun j G p η _ => ∀ σ, 4 * aux_sym_127 (p.map σ) (G.map σ) ≤ 1 → HasUnitMass2 1 (regularOff_2 j) η σ

def AuxNs6670 : Prop := ∀ (g : ℕ) (G p : ℂ[X]), AuxNs168 g G → p.natDegree + 1 ≤ g →
  ∀ᶠ c : ℕ in Filter.atTop, 4 * aux_sym_127 (C (c : ℂ)⁻¹ * p) G ≤ 1

def AuxNs4734 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : F) (e R : ℕ) (c : FinitePlace F → F), b ≠ 0 →
  R ≠ 0 → (∀ v, c v = R * (if v a < 1 then 1 else a ^ e) / b) → {v : FinitePlace F | v (c v) ≠ 1}.Finite ∧
    ∑ᶠ v : FinitePlace F, Real.log (v (c v)) = e * logHeight₁ a - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v b) - e * log⁺ (v a))

def numberFieldPlaceFinrankDef_85 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℤ), n ≠ 0 → ∃ S : Finset (FinitePlace F),
  (∀ w ∉ S, w n = 1) ∧ 0 ≤ primeSum_2 (S : Set (FinitePlace F)) ∧
    primeSum_2 (S : Set (FinitePlace F)) ≤ finrank ℚ F * Real.log |(n : ℝ)|

def AuxNs5120 : Prop := ∀ (F : Type) [Field F] [NumberField F] (e R : ℕ) (G : ℤ[X]) (N : ℤ) (a b : F)
  (p : InfinitePlace F → F[X]), N ≠ 0 → R ≠ 0 → aux_decl_507 (e + 1) G N → b ≠ 0 → b ^ 2 = aeval a G →
  (∀ v, (p v).natDegree ≤ e ∧ (p v).eval a ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v →
    4 * aux_sym_127 ((p v).map σ) (G.map (Int.castRingHom ℂ)) ≤ 1) →
  (∀ (L : Type) [Field L] [Algebra F L] (D : Derivation ℤ L L) (O : ValuationSubring L) (x y : L), y ≠ 0 →
    y ^ 2 = aeval x G → AuxNs4408 O D x y (R * x ^ e / y * D x) ∧
      (O.valuation (algebraMap F L a) < 1 → AuxNs4408 O D x y (R / y * D x))) →
  ∃ A : Subalgebra F F⸨X⸩, IsPointedCurve2 (e + 1) A ∧
    (∀ w : FinitePlace F, w N = 1 → w (small (e + 1)) = 1 → AuxNs919 (e + 1) A w.1) ∧
    ∀ h, FormsLe2 1 (aux_sym_383 A F) h → e * logHeight₁ a - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v ((p v).eval a)) - e * log⁺ (v a)) ≤ h

def AuxNs269 : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (G : ℤ[X]) (x y : L),
  x ∈ O → y ≠ 0 → y ^ 2 = aeval x G → O.valuation 2 = 1 → (∃ i ≤ 2, O.valuation (aeval x (derivative^[i] G)) = 1) →
    AuxNs4408 O D x y (1 / y * D x)

def evalDef_10 : Prop := ∀ (κ : Type) [Field κ] (t : κ), (6 : κ) ≠ 0 →
  (t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 → AuxNs168 2 (aux_sym_104 t)) ∧
  (∀ x, (∀ i ≤ 2, (derivative^[i] (aux_sym_104 t)).eval x = 0) → t = 0 ∧ x = 0) ∧
    ∃ i ≤ 2, (derivative^[i] (reflect 6 (aux_sym_104 t))).eval 0 ≠ 0

def AuxNs3719 : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (t : ℤ) (x y : L), y ≠ 0 →
  y ^ 2 = aeval x (aux_sym_104 t) → O.valuation 6 = 1 → O.valuation t < 1 → O.valuation x < 1 → AuxNs4408 O D x y (x / y * D x)

def derivationAevalDef_9 : Prop := ∃ R : ℕ, R ≠ 0 ∧ ∀ (t : ℤ) (L : Type) [Field L] (D : Derivation ℤ L L)
  (O : ValuationSubring L) (x y : L), t % 12 = 1 → y ≠ 0 → y ^ 2 = aeval x (aux_sym_104 t) →
    AuxNs4408 O D x y (R * x / y * D x) ∧ (O.valuation t = 1 → AuxNs4408 O D x y (R / y * D x))

def complexDef_503 : Prop := ∃ c t₀ : ℕ, c ≠ 0 ∧ ∀ t : ℕ, t₀ ≤ t → 4 * aux_sym_127 (C (t / c : ℂ) * (X - 1)) (aux_sym_104 (t : ℂ)) ≤ 1

def logAevalDef_2 : Prop := ∀ (t : ℕ) (a : ℚ), 13 ≤ t → a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1)) →
  (∃ b : ℚ, b ≠ 0 ∧ b ^ 2 = aeval a (aux_sym_104 (t : ℤ))) ∧ |a| ≤ 1 ∧ 1 / 8 ≤ |a - 1| ∧ 2 * Real.log t - 5 ≤ logHeight₁ a

def numberFieldPolyFinrankDef_34 : Prop := ∀ (e r : ℕ) (G : ℤ[X]) (N : ℤ) (α β B : ℝ), N ≠ 0 → aux_decl_507 (e + 1) G N →
  numberFieldPlaceLaurentDef_3 (e + 1) r α β B → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b : F), finrank ℚ F ≤ r →
    b ≠ 0 → b ^ 2 = aeval a G → e * logHeight₁ a ≤ β * Real.log |(NumberField.discr F : ℝ)| + c

def AuxNs295 : Prop := aux_decl_507 2 (X ^ 6 - 2) 6 ∧ ∀ r : ℕ, 0 < r → aux_decl_507 (2 * r - 1) (aux_sym_3862.comp (X ^ r)) (930 * r)

def aevalDef_10 : Prop := ∀ M : ℝ, (∃ u v : ℚ, v ≠ 0 ∧ v ^ 2 = u ^ 3 - 2 ∧ IsSquare u.den ∧ M ≤ logHeight₁ u) ∧
  ∃ z v : ℚ, v ≠ 0 ∧ v ^ 2 = aeval z aux_sym_3862 ∧ M ≤ logHeight₁ z

def AuxNs3092 : Prop := ∀ (z : ℚ) (r : ℕ), 0 < r → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (θ : F),
  θ ^ r = z ∧ ℚ⟮θ⟯ = ⊤ ∧ finrank ℚ F ≤ r ∧ r * logHeight₁ θ = finrank ℚ F * logHeight₁ z

def AuxNs3606 : Prop := ∀ (F : Type) [Field F] [NumberField F] (θ : F), ℚ⟮θ⟯ = ⊤ →
  Real.log |(NumberField.discr F : ℝ)| ≤ (2 * finrank ℚ F - 2) * logHeight₁ θ + finrank ℚ F ^ 2

def numberFieldFinrankLogDef_92 : Prop := ∀ (F : Type) [Field F] [NumberField F] (θ : F) (u : ℚ), ℚ⟮θ⟯ = ⊤ → θ ^ 2 = u →
  IsSquare u.den → finrank ℚ F = 2 → Real.log |(NumberField.discr F : ℝ)| ≤ logHeight₁ u + 2

structure AuxStruct306 : Prop where
  closure : AuxNs101
  aux_sym_2113 : AuxNs1230
  aux_sym_4383 : auxDef_4268
  aux_sym_7455 : auxDef_88
  aux_sym_8699 : aux_sym_956
  aux_sym_2536 : AuxNs1082.auxDef_65

def auxDef_13728 : Prop := AuxNs285 → evalDef_15
def auxDef_8217 : Prop := AuxStruct306 → AuxNs285 → evalDef_15 → polyDef → aux_sym_3690
def auxDef_4163 : Prop := polyDef_105 → AuxNs285 → aux_sym_3690 → aux_decl_898
def auxDef_4537 : Prop := AuxStruct306 → AuxNs328 → polyDef → derivationPolyAlgHomDef_3 → coeffDef_6
def auxDef_7350 : Prop := AuxStruct306 → AuxNs328 → AuxNs285 → AuxNs2278 → AuxNs2470
def auxDef_13065 : Prop :=
  AuxStruct306 → polyDef_105 → evalDef_15 → aux_sym_3690 → aux_decl_898 → AuxNs328 → coeffDef_6 → AuxNs2470 → AuxNs4734 → AuxNs5120
def auxDef_9040 : Prop := polyDef → AuxNs320 → derivationPolyAlgHomDef_3 → AuxNs269 → evalDef_10 → AuxNs3719 → derivationAevalDef_9
def auxDef_10584 : Prop := numberFieldPlaceFinrankDef_85 → AuxNs5120 → evalDef_10 → derivationAevalDef_9 → complexDef_503 → logAevalDef_2 → AuxNs4397
def auxDef_8936 : Prop := polyDef → AuxNs320 → derivationPolyAlgHomDef_3 → AuxNs6670 → numberFieldPlaceFinrankDef_85 → AuxNs5120 → numberFieldPolyFinrankDef_34
def auxDef_1112 : Prop :=
  numberFieldPolyFinrankDef_34 → AuxNs295 → aevalDef_10 → AuxNs3092 → AuxNs3606 → numberFieldFinrankLogDef_92 → auxDef_4089

theorem aux_lem_13400 (e : AuxStruct306) (aux_sym_4696 : polyDef_105) (aux_sym_9307 : AuxNs285) (exp : auxDef_13728) (rev : polyDef)
    (gen : auxDef_8217) (red : auxDef_4163) (aux_sym_10181 : AuxNs328) (aux_sym_6549 : AuxNs320) (res : derivationPolyAlgHomDef_3) (aux_sym_3187 : auxDef_4537)
    (h_step_16080 : AuxNs2278) (aux_sym_9816 : auxDef_7350) (fin : AuxNs6670) (sum : AuxNs4734) (aux_sym_3273 : numberFieldPlaceFinrankDef_85) (low : auxDef_13065)
    (aux_sym_6153 : AuxNs269) (h_step_1761 : evalDef_10) (aux_sym_722 : AuxNs3719) (log : auxDef_9040) (aux_sym_425 : complexDef_503) (aux_sym_9392 : logAevalDef_2)
    (one : auxDef_10584) (fix : auxDef_8936) (aux_sym_5928 : AuxNs295) (h_step_21681 : aevalDef_10) (aux_sym_7321 : AuxNs3092)
    (aux_sym_2866 : AuxNs3606) (aux_sym_8065 : numberFieldFinrankLogDef_92) (two : auxDef_1112) : AuxNs4397 ∧ auxDef_4089 :=
  have g := gen e aux_sym_9307 (exp aux_sym_9307) rev
  have h := low e aux_sym_4696 (exp aux_sym_9307) g (red aux_sym_4696 aux_sym_9307 g) aux_sym_10181 (aux_sym_3187 e aux_sym_10181 rev res) (aux_sym_9816 e aux_sym_10181 aux_sym_9307 h_step_16080) sum
  ⟨one aux_sym_3273 h h_step_1761 (log rev aux_sym_6549 res aux_sym_6153 h_step_1761 aux_sym_722) aux_sym_425 aux_sym_9392, two (fix rev aux_sym_6549 res fin aux_sym_3273 h) aux_sym_5928 h_step_21681 aux_sym_7321 aux_sym_2866 aux_sym_8065⟩

end aux_sym_5167.aux_sym_7962.AuxNs1254
