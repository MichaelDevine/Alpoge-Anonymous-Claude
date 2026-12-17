import Proofs.MvPolynomial.MvpolyCoeffList

noncomputable section
namespace aux_sym_5167.AuxNs4750
open NumberField Polynomial IntermediateField Module

abbrev aux_sym_9507 := AlgebraicClosure ℚ
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := Height.logHeight₁ x / finrank ℚ F

def AuxNs1834 : Prop := ∀ (E : Type) [Field E] [NumberField E] (i : E →+* aux_sym_9507) (ι κ : Type) [Fintype κ]
  (A : ι → κ → 𝓞 E) (b : κ → 𝓞 E) (l : ℝ), 0 ≤ l → (∀ p q, Real.log (max 1 (house (A p q : E))) ≤ l) →
    ∀ v : κ → aux_sym_9507, (∀ p, ∑ q, i (A p q) * v q = 0) → ∑ q, i (b q) * v q ≠ 0 →
    ∃ w : κ → 𝓞 E, (∀ p, ∑ q, A p q * w q = 0) ∧ ∑ q, b q * w q ≠ 0 ∧
      ∀ q, Real.log (max 1 (house (w q : E))) ≤ Fintype.card κ * (l + Fintype.card κ)

def mvpolyEvalDef_18 (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ) (k : ℕ) : Prop := (∀ j, |z j| ≤ 2 ^ k) ∨
  ({w : Fin 2 → ℤ | MvPolynomial.eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign}.Infinite ∧
    ∃ w : Fin 2 → ℤ, MvPolynomial.eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign ∧ |w j| ≤ 2 ^ 2 ^ k)

structure aux_decl_304 (f : MvPolynomial (Fin 2) ℤ) {E : Type} [Field E] [NumberField E] (i : E →+* aux_sym_9507) (δ e L : ℕ)
    (A : Fin 2 → E[X]) : Prop where
  deg : ∀ j, (A j).natDegree ≤ δ
  small : ∀ j k, ht ((A j).coeff k) ≤ L
  root : MvPolynomial.aeval (fun j => algebraMap aux_sym_9507[X] (RatFunc aux_sym_9507) ((A j).map i) / RatFunc.X ^ e) f = 0
  proper : IntermediateField.adjoin aux_sym_9507
    (Set.range fun j => algebraMap aux_sym_9507[X] (RatFunc aux_sym_9507) ((A j).map i) / RatFunc.X ^ e) = ⊤
  high : ∃ j, e < (A j).natDegree
  low : e = 0 ∨ ∃ j, (A j).coeff 0 ≠ 0

def polyRingHomEvalDef_3 {E : Type} [Field E] (i : E →+* aux_sym_9507) (e : ℕ) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ) : Prop :=
  ∃! u : aux_sym_9507, (e = 0 ∨ u ≠ 0) ∧ ∀ j, (z j : aux_sym_9507) * u ^ e = ((A j).map i).eval u

def auxDef_1186 {E : Type} [Field E] [NumberField E] (e : ℕ) (A : Fin 2 → E[X]) : Prop :=
  finrank ℚ E = 2 ∧ 0 < e ∧ ∃ (σ : E ≃ₐ[ℚ] E) (ν : ℚ), σ ≠ 1 ∧ ν ≠ 0 ∧ ∀ j, (A j).natDegree ≤ 2 * e ∧
    ∀ k ≤ 2 * e, (A j).coeff (2 * e - k) * (ν : E) ^ e = σ ((A j).coeff k) * (ν : E) ^ k

def auxDef_4178 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), AuxNs302 f δ H → f ≠ 0 →
  MvPolynomial.eval z f = 0 → ∃ f₁, f₁ ∣ f ∧ Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f₁) ∧
    AuxNs302 f₁ δ (H + 10 * (δ + 1) ^ 2) ∧ MvPolynomial.eval z f₁ = 0

def AuxNs446 : Prop := ∀ (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ),
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) → ¬ Irreducible (MvPolynomial.map (Int.castRingHom aux_sym_9507) f) →
    MvPolynomial.eval z f = 0 → ∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0

def mvpolyEvalDef_51 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), AuxNs302 f δ H →
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) → MvPolynomial.eval z f = 0 →
    (∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0) → ∀ j, |z j| ≤ 2 ^ ((δ + 2) ^ 20 * (H + 1))

def AuxNs1001 (A B Q : aux_sym_9507[X]) : Set (Option aux_sym_9507) := {r | ∃ P ∈ [A, B], P ≠ 0 ∧
  match r with
  | none => Q.natDegree < P.natDegree
  | some c => P.rootMultiplicity c < Q.rootMultiplicity c}

def intermediateFieldNumberFieldMvpolyDef_3 (f : MvPolynomial (Fin 2) ℤ) (δ L : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* aux_sym_9507) (A B Q : E[X]), Q ≠ 0 ∧
    (∀ P ∈ [A, B, Q], P.natDegree ≤ δ ∧ ∀ k, ht (P.coeff k) ≤ L) ∧
    (AuxNs1001 (A.map i) (B.map i) (Q.map i)).encard ≤ 2 ∧
    let r := fun P : E[X] => algebraMap aux_sym_9507[X] (RatFunc aux_sym_9507) (P.map i) / algebraMap aux_sym_9507[X] (RatFunc aux_sym_9507) (Q.map i)
    MvPolynomial.aeval ![r A, r B] f = 0 ∧ IntermediateField.adjoin aux_sym_9507 {r A, r B} = ⊤

def auxDef_89 : Prop := ∀ (δ L : ℕ) (f : MvPolynomial (Fin 2) ℤ), intermediateFieldNumberFieldMvpolyDef_3 f δ L →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* aux_sym_9507) (e : ℕ) (A : Fin 2 → E[X]),
      aux_decl_304 f i δ e ((δ + 2) ^ 20 * (L + 1)) A

def numberFieldMvpolyPolyDef_21 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* aux_sym_9507) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ), Irreducible (MvPolynomial.map (Int.castRingHom aux_sym_9507) f) →
    aux_decl_304 f i δ e L A → MvPolynomial.eval z f = 0 → (∃ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) ≠ 0) →
    polyRingHomEvalDef_3 i e A z

def numberFieldMvpolyPolyDef_17 : Prop := ∀ (δ e L L' : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i i' : E →+* aux_sym_9507) (A A' : Fin 2 → E[X]), Irreducible (MvPolynomial.map (Int.castRingHom aux_sym_9507) f) →
    aux_decl_304 f i δ e L A → aux_decl_304 f i' δ e L' A' → ∃ α β : aux_sym_9507, α ≠ 0 ∧ (e ≠ 0 → β = 0) ∧
      ((∀ j, C (α ^ e) * (A' j).map i' = ((A j).map i).comp (C α * X + C β)) ∨
        (e ≠ 0 ∧ ∀ j, (A j).natDegree ≤ 2 * e ∧ (A' j).natDegree ≤ 2 * e ∧
          ∀ k ≤ 2 * e, i' ((A' j).coeff (2 * e - k)) * α ^ e = i ((A j).coeff k) * α ^ k))

def AuxNs279 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* aux_sym_9507) (A : Fin 2 → E[X]), Irreducible (MvPolynomial.map (Int.castRingHom aux_sym_9507) f) → aux_decl_304 f i δ e L A →
    (∃ A' : Fin 2 → ℚ[X], aux_decl_304 f (algebraMap ℚ aux_sym_9507) δ e ((δ + 2) ^ 20 * (L + 1)) A') ∨
    ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (i' : E' →+* aux_sym_9507) (A' : Fin 2 → E'[X]),
      aux_decl_304 f i' δ e ((δ + 2) ^ 20 * (L + 1)) A' ∧ auxDef_1186 e A'
def AuxNs4548 : Prop := numberFieldMvpolyPolyDef_17 → AuxNs279

def mvpolyPolyAlgHomDef_32 : Prop := ∀ (δ L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (A : Fin 2 → ℚ[X]) (z : Fin 2 → ℤ),
  aux_decl_304 f (algebraMap ℚ aux_sym_9507) δ 0 L A → polyRingHomEvalDef_3 (algebraMap ℚ aux_sym_9507) 0 A z → mvpolyEvalDef_18 f z ((δ + 2) ^ 30 * (L + 1))

def mvpolyPolyAlgHomDef_21 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (A : Fin 2 → ℚ[X]) (z : Fin 2 → ℤ), 0 < e →
  aux_decl_304 f (algebraMap ℚ aux_sym_9507) δ e L A → polyRingHomEvalDef_3 (algebraMap ℚ aux_sym_9507) e A z →
    ∀ j, |z j| ≤ 2 ^ ((δ + 2) ^ 30 * (L + 1))

def AuxNs5668 (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ) (δ k : ℕ) : Prop :=
  ∃ (D : ℤ) (M : ℕ) (c : Fin 2 → ℕ → ℤ√D) (u : ℤ√D), ¬ IsSquare D ∧ |D| ≤ 2 ^ k ∧ 0 < M ∧ M ≤ 2 ^ k ∧ u.norm ≠ 0 ∧
    |u.norm| ≤ 2 ^ k ∧ (∀ j r, |(c j r).re| ≤ 2 ^ k ∧ |(c j r).im| ≤ 2 ^ k) ∧ (∃ j r, 0 < r ∧ r ≤ δ ∧ c j r ≠ 0) ∧
    (∀ j, M * z j = (∑ r ∈ Finset.range (δ + 1), c j r * u ^ r).re) ∧
    ∀ (u' : ℤ√D) (w : Fin 2 → ℤ), u'.norm = u.norm →
      (∀ j, M * w j = (∑ r ∈ Finset.range (δ + 1), c j r * u' ^ r).re) → MvPolynomial.eval w f = 0

def numberFieldMvpolyPolyDef_8 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* aux_sym_9507) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ), aux_decl_304 f i δ e L A → auxDef_1186 e A → polyRingHomEvalDef_3 i e A z →
    AuxNs5668 f z δ ((δ + 2) ^ 20 * (L + 1))

def auxDef_2068 : Prop := ∀ D : ℕ, ¬ IsSquare D → ∃ a b : ℕ, 0 < b ∧ a ^ 2 = D * b ^ 2 + 1 ∧ a ≤ 2 ^ (1000 * D ^ 5)

def mvpolyDef_216 : Prop := ∀ (δ k : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), AuxNs5668 f z δ k →
  mvpolyEvalDef_18 f z ((δ + 2) ^ 10 * (k + 1))
def auxDef_11513 : Prop := auxDef_2068 → mvpolyDef_216

def AuxNs6074 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), AuxNs302 f δ H →
  MvPolynomial.eval z f = 0 → mvpolyEvalDef_18 f z (aux_decl_193 δ H)
def mvpolyEvalDef_55 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), AuxNs302 f δ H →
  Irreducible (MvPolynomial.map (Int.castRingHom aux_sym_9507) f) →
    (∀ z : Fin 2 → ℤ, MvPolynomial.eval z f = 0 → ∀ j, |z j| ≤ 2 ^ ((15 * (δ + 1)) ^ (45 * 10 ^ 15) * (H + 1))) ∨
    (∃ a b : ℤ, a ≠ 0 ∧ f = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) ∨
    intermediateFieldNumberFieldMvpolyDef_3 f δ ((δ + 2) ^ 200 * (H + 1))
def AuxNs6576 : Prop := mvpolyEvalDef_55 → auxDef_4178 → AuxNs446 → mvpolyEvalDef_51 → auxDef_89 → numberFieldMvpolyPolyDef_21 → AuxNs279 →
  mvpolyPolyAlgHomDef_32 → mvpolyPolyAlgHomDef_21 → numberFieldMvpolyPolyDef_8 → mvpolyDef_216 → AuxNs6074
def auxDef_12201 : Prop := AuxNs6074 → mvpolyEvalDef_29 ∧ mvpolyEvalDef_31
def auxDef_7141 : Prop := mvpolyEvalDef_31 → listDef_52

end aux_sym_5167.AuxNs4750
