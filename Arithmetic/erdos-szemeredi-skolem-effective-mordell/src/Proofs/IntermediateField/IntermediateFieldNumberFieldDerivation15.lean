module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22
public import Proofs.MvPolynomial.MvpolyFinsetEval
public import Proofs.NumberField.NumberFieldPolyFinrank6

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField Height IsDedekindDomain Real Module MvPolynomial aux_sym_4157

namespace AuxNs4048

def finsetSumDef_78 {K : Type} [Field K] {n : ℕ} (x : Fin n → K) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, x i ≠ 0

def numberFieldFinrankDef_90 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) : ℝ :=
  logHeight (Fin.cons (α := fun _ => F) 1 x) / finrank ℚ F

def aux_decl_614 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ i, v.valuation F (x i) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def numberFieldFinrankLogDef_50 (n d : ℕ) (κ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, ∑ i, x i = 1 →
    finsetSumDef_78 x → numberFieldFinrankDef_90 x ≤ κ * aux_decl_614 x + A * (1 + log |(discr F : ℝ)|)

def finsetCardDef_19 {q : ℕ} (l : Fin q → Fin 3 → ℤ) : Prop :=
  (∀ i j, i ≠ j → crossProduct (l i) (l j) ≠ 0) ∧
    ∀ s : Finset (Fin q), s.card = 4 → ∀ y : Fin 3 → ℤ, (∀ i ∈ s, l i ⬝ᵥ y = 0) → y = 0

end AuxNs4048

open AuxNs4048

def auxDef_990 : Prop := ∀ n d : ℕ, ∃ κ A : ℝ, numberFieldFinrankLogDef_50 n d κ A

def mvpolyFinsetEvalDef_4 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 7 ≤ q → finsetCardDef_19 l →
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin 3 → ℤ, Finset.univ.gcd x = 1 → (∀ i, primeDef_135 (l i ⬝ᵥ x)) → eval x G = 0

def mvpolyEvalDef_22 : Prop :=
  ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    ∀ a b c : ℤ, IsSquare (a ^ 2 + b ^ 2) → IsSquare (b ^ 2 + c ^ 2) → IsSquare (a ^ 2 + c ^ 2) →
      IsSquare (a ^ 2 + b ^ 2 + c ^ 2) → eval ![a ^ 2, b ^ 2, c ^ 2] G = 0

def mvpolyEvalDef_23 : Prop :=
  ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    ∀ a b c : ℤ, (∀ i j : ℤ, |i| ≤ 1 → |j| ≤ 1 → IsSquare (c + i * a + j * b)) → eval ![a, b, c] G = 0

def auxDef_913 : Prop := auxDef_7018 → auxDef_990

def auxDef_12726 : Prop := auxDef_7018 → mvpolyFinsetEvalDef_4

def auxDef_7337 : Prop := auxDef_7018 → mvpolyEvalDef_22

def auxDef_3313 : Prop := auxDef_7018 → mvpolyEvalDef_23

namespace AuxNs4048

def mvpolyIdealFinsetDef_9 {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) : Prop :=
  P.IsPrime ∧ (∑ i, X i - 1) ∈ P ∧ ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, X i ∉ P

def mvpolyIdealAevalDef_18 {K : Type} [Field K] [CharZero K] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ))
    (x : Fin n → K) : Prop :=
  ∀ p ∈ P, aeval x p = 0

def numberFieldMvpolyFinrankDef_67 {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) (H : MvPolynomial (Fin n) ℚ) (d : ℕ)
    (κ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, mvpolyIdealAevalDef_18 P x →
    finsetSumDef_78 x → aeval x H ≠ 0 → numberFieldFinrankDef_90 x ≤ κ * aux_decl_614 x + A * (1 + log |(discr F : ℝ)|)

def aux_sym_7846 {K : Type} [Field K] [CharZero K] {r : ℕ} (aux_sym_1508 : Basis (Fin r) K (Derivation ℚ K K))
    (u : Fin r → K) : K :=
  (Matrix.of fun i j => aux_sym_1508 j (u i) / u i).det

def mvpolyIdealRingHomDef_38 {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n) :
    Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = Fin.cons (α := fun _ => Q.K) 1 E ∧
    RingHom.ker (aeval E : MvPolynomial (Fin n) ℚ →ₐ[ℚ] Q.K) = P ∧ ∀ j, Q.g j = ∏ i, X i

def mvpolyIdealDef_16 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), mvpolyIdealFinsetDef_9 P →
    ∃ (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n), mvpolyIdealRingHomDef_38 P Q E hM

def mvpolyIdealDef_32 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    mvpolyIdealFinsetDef_9 P → mvpolyIdealRingHomDef_38 P Q E hM → ∀ I : Fin Q.n → Fin n, Q.prodDef_20 1 0 (Q.aux_sym_10671 (E ∘ I))

def numberFieldMvpolyIdealDef_8 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    mvpolyIdealRingHomDef_38 P Q E hM → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), (∀ i, x i ≠ 0) →
      Q.logSumDef_13 (Fin.cons (α := fun _ => F) 1 x ∘ Fin.cast (congrArg (· + 1) hM)) = aux_decl_614 x

def numberFieldMvpolyIdealDef_3 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    mvpolyIdealRingHomDef_38 P Q E hM → ∀ (N : ℕ) (f : Fin N → Q.K) (U : Q.AuxNs5284 f),
      ∃ H : MvPolynomial (Fin n) ℚ, H ∉ P ∧ ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
        mvpolyIdealAevalDef_18 P x → aeval x H ≠ 0 → ∃ φ : U.A →ₐ[ℚ] F,
          ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.aux_sym_6316 _⟩ = Fin.cons (α := fun _ => F) 1 x i

def numberFieldMvpolyFinrankDef_34 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    mvpolyIdealFinsetDef_9 P → mvpolyIdealRingHomDef_38 P Q E hM →
    ∀ (e : ℕ) (G : MvPolynomial (Fin n) ℚ) (aux_sym_6220 : (Fin Q.n → Fin n) → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 → (∀ I, aeval E (aux_sym_6220 I) = Q.aux_sym_10671 (E ∘ I) * aeval E G ^ e) →
      ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ (H : MvPolynomial (Fin n) ℚ) (C : ℝ), H ∉ P ∧
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, mvpolyIdealAevalDef_18 P x →
          finsetSumDef_78 x → aeval x H ≠ 0 →
            logHeight (fun I => aeval x (aux_sym_6220 I)) / d ≤
              aux_decl_614 x + ε * numberFieldFinrankDef_90 x + C * (1 + log |(discr F : ℝ)|)

def auxDef_12332 : Prop :=
  auxDef_7018 → mvpolyIdealDef_32 → numberFieldMvpolyIdealDef_8 → numberFieldMvpolyIdealDef_3 → numberFieldMvpolyFinrankDef_34

def intermediateFieldDerivationDef_16 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Set K), s.Finite → IntermediateField.adjoin ℚ s = ⊤ →
    ∀ E : IntermediateField ℚ K, ¬ Algebra.IsAlgebraic E K → ∃ D : Derivation ℚ K K, D ≠ 0 ∧ ∀ y ∈ E, D y = 0

def indicatorSumDef : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (w x : Fin n → K), (∀ m : ℕ, 1 ≤ m → ∑ j, w j ^ m * x j = 0) →
    ∀ c : K, c ≠ 0 → ∑ j, Set.indicator {j | w j = c} x j = 0

def intermediateFieldDerivationSumDef : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n r : ℕ) (x : Fin n → K) (aux_sym_1508 : Basis (Fin r) K (Derivation ℚ K K)),
    ∑ i, x i = 1 → finsetSumDef_78 x → IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℚ
        {y | ∃ I J : Fin r → Fin n, aux_sym_7846 aux_sym_1508 (x ∘ J) ≠ 0 ∧ y = aux_sym_7846 aux_sym_1508 (x ∘ I) / aux_sym_7846 aux_sym_1508 (x ∘ J)}) K

def auxDef_4091 : Prop := intermediateFieldDerivationDef_16 → indicatorSumDef → intermediateFieldDerivationSumDef

def auxDef_6669 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (E : Fin n → K) (ι : Type) [Fintype ι] (f : ι → K),
    IntermediateField.adjoin ℚ (Set.range E) = ⊤ → ∃ (G : MvPolynomial (Fin n) ℚ) (aux_sym_6220 : ι → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 ∧ ∀ i, aeval E (aux_sym_6220 i) = f i * aeval E G

def intermediateFieldMvpolyIdealDef : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    mvpolyIdealRingHomDef_38 P Q E hM →
    ∀ (e : ℕ) (G : MvPolynomial (Fin n) ℚ) (aux_sym_6220 : (Fin Q.n → Fin n) → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 → (∀ I, aeval E (aux_sym_6220 I) = Q.aux_sym_10671 (E ∘ I) * aeval E G ^ e) →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℚ {y | ∃ I J : Fin Q.n → Fin n,
        Q.aux_sym_10671 (E ∘ J) ≠ 0 ∧ y = Q.aux_sym_10671 (E ∘ I) / Q.aux_sym_10671 (E ∘ J)}) Q.K →
      ∀ j, ∃ (m w : ℕ) (A : Fin (m + 1) → MvPolynomial (Fin Q.n → Fin n) ℤ), (∀ t, (A t).IsHomogeneous w) ∧
        aeval (fun I => aeval E (aux_sym_6220 I)) (A (Fin.last m)) ≠ 0 ∧
        ∑ t, aeval (fun I => aeval E (aux_sym_6220 I)) (A t) * E j ^ (t : ℕ) = 0

def numberFieldFinrankLogDef_27 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (e : ℕ) (a : Fin (e + 1) → F) (y : F), a (Fin.last e) ≠ 0 →
    ∑ t, a t * y ^ (t : ℕ) = 0 → logHeight₁ y ≤ logHeight a + finrank ℚ F * log 2

def numberFieldMvpolyFinrankDef_41 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (w : ℕ) (A : κ → MvPolynomial ι ℤ), (∀ t, (A t).IsHomogeneous w) →
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (z : ι → F),
      logHeight (fun t => aeval z (A t)) ≤ w * logHeight z + finrank ℚ F * C

def numberFieldSumDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x : Fin n → F),
    logHeight (Fin.cons (α := fun _ => F) 1 x) ≤ ∑ j, logHeight₁ (x j)

def AuxNs2469 : Prop :=
  ∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), mvpolyIdealFinsetDef_9 P →
    ∃ H : MvPolynomial (Fin n) ℚ, H ∉ P ∧ ∃ κ A : ℝ, numberFieldMvpolyFinrankDef_67 P H d κ A

def auxDef_10782 : Prop :=
  mvpolyIdealDef_16 → numberFieldMvpolyFinrankDef_34 → intermediateFieldDerivationSumDef → auxDef_6669 → intermediateFieldMvpolyIdealDef →
    numberFieldFinrankLogDef_27 → numberFieldMvpolyFinrankDef_41 → numberFieldSumDef → AuxNs2469

def mvpolyIdealDef_49 : Prop :=
  AuxNs2469 → ∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), mvpolyIdealFinsetDef_9 P →
    ∃ κ A : ℝ, numberFieldMvpolyFinrankDef_67 P 1 d κ A

def mvpolyIdealDef_26 : Prop :=
  (∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), mvpolyIdealFinsetDef_9 P → ∃ κ A : ℝ, numberFieldMvpolyFinrankDef_67 P 1 d κ A) →
    auxDef_990

def auxDef_2686 : Prop := auxDef_990 → auxDef_12541

def matrixDetFinsetDef_2 {q : ℕ} (l : Fin q → Fin 3 → ℤ) (x : Fin 3 → ℤ) (t : Fin q × Fin q × Fin q) : ℤ :=
  (Matrix.of ![l t.1, l t.2.1, l t.2.2]).det * ∏ m ∈ Finset.univ \ {t.1, t.2.1, t.2.2}, l m ⬝ᵥ x

def auxDef_7532 {q : ℕ} (l : Fin q → Fin 3 → ℤ) (x : Fin 3 → ℤ) : ℝ :=
  logHeight (fun t => (matrixDetFinsetDef_2 l x t : ℚ))

def logFinsetDef_3 {ι : Type} [Fintype ι] (x : ι → ℤ) : ℝ := log (Finset.univ.sup fun k => (x k).natAbs : ℕ)

def mvpolyLogFinsetDef : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), (∀ i, l i ≠ 0) → (∀ i j, i ≠ j → crossProduct (l i) (l j) ≠ 0) →
    ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin 3 → ℤ, Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) → eval x G ≠ 0 →
        auxDef_7532 l x ≤ log (aux_sym_9553 (∏ i, l i ⬝ᵥ x).natAbs) + ε * logFinsetDef_3 x + C

def auxDef_11787 : Prop := auxDef_7018 → mvpolyLogFinsetDef

def logFinsetDef_5 : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → ℤ), v ≠ 0 →
    logHeight (fun t => (v t : ℚ)) = logFinsetDef_3 v - log ((Finset.univ.gcd v : ℤ) : ℝ)

def logFinsetProdDef_2 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 3 ≤ q → finsetCardDef_19 l → ∃ C : ℝ, ∀ x : Fin 3 → ℤ,
    Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) → (∀ i, primeDef_135 (l i ⬝ᵥ x)) →
      log (aux_sym_9553 (∏ i, l i ⬝ᵥ x).natAbs) + log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| / 2 - C ≤
        log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| - log ((Finset.univ.gcd (matrixDetFinsetDef_2 l x) : ℤ) : ℝ)

def logFinsetProdDef_3 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 3 ≤ q → finsetCardDef_19 l → ∃ C : ℝ, ∀ x : Fin 3 → ℤ,
    Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) →
      ((q : ℝ) / 2 - 3) * logFinsetDef_3 x - log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| / 2 - C ≤
        logFinsetDef_3 (matrixDetFinsetDef_2 l x) - log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)|

def auxDef_4919 : Prop :=
  mvpolyLogFinsetDef → logFinsetDef_5 → logFinsetProdDef_2 → logFinsetProdDef_3 → mvpolyFinsetEvalDef_4

def auxDef_11203 : Prop := mvpolyFinsetEvalDef_4 → mvpolyEvalDef_22

def auxDef_659 : Prop := mvpolyFinsetEvalDef_4 → mvpolyEvalDef_23

end AuxNs4048

end AuxNs3019
