module
public import Proofs.NumberField.NumberFieldPlacePoly37
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly71
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs5
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3895
open NumberField Height Real Module Polynomial IsDedekindDomain IntermediateField aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs4620
  aux_sym_5167.AuxNs1866 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255 AuxNs3019.AuxNs874

def mvpolyPolyAevalDef_8 {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → ℚ[X], (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧ ∀ F ∈ I, MvPolynomial.aeval p F = 0

def AuxNs5628 (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ mvpolyPolyAevalDef_8 I x) → (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def AuxNs302 (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ exp h

def AuxNs434 {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0

def AuxNs397 {σ : Type} (I : Set (MvPolynomial σ ℤ)) : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (u : σ → Ω), AuxNs434 I u → ∀ a ∈ Algebra.adjoin ℚ (Set.range u), ∀ b ∈ Algebra.adjoin ℚ (Set.range u),
    ¬ AlgebraicIndependent ℚ ![a, b]

def mvpolyIdealAevalDef_8 : Prop := ∀ (n m : ℕ) (I : Set (MvPolynomial (Fin m) ℚ)), (∀ F ∈ I, F.totalDegree ≤ n) →
  ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 → ∃ (I' : Set (MvPolynomial (Fin m) ℤ)) (h : ℝ),
    0 ≤ h ∧ (∀ f ∈ I', AuxNs302 n h f) ∧ AuxNs397 I' ∧
      ∀ x : Fin m → ℤ, (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) → AuxNs434 I' x

variable (G : ℕ → ℕ)

def AuxNs3896 : Prop := ∀ (g m : ℕ) (h : ℝ) (I : Set (MvPolynomial (Fin (m + 1)) ℤ)), m ≤ g → 0 ≤ h →
  (∀ f ∈ I, AuxNs302 g h f) → (∃ f ∈ I, f ≠ 0) → ∃ (c : Fin m → ℕ) (F : (MvPolynomial (Fin m) ℤ)[X]) (a : ℤ)
    (I' : Set (MvPolynomial (Fin m) ℤ)), (∀ i, c i ≤ g) ∧ a ≠ 0 ∧ F.leadingCoeff = MvPolynomial.C a ∧ F.natDegree ≤ g ∧
      (∀ j, AuxNs302 g (h + G g) (F.coeff j)) ∧ (∀ f ∈ I', AuxNs302 (G g) (G g * (1 + h)) f) ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] (u : Fin m → Ω),
        (∀ t, AuxNs434 I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) →
          AuxNs434 I' u ∧ F.eval₂ (MvPolynomial.aeval u).toRingHom t = 0) ∧
        (IsAlgClosed Ω → AuxNs434 I' u → ∃ t, AuxNs434 I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω))

def numberFieldFinrankDef_93 (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ log |(discr F : ℝ)| ≤ J

def AuxNs5824 : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)), Fintype.card σ ≤ g →
  0 ≤ h → (∀ f ∈ I, AuxNs302 g h f) → (∃ u : σ → AlgebraicClosure ℚ, AuxNs434 I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), numberFieldFinrankDef_93 (G g) (G g * (1 + h)) F ∧ AuxNs434 I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)

def polyExpFinsetDef (n : ℕ) (J : ℝ) {ι : Type} (T : Finset (ι → ℤ)) : Prop := (T.card : ℝ) ≤ G n * exp (J / (n + 1)) ∨
  ∃ (p : ι → ℚ[X]) (T' : Finset (ι → ℤ)), T' ⊆ T ∧ T.card ≤ G n * T'.card ∧ (∀ i, (p i).natDegree ≤ G n) ∧
    ∀ x ∈ T', ∃ s : ℤ, |(s : ℝ)| ≤ exp (G n * J) ∧ ∀ i, (p i).eval (s : ℚ) = x i

def auxDef_10876 (P : ℚ[X][X]) (J : ℝ) (T : Finset (Fin 2 → ℤ)) : Prop :=
  ∀ z ∈ T, (∀ i, |(z i : ℝ)| ≤ exp J) ∧ P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0

def AuxNs6504 : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)), 1 ≤ J → P.Monic → auxDef_682 P n →
  auxDef_10876 P J T → polyExpFinsetDef G n J T

def mvpolyExpFinsetDef_2 : Prop := ∀ (n m : ℕ) (J h : ℝ) (I : Set (MvPolynomial (Fin (m + 1)) ℤ)) (T : Finset (Fin (m + 1) → ℤ)),
  m ≤ n → 1 ≤ J → 0 ≤ h → (∀ f ∈ I, AuxNs302 n h f) → AuxNs397 I → (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ exp J) ∧ AuxNs434 I x) →
    polyExpFinsetDef G n J T

section Data
variable {k : Type} [Field k] (S : k → Prop) (d n : ℕ)

def AuxNs6069 (A : k[X][X]) (B : k[X]) : Prop := A.natDegree < d ∧ (∀ i, (A.coeff i).natDegree ≤ n) ∧ B ≠ 0 ∧
  B.natDegree ≤ n ∧ (∀ i j, S ((A.coeff i).coeff j)) ∧ ∀ j, S (B.coeff j)

def aux_sym_42 (A : k[X][X]) (B : k[X]) (z : Fin 2 → ℤ) : k := A.evalEval (z 0 : k) (z 1 : k) / B.eval (z 0 : k)

def polyFinsetCardDef_17 (T : Finset (Fin 2 → ℤ)) : Prop := ∃ (A : k[X][X]) (B p r : k[X]) (α β : k) (E : Finset ℤ),
  AuxNs6069 S d n A B ∧ (∀ c, A ≠ C (C c * B)) ∧ α ≠ β ∧ p.eval α ≠ 0 ∧ p.eval β ≠ 0 ∧ p.natDegree ≤ n ∧
    r.natDegree ≤ n ∧ S α ∧ S β ∧ (∀ j, S (p.coeff j) ∧ S (r.coeff j)) ∧ E.card ≤ n ∧ ∀ z ∈ T, z 0 ∉ E →
      B.eval (z 0 : k) ≠ 0 ∧ z 0 * (aux_sym_42 A B z - α) * (aux_sym_42 A B z - β) * r.eval (aux_sym_42 A B z) = p.eval (aux_sym_42 A B z)

def polyFinsetCardDef_10 (T : Finset (Fin 2 → ℤ)) : Prop := ∃ (A A' : k[X][X]) (B : k[X]) (e : Fin 3 → k) (E : Finset ℤ),
  AuxNs6069 S d n A B ∧ AuxNs6069 S d n A' B ∧ (∀ c, A ≠ C (C c * B)) ∧ Function.Injective e ∧ (∀ a, S (e a)) ∧
    E.card ≤ n ∧ ∀ z ∈ T, z 0 ∉ E → B.eval (z 0 : k) ≠ 0 ∧ aux_sym_42 A' B z ^ 2 = ∏ a, (aux_sym_42 A B z - e a)
end Data

def polyAevalDef_6 (P : ℚ[X][X]) (n : ℕ) : Prop := ∃ (A : ℚ[X][X]) (B p q : ℚ[X]), B ≠ 0 ∧ B.natDegree ≤ n ∧
  0 < p.natDegree ∧ p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω),
    aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y

section Functions
variable {K : Type} [Field K] [Algebra ℚ K]

def laurentAlgHomDef_7 (ι : K →ₐ[ℚ] LaurentSeries ℚ) (j : ℕ) (f : K) : Prop := -(j : ℤ) ≤ (ι f).order ∧
  ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ ∀ u, u ∈ O ↔ 0 ≤ (ι u).order

def laurentDef_15 (ι : K →ₐ[ℚ] LaurentSeries ℚ) (x y : K) (x₀ y₀ : ℚ) : Prop :=
  ι (x - algebraMap ℚ K x₀) = HahnSeries.single 1 1 ∧ 0 < (ι (y - algebraMap ℚ K y₀)).orderTop ∧
    ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → O.valuation (x - algebraMap ℚ K x₀) < 1 →
      O.valuation (y - algebraMap ℚ K y₀) < 1 → ∀ u, u ∈ O ↔ 0 ≤ (ι u).order
end Functions

def AuxNs1528 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ), P.Monic →
  AuxNs6188 P x y → P.evalEval x₀ y₀ = 0 → (derivative P).evalEval x₀ y₀ ≠ 0 →
    AuxNs699 ℚ K ∧ ∃ ι : K →ₐ[ℚ] LaurentSeries ℚ, laurentDef_15 ι x y x₀ y₀

def AuxNs6340 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ)
  (ι : K →ₐ[ℚ] LaurentSeries ℚ), P.Monic → AuxNs6188 P x y → P.evalEval x₀ y₀ = 0 → (derivative P).evalEval x₀ y₀ ≠ 0 →
    AuxNs699 ℚ K → laurentDef_15 ι x y x₀ y₀ → ∀ j : ℕ, ∃ V : Submodule ℚ K, j + 1 ≤ finrank ℚ V + aux_sym_2928 ℚ K ∧
      ∀ f ∈ V, laurentAlgHomDef_7 ι j f

def AuxNs4235 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (ι : K →ₐ[ℚ] LaurentSeries ℚ), AuxNs699 ℚ K →
  (∀ j : ℕ, ∃ V : Submodule ℚ K, j ≤ finrank ℚ V ∧ ∀ f ∈ V, laurentAlgHomDef_7 ι j f) →
    (∃ s, laurentAlgHomDef_7 ι 1 s ∧ (ι s).order = -1 ∧ ℚ⟮s⟯ = ⊤) ∨ ∃ (u v : K) (c : ℚ[X]), laurentAlgHomDef_7 ι 2 u ∧ laurentAlgHomDef_7 ι 3 v ∧
      (ι u).order = -2 ∧ c.Monic ∧ c.natDegree = 3 ∧ c.Separable ∧ v ^ 2 = aeval u c

def AuxNs1659 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y f : K) (n : ℕ), P.Monic →
  AuxNs6188 P x y → AuxNs699 ℚ K → auxDef_682 P n → (∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    f ∈ O ∨ (x ∉ O ∧ f / x ^ 3 ∈ O)) → ∃ (A : ℚ[X][X]) (B : ℚ[X]),
      AuxNs6069 (fun _ => True) P.natDegree ((n + 2) ^ 3) A B ∧ aeval x B * f = aevalAeval x y A

def polyLaurentAlgHomDef (Q : ∀ (K : Type) [Field K] [Algebra ℚ K], (K →ₐ[ℚ] LaurentSeries ℚ) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ) (ι : K →ₐ[ℚ] LaurentSeries ℚ) (n : ℕ)
    (J : ℝ) (T : Finset (Fin 2 → ℤ)), P.Monic → AuxNs6188 P x y → AuxNs699 ℚ K → auxDef_682 P n → laurentDef_15 ι x y x₀ y₀ →
      auxDef_10876 P J T → Q K ι → polyAevalDef_6 P ((n + 2) ^ 4) ∨
        polyFinsetCardDef_17 (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T ∨
          polyFinsetCardDef_10 (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T

def auxDef_13789 : Prop := AuxNs1659 → polyLaurentAlgHomDef fun _ _ _ ι => ∃ s, laurentAlgHomDef_7 ι 1 s ∧ (ι s).order = -1 ∧ ℚ⟮s⟯ = ⊤

def AuxNs1133 : Prop := AuxNs1659 → polyLaurentAlgHomDef fun K _ _ ι => ∃ (u v : K) (c : ℚ[X]), laurentAlgHomDef_7 ι 2 u ∧
  laurentAlgHomDef_7 ι 3 v ∧ (ι u).order = -2 ∧ c.Monic ∧ c.natDegree = 3 ∧ c.Separable ∧ v ^ 2 = aeval u c

def AuxNs641 (D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop) : Prop :=
  ∀ (d n : ℕ) (J : ℝ) (T : Finset (Fin 2 → ℤ)), d ≤ n → 1 ≤ J → (∀ z ∈ T, ∀ i, |(z i : ℝ)| ≤ exp J) →
    D (k := AlgebraicClosure ℚ) (fun _ => True) d n T → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      numberFieldFinrankDef_93 (G n) (G n * J) F ∧ D (k := F) (fun c => logHeight₁ c ≤ G n * J) d (2 * n) T

def AuxNs5627 : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)), 1 ≤ J → P.Monic →
  auxDef_682 P n → auxDef_10876 P J T → polyAevalDef_6 P n → polyExpFinsetDef G n J T

def AuxNs6631 : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (P : ℚ[X][X]) (H : k[X][X]), P.Monic →
  Irreducible P → auxDef_682 P n → H ≠ 0 → H.natDegree < P.natDegree → (∀ i, (H.coeff i).natDegree ≤ n) →
    {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : k) (z 1 : k) = 0}.encard ≤
      (16 * n ^ 3 : ℕ)

def aux_sym_4270 {L : Type} [Field L] [NumberField L] {n : ℕ} (z : Fin n → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ j, aux_sym_7900 v (z j) ≠ 0}

def AuxNs574 : Prop := ∀ (k n g : ℕ) (J θ : ℝ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L)
  (z : Fin n → L) (w : InfinitePlace L) (x₀ : L) (X : Finset L), k ≤ n → numberFieldFinrankDef_93 n J L → (n + 4) ^ 2 ≤ g → 1 ≤ J →
    0 < θ → θ ≤ 1 → auxDef_1262 ρ → (∀ j, logHeight₁ (ρ j) ≤ J) → (∀ j, logHeight₁ (z j) ≤ J) → logHeight₁ x₀ ≤ J →
    prodDef_77 ρ x₀ ≠ 0 → (∀ x ∈ X, prodDef_77 ρ x ≠ 0 ∧ x ≠ x₀ ∧ logHeight₁ x ≤ J ∧
      ∀ a, w (x - x₀) ≤ θ * w (x - aux_decl_388 ρ a)) → G g < X.card → ∃ x ∈ X, auxDef_13439 ρ x - log θ ≤
        sumDef_93 (auxDef_8720 ρ x \ (auxDef_7956 ρ ∪ auxDef_8720 ρ x₀ ∪ aux_sym_4270 z)) + (n + 4) ^ 3 * J / g + G g

def AuxNs66 : Prop := ∀ (α : Type) (T : Finset α) (f : α → ℂ) (R θ : ℝ) (M : ℕ), 1 ≤ R → 0 < θ → θ ≤ 1 →
  (∀ a ∈ T, f a ≠ 0 ∧ |log ‖f a‖| ≤ R) → (∀ T' ⊆ T, (∀ a ∈ T', ∀ b ∈ T', ‖f a - f b‖ ≤ θ * ‖f a‖) → T'.card ≤ M) →
    (T.card : ℝ) ≤ 10 ^ 4 * R / θ ^ 2 * M

def numberFieldExpFinsetDef : Prop := ∀ (k n : ℕ) (J : ℝ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L)
  (z : Fin n → L) (X : Finset L), k ≤ n → numberFieldFinrankDef_93 n J L → 1 ≤ J → auxDef_1262 ρ → (∀ j, logHeight₁ (ρ j) ≤ J) →
    (∀ j, logHeight₁ (z j) ≤ J) → (∀ x ∈ X, prodDef_77 ρ x ≠ 0 ∧ logHeight₁ x ≤ J ∧ ∀ x₀ ∈ X,
      sumDef_93 (auxDef_8720 ρ x \ (auxDef_7956 ρ ∪ auxDef_8720 ρ x₀ ∪ aux_sym_4270 z)) ≤ auxDef_13439 ρ x + n) →
        (X.card : ℝ) ≤ G n * exp (J / (n + 1))

def AuxNs2073 (D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop) : Prop :=
  ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)) (F : Type) [Field F] [NumberField F], 1 ≤ J → P.Monic →
    Irreducible P → auxDef_682 P n → auxDef_10876 P J T → numberFieldFinrankDef_93 n J F →
      D (k := F) (fun c => logHeight₁ c ≤ J) P.natDegree n T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

structure AuxNs5867 : Prop where
  thin : mvpolyIdealAevalDef_8
  aux_sym_723 : ∀ G G', Lift G G' → AuxNs3896 G'
  aux_sym_8672 : ∀ G G', AuxNs156 1 G G' → intermediateFieldNumberFieldFinrankDef_5 G → AuxNs3896 G → AuxNs5824 G'
  branch : AuxNs1528
  aux_sym_889 : AuxNs6020 → finrankSubmoduleAlgHomDef → AuxNs6340
  aux_sym_3642 : AuxNs4235
  fraction : AuxNs6020 → AuxNs1659
  aux_sym_3043 : auxDef_13789
  aux_sym_786 : AuxNs1133
  aux_sym_6152 : ∀ G G', Lift G G' → AuxNs5824 G → AuxNs641 G' polyFinsetCardDef_17
  aux_sym_10178 : ∀ G G', Lift G G' → AuxNs5824 G → AuxNs641 G' polyFinsetCardDef_10
  polynomial : ∀ G G', Lift G G' → AuxNs5824 G → AuxNs5627 G'
  common : AuxNs6631
  cell : numberFieldPlaceLogDef_3 → ∀ G, auxDef_8823 G → AuxNs574 G
  cells : AuxNs66
  lineCount : AuxNs66 → ∀ G G', Lift G G' → intermediateFieldNumberFieldFinrankDef_5 G → AuxNs574 G → numberFieldExpFinsetDef G'
  aux_sym_7676 : AuxNs6631 → ∀ G G', Lift G G' → numberFieldExpFinsetDef G → AuxNs2073 G' polyFinsetCardDef_17
  aux_sym_5850 : AuxNs6631 → numberFieldFinrankLogDef_120 → ∀ G G', Lift G G' → numberFieldExpFinsetDef G → AuxNs2073 G' polyFinsetCardDef_10
  aux_sym_3472 : AuxNs1528 → AuxNs6340 → AuxNs4235 → AuxNs1659 → auxDef_13789 → AuxNs1133 → AuxNs6631 →
    ∀ G G', Lift G G' → numberFieldPolyFinrankDef_11 G → AuxNs641 G polyFinsetCardDef_17 → AuxNs641 G polyFinsetCardDef_10 → AuxNs5627 G →
      AuxNs2073 G polyFinsetCardDef_17 → AuxNs2073 G polyFinsetCardDef_10 → AuxNs6504 G'
  space : ∀ G G', AuxNs156 1 G G' → AuxNs3896 G → AuxNs6504 G → mvpolyExpFinsetDef_2 G'
  top : mvpolyIdealAevalDef_8 → ∀ G G', Lift G G' → mvpolyExpFinsetDef_2 G → AuxNs5628 G'

theorem AuxNs5867.aux_sym_3671 (s : AuxNs5867) (reduced : AuxNs6020) (aux_sym_2536 : finrankSubmoduleAlgHomDef) (aux_sym_6859 : numberFieldPlaceLogDef_3)
    (meet : numberFieldFinrankLogDef_120) (facts : AuxNs2496) {G : ℕ → ℕ} (h : aux_sym_8606 G) (fibre : AuxNs5983 G auxDef_8823)
    (high : AuxNs5983 G numberFieldPolyFinrankDef_11) : AuxNs5983 (aux_sym_1727^[6] G) AuxNs5628 := by
  have up : ∀ i {G'}, (∀ b, aux_sym_1727^[i + 1] G b ≤ G' b) → AuxNs156 1 (aux_sym_1727^[i] G) G' := fun i _ hG =>
    ⟨h.aux_sym_9103 i, fun b => by rw [Function.iterate_one, ← Function.iterate_succ_apply' aux_sym_1727]; exact hG b⟩
  have le : ∀ i j b, aux_sym_1727^[i] G b ≤ aux_sym_1727^[i + j] G b := h.aux_sym_4452
  have f₁ : AuxNs5983 (aux_sym_1727^[1] G) intermediateFieldNumberFieldFinrankDef_5 := fun _ hG => facts _ _ (up 0 hG).lift
  have e₁ : AuxNs5983 (aux_sym_1727^[1] G) AuxNs3896 := fun _ hG => s.aux_sym_723 _ _ (up 0 hG).lift
  have z₂ : AuxNs5824 (aux_sym_1727^[2] G) := s.aux_sym_8672 _ _ (up 1 (le 2 0)) (f₁ _ (le 1 0)) (e₁ _ (le 1 0))
  have l₂ : numberFieldExpFinsetDef (aux_sym_1727^[2] G) := s.lineCount s.cells _ _ (up 1 (le 2 0)).lift (f₁ _ (le 1 0))
    (s.cell aux_sym_6859 _ (fibre _ (le 0 1)))
  have u₃ := (up 2 (le 3 0)).lift
  have p₄ : AuxNs6504 (aux_sym_1727^[4] G) := s.aux_sym_3472 s.branch (s.aux_sym_889 reduced aux_sym_2536) s.aux_sym_3642 (s.fraction reduced)
    s.aux_sym_3043 s.aux_sym_786 s.common _ _ (up 3 (le 4 0)).lift (high _ (le 0 3)) (s.aux_sym_6152 _ _ u₃ z₂)
    (s.aux_sym_10178 _ _ u₃ z₂) (s.polynomial _ _ u₃ z₂) (s.aux_sym_7676 s.common _ _ u₃ l₂)
    (s.aux_sym_5850 s.common meet _ _ u₃ l₂)
  exact fun _ hG => s.top s.thin _ _ (up 5 hG).lift (s.space _ _ (up 4 (le 5 0)) (e₁ _ (le 1 3)) p₄)

end AuxNs3019.AuxNs3895
