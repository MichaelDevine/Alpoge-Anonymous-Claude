import Proofs.General.AuxDefs39

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter Height KaehlerDifferential
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

theorem aux_sym_6007 : AuxStruct341 := aux_sym_126.aux_sym_6007 AuxNs409.aux_sym_7389 AuxNs2369.aux_lem_2201

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n₁ n₂ n₃ n₄ : ℕ}

abbrev AuxNs243 (U : ValuationSubring L) : Prop := ∀ q : ℚ, (q : L) ∈ U

def Le (b : Set L) (k k' : ℕ) (l : L) (A : Fin n₁ → L) (B : Fin n₂ → L) (A' : Fin n₃ → L) (B' : Fin n₄ → L) : Prop :=
  ∃ j i', ∀ i j', ∃ G ∈ b, l * (A i ^ k' * B' j' ^ k) = G * (B j ^ k' * A' i' ^ k)

def AuxNs2477 (U : ValuationSubring L) (k : ℕ) (A : Fin n₁ → L) (B : Fin n₂ → L) (γ : L) : Prop := γ ≠ 0 ∧ ∃ i j,
  (∀ i', U.valuation (A i') ≤ U.valuation (A i)) ∧ (∀ j', U.valuation (B j') ≤ U.valuation (B j)) ∧
    U.valuation (A i) = U.valuation γ ^ k * U.valuation (B j)

def aux_decl_898 (O : ValuationSubring L) (A : Fin n₁ → L) (a : Fin n₁ → K) : Prop :=
  a ≠ 0 ∧ ∃ μ, ∀ i, O.valuation (μ * A i - algebraMap K L (a i)) < 1

def aux_sym_7087 {X : Scheme.{0}} [IsIntegral X] (q : Spec (.of L) ⟶ X) (U : ValuationSubring L) (y : X) : Prop :=
  aux_sym_234 q ⤳ y ∧ ∀ f ∈ aux_sym_5398 y, ∃ z ∈ U, algHomDef_4 q f z

structure AuxNs421 (Φ : AuxStruct308) (d : Derivation K L L) : Type where
  q : Spec (.of L) ⟶ Φ.X
  p : Spec (.of K) ⟶ Φ.X
  A : Fin Φ.ν → L
  B : Fin Φ.ν' → L
  base : q ≫ Φ.π = spec (algebraMap K L) ≫ p ≫ Φ.π
  smooth : Φ.auxDef_118 (aux_sym_234 q)
  off : aux_sym_234 q ∉ Set.range Φ.z
  fld_1149 : A ≠ 0
  fld_781 : B ≠ 0
  cross : ∀ (u f g : Φ.K) f' a b i j, D (Base Φ.π) Φ.K f = g • Φ.θ → algHomDef_4 q f f' → algHomDef_4 q (u * Φ.s i) a →
    algHomDef_4 q (u * g ^ Φ.k * Φ.r j) b → A i * b = d f' ^ Φ.k * a * B j

variable {Φ Φ' : AuxStruct308} {d : Derivation K L L} (S : AuxNs421 Φ d)

abbrev AuxNs421.AuxNs32 (U : ValuationSubring L) (γ : L) : Prop := AuxNs2477 U Φ.k S.A S.B γ

abbrev AuxNs421.Le (S' : AuxNs421 Φ' d) (b : Set L) : Prop := aux_sym_5586.Le b Φ.k Φ'.k 1 S.A S.B S'.A S'.B

def AuxNs421.auxDef_704 (γ : Φ.X → L) : Prop := ∀ y, aux_sym_234 S.q ⤳ y → γ y ≠ 0 ∧
  (∀ z, aux_sym_234 S.q ⤳ z → algHomDef_4 S.q (Φ.aux_decl_95 y / Φ.aux_decl_95 z) (γ y / γ z)) ∧ (∀ f e f' e', Φ.AuxNs215 (Φ.aux_decl_95 y) f e →
    algHomDef_4 S.q f f' → algHomDef_4 S.q e e' → d f' ^ Φ.k = (e' * γ y) ^ Φ.k) ∧ ∃ T : Finset Φ.K, (∀ f ∈ T, f ∈ aux_sym_5398 y) ∧
      ∀ U, (∀ f ∈ T, ∃ z ∈ U, algHomDef_4 S.q f z) → S.AuxNs32 U (γ y)

def auxDef_1785 (Φ : AuxStruct308) (p : Spec (.of K) ⟶ Φ.X) (w : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (σ : E →+* K) (a : Fin Φ.ν → E) (b : Fin Φ.ν' → E), auxDef_197 p Φ.s (σ ∘ a) ∧ auxDef_197 p Φ.r (σ ∘ b) ∧
    w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

end

def derivationDef_10 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {Φ : AuxStruct308} {d : Derivation K L L},
    AuxNs421 Φ d → Prop) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (Φ : AuxStruct308)
  (d : Derivation K L L) (S : AuxNs421 Φ d), P S

def auxDef_2350 (P : ∀ (_ : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
    [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) →
    ((∀ k, L k) →+* Ω) → Prop) : Prop :=
  ∀ (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type) [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K Ω : Type)
    [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω), ringHomEventuallyDef 𝒰 e →
    ringHomEventuallyDef 𝒰 ℓ → (∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k)) → P 𝒰 e ℓ

def AuxNs5898 : Prop := ∀ (L : Type) [Field L] (U : ValuationSubring L) (n₁ n₂ k : ℕ) (A : Fin n₁ → L) (B : Fin n₂ → L) γ,
  0 < k → B ≠ 0 → AuxNs2477 U k A B γ → (∀ γ', AuxNs2477 U k A B γ' → U.valuation γ = U.valuation γ') ∧
    ∀ (n₃ n₄ k' : ℕ) (A' : Fin n₃ → L) (B' : Fin n₄ → L) γ', 0 < k' → B' ≠ 0 → AuxNs2477 U k' A' B' γ' →
      (Le U k k' 1 A B A' B' ↔ U.valuation γ ≤ U.valuation γ')

def AuxNs1028 : Prop := ∀ (k k' : ℕ) (N : ℕ+), 0 < k → 0 < k' → ∃ c : ℝ, ∀ (K E E' : Type) [Field K] [CharZero K]
  [Algebra.IsAlgebraic ℚ K] [Field E] [NumberField E] [Field E'] [NumberField E'] (σ : E →+* K) (σ' : E' →+* K)
  (n₁ n₂ n₃ n₄ : ℕ) (a : Fin n₁ → E) (b : Fin n₂ → E) (a' : Fin n₃ → E') (b' : Fin n₄ → E') (l : K), a ≠ 0 → b ≠ 0 →
  a' ≠ 0 → b' ≠ 0 → l ≠ 0 → (∀ β, aux_decl_937 β → Le (β N) k k' l (σ ∘ a) (σ ∘ b) (σ' ∘ a') (σ' ∘ b')) →
    (logHeight a - logHeight b) / (k * finrank ℚ E) ≤ (logHeight a' - logHeight b') / (k' * finrank ℚ E') + c

def auxDef_11984 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n₁ n₂ n₃ n₄ k k' : ℕ) (N : ℕ+) (A : Fin n₁ → L)
  (B : Fin n₂ → L) (A' : Fin n₃ → L) (B' : Fin n₄ → L) (a b a' b' : _ → K), ∀ O ∈ aux_sym_7738 K L, aux_decl_898 O A a →
  aux_decl_898 O B b → aux_decl_898 O A' a' → aux_decl_898 O B' b' → Le O k k' 1 A B A' B' → Le O k' k 1 A' B' A B →
  (∀ β, aux_decl_937 β → Le (β N) k k' 1 A B A' B') → ∃ l ≠ 0, ∀ β, aux_decl_937 β → Le (β N) k k' l a b a' b'

def finsetDef_16 : Prop := auxDef_3935 fun {K} L _ _ _ W => ∀ (U : ValuationSubring L) (s : Finset L) (F : L), AuxNs4698 W U →
  (∀ x ∈ s, x ∈ U) → (∃ x ∈ s, Transcendental K x) → (∀ O, Over K O → (∀ x ∈ s, x ∈ O) → F ∈ O) →
  (∀ V : AuxNs5 L W, (∀ x ∈ s, x ∈ V.V) → ∀ x ∈ s, AuxNs3684 K V.V x → F ∈ V.V) → F ∈ U

def AuxNs4442 : Prop := derivationDef_10 fun {K L} _ _ _ {Φ _} S => ∀ W : ValuationSubring K, AuxNs243 W → ∃ τ : Φ.T,
  ∀ U : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ U) → ∃ y, aux_sym_7087 S.q U y ∧ Φ.π y ⤳ τ ∧ (AuxNs4698 W U → Φ.π y = τ)

def AuxStruct27 : Prop := derivationDef_10 fun S => ∃ γ, S.auxDef_704 γ

def auxDef_5947 : Prop := derivationDef_10 fun {K L} _ _ _ {_ _} S => ∀ (W : ValuationSubring K) (U : ValuationSubring L), AuxNs243 W →
  AuxNs4698 W U → ∃ j > 0, ∃ η γ, S.AuxNs32 U γ ∧ U.valuation η = U.valuation γ ^ j ∧ ∀ U' : ValuationSubring L,
    (∀ a ∈ W, algebraMap K L a ∈ U') → ∃ γ', S.AuxNs32 U' γ' ∧ U'.valuation η ≤ U'.valuation γ' ^ j

def AuxNs376 : Prop := derivationDef_10 fun {_ L} _ _ _ {_ d} S => ∀ U : ValuationSubring L, AuxNs243 U →
  ∃ γ v, S.AuxNs32 U γ ∧ U.valuation γ ≤ U.valuation (d v / v)

def auxDef_11444 : Prop := derivationDef_10 fun {_ L} _ _ _ {_ d} S => ∀ U : ValuationSubring L, AuxNs243 U → ∃ (s : Finset L) (γ : L),
  (∀ x ∈ s, x ∈ U) ∧ (∃ x ∈ s, d x ≠ 0) ∧ ∀ U' : ValuationSubring L, AuxNs243 U' → (∀ x ∈ s, x ∈ U') →
    S.AuxNs32 U' γ ∧ ∀ x ∈ s, U'.valuation (d x) ≤ U'.valuation γ

def AuxNs4199 : Prop := auxDef_5598 fun K L _ _ _ => ∀ (Φ Φ' : AuxStruct308) (d : Derivation K L L) (S : AuxNs421 Φ d) (S' : AuxNs421 Φ' d),
  (∀ O : ValuationSubring L, Over K O → S.Le S' O) → ∀ U : ValuationSubring L, AuxNs243 U → S.Le S' U

def ringHomDef_168 : Prop := ∀ (𝒰 : Ultrafilter ℕ) (E : ℕ → Type) [∀ k, Field (E k)] (K : Type) [Field K]
  (e : (∀ k, E k) →+* K), ringHomEventuallyDef 𝒰 e → (∀ k, IsAlgClosed (E k)) → IsAlgClosed K

def derivationDef_115 : Prop := auxDef_2350 fun _ {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ d : ∀ k, Derivation (E k) (L k) (L k),
  ∃ δ : Derivation K Ω Ω, ∀ w, δ (ℓ w) = ℓ fun k => d k (w k)

def derivationDef_69 : Prop := auxDef_2350 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ (Φ : AuxStruct308)
  (d : ∀ k, Derivation (E k) (L k) (L k)) (δ : Derivation K Ω Ω) (S : ∀ k, AuxNs421 Φ (d k)),
  (∀ w, δ (ℓ w) = ℓ fun k => d k (w k)) → ∃ S' : AuxNs421 Φ δ, schemeRingHomEventuallyDef 𝒰 ℓ (fun k => (S k).q) S'.q ∧
    (∀ i, S'.A i = ℓ fun k => (S k).A i) ∧ ∀ j, S'.B j = ℓ fun k => (S k).B j

def AuxNs273 : Prop := ∀ (Φ : AuxStruct308) (y : Φ.X), Φ.auxDef_118 y → ∃ (O : Φ.X.Opens) (u : Φ.K) (N : ℕ), y ∈ O ∧
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (d : Derivation K L L) (S : AuxNs421 Φ d), aux_sym_234 S.q ∈ O →
    ∃ x, algHomDef_4 S.q u x ∧ d x ≠ 0 ∧ (adjoin K (aux_sym_77 S.q) = ⊤ → FiniteDimensional K⟮x⟯ L ∧ finrank K⟮x⟯ L ≤ N) ∧
      ∃ s : Finset L, aux_sym_77 S.q ⊆ adjoin K (s : Set L) ∧ ∀ z ∈ s, IsAlgebraic K⟮x⟯ z

def intermediateFieldDerivationFinsetDef : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (δ : Derivation K Ω Ω) (x : Ω),
  δ x ≠ 0 → Transcendental K x ∧ ∀ s : Finset Ω, (∀ z ∈ s, IsAlgebraic K⟮x⟯ z) → ∃ (L : IntermediateField K Ω)
    (d : Derivation K L L), aux_sym_6463.V.aux_sym_6047 K L ∧ (s : Set Ω) ⊆ L ∧ ∀ z : L, δ z = δ x * d z

def AuxNs279 : Prop := derivationDef_10 fun {K Ω} _ _ _ {Φ δ} S => ∀ (L : IntermediateField K Ω) (d : Derivation K L L) (μ : Ω),
  aux_sym_77 S.q ⊆ L → (∀ z : L, δ z = μ * d z) → ∃ (S' : AuxNs421 Φ d) (ν : Ω), ν ≠ 0 ∧
    (∀ i, S.A i = μ ^ Φ.k * ν * S'.A i) ∧ ∀ j, S.B j = ν * S'.B j

def intermediateFieldEventuallyDef_2 : Prop := auxDef_2350 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ => (∀ k, IsAlgClosed (E k)) → IsAlgClosed K →
  ∀ M : IntermediateField K Ω, aux_sym_6463.V.aux_sym_6047 K M → ∀ O : ValuationSubring M, Over K O → ∃ P : ∀ k, ValuationSubring (L k),
    (∀ k, Over (E k) (P k)) ∧ ∀ (z : M) w, z = ℓ w → (∀ᶠ k in 𝒰, w k ∈ P k) → z ∈ O

def aux_sym_388 : Prop := ∀ Φ Φ' : AuxStruct308, ∃ N : ℕ+, ∀ (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L]
  [Algebra K L] (d : Derivation K L L) (S : AuxNs421 Φ d) (S' : AuxNs421 Φ' d), adjoin K (aux_sym_77 S.q) = ⊤ →
  adjoin K (aux_sym_77 S'.q) = ⊤ → (∀ O : ValuationSubring L, Over K O → S.Le S' O) → ∀ β, aux_decl_937 β → S.Le S' (β N)

def AuxNs95 : Prop := ∀ (Φ : AuxStruct308) (m : ℕ) (F K : Type) [Field F] [NumberField F] [Field K] [IsAlgClosed K]
  [Algebra F K] [Algebra.IsAlgebraic F K] (P : Pair F) (w : ℝ) (C : AuxNs2369 K) (p : C.X ⟶ P.C.X) (x : C.AuxStruct13),
  Φ.schemeNumberFieldFinrankDef Φ.s Φ.r Φ.k m P w → schemeAlgHomDef p → p x.aux_decl_415 = P.x.aux_decl_415 → ∃ (t : _) (i : C.X ⟶ Φ.X),
    IsPullback i C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = p ⁻¹' P.Δ ∧ auxDef_1785 Φ (x.1 ≫ i) w

def derivationDef_129 : Prop := ∀ (Φ : AuxStruct308) (K : Type) [Field K] [CharZero K] (φ : Φ.aux_sym_2892 K) (x : φ.C.AuxStruct13)
  (d : Derivation K φ.C.field φ.C.field), d ≠ 0 → φ.i x.aux_decl_415 ∉ Set.range Φ.z → ∃ S : AuxNs421 Φ d, S.q = φ.q ∧
    ∀ (z : φ.C.X) (O : ValuationSubring φ.C.field), O.toSubring = aux_sym_5398 z → ∃ κ, ∃ a ∈ O, S.AuxNs32 O (κ / a) ∧
      (∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) ∧ (∃ f ∈ O, O.valuation (d f) = O.valuation κ) ∧
      (O.valuation a < 1 → O.valuation (d a) = O.valuation κ) ∧ (O.valuation a < 1 ↔ φ.i z ∈ Set.range Φ.z)

def derivationDef_2 : Prop := ∀ (Φ : AuxStruct308) (K : Type) [Field K] [CharZero K] (φ : Φ.aux_sym_2892 K) (x : φ.C.AuxStruct13)
  (d : Derivation K φ.C.field φ.C.field) (S : AuxNs421 Φ d) (O : ValuationSubring φ.C.field) a b, S.q = φ.q →
  O.toSubring = aux_sym_5398 x.aux_decl_415 → auxDef_197 (x.1 ≫ φ.i) Φ.s a → auxDef_197 (x.1 ≫ φ.i) Φ.r b →
    aux_decl_898 O S.A a ∧ aux_decl_898 O S.B b

def aux_sym_340 : Prop := AuxNs2369.numberFieldDef_6

structure AuxStruct238 : Prop extends AuxStruct278

structure AuxStruct168 : Prop extends AuxStruct238 where
  fld_1536 : aux_sym_5586.AuxNs5898

structure AuxStruct331 : Prop extends AuxStruct168 where
  fld_2692 : aux_sym_5586.AuxNs1028

structure AuxStruct319 : Prop extends AuxStruct331 where
  fld_2509 : aux_sym_5586.auxDef_11984

structure AuxStruct126 : Prop extends AuxStruct319 where
  fld_1551 : aux_sym_5586.finsetDef_16

structure AuxStruct40 : Prop extends AuxStruct126 where
  fld_1916 : aux_sym_5586.AuxNs4442

structure AuxStruct64 : Prop extends AuxStruct40 where
  fld_2305 : aux_sym_5586.AuxStruct27

structure AuxStruct36 : Prop extends AuxStruct64 where
  fld_1869 : aux_sym_5586.auxDef_5947

structure AuxStruct186 : Prop extends AuxStruct36 where
  aux_sym_6114 : aux_sym_5586.AuxNs376

structure AuxStruct84 : Prop extends AuxStruct186 where
  fld_837 : aux_sym_5586.auxDef_11444

structure AuxStruct78 : Prop extends AuxStruct84 where
  fld_2139 : aux_sym_5586.AuxNs4199

structure AuxStruct117 : Prop extends AuxStruct78 where
  fld_1502 : aux_sym_5586.ringHomDef_168

structure AuxStruct173 : Prop extends AuxStruct117 where
  fld_869 : aux_sym_5586.derivationDef_115

structure AuxStruct102 : Prop extends AuxStruct173 where
  fld_919 : aux_sym_5586.derivationDef_69

structure AuxStruct93 : Prop extends AuxStruct102 where
  fld_1488 : aux_sym_5586.AuxNs273

structure AuxStruct99 : Prop extends AuxStruct93 where
  fld_47 : aux_sym_5586.intermediateFieldDerivationFinsetDef

structure AuxStruct240 : Prop extends AuxStruct99 where
  fld_2152 : aux_sym_5586.AuxNs279

structure AuxStruct95 : Prop extends AuxStruct240 where
  fld_2432 : aux_sym_5586.intermediateFieldEventuallyDef_2

structure AuxStruct149 : Prop extends AuxStruct95 where
  fld_663 : aux_sym_5586.aux_sym_388

structure AuxStruct219 : Prop extends AuxStruct149 where
  fld_2076 : aux_sym_5586.AuxNs95

structure AuxStruct42 : Prop extends AuxStruct219 where
  fld_2751 : aux_sym_5586.derivationDef_129

structure AuxStruct165 : Prop extends AuxStruct42 where
  fld_1810 : aux_sym_5586.derivationDef_2

end aux_sym_5167.AuxNs99.aux_sym_5586
