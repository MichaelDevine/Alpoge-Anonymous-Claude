module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open Module Polynomial IntermediateField
open scoped NNReal ENNReal

abbrev aux_sym_7787 : Type := AlgebraicClosure ℚ

structure aux_sym_3292 where
  v : Valuation aux_sym_7787 ℝ≥0
  p : ℕ
  prime : p.Prime
  lt : v p < 1

section Base
variable (L : Type) {F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

def aux_sym_198 (φ : F) (x : Fin g → F) : ⋀[F]^g Ω[F⁄L] :=
  φ • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D L F (x i)

def AuxNs146 (x : Fin g → F) : Prop := AlgebraicIndependent L x ∧ FiniteDimensional (adjoin L (Set.range x)) F

def AuxNs6535 (v : Valuation F ℝ≥0) (y : F) : Prop := IsIntegral L y ∧ L⟮y⟯ = ⊤ ∧
  (∀ i, v (algebraMap L F ((minpoly L y).coeff i)) ≤ 1) ∧ v (aeval y (derivative (minpoly L y))) = 1

variable {L}
def AuxNs4021 (u : Valuation L ℝ≥0) (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop :=
  ∀ P : MvPolynomial (Fin g) L, v (MvPolynomial.aeval T P) = P.support.sup fun d => u (P.coeff d)

def auxDef_12956 (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop := ∀ x, v x ≤ 1 → ∃ q : F[X],
  (∀ i, q.coeff i ∈ Subfield.closure (Set.range T) ∧ v (q.coeff i) ≤ 1) ∧ v (q.eval x) < 1 ∧
    v (q.derivative.eval x) = 1
end Base

variable {F : Type} [Field F] [Algebra aux_sym_7787 F] {g : ℕ}

structure AuxNs3083 (s : aux_sym_3292) (v : Valuation F ℝ≥0) : Prop where
  const : ∀ c, v (algebraMap aux_sym_7787 F c) = s.v c
  level : ∀ S : Finset F, ∃ (K : Subfield F) (π : aux_sym_7787), (S : Set F) ⊆ K ∧ algebraMap aux_sym_7787 F π ∈ K ∧ π ≠ 0 ∧
    s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n

structure AuxNs564 (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop where
  basis : AuxNs146 aux_sym_7787 T
  mem : ∀ i, v (T i) ≤ 1
  span : ∀ f, v f ≤ 1 → ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧
    KaehlerDifferential.D aux_sym_7787 F f = ∑ i, a i • KaehlerDifferential.D aux_sym_7787 F (T i)

structure ValuationNnrealStruct (s : aux_sym_3292) (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop where
  place : AuxNs3083 s v
  frame : AuxNs564 v T
  aux_sym_3533 : AuxNs4021 s.v v T
  aux_sym_4098 : auxDef_12956 v T
  etale : ∃ y, AuxNs6535 (adjoin aux_sym_7787 (Set.range T)) v y

def valuationNnrealDef_17 (s : aux_sym_3292) (v : Valuation F ℝ≥0) (ω : ⋀[F]^g Ω[F⁄aux_sym_7787]) (t : ℝ≥0) : Prop :=
  AuxNs3083 s v ∧ ∃ T ψ, AuxNs564 v T ∧ ω = aux_sym_198 aux_sym_7787 ψ T ∧ v ψ = t

def valuationEnnrealNnrealDef (s : aux_sym_3292) (φ : F) (x : Fin g → F) : ℝ≥0∞ :=
  ⨆ (v : Valuation F ℝ≥0) (t : ℝ≥0) (_ : valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 φ x) t), t

def ringHomAlgHomDef_68 {F₁ F₂ : Type} [Field F₁] [Field F₂] [Algebra aux_sym_7787 F₁] [Algebra aux_sym_7787 F₂] (i₁ : F₁ →ₐ[aux_sym_7787] F)
    (i₂ : F₂ →ₐ[aux_sym_7787] F) : Prop := IsCompositumInternal (algebraMap aux_sym_7787 F₂) (algebraMap aux_sym_7787 F₁) (i₂ : F₂ →+* F) (i₁ : F₁ →+* F)

def AuxNs348 {J : Type} {E : J → Type} [∀ j, Field (E j)] [∀ j, Algebra aux_sym_7787 (E j)] (i : ∀ j, E j →ₐ[aux_sym_7787] F) :
    Prop := ∀ j (n : ℕ) (x : Fin n → E j), LinearIndependent aux_sym_7787 x →
      LinearIndependent (adjoin aux_sym_7787 (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))) (i j ∘ x)

def valuationNnrealDef_25 (P : ∀ (F : Type) [Field F] [Algebra aux_sym_7787 F], aux_sym_3292 → Valuation F ℝ≥0 → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Algebra aux_sym_7787 F] s v, P F s v

def auxDef_7897 (P : ∀ (E F : Type) [Field E] [Field F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 F] [Algebra E F]
    [IsScalarTower aux_sym_7787 E F], Prop) : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 F] [Algebra E F] [IsScalarTower aux_sym_7787 E F], P E F

def AuxNs2730 : Prop := ∀ (L F L' F' : Type) [Field L] [Field F] [Algebra L F] [Field L'] [Field F'] [Algebra L' F']
  [CharZero L] (a : L →+* L') (ψ : F →+* F') (g n : ℕ) (φ : Fin n → F) (x : Fin n → Fin g → F),
  ψ.comp (algebraMap L F) = (algebraMap L' F').comp a →
    (∑ j, aux_sym_198 L (φ j) (x j) = 0 → ∑ j, aux_sym_198 L' (ψ (φ j)) (ψ ∘ x j) = 0) ∧
    ((letI := a.toAlgebra; Algebra.IsAlgebraic L L') → (∃ T : Fin g → F, AuxNs146 L T) →
      ∑ j, aux_sym_198 L' (ψ (φ j)) (ψ ∘ x j) = 0 → ∑ j, aux_sym_198 L (φ j) (x j) = 0)

def AuxNs1400 : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [CharZero L] (g : ℕ) (T : Fin g → F),
  (∀ (φ : F) (f : Fin g → F) (a : Matrix (Fin g) (Fin g) F), (∀ i, KaehlerDifferential.D L F (f i) =
    ∑ j, a i j • KaehlerDifferential.D L F (T j)) → aux_sym_198 L φ f = aux_sym_198 L (φ * a.det) T) ∧
  (AlgebraicIndependent L T ↔ aux_sym_198 L 1 T ≠ 0) ∧
  (AuxNs146 L T → (∀ ω : ⋀[F]^g Ω[F⁄L], ∃! ψ, ω = aux_sym_198 L ψ T) ∧
    (∀ T' : Fin g → F, AlgebraicIndependent L T' → AuxNs146 L T') ∧
    ∃ D : Fin g → Derivation L F F, ∀ f, KaehlerDifferential.D L F f = ∑ j, D j f • KaehlerDifferential.D L F (T j))

def AuxNs590 : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra aux_sym_7787 (E j)]
  (F : Type) [Field F] [Algebra aux_sym_7787 F] (i : ∀ j, E j →ₐ[aux_sym_7787] F) (g G : ℕ) (e : Fin G ≃ J × Fin g)
  (φ ψ : ∀ j, E j) (x f : ∀ j, Fin g → E j), (∀ j, AuxNs146 aux_sym_7787 (x j)) →
  (∀ j, aux_sym_198 aux_sym_7787 (φ j) (x j) = aux_sym_198 aux_sym_7787 (ψ j) (f j)) →
    aux_sym_198 aux_sym_7787 (∏ j, i j (φ j)) (fun n => i _ (x (e n).1 (e n).2)) =
      aux_sym_198 aux_sym_7787 (∏ j, i j (ψ j)) fun n => i _ (f (e n).1 (e n).2)

def AuxNs5178 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [Algebra.IsAlgebraic E F]
  (u : Valuation E ℝ≥0), ∃ v : Valuation F ℝ≥0, ∀ x, v (algebraMap E F x) = u x

def AuxNs2847 : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] (a : K →+* L) (b : K →+* E)
  (c : L →+* F) (ψ : E →+* F) (u : Valuation L ℝ≥0) (w : Valuation E ℝ≥0), IsCompositumInternal a b c ψ →
  (letI := a.toAlgebra; Algebra.IsAlgebraic K L) → (∀ x, u (a x) = w (b x)) →
    ∃ v : Valuation F ℝ≥0, (∀ x, v (c x) = u x) ∧ ∀ x, v (ψ x) = w x

def AuxNs4333 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] (g : ℕ) (T : Fin g → F)
  (u : Valuation E ℝ≥0), AlgebraicIndependent E T → adjoin E (Set.range T) = ⊤ → ∃ v, AuxNs4021 u v T

def AuxNs930 : Prop := ∀ s : aux_sym_3292, AuxNs3083 s s.v ∧
  (∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) ∧
  (∀ t : ℝ≥0, t < 1 → ∃ c, t < s.v c ∧ s.v c < 1) ∧
  ∀ (l : ℕ) (ζ : aux_sym_7787), l.Prime → IsPrimitiveRoot ζ l → s.v (ζ - 1) ^ (l - 1) = s.v l ∧ (l ≠ s.p → s.v l = 1)

def AuxNs4774 : Prop := auxDef_7897 fun E F _ _ _ _ _ _ => ∀ (g : ℕ) (T : Fin g → F) s (u : Valuation E ℝ≥0)
  (v : Valuation F ℝ≥0), AuxNs3083 s u → adjoin E (Set.range T) = ⊤ → AuxNs4021 u v T → AuxNs3083 s v ∧
    ∀ x, v x ≤ 1 → ∃ a b : MvPolynomial (Fin g) E, (∀ d, u (a.coeff d) ≤ 1 ∧ u (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a

def AuxNs2618 : Prop := auxDef_7897 fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (y : F),
  AuxNs3083 s (v.comap (algebraMap E F)) → AuxNs6535 E v y → AuxNs3083 s v ∧
    ∀ x, v x ≤ 1 → ∃ a b : E[X], (∀ i, v (algebraMap E F (a.coeff i)) ≤ 1 ∧ v (algebraMap E F (b.coeff i)) ≤ 1) ∧
      v (aeval y b) = 1 ∧ x * aeval y b = aeval y a

def AuxNs2402 : Prop := (auxDef_7897 fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (y : F) (g : ℕ) (T : Fin g → E),
  AuxNs3083 s (v.comap (algebraMap E F)) → AuxNs6535 E v y → AuxNs564 (v.comap (algebraMap E F)) T →
    AuxNs564 v (algebraMap E F ∘ T)) ∧ valuationNnrealDef_25 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
      adjoin aux_sym_7787 (Set.range T) = ⊤ → AuxNs4021 s.v v T → AuxNs564 v T

def AuxNs2889 : Prop := valuationNnrealDef_25 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  AuxNs3083 s v → AuxNs564 v T → AuxNs4021 s.v v T

def AuxNs1914 : Prop := valuationNnrealDef_25 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  AuxNs146 aux_sym_7787 T → AuxNs4021 s.v v T → ∃ T' : Fin g → F, AuxNs146 aux_sym_7787 T' ∧ AuxNs4021 s.v v T' ∧ auxDef_12956 v T'

def AuxNs4410 : Prop := valuationNnrealDef_25 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  AuxNs3083 s v → AuxNs146 aux_sym_7787 T → auxDef_12956 v T → ∃ y, AuxNs6535 (adjoin aux_sym_7787 (Set.range T)) v y

def auxDef_11713 : Prop := valuationNnrealDef_25 fun F _ _ s v => ∀ g : ℕ,
  (∀ T : Fin g → F, AuxNs3083 s v → AuxNs146 aux_sym_7787 T → AuxNs4021 s.v v T → ∃ T' : Fin g → F, ValuationNnrealStruct s v T') ∧
  ∀ (ω : ⋀[F]^g Ω[F⁄aux_sym_7787]) t, valuationNnrealDef_17 s v ω t → (∃ T ψ, ValuationNnrealStruct s v T ∧ ω = aux_sym_198 aux_sym_7787 ψ T ∧ v ψ = t) ∧
    ∀ (f : Fin g → F) φ, (∀ i, v (f i) ≤ 1) → ω = aux_sym_198 aux_sym_7787 φ f → t ≤ v φ

def AuxNs2721 : Prop := valuationNnrealDef_25 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (S : Finset F) (c : aux_sym_7787),
  ValuationNnrealStruct s v T → (∀ r ∈ S, v r ≤ 1) → c ≠ 0 → s.v c < 1 → ∃ (v' : Valuation F ℝ≥0) (t : Fin g → aux_sym_7787),
    AuxNs3083 s v' ∧ AuxNs564 v' (fun i => (T i - algebraMap aux_sym_7787 F (t i)) / algebraMap aux_sym_7787 F c) ∧
      ∀ r ∈ S, ∃ a, s.v a ≤ 1 ∧ v' (r - algebraMap aux_sym_7787 F a) ≤ s.v c

def AuxNs413 : Prop := valuationNnrealDef_25 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (f : F) (ζ : aux_sym_7787) (R : ℝ≥0),
  AuxNs3083 s v → auxDef_12956 v T → v f = 1 → IsPrimitiveRoot ζ s.p → s.v (ζ - 1) ^ s.p < R → ∃ h, v h = 1 ∧
    (v (f / h ^ s.p - 1) ≤ R ∨ ∃ (c : aux_sym_7787) (u : F), s.v (ζ - 1) < s.v c ∧ s.v c ≤ 1 ∧ v u ≤ 1 ∧
      f / h ^ s.p = 1 + algebraMap aux_sym_7787 F c ^ s.p * u ∧ ∀ t, 1 ≤ v (u - t ^ s.p))

def AuxNs5030 : Prop := valuationNnrealDef_25 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (u : F), ValuationNnrealStruct s v T →
  v u ≤ 1 → (∀ t, 1 ≤ v (u - t ^ s.p)) → ∃ i, AuxNs564 v (Function.update T i u)

def AuxNs6686 : Prop := auxDef_7897 fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (g : ℕ) (T : Fin g → E) (i : Fin g)
  (z : F) (ζ c : aux_sym_7787) (σ : F ≃ₐ[E] F), finrank E F = s.p → AuxNs3083 s (v.comap (algebraMap E F)) →
  AuxNs564 (v.comap (algebraMap E F)) T → (∀ t : E, 1 ≤ v (algebraMap E F (T i - t ^ s.p))) → IsPrimitiveRoot ζ s.p →
  s.v (ζ - 1) < s.v c → s.v c ≤ 1 → v z = 1 → z ^ s.p = 1 + algebraMap aux_sym_7787 F c ^ s.p * algebraMap E F (T i) →
  σ z = algebraMap aux_sym_7787 F ζ * z → AuxNs3083 s v ∧
    AuxNs564 v (Function.update (algebraMap E F ∘ T) i ((z - 1) / algebraMap aux_sym_7787 F c)) ∧
    ∀ x, v (σ x - x) * s.v c ≤ s.v (ζ - 1) * v x

def Lift : Prop := auxDef_7897 fun E F _ _ _ _ _ _ => ∀ s (l g : ℕ) (φ : E) (x : Fin g → E) (σ : F ≃ₐ[E] F) (t : ℝ≥0),
  l.Prime → finrank E F = l → σ ≠ 1 → t < valuationEnnrealNnrealDef s φ x → ∃ (v : Valuation F ℝ≥0) (t' ρ : ℝ≥0),
    valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 (algebraMap E F φ) (algebraMap E F ∘ x)) t' ∧ t * ρ ^ (l - 1) ≤ t' ∧
      s.v l ≤ ρ ^ (l - 1) ∧ (ρ = 1 ∨ ρ < 1 ∧ ∀ y, v (σ y - y) ≤ ρ * v y)

def AuxNs5058 : Prop := ∀ (F₁ F₂ F : Type) [Field F₁] [Field F₂] [Field F] [Algebra aux_sym_7787 F₁] [Algebra aux_sym_7787 F₂]
  [Algebra aux_sym_7787 F] (i₁ : F₁ →ₐ[aux_sym_7787] F) (i₂ : F₂ →ₐ[aux_sym_7787] F) s (v₁ : Valuation F₁ ℝ≥0) (v₂ : Valuation F₂ ℝ≥0) (g : ℕ)
  (T : Fin g → F₂), ringHomAlgHomDef_68 i₁ i₂ → AuxNs3083 s v₁ → ValuationNnrealStruct s v₂ T → ∃ v : Valuation F ℝ≥0, AuxNs3083 s v ∧
    (∀ x, v (i₁ x) = v₁ x) ∧ (∀ x, v (i₂ x) = v₂ x) ∧ ∀ x, v x ≤ 1 →
      ∃ a ∈ Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1}),
      ∃ b ∈ Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1}), v b = 1 ∧ x * b = a

def finrankAlgHomPrimeDef : Prop := auxDef_7897 fun E F _ _ _ _ _ _ => ∀ (s : aux_sym_3292) (l g : ℕ) (φ : E) (x : Fin g → E)
  (σ : F ≃ₐ[E] F), l.Prime → finrank E F = l → σ ≠ 1 →
    s.v l * valuationEnnrealNnrealDef s φ x ≤ valuationEnnrealNnrealDef s (algebraMap E F φ) (algebraMap E F ∘ x)

def AuxNs4998 : Prop := auxDef_7897 fun E₁ F₁ _ _ _ _ _ _ => auxDef_7897 fun E₂ F₂ _ _ _ _ _ _ =>
  ∀ (F : Type) [Field F] [Algebra aux_sym_7787 F] (i₁ : F₁ →ₐ[aux_sym_7787] F) (i₂ : F₂ →ₐ[aux_sym_7787] F) (s : aux_sym_3292) (l g : ℕ) (φ₁ : E₁)
  (x₁ : Fin g → E₁) (φ₂ : E₂) (x₂ : Fin g → E₂) (σ₁ : F₁ ≃ₐ[E₁] F₁) (σ₂ : F₂ ≃ₐ[E₂] F₂) (σ τ : F ≃ₐ[aux_sym_7787] F) (y : F)
  (ζ : aux_sym_7787), l.Prime → finrank E₁ F₁ = l → finrank E₂ F₂ = l → ringHomAlgHomDef_68 i₁ i₂ → (∀ a, σ (i₁ a) = i₁ (σ₁ a)) →
  (∀ a, σ (i₂ a) = i₂ a) → (∀ a, τ (i₁ a) = i₁ a) → (∀ a, τ (i₂ a) = i₂ (σ₂ a)) → y ≠ 0 → IsPrimitiveRoot ζ l →
  σ (τ y) * y = algebraMap aux_sym_7787 F ζ * (σ y * τ y) → s.v l * (valuationEnnrealNnrealDef s φ₁ x₁ * valuationEnnrealNnrealDef s φ₂ x₂) ≤
    valuationEnnrealNnrealDef s (algebraMap E₁ F₁ φ₁) (algebraMap E₁ F₁ ∘ x₁) * valuationEnnrealNnrealDef s (algebraMap E₂ F₂ φ₂) (algebraMap E₂ F₂ ∘ x₂)

def AuxNs4938 : Prop := auxDef_7897 fun E F _ _ _ _ _ _ => ∀ (s : aux_sym_3292) (v : Valuation F ℝ≥0) (g G : ℕ) (x : Fin g → E)
  (T : Fin G → F), AuxNs146 aux_sym_7787 x → AuxNs146 aux_sym_7787 T → AuxNs4021 s.v v T →
    ∃ T' : Fin g → E, AuxNs146 aux_sym_7787 T' ∧ AuxNs4021 s.v (v.comap (algebraMap E F)) T'

def algHomProdDef_3 : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra aux_sym_7787 (E j)]
  (F : Type) [Field F] [Algebra aux_sym_7787 F] (i : ∀ j, E j →ₐ[aux_sym_7787] F) (g G : ℕ) (e : Fin G ≃ J × Fin g) (s : aux_sym_3292)
  (φ : ∀ j, E j) (x : ∀ j, Fin g → E j), (∀ j, AuxNs146 aux_sym_7787 (x j)) →
    valuationEnnrealNnrealDef s (∏ j, i j (φ j)) (fun n => i _ (x (e n).1 (e n).2)) ≤ ∏ j, valuationEnnrealNnrealDef s (φ j) (x j)

def aux_decl_590 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 F] (s : aux_sym_3292) (g : ℕ) (φ : E)
  (x : Fin g → E), (∀ c : aux_sym_7787, c ≠ 0 → valuationEnnrealNnrealDef s (algebraMap aux_sym_7787 E c * φ) x = s.v c * valuationEnnrealNnrealDef s φ x) ∧
    ∀ j : E ≃ₐ[aux_sym_7787] F, valuationEnnrealNnrealDef s (j φ) (j ∘ x) = valuationEnnrealNnrealDef s φ x

end aux_sym_5167.aux_sym_6953.Dual
