import Proofs.IntermediateField.IntermediateFieldValuationDerivation30
import Proofs.Galois.GaloisIntermediateFieldDerivation3

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657

open Module IntermediateField
open scoped Classical

set_option linter.unusedVariables false

section
variable {Ω : Type} (F : Type) [Field Ω] [Field F] [Algebra Ω F]

def Flat (d : Derivation ℤ Ω Ω) : Prop := ∃ a : Derivation ℤ F F, AuxNs1031 d a ∧ ∀ P : aux_sym_9762 Ω F, P.aux_decl_218 0 (a P.aux_sym_350)

def aux_sym_57 (σ : Ω → Ω) : Prop := ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)

def aux_sym_9993 [Algebra ℂ Ω] (d : Derivation ℤ Ω Ω) : Prop := ∀ c : ℂ, d (algebraMap ℂ Ω c) = 0

def aux_sym_277 (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (b + 1) ×ˢ Finset.range a).filter fun p => a * p.1 + b * p.2 ≤ a * b

def aux_sym_3472 (a b : ℕ) (c : ℕ × ℕ → Ω) : MvPolynomial (Fin 2) Ω :=
  .X 1 ^ a + ∑ p ∈ aux_sym_277 a b, .C (c p) * .X 0 ^ p.1 * .X 1 ^ p.2

def auxDef_6742 (f : MvPolynomial (Fin 2) Ω) (p : Fin 2 → Ω) : Prop :=
  MvPolynomial.eval p f = 0 ∧ ∀ i, MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0

structure AuxNs3650 (a b : ℕ) (c : ℕ × ℕ → Ω) (x y : F) (P : aux_sym_9762 Ω F) : Prop where
  eq : MvPolynomial.aeval ![x, y] (aux_sym_3472 a b c) = 0
  gen : adjoin Ω {x, y} = ⊤
  pole : P.aux_sym_61 x = -a ∧ P.aux_sym_61 y = -b
  reg : ∀ Q : aux_sym_9762 Ω F, Q ≠ P → Q.aux_decl_218 0 x ∧ Q.aux_decl_218 0 y

end

def auxDef_10453 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K],
  (∀ (ι : Type) (y : ι → Ω), IsTranscendenceBasis K y → ∀ (d : Derivation ℤ K Ω) (v : ι → Ω),
    ∃! d' : Derivation ℤ Ω Ω, (∀ c, d' (algebraMap K Ω c) = d c) ∧ ∀ i, d' (y i) = v i) ∧
  ∀ x : Ω, IsAlgebraic K x ↔ ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap K Ω c) = 0) → d x = 0

def auxDef_12040 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (k' : Type) [Field k']
  [IsAlgClosed k'] (i : k →+* k'), ∃ (F' : Type) (_ : Field F') (_ : Algebra k' F') (j : F →+* F'), AuxNs5990 i j

def derivationLinIndepRingHomDef : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), AuxNs5990 i j →
  AuxNs699 k' F' ∧ aux_sym_2928 k' F' = aux_sym_2928 k F ∧ (∀ x, Transcendental k x → Transcendental k' (j x)) ∧
  (∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (j ∘ v)) ∧
  (∀ P' : aux_sym_9762 k' F', (∃ P : aux_sym_9762 k F, ∀ f, P'.aux_sym_61 (j f) = P.aux_sym_61 f) ∨ ∀ f, P'.aux_decl_218 0 (j f)) ∧
  (∀ P : aux_sym_9762 k F, ∃! P' : aux_sym_9762 k' F', ∀ f, P'.aux_sym_61 (j f) = P.aux_sym_61 f) ∧
  (∀ (E : AuxNs84 k F) (E' : AuxNs84 k' F'), (∀ P P', (∀ f, P'.aux_sym_61 (j f) = P.aux_sym_61 f) → E' P' = E P) →
    (∀ P', (∀ f, P'.aux_decl_218 0 (j f)) → E' P' = 0) → aux_sym_2217 k' E' = .span k' (j '' aux_sym_2217 k E)) ∧
  ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F) (d' : Derivation ℤ k' k'), AuxNs1031 d a →
    (∀ c, d' (i c) = i (d c)) → ∃ a' : Derivation ℤ F' F', AuxNs1031 d' a' ∧ ∀ f, a' (j f) = j (a f)

def ringHomDef_128 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), AuxNs5990 i j →
  ∀ X : Frame k F, ∃ X' : Frame k' F', X'.x = j X.x ∧ (∀ f, X'.D (j f) = j (X.D f)) ∧
    ∀ n, X'.R n 0 = .span k' (j '' X.R n 0)

def derivationRingHomDef_10 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), AuxNs5990 i j →
  ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F) (d' : Derivation ℤ k' k') (a' : Derivation ℤ F' F'), AuxNs1031 d a →
    AuxNs1031 d' a' → (∀ f, a' (j f) = j (a f)) →
      ((∀ P : aux_sym_9762 k F, P.aux_decl_218 0 (a P.aux_sym_350)) ↔ ∀ P : aux_sym_9762 k' F', P.aux_decl_218 0 (a' P.aux_sym_350)) ∧
      ∀ (X : Frame k F) (X' : Frame k' F'), X'.x = j X.x → ∀ q ∈ X.R 2 0, aux_sym_1211 X' a' (j q) = i (aux_sym_1211 X a q)

def derivationRingHomDef_5 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), AuxNs5990 i j →
  ∀ f : F', (∀ (d' : Derivation ℤ k' k') (a' : Derivation ℤ F' F'), AuxNs1031 d' a' →
    (∀ f₀, a' (j f₀) = 0) → a' f = 0) → f ∈ Set.range j

def auxDef_7923 : Prop := derivationLinIndepRingHomDef ∧ ringHomDef_128 ∧ derivationRingHomDef_10 ∧ derivationRingHomDef_5

def ringHomDef_164 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), AuxNs5990 i j →
  ∀ (σ : k ≃+* k) (τ : k' ≃+* k'), (∀ c, τ (i c) = i (σ c)) → aux_sym_57 F σ → aux_sym_57 F' τ

def AuxNs340 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), AuxNs5990 i j →
  2 ≤ aux_sym_2928 k F → ∀ (σ : k ≃+* k) (j' : F →+* F'), AuxNs5990 (i.comp σ.toRingHom) j' → aux_sym_57 F σ

def auxDef_6647 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (f : F), ∃ s : Finset k,
  ∀ σ : k ≃+* k, (∀ c ∈ s, σ c = c) →
    ∃ j : F ≃+* F, (∀ c, j (algebraMap k F c) = algebraMap k F (σ c)) ∧ j f = f

def ringHomAlgHomComplexDef_16 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [AuxNs699 Ω F] (Ω' F' : Type) [Field Ω']
  [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i : Ω →ₐ[ℂ] Ω') (j : F →+* F'),
  AuxNs5990 i.toRingHom j → ∀ μ ∈ aux_sym_3255 Ω F, ∀ σ : Ω' ≃ₐ[ℂ] Ω', i μ ∈ aux_sym_3255 Ω' F' ∧ (aux_sym_57 F' σ → σ (i μ) = i μ)

def AuxNs408 : Prop := ∀ (A : Type) [CommRing A] [Algebra ℚ A] (a : Derivation ℤ A A), ∃ E : A →+* PowerSeries A,
  ∀ f n, PowerSeries.coeff n (E f) = ((n.factorial : ℚ)⁻¹) • a^[n] f

def AuxNs3684 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [AuxNs699 Ω F], 2 ≤ aux_sym_2928 Ω F →
  ∀ d, aux_sym_9993 d → Flat F d → ∀ μ ∈ aux_sym_3255 Ω F, d μ = 0

def intermediateFieldDerivationAlgHomDef_8 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra ℂ L] [Algebra L Ω] [Algebra ℂ Ω]
  [IsScalarTower ℂ L Ω] (t : Ω), AuxNs311 L t → ∀ (K : IntermediateField ℂ Ω) (r : ℕ),
  Algebra.trdeg ℂ K = (r + 1 : ℕ) → (∃ x ∈ K, Transcendental L x) →
    ∃ (d₀ : Derivation ℤ Ω Ω) (d : Fin r → Derivation ℤ Ω Ω), (d₀ t = 1 ∧ ∀ c, d₀ (algebraMap L Ω c) = 0) ∧
      (∀ i, aux_sym_9993 (d i) ∧ d i t = 0 ∧ ∀ c, ∃ c', d i (algebraMap L Ω c) = algebraMap L Ω c') ∧
      ∀ (c₀ : Ω) (c : Fin r → Ω), (∀ x ∈ K, c₀ * d₀ x + ∑ i, c i * d i x = 0) → c₀ = 0 ∧ c = 0

def AuxNs161 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F) (ι : Type) [Fintype ι]
  (d : ι → Derivation ℤ k k) (a : ι → Derivation ℤ F F), 2 ≤ aux_sym_2928 k F → Fintype.card ι + 3 = 3 * aux_sym_2928 k F →
  (∀ i, AuxNs1031 (d i) (a i)) →
    ((∀ c : ι → k, Flat F (∑ i, c i • d i) → c = 0) ↔ ∀ q ∈ X.R 2 0, (∀ i, aux_sym_1211 X (a i) q = 0) → q = 0)

def algHomDef_17 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F),
  3 ≤ aux_sym_2928 k F → derivationDef_81 X → ∀ j : F ≃ₐ[k] F, j = 1

def AuxNs2800 : Prop := ∀ (g : ℕ) (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], AuxNs4317 Ω F g → 2 ≤ g →
  ∀ σ : Ω ≃+* Ω, (∀ μ ∈ aux_sym_3255 Ω F, σ μ = μ) → aux_sym_57 F σ

def algHomDef_3 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] (t : Ω),
  AuxNs311 L t → ∀ N : AuxNs345 L t, (∀ j : F ≃ₐ[Ω] F, j = 1) → (∀ γ : Ω ≃ₐ[N.1] Ω, aux_sym_57 F γ) →
    ∃ C : AuxNs409 L F t, C.N = N

def intermediateFieldAlgHomDef_7 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] (M E : IntermediateField K Ω),
  (M ≤ E → E.FG → M.FG) ∧ (IsAlgClosed Ω → ∀ x : Ω, (∀ σ : Ω ≃ₐ[E] Ω, σ x = x) → x ∈ E)

def AuxNs5259 : Prop := ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b →
  2 * (aux_sym_277 a b).card = (a - 1) * (b - 1) + 2 * (a + b) ∧ ∃ (c : ℕ × ℕ → ℂ) (Z : Finset (Fin 2 → ℂ)),
    c (b, 0) ≠ 0 ∧ (a - 1) * (b - 1) ≤ 2 * Z.card ∧ ∀ p ∈ Z, auxDef_6742 (aux_sym_3472 a b c) p

def auxDef_4722 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℂ) (p : ι → ℂ),
  (∀ l, MvPolynomial.eval p (f l) = 0) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (_ : IsAlgClosed Ω) (x : ι → Ω)
    (s : ℕ), (∀ l, MvPolynomial.aeval x (f l) = 0) ∧
    (∀ h : MvPolynomial ι ℂ, MvPolynomial.aeval x h = 0 → MvPolynomial.eval p h = 0) ∧
    Algebra.IsAlgebraic (adjoin ℂ (Set.range x)) Ω ∧ Algebra.trdeg ℂ Ω = s ∧ Fintype.card ι ≤ s + Fintype.card κ

def auxDef_12872 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (a b : ℕ) (c : ℕ × ℕ → k),
  2 ≤ a → 2 ≤ b → a.Coprime b → c (b, 0) ≠ 0 →
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : AuxNs699 k F) (x y : F) (P : aux_sym_9762 k F), AuxNs3650 F a b c x y P

def auxDef_12600 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (a b : ℕ) (c : ℕ × ℕ → k)
  (x y : F) (P : aux_sym_9762 k F), 2 ≤ a → 2 ≤ b → a.Coprime b → AuxNs3650 F a b c x y P →
    ∀ Z : Finset (Fin 2 → k), (∀ p ∈ Z, auxDef_6742 (aux_sym_3472 a b c) p) → 2 * (aux_sym_2928 k F + Z.card) ≤ (a - 1) * (b - 1)

def auxDef_13971 : Prop := ∀ g a b : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b → 2 * g ≤ (a - 1) * (b - 1) →
  ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F) (_ : AuxNs699 Ω F) (c : ℕ × ℕ → Ω)
    (x y : F) (P : aux_sym_9762 Ω F) (s : ℕ), AuxNs3650 F a b c x y P ∧ aux_sym_2928 Ω F ≤ g ∧ Algebra.trdeg ℂ Ω = s ∧
      g + a + b ≤ s ∧ Algebra.IsAlgebraic (adjoin ℂ (c '' aux_sym_277 a b)) Ω

def derivationComplexDef_7 : Prop := ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F)
  (_ : AuxNs699 Ω F) (X : Frame Ω F) (s : ℕ), aux_sym_2928 Ω F = g ∧ Algebra.trdeg ℂ Ω = s ∧
    ∀ q ∈ X.R 2 0, (∀ (d : Derivation ℤ Ω Ω) a, aux_sym_9993 d → AuxNs1031 d a → aux_sym_1211 X a q = 0) → q = 0

def derivationComplexDef_11 : Prop := ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F)
  (_ : AuxNs699 Ω F), aux_sym_2928 Ω F = g ∧ Algebra.trdeg ℂ Ω = (3 * g - 3 : ℕ) ∧
    ∀ d : Derivation ℤ Ω Ω, aux_sym_9993 d → Flat F d → d = 0

def derivationRingHomAlgHomDef_2 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [AuxNs699 Ω F], 2 ≤ aux_sym_2928 Ω F →
  Algebra.trdeg ℂ Ω = (3 * aux_sym_2928 Ω F - 3 : ℕ) → (∀ d : Derivation ℤ Ω Ω, aux_sym_9993 d → Flat F d → d = 0) →
  ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[ℂ] Ω')
    (j j' : F →+* F'), AuxNs5990 i.toRingHom j → AuxNs5990 e.toRingHom j' → Set.range i = Set.range e

def AuxNs374 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [AuxNs699 Ω F], 2 ≤ aux_sym_2928 Ω F →
  ∀ σ : ℕ → Ω ≃ₐ[ℂ] Ω, (∀ n, aux_sym_57 F (σ n)) →
    ∃ (Ω' F' : Type) (_ : Field Ω') (_ : Field F') (_ : Algebra ℂ Ω') (_ : Algebra Ω' F') (_ : IsAlgClosed Ω')
      (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), AuxNs5990 i.toRingHom j ∧ AuxNs5990 e.toRingHom j' ∧
        ∀ μ μ', e μ = i μ' → {n | σ n μ = μ'}.Infinite

def auxDef_9446 : Prop := auxDef_10453
def AuxNs1982 : Prop := AuxNs2638 → auxDef_12040
def auxDef_411 : Prop := AuxNs2638 → derivationLinIndepRingHomDef
def auxDef_9357 : Prop := AuxNs2638 → derivationLinIndepRingHomDef → ringHomDef_128
def auxDef_10793 : Prop := AuxNs2638 → derivationLinIndepRingHomDef → ringHomDef_128 → derivationRingHomDef_10
def auxDef_11071 : Prop := AuxNs2638 → auxDef_10453 → derivationLinIndepRingHomDef → derivationRingHomDef_5
def auxDef_2813 : Prop := AuxNs2638 → auxDef_7923 → ringHomDef_164
def auxDef_2207 : Prop := AuxNs2638 → auxDef_10453 → auxDef_7923 → AuxNs340
def auxDef_646 : Prop := AuxNs2638 → auxDef_6647
def auxDef_11413 : Prop := auxDef_7923 → ringHomAlgHomComplexDef_16
def auxDef_3638 : Prop := AuxNs408
def AuxNs1654 : Prop := AuxNs2638 → AuxNs408 → AuxNs3684
def auxDef_2203 : Prop := auxDef_10453 → intermediateFieldDerivationAlgHomDef_8
def auxDef_7162 : Prop := AuxNs2638 → auxDef_126 → AuxNs161
def auxDef_6187 : Prop := AuxNs2638 → auxDef_126 → algHomDef_17
def auxDef_8554 : Prop := AuxNs340 → auxDef_6647 → AuxNs2800
def auxDef_11531 : Prop := AuxNs2638 → auxDef_6647 → algHomDef_3
def auxDef_12963 : Prop := AuxNs2638 → auxDef_126 → Core → auxDef_12040 → auxDef_7923 → ringHomDef_164 → ringHomAlgHomComplexDef_16 → AuxNs3684 → intermediateFieldDerivationAlgHomDef_8 →
  AuxNs161 → algHomDef_17 → AuxNs2800 → algHomDef_3 → AuxNs203
def auxDef_8908 : Prop := intermediateFieldAlgHomDef_7
def auxDef_7859 : Prop := AuxNs2638 → auxDef_126 → auxDef_10453 → auxDef_6647 → ringHomAlgHomComplexDef_16 → AuxNs3684 → intermediateFieldAlgHomDef_7 → complexDef_70
def auxDef_8427 : Prop := AuxNs5259
def auxDef_12213 : Prop := auxDef_4722
def auxDef_10603 : Prop := AuxNs2638 → auxDef_12872
def auxDef_12899 : Prop := AuxNs2638 → auxDef_12600
def auxDef_1829 : Prop := AuxNs5259 → auxDef_4722 → auxDef_12872 → auxDef_12600 → intermediateFieldAlgHomDef_7 → auxDef_13971
def auxDef_10399 : Prop := AuxNs2638 → auxDef_126 → auxDef_10453 → auxDef_13971 → derivationComplexDef_7
def auxDef_2297 : Prop := AuxNs2638 → auxDef_126 → auxDef_10453 → AuxNs161 → derivationComplexDef_7 → derivationComplexDef_11
def auxDef_5264 : Prop := AuxNs2638 → auxDef_126 → auxDef_10453 → auxDef_7923 → AuxNs161 → derivationRingHomAlgHomDef_2
def auxDef_7367 : Prop := AuxNs2638 → AuxNs374
def auxDef_2510 : Prop := AuxNs340 → derivationComplexDef_11 → derivationRingHomAlgHomDef_2 → AuxNs374 → complexDef_291

end aux_sym_5167.AuxNs6291.AuxNs4657
