import Proofs.IntermediateField.IntermediateFieldValuationDerivation16
import Proofs.IntermediateField.IntermediateFieldSubmoduleRingHom2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero5
import Proofs.NumberField.NumberFieldPlaceValuation
import Proofs.NumberField.NumberFieldPlaceFinrank14
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe6

set_option autoImplicit false
noncomputable section
namespace aux_sym_3197
open IntermediateField AuxNs aux_sym_10583 aux_sym_9017 GT Set NumberField Module Height
open Real (log posLog)
section aux_sym_4681
variable {k E F : Type} [Field k] [Field E] [Algebra k E] [Field F]
def AuxNs6116 (v : aux_sym_9762 k E) (ζ : E) : Prop := v.aux_sym_61 ζ < 0 ∧ ∀ v' : aux_sym_9762 k E, v' ≠ v → v'.aux_sym_10637 ζ 0
variable (k) in
def AuxStruct24 (t ω : E) (d : ℕ) : Prop := ∀ v : aux_sym_9762 k E, v.aux_sym_10637 ω (d * min (v.aux_sym_61 t) 0)
def lam (ζ : aux_sym_9762 k E → E) (p : E → F) (w : AbsoluteValue F ℝ) (v : aux_sym_9762 k E) : ℝ := posLog (w (p (ζ v))) / (-v.aux_sym_61 (ζ v) : ℤ)
def aux_sym_4554 [NumberField F] (ζ : aux_sym_9762 k E → E) (p : E → F) (v : aux_sym_9762 k E) : ℝ := logHeight₁ (p (ζ v)) / (-v.aux_sym_61 (ζ v) : ℤ)
open Classical in
def aux_decl_367 {σ : Type} (j : E) (u : σ → E) (v : aux_sym_9762 k E) : ℤ := -v.aux_sym_61 j - if ∃ i, v.aux_sym_61 (u i) ≠ 0 then 1 else 0
def aux_sym_6700 {B σ : Type} [NumberField F] (p : E → F) (j : B → E) (u : B → σ → E) (a : InfinitePlace F → B) (b : FinitePlace F → B) : ℝ :=
  aux_sym_5526 (fun w => log (aux_sym_2804 w)) (p ∘ j) (fun β i => p (u β i)) a b
variable (k E)
def aux_sym_7087 (q : ∀ (F : Type) [Field F], (E → F) → AbsoluteValue F ℝ → ℝ → ℝ → Prop) : Prop := ∃ (G : Finset E) (T : Finset k) (C : ℕ),
  ∀ (F : Type) [Field F] (p : E → F) (w : AbsoluteValue F ℝ), aux_sym_3628 ℤ G p → (IsNonarchimedean w ∨ w 2 = 2) →
    q F p w C (C * (posLog (w 2) + ∑ c ∈ T, posLog (w (p (algebraMap k E c)))))
def AuxNs3832 (q : ∀ (F : Type) [Field F] [NumberField F], (E → F) → ℝ → Prop) : Prop := ∃ (G : Finset E) (T : Finset k) (C : ℕ),
  ∀ (F : Type) [Field F] [NumberField F] (p : E → F), aux_sym_3628 ℤ G p → q F p (C * (finrank ℚ F + ∑ c ∈ T, logHeight₁ (p (algebraMap k E c))))
end aux_sym_4681
def auxDef_9058 (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], Prop) : Prop :=
  ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [AuxNs699 k E], q k E
def auxDef_11751 (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], E → Prop) : Prop := auxDef_9058 fun k E _ _ _ => ∀ t : E, Transcendental k t → q k E t
def AuxNs4721 (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] (q : ℕ → ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (R → E) → ℕ → Prop) : Prop :=
  ∃ (G : Finset R) (T : Finset Ω) (C : ℕ), auxDef_9058 fun k E _ _ _ => ∀ p : R → E, aux_sym_3628 ℤ G p → q C k E p (∑ c ∈ T, aux_sym_377 k (p (algebraMap Ω R c)))

def linIndepSumDef : Prop := auxDef_11751 fun k E _ _ _ t => ∀ (ω : Fin (aux_sym_377 k t) → E) (d : Fin (aux_sym_377 k t) → ℕ), LinearIndependent k⟮t⟯ ω → (∀ j, AuxStruct24 k t (ω j) (d j)) →
  ∀ D : aux_sym_9762 k E →₀ ℕ, ∃ f : Fin (D.degree + aux_sym_377 k t - ∑ j, d j) → E, LinearIndependent k f ∧ ∀ i (v : aux_sym_9762 k E), v.aux_sym_10637 (f i) (-D v)
def auxDef_9049 : Prop := auxDef_9058 fun k E _ _ _ => (∀ D : aux_sym_9762 k E →₀ ℕ, (∃ f : Fin (D.degree + 1 - aux_sym_2928 k E) → E, LinearIndependent k f ∧ ∀ i (v : aux_sym_9762 k E), v.aux_sym_10637 (f i) (-D v)) ∧
    (∀ n (f : Fin n → E), LinearIndependent k f → (∀ i (v : aux_sym_9762 k E), v.aux_sym_10637 (f i) (-D v)) → n ≤ D.degree + 1) ∧
    ∀ D' : aux_sym_9762 k E →₀ ℕ, aux_sym_2928 k E + D'.degree ≤ D.degree → ∃ f ≠ (0 : E), ∀ v : aux_sym_9762 k E, v.aux_sym_10637 f (D' v - D v)) ∧
  (∀ v : aux_sym_9762 k E, ∃ ζ, AuxNs6116 v ζ ∧ aux_sym_377 k ζ ≤ aux_sym_2928 k E + 1) ∧ ∀ t : E, Transcendental k t → ∀ (ω : Fin (aux_sym_377 k t) → E) (d : Fin (aux_sym_377 k t) → ℕ),
    LinearIndependent k⟮t⟯ ω → (∀ j, AuxStruct24 k t (ω j) (d j)) → aux_sym_2928 k E + aux_sym_377 k t ≤ ∑ j, d j + 1
def auxDef_12687 : Prop := auxDef_11751 fun k E _ _ _ t => ∃ (ω : Fin (aux_sym_377 k t) → E) (d : Fin (aux_sym_377 k t) → ℕ), LinearIndependent k⟮t⟯ ω ∧ (∀ j, AuxStruct24 k t (ω j) (d j)) ∧
  ∑ j, d j + 1 ≤ aux_sym_2928 k E + aux_sym_377 k t ∧ ∀ r f, AuxStruct24 k t f r → ∃ c : Fin (aux_sym_377 k t) → Polynomial k, f = ∑ j, Polynomial.aeval t (c j) * ω j ∧ ∀ j, c j ≠ 0 → (c j).natDegree + d j ≤ r
def auxDef_8236 : Prop := auxDef_11751 fun k E _ _ _ t => ∀ a d, AuxStruct24 k t a d → ∃ τ : Polynomial k, τ.natDegree ≤ d ∧ (Algebra.trace k⟮t⟯ E a : E) = Polynomial.aeval t τ
def auxDef_13383 : Prop := auxDef_9058 fun k E _ _ _ => ∀ S : Finset (aux_sym_9762 k E), 2 * aux_sym_2928 k E + S.card ≤ 2 → ∃ (E' : Type) (_ : Field E') (_ : Algebra k E') (_ : AuxNs699 k E')
  (φ : E →ₐ[k] E') (S' : Finset (aux_sym_9762 k E')), aux_sym_332 φ = 2 ∧ 2 * aux_sym_2928 k E' + S'.card ≤ 2 ∧ ∀ v ∈ S, ∀ w : aux_sym_9762 k E', (∀ u, v.aux_sym_10637 u 0 → w.aux_sym_10637 (φ u) 0) → w ∈ S'
def aux_sym_8992 : Prop := auxDef_9058 fun k E _ _ _ => aux_sym_4076 k E = 2 - 2 * aux_sym_2928 k E

def AuxNs2474 : Prop := auxDef_9058 fun k E _ _ _ => ∀ (Y : Finset E) (a : E), (∀ v : aux_sym_9762 k E, (∀ y ∈ Y, v.aux_sym_10637 y 0) → v.aux_sym_10637 a 0) →
  aux_sym_7087 k E fun _ _ p w C e => posLog (w (p a)) ≤ C * ∑ y ∈ Y, posLog (w (p y)) + e
def auxDef_6830 (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (aux_sym_9762 k E → E) → Prop) : Prop := auxDef_9058 fun k E _ _ _ => ∀ ζ, (∀ v, AuxNs6116 v (ζ v)) → q k E ζ
def aux_sym_672 : Prop := auxDef_6830 fun k E _ _ _ ζ => ∀ (S : Finset (aux_sym_9762 k E)) (Y : Finset E), (∀ f ∈ Y, f ≠ 0 ∧ ∀ v ∉ S, v.aux_sym_61 f = 0) → aux_sym_7087 k E fun _ _ p w _ e =>
  (∀ f ∈ Y, p f ≠ 0 ∧ |log (w (p f)) + ∑ v ∈ S, v.aux_sym_61 f * lam ζ p w v| ≤ e) ∧ ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → min (lam ζ p w v) (lam ζ p w v') ≤ e
def auxDef_11889 : Prop := auxDef_6830 fun k E _ _ _ ζ => ∀ (v₀ v : aux_sym_9762 k E) (y : E), ∀ δ > (0 : ℝ), AuxNs3832 k E fun _ _ _ p e =>
  |aux_sym_4554 ζ p v - aux_sym_4554 ζ p v₀| ≤ δ * aux_sym_4554 ζ p v₀ + e ∧ |logHeight₁ (p y) - aux_sym_377 k y * aux_sym_4554 ζ p v₀| ≤ δ * aux_sym_4554 ζ p v₀ + e
def finsetSumDef_130 : Prop := auxDef_6830 fun k E _ _ _ ζ => ∀ (B σ : Type) [Fintype B] [Fintype σ] (j : B → E) (u : B → σ → E) (b : aux_sym_9762 k E → B) (S : Finset (aux_sym_9762 k E)),
  (∀ β, j β ≠ 0 ∧ (∀ i, u β i ≠ 0) ∧ ∀ v ∉ S, v.aux_sym_61 (j β) = 0 ∧ ∀ i, v.aux_sym_61 (u β i) = 0) → AuxNs3832 k E fun _ _ _ p e =>
    ∃ a b', ∑ v ∈ S, aux_decl_367 (j (b v)) (u (b v)) v * aux_sym_4554 ζ p v ≤ aux_sym_6700 p j u a b' + e
def auxDef_9491 : Prop := ∀ (F₀ : Type) [Field F₀] [NumberField F₀] (n : ℕ) (M : ℝ), 0 < n → ∃ C : ℝ, ∀ (A : Type) [CommRing A] [Algebra F₀ A] (ω : Basis (Fin n) F₀ A) (r : Fin n → ℝ),
  (∀ i, IsIntegral ℤ (ω i) ∧ 1 ≤ r i) → Algebra.discr F₀ ω ≠ 0 → (∀ (s : F₀ →+* ℂ) i j, ‖s (Algebra.trace F₀ A (ω i * ω j))‖ ≤ M * (r i * r j)) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F₀ F) (_ : A →ₐ[F₀] F), finrank F₀ F ≤ n ∧
      n * log |(discr F : ℝ)| ≤ finrank ℚ F * (2 * ∑ i, log (r i) + C)
def auxDef_2992 : Prop := auxDef_11751 fun k E _ _ _ t => ∀ (G : Finset E) (T : Finset k), ∃ C b₀ : ℕ, ∀ b ≥ b₀, ∃ (F : Type) (_ : Field F) (_ : NumberField F) (p : E → F),
  aux_sym_3628 ℤ G p ∧ p t = b ∧ finrank ℚ F ≤ C ∧ (∀ c ∈ T, logHeight₁ (p (algebraMap k E c)) ≤ C) ∧
    aux_sym_377 k t * log |(discr F : ℝ)| ≤ finrank ℚ F * (2 * (aux_sym_2928 k E + aux_sym_377 k t - 1 : ℕ) * log b + C)
def aux_sym_10769 : Prop := auxDef_9058 fun k E _ _ _ => ∀ (B σ ι : Type) [Fintype B] [Fintype σ] [Fintype ι] (j : B → E) (u : B → σ → E) (y : ι → E) (e : ι → ℝ) (C : ℕ) (c : ℕ → ℝ)
  (G : Finset E), (∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) → (∀ (F : Type) [Field F] [NumberField F] (p : E → F), aux_sym_3628 ℤ G p → ∀ a b,
    aux_sym_6700 p j u a b ≤ ∑ i, e i * logHeight₁ (p (y i)) + c (finrank ℚ F) + C * log |(discr F : ℝ)|) →
  ∀ b : aux_sym_9762 k E → B, (∑ᶠ v, aux_decl_367 (j (b v)) (u (b v)) v : ℤ) ≤ ∑ i, e i * aux_sym_377 k (y i) + 4 * C * aux_sym_2928 k E

def auxDef_4789 (q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] (n : ℕ), (Fin n → R) → (Fin n → Derivation Ω R R) → Prop) : Prop :=
  auxDef_959 fun Ω R _ _ _ => ∀ n z D, AuxNs985 z D → q Ω R n z D
def numberFieldFinrankDef_81 : Prop := auxDef_4789 fun Ω R _ _ _ n z D => ∀ (B : Type) [Fintype B] (u : B → Fin n → R), (∀ β, auxDef_7729 D (u β) ≠ 0) → ∀ ε > (0 : ℝ),
  ∃ (G : Finset R) (T : Finset Ω) (C : ℕ) (c : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (p : R → F), aux_sym_3628 ℤ G p → ∀ a b,
    aux_sym_6700 p (fun β => auxDef_7729 D (u β)) u a b ≤ ε * ∑ i, (logHeight₁ (p (z i)) + ∑ β, logHeight₁ (p (u β i))) +
      C * ∑ t ∈ T, logHeight₁ (p (algebraMap Ω R t)) + c (finrank ℚ F) + C * log |(discr F : ℝ)|
def sumDef_91 : Prop := auxDef_959 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (s : ι → R) (y : R), IsAlgebraic (adjoin Ω (range s)) y →
  AuxNs4721 Ω R fun C k _ _ _ _ p h => aux_sym_377 k (p y) ≤ C * (∑ i, aux_sym_377 k (p (s i)) + h)
def sumDef_182 : Prop := auxDef_4789 fun Ω R _ _ _ n z D => ∀ (B : Type) [Fintype B] (u : B → Fin n → R), (∀ β, auxDef_7729 D (u β) ≠ 0) → ∀ ε > (0 : ℝ), AuxNs4721 Ω R fun C k E _ _ _ p h =>
  ∀ b : aux_sym_9762 k E → B, (∑ᶠ v, aux_decl_367 (p (auxDef_7729 D (u (b v)))) (p ∘ u (b v)) v : ℤ) ≤ ε * ∑ i, aux_sym_377 k (p (z i)) + C * (aux_sym_2928 k E + h)
def auxDef_8621 : Prop := ∀ (R E : Type) [Field R] [Field E] (G : Finset R) (p : R → E) (V : ValuationSubring E), aux_sym_3628 ℤ G p → ∃ O : ValuationSubring R,
  ∀ a ∈ Algebra.adjoin ℤ (G : Set R), ∀ a' ∈ Algebra.adjoin ℤ (G : Set R), p a' ≠ 0 → (O.valuation a ≤ O.valuation a' ↔ V.valuation (p a) ≤ V.valuation (p a'))
def auxDef_2600 : Prop := auxDef_959 fun Ω R _ _ _ => (∀ (A : Type) (q : A → ValuationSubring R → Prop), (∀ a, ∃ Y : Finset R, ∀ O O', (∀ y ∈ Y, y ∈ O ↔ y ∈ O') → q a O → q a O') →
    (∀ O, Over Ω O → ∃ a, q a O) → ∃ (U : Finset A) (T : Finset Ω), ∀ O, (∀ c ∈ T, algebraMap Ω R c ∈ O) → ∃ a ∈ U, q a O) ∧
  ∀ (ι : Type) [Fintype ι] (y : ι → R) (f : R), (∀ O, Over Ω O → O.valuation f ≤ aux_sym_9734 O y) →
    ∃ T : Finset Ω, ∀ O : ValuationSubring R, O.valuation f ≤ aux_sym_9017.ht (fun c : T => algebraMap Ω R c) O * aux_sym_9734 O y
def auxDef_5933 : Prop := auxDef_4789 fun Ω R _ _ _ _ _ D => ∀ m > 0, ∀ (ι : Type) [Fintype ι] (s : ι → R) c g, AuxStruct77 D m (fun O => aux_sym_9017.ht s O ^ c) g →
  ∀ O, Over Ω O → (∀ i, s i ∈ O) → aux_sym_6738 D O m g 1
def auxDef_1665 (q : ∀ (Ω R ι α : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] [Fintype α] (n : ℕ), (Fin n → R) → (Fin n → Derivation Ω R R) → Set ι → (ι → R) → ι →
    ℕ → (α → R) → Prop) : Prop := auxDef_4789 fun Ω R _ _ _ n z D => ∀ (ι α : Type) [Fintype ι] [Fintype α] J x j₀, j₀ ∈ J → x j₀ ≠ 0 → ∀ m > 0, ∀ a ≠ 0, q Ω R ι α n z D J x j₀ m a
def auxDef_11717 : Prop := auxDef_1665 fun Ω R _ _ _ _ _ _ _ n _ D J x j₀ m a => ∀ f, AuxNs376 D J x m a f → ∀ A > 0, ∀ O, Over Ω O → ∃ u : Fin n → R, auxDef_7729 D u ≠ 0 ∧
  (aux_sym_10349 J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧ O.valuation (f ^ A * x j₀) ≤ (aux_sym_9734 O a * O.valuation (auxDef_7729 D u) ^ m) ^ A * aux_sym_9734 O x
def sumDef_11 : Prop := auxDef_1665 fun Ω R _ _ _ _ _ _ _ _ z D J x _ m a => ∀ s (f : Fin s → R), (∀ i, AuxNs376 D J x m a (f i)) → ∀ ε > (0 : ℝ), AuxNs4721 Ω R fun C k E _ _ _ p h =>
  (AuxNs.ht k (p ∘ f) : ℝ) ≤ m * aux_decl_297 k J (p ∘ x) + AuxNs.ht k (p ∘ a) + ε * (AuxNs.ht k (p ∘ x) + ∑ i, aux_sym_377 k (p (z i))) + C * (aux_sym_2928 k E + h)
def auxDef_10897 : Prop := auxDef_959 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → derivationDef_12 Ω J x →
  AuxNs4721 Ω R fun C k E _ _ _ p h => AuxNs.ht k (p ∘ x) ≤ (C * (2 * aux_sym_2928 k E + aux_decl_297 k J (p ∘ x) - 2 + h) : ℕ)
def auxDef_6207 : Prop := auxDef_959 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (x : ι → R), derivationDef_12 Ω univ x ↔ auxDef_13048 Ω R
def auxDef_12445 : Prop := sumDef_91 → (sumDef_11 → aux_sym_5681) ∧ (auxDef_10897 → auxDef_8874)
def auxDef_6783 : Prop := auxDef_6731 → algHomDef_39 → auxDef_6207 → auxDef_10897 → AuxNs5459
def auxDef_13510 : Prop := auxDef_12162 → aux_sym_5681 → auxDef_218
end aux_sym_3197
