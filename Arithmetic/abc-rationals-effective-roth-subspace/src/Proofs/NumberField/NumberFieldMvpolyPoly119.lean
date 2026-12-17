import Proofs.MvPolynomial.MvpolyPolyPrime8
import Proofs.Computability.ComputableLe8
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs9

section

noncomputable section
namespace aux_sym_5167.V.AuxNs5038.AuxNs609
open NumberField MvPolynomial TrivSqZeroExt aux_sym_5167.V.aux_sym_7037
open Fintype (card)

def aux_decl_325 {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) (i : Fin d) : A :=
  (∏ a, (Polynomial.X - Polynomial.C (z a))).coeff i

def aux_sym_1606 {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) (i : Fin d) : A :=
  (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (z a))).coeff i

def aux_decl_343 {ι A : Type} [CommRing A] (y v : ι → A) (i : ι) : DualNumber A := inl (y i) + inr (v i)

structure AuxNs5212 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ) : Prop where
  pos : 0 < θ
  le_one : θ ≤ 1
  sum : ∀ (ι : Type) (s : Finset ι) (a : ι → F) (x : ℝ), s.card ≤ B → 0 ≤ x → (∀ i ∈ s, w (a i) ≤ x) →
    θ * w (∑ i ∈ s, a i) ≤ x
  nat : ∀ n : ℕ, 0 < n → n ≤ B → θ ≤ w n

def AuxNs3156 : Prop := ∀ B : ℕ, 0 < B → AuxNs5212 (NormedField.toAbsoluteValue ℂ) B (1 / B) ∧
  ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ), IsNonarchimedean w → AuxNs5212 w B (w B.factorial)

def mvpolyOptionAevalDef_8 : Prop := ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Option τ) ℤ), aux_sym_388 g H →
  ∃ R : MvPolynomial τ ℤ, aux_sym_388 ((2 * (d + g) + 1) ^ 2) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = aux_decl_325 z → aeval y R = ∏ a, aeval (fun o : Option τ => o.elim (z a) y) H

def AuxNs697 : Prop := ∀ (A : Type) [CommRing A],
  (∀ (ι : Type) [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ),
    aeval (aux_decl_343 y v) f = inl (aeval y f) + inr (aux_sym_6637 y v f)) ∧
  ∀ (d : ℕ) (z β : Fin d → A), aux_decl_325 (aux_decl_343 z β) = aux_decl_343 (aux_decl_325 z) (aux_sym_1606 z β)

def AuxNs2880 : Prop := ∀ (F S σ : Type) [Field F] [Fintype S] [DecidableEq S] [Fintype σ] (w : AbsoluteValue F ℝ)
  (B : ℕ) (θ Λ : ℝ) (a b : S → σ → F) (T : σ → F) (M : S → ℝ) (s₀ : S), AuxNs5212 w B θ → card σ ^ card S ≤ B → 0 ≤ Λ →
  (∀ s, 0 ≤ M s) → (∀ α, w ((∏ s, ∑ p, C (aux_decl_343 (a s) (b s) p) * X p).coeff α).snd ≤
    Λ * w ((∏ s, ∑ p, C (aux_decl_343 (a s) (b s) p) * X p).coeff α).fst) →
  (∀ s p, w (a s p * T p) ≤ M s) → ∑ p, a s₀ p * T p = 0 →
    θ ^ 2 * (w (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, w (∑ p, a s p * T p)) ≤ Λ * ∏ s, M s

def AuxNs308 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (B d : ℕ) (θ : ℝ) (z : Fin d → F)
  (s : Fin d → Fin d), AuxNs5212 w B θ → d.factorial + 2 ≤ B → Function.Injective z → s ≠ id →
    ∃ a b, θ ^ (d.factorial + 3) ≤ w ((z a - z b)⁻¹ * (z (s a) - z (s b) - (z a - z b)))

def AuxNs4155 : Prop := ∀ (F S P : Type) [Field F] [Fintype S] [Fintype P] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ)
  (c : S → P → F), AuxNs5212 w B θ → card S + 2 ≤ B →
    ∃ t : P → ℕ, (∀ p, t p ≤ card S ^ 2) ∧ ∀ s p, θ ^ (3 * card S) * w (c s p) ≤ w (∑ r, t r * c s r)

def AuxNs6643 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (d : ℕ) (q : ℝ) (z β : Fin d → F),
  IsNonarchimedean w → 1 < q → (∀ n : ℕ, 0 < n → n ≤ d → w n = 1) → (∀ a, w (z a) ≤ 1) →
  (∀ i, w (aux_sym_1606 z β i) ≤ 1) → (∀ a b, w (β a - β b) ≤ q * w (z a - z b)) → ∀ a, w (β a) < q

def AuxNs4810 : Prop := ∀ (d : ℕ) (P : Polynomial ℚ) (v : Fin d → ℚ), P.Separable → ∃ R : Polynomial ℚ,
  ∀ (F : Type) [Field F] [CharZero F] (z : Fin d → F),
    P.map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a)) →
      (aux_sym_1606 z fun a => Polynomial.aeval (z a) R) = fun i => (v i : F)

def numberFieldPolyRingHomDef_4 : Prop := ∀ (x : ℂ) (d : ℕ), IsIntegral ℚ x → (minpoly ℚ x).natDegree = d →
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : F →+* ℂ) (z : Fin d → F), Function.Injective z ∧
    (minpoly ℚ x).map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a))

variable (G : ℕ → ℕ)

def mvpolyAevalProdDef_2 : Prop := ∀ (g d k : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ), d + k ≤ g →
  aux_sym_388 g H → ∃ R : MvPolynomial τ ℤ, aux_sym_388 (G g) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = aux_decl_325 z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H

def mvpolyCardCoeffDef : Prop := ∀ (g d : ℕ) (σ : Type) [Fintype σ] (x : σ → MvPolynomial (Fin d) ℤ), d + card σ ≤ g →
  (∀ p, aux_sym_388 g (x p)) → ∃ f : (σ →₀ ℕ) → MvPolynomial (Fin d) ℤ, (∀ α, aux_sym_388 (G g) (f α)) ∧
    ∀ (A : Type) [CommRing A] (z : Fin d → A) (α : σ →₀ ℕ),
      aeval (aux_decl_325 z) (f α) = (∏ s : Fin d → Fin d, ∑ p, C (aeval (z ∘ s) (x p)) * X p).coeff α

def mvpolyAevalDef_84 : Prop := ∀ (g d : ℕ) (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F)
  (x : MvPolynomial (Fin d) ℤ) (r : F), d ≤ g → aux_sym_388 g x → AuxNs5212 w (G g) θ → Function.Injective z → 0 ≤ Λ →
  (∀ f, aux_sym_388 (G g) f → w (aux_sym_6637 (aux_decl_325 z) (aux_sym_1606 z β) f) ≤ Λ * w (aeval (aux_decl_325 z) f)) →
    w (r * aeval z x) ≤ 1 → θ ^ G g * w (r * aux_sym_6637 z β x) ≤ Λ

def numberFieldPolyRingHomDef_2 : Prop := ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d), d ≤ g → Function.Injective z → (∀ b, IsIntegral ℤ (z b)) →
  aux_sym_4781.AuxNs2405.polyPrimeComplexDef m (τ (z a)) → (aux_decl_325 z = fun i => (e i : F)) →
  ((aux_sym_1606 z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ f, aux_sym_388 (G g) f → mvpolyPrimeAevalDef_13 (m * (G g).factorial) e v f) →
    IsIntegral ℤ (((G g).factorial : F) * Polynomial.aeval (z a) R)

def AuxNs6796 : Prop := AuxNs3435 → mvpolyOptionAevalDef_8
def AuxNs4875 : Prop := AuxNs3435 → mvpolyOptionAevalDef_8 → ∀ G G', AuxNs156 1 G G' → mvpolyAevalProdDef_2 G'
def AuxNs3373 : Prop := AuxNs3435 → ∀ G G', Lift G G' → mvpolyAevalProdDef_2 G → mvpolyCardCoeffDef G'
def AuxNs3162 : Prop := AuxNs3435 → AuxNs697 → AuxNs2880 → AuxNs308 → AuxNs4155 → ∀ G G', Lift G G' →
  mvpolyCardCoeffDef G → mvpolyAevalDef_84 G'
def AuxNs879 : Prop := AuxNs3435 → aux_sym_4781.AuxNs2616.aux_sym_340.AuxNs5228 → aux_sym_4781.AuxNs2405.numberFieldPlacePolyDef_10 → AuxNs3156 → AuxNs6643 →
  ∀ G G', Lift G G' → mvpolyAevalDef_84 G → numberFieldPolyRingHomDef_2 G'
def AuxNs3907 : Prop := AuxNs3435 → AuxNs3156 → AuxNs4810 → numberFieldPolyRingHomDef_4 → ∀ G G', Lift G G' →
  mvpolyAevalDef_84 G → numberFieldPolyRingHomDef_2 G → polyComplexCoeffDef_5 G'

structure AuxNs5867 : Prop where
  aux_sym_939 : AuxNs3156
  roots : AuxNs6796
  dual : AuxNs697
  product : AuxNs2880
  separation : AuxNs308
  vector : AuxNs4155
  strict : AuxNs6643
  aux_sym_1606 : AuxNs4810
  split : numberFieldPolyRingHomDef_4
  maps : AuxNs4875
  aux_sym_4807 : AuxNs3373
  speed : AuxNs3162
  integral : AuxNs879
  aux_sym_2534 : AuxNs3907

end aux_sym_5167.V.AuxNs5038.AuxNs609
