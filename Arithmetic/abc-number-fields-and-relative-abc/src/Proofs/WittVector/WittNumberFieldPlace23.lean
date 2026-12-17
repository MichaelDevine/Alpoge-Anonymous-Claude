import Proofs.NumberField.NumberFieldPlaceMvpoly133

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs5676 aux_sym_311 auxDef_230)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 numberFieldSumDef_3)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open aux_sym_4157 (ht)
open Fintype (card)

def submoduleDef_112 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) {κ S : Type} [CommRing S] [Algebra K S]
    (r : aux_sym_3628 p κ S) : Submodule K S :=
  (submoduleDef_52 p (fun _ : κ => n) K 1 1 ⊓ submoduleDef_45 p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def AuxNs232 {K S φ : Type} [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S) (𝓕 : ℕ → φ → Submodule K S)
    (len : ℕ) : Prop := ∃ 𝒞 : ℕ → Submodule K S, 𝒞 0 = ⊥ ∧
  (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ f, 𝒞 (a + 1) ≤ 𝓕 a f ⊔ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪

structure AuxNs5089 (γ ι ζ φ μ κ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  z : μ → φ → ζ → MvPolynomial (γ ⊕ ι) ℤ
  β : μ → φ → MvPolynomial (γ ⊕ ι) ℤ
  ρ : κ → MvPolynomial (γ ⊕ ι) ℤ

namespace AuxNs5089
variable {γ ι ζ φ μ κ : Type} (𝒜 : AuxNs5089 γ ι ζ φ μ κ)
def AuxNs32 (g : ℕ) : Prop :=
  aux_sym_388 g 𝒜.D ∧ (∀ j f i, aux_sym_388 g (𝒜.z j f i)) ∧ (∀ j f, aux_sym_388 g (𝒜.β j f)) ∧ ∀ i, aux_sym_388 g (𝒜.ρ i)
def AuxNs334 (j : μ) : aux_sym_280 γ ι ζ φ :=
  ⟨𝒜.D, Polynomial.X, fun f i => Polynomial.C (𝒜.z j f i), fun f => Polynomial.C (𝒜.β j f), Polynomial.monic_X⟩
def wittSubmoduleAlgHomDef (p : ℕ) [Fact p.Prime] (n k len : ℕ) (aux_sym_425 : ℕ → μ) (c : γ → AuxNs265 p) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (aux_sym_7932 p) S] (x : aux_sym_3628 p ι S) (E : WittVector p S),
    let val := aux_sym_636 (fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)) x
    val 𝒜.D * E = 1 → AuxNs232 (submoduleDef_114 p (aux_sym_7932 p) n (fun o : Option ι => o.elim E x) k)
      (submoduleDef_112 p (aux_sym_7932 p) n k fun i => val (𝒜.ρ i))
      (fun a f => Submodule.span (aux_sym_7932 p) {(E * val (𝒜.β (aux_sym_425 a) f)).coeff 0 ^ p ^ (n - 1)} *
        submoduleDef_114 p (aux_sym_7932 p) n (fun i => E * val (𝒜.z (aux_sym_425 a) f i)) k) len
end AuxNs5089

section System
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {α β κ : Type} (den : MvPolynomial α (AuxNs265 p)) (num : β → MvPolynomial α (AuxNs265 p))
  (ρ : κ → MvPolynomial α (AuxNs265 p))
def auxDef_5240 (u : ℕ → α) (τ : α ⊕ β → ℝ) (γ : ℕ → ℝ) (k len : ℕ) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (aux_sym_7932 p) S] (x : aux_sym_3628 p (α ⊕ β) S) (E : WittVector p S),
    wittMvpolyRingHomDef p (aux_sym_7932 p) (x ∘ .inl) den * E = 1 → (∀ l, x (.inr l) = E * wittMvpolyRingHomDef p (aux_sym_7932 p) (x ∘ .inl) (num l)) →
    let 𝒪 := submoduleDef_114 p (aux_sym_7932 p) n (fun o : Option α => o.elim E (x ∘ .inl)) k
    let 𝓡 := submoduleDef_112 p (aux_sym_7932 p) n k fun i => wittMvpolyRingHomDef p (aux_sym_7932 p) (x ∘ .inl) (ρ i)
    ∃ 𝒞 : ℕ → Submodule (aux_sym_7932 p) S, 𝒞 0 = ⊥ ∧ (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ q ∈ 𝒞 (a + 1),
      ∃ P R : AuxNs536 (aux_sym_7932 p) n (α ⊕ β), P ∈ submoduleDef_45 p _ _ τ (γ a) ∧ P ∈ submoduleDef_45 p _ _ 1 k ∧ R ∈ submoduleDef_45 p _ _ 1 k ∧
        q ∈ Submodule.span (aux_sym_7932 p) {ev (aux_sym_7932 p) _ x P} * 𝒪 ⊔ (𝒞 a ⊔ 𝓡) * 𝒪 ∧
        ev (aux_sym_7932 p) _ x (P - coeffDef_24 p (aux_sym_7932 p) n (u a) * R) ∈ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪
end System

def mvpolyOptionDef_24 {α β κ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) : Option (β ⊕ κ) → MvPolynomial ((α ⊕ β) ⊕ Bool) R
  | some (.inl l) => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | some (.inr i) => rename (.inl ∘ .inl) (ρ i)
  | none => X (.inr true) - (1 + X (.inr false) * rename (.inl ∘ .inl) den)

def AuxNs4162 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β S : Type) [Field K] [CharP K p] [Field S] [Algebra K S] (n : ℕ)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (x : aux_sym_3628 p (α ⊕ β) S)
  (A : AuxNs536 K n (α ⊕ β)), 0 < n → Function.Injective (ev K (fun _ : α => n) (x ∘ .inl)) →
  (wittMvpolyRingHomDef p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, wittMvpolyRingHomDef p K (x ∘ .inl) den * x (.inr l) = wittMvpolyRingHomDef p K (x ∘ .inl) (num l)) → ev K _ x A = 0 →
    auxDef_2247 p K n den num A

def mvpolyPrimeCoeffDef_7 : Prop := ∀ (N n k H len t c : ℕ), 0 < n → c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 →
  ∀ k' ≥ c ^ 3, ∀ (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ]
    (den : MvPolynomial α (AuxNs265 p)) (num : β → MvPolynomial α (AuxNs265 p)) (ρ : κ → MvPolynomial α (AuxNs265 p)) (u : ℕ → α)
    (τ : (α ⊕ β) ⊕ Bool → ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) →
    (∀ i, (ρ i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → auxDef_5240 p n den num ρ u (τ ∘ .inl) γ k len →
    ∀ x : (α ⊕ β) ⊕ Bool → AuxNs265 p, (∀ i, eval x (mvpolyOptionDef_24 den num ρ i) = 0) →
      mvpolyPrimeDef_17 p n (3 * len) k' x (mvpolyOptionDef_24 den num ρ)
        (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
        (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1) τ
        (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ (j / 3) + (t * (n * N + N + 1) : ℕ) else c) →
      (eval (fun l => x (.inl (.inl l))) den).coeff 0 = 0

variable (G : ℕ → ℕ)
def numberFieldMvpolyRingHomDef_12 : Prop := ∀ (γ α β κ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype κ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (u : ℕ → α)
  (n len y g : ℕ), 0 < n → n + len + card α + card β + card κ ≤ y → y ≤ g → aux_sym_388 g den → (∀ l, aux_sym_388 g (num l)) →
  (∀ i, aux_sym_388 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (γ' : ℕ → ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldMvpolyStruct den num g (G y) (1 / (g + 2) ^ G y) J c z τ M → (∀ i, aux_sym_636 c (z ∘ .inl) (ρ i) = 0) →
    (∀ a < len, 0 ≤ γ' a ∧ (γ' a + 1 / g) * J ≤ aux_sym_4393 (z (.inl (u a)))) →
    ¬ ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* AuxNs265 p), g < p → IsUnit (s M) →
      auxDef_5240 p n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) (fun i => specialize (s ∘ c) (ρ i)) u τ γ'
        g len

def aux_sym_268 {γ ι φ μ : Type} (j : μ) : Option γ ⊕ aux_sym_311 ι φ → Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) :=
  Sum.map id (Sum.map id fun w => (j, w))

def mvpolyPrimeFinsetDef_2 : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ] (𝒜 : AuxNs5089 γ ι ζ φ μ κ) (n k len g : ℕ) (aux_sym_425 : ℕ → μ) (den cof : μ → _) (num : μ → _)
  (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ), 0 < n →
  (∀ j, AuxNs5676 (𝒜.AuxNs334 j) (n * k) 0 (den j) (cof j) (num j)) → n + k + card φ + card μ ≤ g → 𝒜.AuxNs32 g →
  (∀ j, aux_sym_388 g (den j) ∧ aux_sym_388 g (cof j) ∧ ∀ l, aux_sym_388 g (num j l)) →
  (∀ (R : Type) [CommRing R] c' x (c : γ → R) (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
    (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
    ∀ i, aux_sym_636 c' x (ρ' i) = (c' none * x (.inl none)) ^ g * aux_sym_636 c t (𝒜.ρ i)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → AuxNs265 p) (c : γ → AuxNs265 p), (∀ a, c' (some a) = c' none * c a) →
    𝒜.wittSubmoduleAlgHomDef p n k len aux_sym_425 c → ∀ (τ : _ ⊕ μ × auxDef_230 ζ φ → ℝ) (s s' : μ → ℝ), (∀ j, 0 ≤ s j ∧ ∀ f,
      τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧
        ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j) → ∀ k' ≥ G g,
    auxDef_5240 p n (specialize c' (∏ j, rename (aux_sym_268 j) (den j)))
      (fun l => specialize c' (rename (aux_sym_268 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (aux_sym_268 j) (den j)))
      (fun i => specialize c' (ρ' i)) (fun a => .inr (aux_sym_425 a, .inr 0)) τ
      (fun a => τ (.inl (.inr (aux_sym_425 a, .inr 1))) + s' (aux_sym_425 a) + (n * k : ℕ) * s (aux_sym_425 a)) k' len

def numberFieldPlaceFinrankDef_80 : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [Fintype κ]
  [Nonempty μ] (𝒜 : AuxNs5089 γ ι ζ φ μ κ) (n len y g : ℕ) (aux_sym_425 : ℕ → μ), 0 < n →
  n + len + card ι + card κ + card μ * (card φ + 1) * (card ζ + 1) ≤ y → y ≤ g → card γ ≤ g → 𝒜.AuxNs32 g →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, 𝒜.wittSubmoduleAlgHomDef p n g len aux_sym_425 c) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (a : μ → InfinitePlace F → φ)
    (b : μ → FinitePlace F → φ), (g + 2) ^ G y * (AuxNs108.aux_decl_136 c + numberFieldFinrankLogDef_10 (G y) F) ≤ J → (∀ l, ht (t l) ≤ g * J) →
    aux_sym_636 c t 𝒜.D ≠ 0 → (∀ j f, aux_sym_636 c t (𝒜.β j f) ≠ 0) → (∀ i, aux_sym_636 c t (𝒜.ρ i) = 0) →
    (∀ j (w : InfinitePlace F) i, w (aux_sym_636 c t (𝒜.z j (a j w) i) / aux_sym_636 c t 𝒜.D) ≤ 1) →
    (∀ j (w : FinitePlace F) i, w (aux_sym_636 c t (𝒜.z j (b j w) i) / aux_sym_636 c t 𝒜.D) ≤ 1) →
    ¬ ∀ i < len, finrank ℚ F * J ≤
      numberFieldPlaceLogDef_2 (fun f => aux_sym_636 c t (𝒜.β (aux_sym_425 i) f) / aux_sym_636 c t 𝒜.D) (a (aux_sym_425 i)) (b (aux_sym_425 i))

def AuxNs6482 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs4162
def AuxNs793 : Prop := AuxNs210 → aux_sym_280.wittPrimeDef_11 → AuxNs4162 → mvpolyPrimeCoeffDef_7
def auxDef_6507 : Prop := numberFieldDef_42 → auxDef_8382 → AuxNs108.numberFieldCardDef_5 (aux_sym_217 0 1) →
  AuxNs108.numberFieldMvpolyRingHomDef_5 fun y => (y + 2) ^ (6 * 10 ^ 18)
def auxDef_11698 : Prop := numberFieldDef_42 → auxDef_8382 → numberFieldDef_156 → aux_sym_7037.AuxNs207.numberFieldMvpolyCoeffDef_5 (aux_sym_217 0 1) →
  (AuxNs108.numberFieldMvpolyRingHomDef_5 fun y => (y + 2) ^ (6 * 10 ^ 18)) → mvpolyPrimeCoeffDef_7 → numberFieldMvpolyRingHomDef_12 fun y => (y + 2) ^ (2 * 10 ^ 19)
def AuxNs4675 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs272.wittPrimeCoeffDef_6 → mvpolyPrimeFinsetDef_2 fun g => (g + 2) ^ 20
def auxDef_7091 : Prop := numberFieldDef_42 → auxDef_8382 → AuxNs866 → aux_sym_7037.AuxNs3435 →
  AuxNs3439.numberFieldPlaceFinrankDef_58 (aux_sym_217 0 1) → aux_sym_7037.AuxNs207.polyCardDef_2 (aux_sym_217 0 1) → numberFieldSumDef_3 (aux_sym_217 0 1) →
  (mvpolyPrimeFinsetDef_2 fun g => (g + 2) ^ 20) → (numberFieldMvpolyRingHomDef_12 fun y => (y + 2) ^ (2 * 10 ^ 19)) →
  numberFieldPlaceFinrankDef_80 fun y => (y + 2) ^ 10 ^ 20

end aux_sym_5167.AuxNs1036
