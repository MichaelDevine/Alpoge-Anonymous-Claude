module
public import Mathlib

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037
open MvPolynomial

def aux_sym_8606 (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b

def aux_sym_1727 (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def Lift (G G' : ℕ → ℕ) : Prop := aux_sym_8606 G ∧ ∀ b, G^[99] b ≤ G' b

def AuxNs156 (i : ℕ) (G G' : ℕ → ℕ) : Prop := aux_sym_8606 G ∧ ∀ b, aux_sym_1727^[i] G b ≤ G' b

def AuxNs5983 (G : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G' : ℕ → ℕ, (∀ b, G b ≤ G' b) → P G'

def aux_sym_388 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def AuxNs4315 (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, aux_sym_388 g (q.coeff k)

def aux_sym_6190 (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ aux_sym_388 e H ∧ aeval t H = 0

def aux_sym_9536 (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  aux_sym_6190 g fun o : Option τ => o.elim x y

def AuxNs6360 (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, aux_sym_388 g a ∧ aux_sym_388 g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

def mvpolyFinsetAevalDef_14 {ι R F : Type} [Fintype ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι) (ρ : ι → MvPolynomial ι R)
    (x : ι → F) : Prop :=
  (∀ i ∉ T, aeval x (ρ i) = 0) ∧ ∀ v : ι → F, (∀ l ∈ T, v l = 0) →
    (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0

def AuxNs3351 {τ K F : Type} [CommRing K] [CommRing F] (w : τ → K) (w' : τ → F) : Prop :=
  ∀ f : MvPolynomial τ ℤ, aeval w f = 0 → aeval w' f = 0

def auxDef_9374 : Prop := ∀ G, aux_sym_8606 G → (∀ b, b < G b) ∧ (∀ i, aux_sym_8606 G^[i + 1]) ∧ aux_sym_8606 (aux_sym_1727 G) ∧
  (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
  (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧
    2 ^ x ≤ G^[i + 1] b ∧ x.factorial ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ (∀ b, 10 ^ 9 ≤ G^[3] b) ∧
  (∀ (b n : ℕ) (x : ℕ → ℕ), n ≤ G^[97] b → x 0 ≤ G^[99] b → (∀ j < n, x (j + 1) ≤ G^[99] (x j)) →
    G^[99] (x n) ≤ aux_sym_1727 G b) ∧
  (∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j]) ∧ (∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ aux_sym_1727 G b) ∧
  (∀ i j, AuxNs156 i G (aux_sym_1727^[i + j] G)) ∧ ∀ i G', AuxNs156 (i + 1) G G' → Lift G G' ∧ AuxNs156 i (aux_sym_1727 G) G'

def computableDef_3 : Prop := ∀ G : ℕ → ℕ, Computable G → Computable (aux_sym_1727 G)

def AuxNs3435 : Prop := ∀ (σ τ : Type) (g g' : ℕ) (P Q : MvPolynomial σ ℤ),
  (g ≤ g' → aux_sym_388 g P → aux_sym_388 g' P) ∧ aux_sym_388 g (0 : MvPolynomial σ ℤ) ∧ (∀ i : σ, aux_sym_388 1 (X i : MvPolynomial σ ℤ)) ∧
  (∀ m : ℤ, m.natAbs ≤ 2 ^ g → aux_sym_388 g (C m : MvPolynomial σ ℤ)) ∧ (aux_sym_388 g P → aux_sym_388 g (-P)) ∧
  (aux_sym_388 g P → aux_sym_388 g Q → aux_sym_388 (g + 1) (P + Q)) ∧ (aux_sym_388 g P → aux_sym_388 g' Q → aux_sym_388 (g + g') (P * Q)) ∧
  (aux_sym_388 g P → ∀ k, aux_sym_388 (k * g) (P ^ k)) ∧ (aux_sym_388 g P → ∀ i, aux_sym_388 (2 * g) (pderiv i P)) ∧
  (aux_sym_388 g P → ∀ f : σ → τ, aux_sym_388 g (rename f P)) ∧ (aux_sym_388 g P → P.support.card ≤ 2 ^ g) ∧
  (aux_sym_388 g P → ∀ f : σ → MvPolynomial τ ℤ, (∀ i, aux_sym_388 g' (f i)) → aux_sym_388 (g + g * g') (aeval f P)) ∧
  (∀ (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, aux_sym_388 g (f i)) →
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) ∧ aux_sym_388 (s.card * g) (∏ i ∈ s, f i)) ∧
  (∀ [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ)), (∀ i j, aux_sym_388 g (M i j)) →
    aux_sym_388 (Fintype.card τ * (g + Fintype.card τ)) M.det) ∧
  (∀ R : MvPolynomial (σ ⊕ τ) ℤ, aux_sym_388 g R → ∀ a, aux_sym_388 g ((sumAlgEquiv ℤ σ τ R).coeff a)) ∧
  (∀ R : MvPolynomial (Option σ) ℤ, aux_sym_388 g R → AuxNs4315 g (optionEquivLeft ℤ σ R)) ∧
  ∀ R : MvPolynomial (Option σ) ℤ, AuxNs4315 g (optionEquivLeft ℤ σ R) → aux_sym_388 (2 * g + 1) R

end aux_sym_5167.V.aux_sym_7037
