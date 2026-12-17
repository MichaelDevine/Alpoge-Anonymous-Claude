module
public import Proofs.NumberField.NumberFieldPlaceMvpoly87

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.aux_sym_6159
open Fintype (card)

structure matrix_det_aux (a : ℕ) (G : ℕ → ℕ) {K : Type} [Field K] [CharZero K] {n : ℕ} (z : Fin n → K) : Prop where
  quot : ∀ (g : ℕ) (ι : Type) [Fintype ι] (w : ι → K) (x : K), card ι ≤ (a + 2) ^ 2 → (∀ l, aux_sym_9536 g z (w l)) →
    AuxNs6360 g w x → aux_sym_9536 (G g) z x
  base : ∀ (g : ℕ) (ι : Type) [Fintype ι] (y : ι → K) (x : K), AlgebraicIndependent ℚ y → (∀ l, aux_sym_9536 g z (y l)) →
    aux_sym_9536 g z x → IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x → aux_sym_9536 (G g) y x
  det : ∀ (g : ℕ) (M : Matrix (Fin n) (Fin n) K), (∀ i j, aux_sym_9536 g z (M i j)) → aux_sym_9536 (G g) z M.det
  deriv : ∀ (g : ℕ) (D : Derivation ℚ K K) (x : K), (∀ i, aux_sym_9536 g z (D (z i))) → aux_sym_9536 g z x →
    aux_sym_9536 (G g) z (D x)

structure AuxNs5212 (a : ℕ) (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  aux_sym_6938 : ∀ b, (a + b + 2) ^ 4 ≤ G b
  aux_sym_5779 : AuxNs32.AuxNs2804 G
  field : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), IsTranscendenceBasis ℚ z → n ≤ a →
    matrix_det_aux a G z
  root : AuxNs5666.AuxNs1919 G
  height : numberFieldSumDef_3 G

def AuxNs57 (a : ℕ) (G G' : ℕ → ℕ) : Prop := AuxNs5212 a G ∧ ∀ b, G^[99] b ≤ G' b

def auxDef_8578 (a g : ℕ) {K : Type} [Field K] [CharZero K] {n : ℕ} (z : Fin n → K) : Prop :=
  IsTranscendenceBasis ℚ z ∧ n ≤ a ∧ ∃ s ≤ a, ∃ w : Fin s → K, (∀ l, aux_sym_9536 g z (w l)) ∧ gen w = ⊤

def auxDef_11380 (a : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  IsTranscendenceBasis ℚ (P.x ∘ T) ∧ P.n ≤ a ∧ P.M + 1 ≤ a

def AuxNs6188 {M ι : Type} [Field M] [CharZero M] (O : ValuationSubring M) (S : Set M) (ξ : ι → M)
    (R : Subalgebra ℚ M) : Prop :=
  R.FG ∧ (∀ r ∈ R, r ∈ O) ∧ (∀ s ∈ S, s ∈ O → s ∈ R) ∧ ∀ D : Derivation ℚ M M, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) →
    (∀ r ∈ R, IsIntegral R (D r)) ∧ ∀ s ∈ S, IsIntegral R (D s / s)

def auxDef_11764 (s : ℕ) {M : Type} [Field M] {n : ℕ} (t α : Fin n → M) : Prop :=
  ∀ i, aux_sym_9536 s (fun j : Set.Iio i => t j) (α i)

def auxDef_3752 : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (g : ℕ) (y : τ → K), AlgebraicIndependent ℚ y →
  {f | aux_sym_9536 g y f}.Finite ∧ {f | aux_sym_9536 g y f}.ncard ≤ 2 ^ (g + 2) ^ (card τ + 3)

def AuxNs5232 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (n s : ℕ) (t α : Fin n → M)
  (D : Fin n → Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → AlgebraicIndependent ℚ t → derivationDef_74 D t →
  auxDef_11764 s t α → AuxNs5957.aux_sym_10671 D (t - α) ≠ 0 ∧ ∃ p : Fin n → MvPolynomial (Fin n) ℤ,
    (∀ i, aux_sym_388 (s * s + s) (p i)) ∧
      O.valuation (AuxNs5957.aux_sym_10671 D (t - α)) ≤ O.valuation (AuxNs5957.aux_sym_10671 D fun i => aeval t (p i))

variable (a : ℕ) (G : ℕ → ℕ)

def AuxNs1824 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), auxDef_8578 a g z →
  AlgebraicIndependent ℚ z' → (∀ l, aux_sym_9536 g z (z' l)) → auxDef_8578 a (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (aux_sym_9536 h z x → aux_sym_9536 (G h) z' x) ∧ (aux_sym_9536 h z' x → aux_sym_9536 (G h) z x)

def AuxNs321 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), auxDef_8578 a g z →
  ∃ y W, auxDef_2470 z y W ∧ AuxNs4315 (G g) W ∧ aux_sym_9536 (G g) z y

def derivationDef_85 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), auxDef_8578 a g z → derivationDef_74 D z → AuxNs711 O z → O.valuation (z i) < 1 →
  (∀ x ∈ O, aux_sym_9536 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', derivationDef_44 g z D O O'

def AuxNs99 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), auxDef_8578 a g z → derivationDef_74 D z → AuxNs711 O z → c ≠ 0 → aux_sym_9536 g z c →
  O.valuation c < 1 → (∀ x ∈ O, aux_sym_9536 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', derivationDef_44 g z D O O'

def auxDef_7884 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), auxDef_11380 a P T → auxDef_6837 g P T e t b → AuxNs711 O t →
  AuxNs564 g P T u → (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.aux_sym_10671 u ^ e) ∨
    ∃ u', AuxNs564 (G g) P T u' ∧ (∀ l, O.valuation (u' l) = 1) ∧
      O.valuation (P.aux_sym_10671 u) < O.valuation (P.aux_sym_10671 u')

def auxDef_8498 : Prop := ∀ (M γ ι : Type) [Field M] [CharZero M] [Fintype γ] (O : ValuationSubring M) (n g : ℕ)
  (t : Fin n → M) (e : γ → Fin n) (ξ : ι → M) (R : Subalgebra ℚ M), (∀ q : ℚ, (q : M) ∈ O) → IsTranscendenceBasis ℚ t →
  n ≤ a → Function.Injective e → AuxNs6188 O {x | AuxNs6360 (G g) (t ∘ e) x} ξ R →
    ∃ R', AuxNs6188 O {x | aux_sym_9536 g (t ∘ e) x} ξ R'

def subalgebraOptionDef : Prop := ∀ (M γ ι : Type) [Field M] [CharZero M] [IsAlgClosed M] [Fintype γ] (O : ValuationSubring M)
  (g : ℕ) (c : Option γ → M) (ξ : ι → M) (R : Subalgebra ℚ M), AlgebraicIndependent ℚ c →
  AuxNs6188 O {x | aux_sym_9536 (G g) (c ∘ some) x} ξ R → ∃ α R', aux_sym_9536 (G g) (c ∘ some) α ∧
    AuxNs6188 O {x | AuxNs6360 g c x} (fun o : Option ι => o.elim (c none - α) ξ) R'

def auxDef_1130 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M) (n g : ℕ)
  (t : Fin n → M), (∀ q : ℚ, (q : M) ∈ O) → IsTranscendenceBasis ℚ t → n ≤ a →
    ∃ α R, auxDef_11764 (G g) t α ∧ AuxNs6188 O {x | aux_sym_9536 g t x} (t - α) R

def auxDef_13069 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s n : ℕ} (t : Fin s → P.K)
    (b : Fin n → P.K) : Prop :=
  auxDef_4018 g P T ∧ aux_sym_8946.auxDef_5423 P T ∧ e ≤ g ∧ (∀ j, aux_sym_9536 g (P.x ∘ T) (t j)) ∧
    (∀ i, aux_sym_9536 g (P.x ∘ T) (b i)) ∧ (∃ i, b i ≠ 0) ∧ ∀ O : ValuationSubring P.K, mvpolyAlgHomAevalDef_18 ℚ P.n O →
      AuxNs711 O t → ∃ u i, 1 ≤ O.valuation (b i * P.aux_sym_10671 u ^ e)

def auxDef_4140 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s n : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), auxDef_11380 a P T → auxDef_13069 g P T e t b → ∀ O : ValuationSubring P.K, AuxNs711 O t →
    ∃ u i, AuxNs564 (G g) P T u ∧ 1 ≤ O.valuation (b i * P.aux_sym_10671 u ^ e)

def AuxNs2262 : Prop := ∀ a G G', AuxNs57 a G G' → AuxNs1824 a G'
def AuxNs1966 : Prop := ∀ a G G', AuxNs57 a G G' → AuxNs321 a G'
def aux_sym_4880 : Prop := AuxNs5175 → AuxNs298 → AuxNs6470 → AuxNs2800 → AuxNs5920 → AuxNs354 →
  AuxNs3497 → ∀ a G G', AuxNs57 a G G' → AuxNs321 a G → derivationDef_85 a G'
def AuxNs6145 : Prop := AuxNs5175 → AuxNs5256 → ∀ a G G', AuxNs57 a G G' → AuxNs1824 a G → derivationDef_85 a G → AuxNs99 a G'
def AuxNs4963 : Prop := AuxNs5256 → ∀ a G G', AuxNs57 a G G' → AuxNs1824 a G → AuxNs99 a G → auxDef_7884 a G'
def AuxNs6810 : Prop := (AuxNs2660.derivationSubalgebraDef_6 fun _ _ _ _ => True) → auxDef_3752 → ∀ a G G', AuxNs57 a G G' →
  auxDef_8498 a G'
def auxDef_4330 : Prop := auxDef_3752 → ∀ a G G', AuxNs57 a G G' → subalgebraOptionDef G'
def AuxNs5369 : Prop := ∀ a G G', AuxNs5212 a G → (∀ b, G^[2 * a + 1] b ≤ G' b) → auxDef_8498 a G → subalgebraOptionDef G →
  auxDef_1130 a G'
def AuxNs3417 : Prop := AuxNs289.derivationAlgHomDef_37 → AuxNs5256 → AuxNs4368.auxDef_9426 → AuxNs5232 → ∀ a G G', AuxNs57 a G G' →
  auxDef_1130 a G → auxDef_4140 a G'

end aux_sym_5167.AuxNs5494
