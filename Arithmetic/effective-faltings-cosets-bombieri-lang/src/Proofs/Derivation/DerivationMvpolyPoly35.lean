module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

abbrev ring (z : Fin n → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range z)

def derivationDef_74 (D : Fin n → Derivation ℚ K K) (z : Fin n → K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0

def mvpolyAevalDef_50 (h : ℕ) (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop :=
  AuxNs711 O z ∧ O.valuation (z i) < 1 ∧
    ∀ c : MvPolynomial (Fin n) ℤ, aux_sym_388 h c → ¬ X i ∣ c → O.valuation (aeval z c) = 1

def auxDef_133 (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop := ∀ h, mvpolyAevalDef_50 h O z i

def auxDef_7241 (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : K := W.eval₂ (aeval z).toRingHom y

def auxDef_2470 (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : Prop :=
  W.Monic ∧ auxDef_7241 z y W = 0 ∧ auxDef_7241 z y W.derivative ≠ 0 ∧ (gen fun o : Option (Fin n) => o.elim y z) = ⊤

def AuxNs4866 (g : ℕ) (z : Fin n → K) : Prop := AlgebraicIndependent ℚ z ∧ n ≤ g ∧
  ∃ s ≤ g, ∃ w : Fin s → K, (∀ l, aux_sym_9536 g z (w l)) ∧ gen w = ⊤

def derivationDef_44 (g : ℕ) (z : Fin n → K) (D : Fin n → Derivation ℚ K K) (O O' : ValuationSubring K) : Prop :=
  mvpolyAlgHomAevalDef_18 ℚ n O' ∧ (∀ j, ∀ x ∈ O', D j x ∈ O') ∧
    ∀ x, aux_sym_9536 g z x → (x ∈ O → x ∈ O') ∧ (O.valuation x < 1 → O'.valuation x < 1)
end

def AuxNs6858 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K),
  (∀ g, AuxNs4866 g z → IsTranscendenceBasis ℚ z) ∧ (IsTranscendenceBasis ℚ z → ∀ x, ∃ h, aux_sym_9536 h z x)

def AuxNs5175 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (c : MvPolynomial (Fin n) ℤ), AuxNs711 O z → c ≠ 0 → aux_sym_388 h c → O.valuation (aeval z c) < 1 →
    ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n), aux_sym_388 (h * h + h) p ∧ i ∈ c.vars ∧ O.valuation (aeval z p) < 1 ∧
      O.valuation (aeval z (pderiv i p)) = 1

def AuxNs298 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (i : Fin n) (a : K), AlgebraicIndependent ℚ z → mvpolyAevalDef_50 h O z i → aux_sym_9536 h z a → a ∈ O →
    ∃ b, IsIntegral (ring z) b ∧ IsIntegral (ring z) (b * a) ∧ O.valuation b = 1

def AuxNs6470 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (i : Fin n) (a : K), AlgebraicIndependent ℚ z → mvpolyAevalDef_50 h O z i → aux_sym_9536 h z a → a ≠ 0 →
    (a ∈ O → z i ^ h / a ∈ O) ∧
      (O.valuation a < 1 → ∃ e c : ℕ, 0 < e ∧ 0 < c ∧ O.valuation a ^ e = O.valuation (z i) ^ c)

def AuxNs2800 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K) (i : Fin n),
  AlgebraicIndependent ℚ z → AuxNs711 O z → O.valuation (z i) < 1 → ∃ O' : ValuationSubring K, auxDef_133 O' z i ∧
    ∀ b, IsIntegral (ring z) b → O.valuation b = 1 → O'.valuation b = 1

def AuxNs5920 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (i : Fin n), z i ≠ 0 → auxDef_133 O z i → mvpolyAlgHomAevalDef_18 ℚ n O

def derivationDef_108 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasis ℚ z → derivationDef_74 D z → auxDef_133 O z i → ∀ x,
    AuxNs289.auxDef_5298 O True (z i • D i) x ∧ ∀ j, j ≠ i → AuxNs289.auxDef_5298 O False (D j) x

def AuxNs88 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K) (y : K)
  (W : Polynomial (MvPolynomial (Fin n) ℤ)), AlgebraicIndependent ℚ z → auxDef_2470 z y W → ∀ b,
    IsIntegral (ring z) b → auxDef_7241 z y W.derivative * b ∈ Algebra.adjoin ℚ (insert y (Set.range z))

def AuxNs354 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n N : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)),
  IsTranscendenceBasis ℚ z → derivationDef_74 D z → auxDef_133 O z i → auxDef_2470 z y W →
  z i ^ N / auxDef_7241 z y W.derivative ∈ O → (∀ k ≤ N + 1, (D i)^[k] y ∈ O) → ∀ j, ∀ x ∈ O, D j x ∈ O

def AuxNs3497 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g k : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)), derivationDef_74 D z →
  auxDef_2470 z y W → AuxNs4315 g W →
    AuxNs6360 (30 * (g + k + 1) ^ 3) (fun o : Option (Fin n) => o.elim y z) ((D i)^[k] y) ∧
      AuxNs6360 (4 * g) (fun o : Option (Fin n) => o.elim y z) (auxDef_7241 z y W.derivative)

def AuxNs5256 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (d : Fin n → Derivation ℚ K K) (u : Fin n → K),
  (derivationDef_74 d u → ∀ i x, aux_sym_211 d (Function.update u i x) = d i x) ∧ (aux_sym_211 d u ≠ 0 → AlgebraicIndependent ℚ u ∧
    ∃ D : Fin n → Derivation ℚ K K, derivationDef_74 D u ∧ ∀ u', aux_sym_211 d u' = aux_sym_211 D u' * aux_sym_211 d u)

variable (G : ℕ → ℕ)

def AuxNs1824 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), AuxNs4866 g z →
  AlgebraicIndependent ℚ z' → (∀ l, aux_sym_9536 g z (z' l)) → AuxNs4866 (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (aux_sym_9536 h z x → aux_sym_9536 (G h) z' x) ∧ (aux_sym_9536 h z' x → aux_sym_9536 (G h) z x)

def AuxNs321 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), AuxNs4866 g z →
  ∃ y W, auxDef_2470 z y W ∧ AuxNs4315 (G g) W ∧ aux_sym_9536 (G g) z y

def derivationDef_85 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), AuxNs4866 g z → derivationDef_74 D z → AuxNs711 O z → O.valuation (z i) < 1 →
  (∀ x ∈ O, aux_sym_9536 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', derivationDef_44 g z D O O'

def AuxNs99 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), AuxNs4866 g z → derivationDef_74 D z → AuxNs711 O z → c ≠ 0 → aux_sym_9536 g z c →
  O.valuation c < 1 → (∀ x ∈ O, aux_sym_9536 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', derivationDef_44 g z D O O'

def AuxNs3861 : Prop := AuxNs289.intermediateFieldFinsetDef → AuxNs289.derivationAlgHomDef_37 → derivationDef_108
def AuxNs6271 : Prop := AuxNs6858 → AuxNs298 → AuxNs6470 → derivationDef_108 → AuxNs88 → AuxNs354
def AuxNs2262 : Prop := AuxNs6858 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1824 G'
def AuxNs1966 : Prop := AuxNs6858 → auxDef_12438 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → Field.mvpolyPolyDef_12 G →
  AuxNs321 G'
def aux_sym_4880 : Prop := AuxNs6858 → AuxNs5175 → AuxNs298 → AuxNs6470 → AuxNs2800 → AuxNs5920 → AuxNs354 →
  AuxNs3497 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs321 G → derivationDef_85 G'
def AuxNs6145 : Prop := AuxNs5175 → AuxNs5256 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1824 G → derivationDef_85 G →
  AuxNs99 G'

end aux_sym_5167.aux_sym_6159
