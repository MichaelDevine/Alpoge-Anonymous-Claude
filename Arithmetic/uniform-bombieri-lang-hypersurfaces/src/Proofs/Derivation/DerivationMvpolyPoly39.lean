import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3
import Proofs.IntermediateField.IntermediateFieldValuationDerivation21

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
open MvPolynomial aux_sym_5167.V.aux_sym_7037

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def mvpolyAlgHomAevalDef_18 (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : ℚ, algebraMap ℚ K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1

def aux_sym_211 (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) : K := (Matrix.of fun i j => δ j (u i)).det

def AuxNs711 {ι : Type} (O : ValuationSubring K) (t : ι → K) : Prop := (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O

def auxDef_5298 (O : ValuationSubring K) (strict : Prop) (D : Derivation ℚ K K) (g : K) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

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
  mvpolyAlgHomAevalDef_18 n O' ∧ (∀ j, ∀ x ∈ O', D j x ∈ O') ∧
    ∀ x, aux_sym_9536 g z x → (x ∈ O → x ∈ O') ∧ (O.valuation x < 1 → O'.valuation x < 1)
end

def AuxNs5175 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (c : MvPolynomial (Fin n) ℤ), AuxNs711 O z → c ≠ 0 → aux_sym_388 h c → O.valuation (aeval z c) < 1 →
    ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n), aux_sym_388 (h * h + h) p ∧ i ∈ c.vars ∧ O.valuation (aeval z p) < 1 ∧
      O.valuation (aeval z (pderiv i p)) = 1

def AuxNs5920 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (i : Fin n), z i ≠ 0 → auxDef_133 O z i → mvpolyAlgHomAevalDef_18 n O

def derivationDef_108 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasis ℚ z → derivationDef_74 D z → auxDef_133 O z i → ∀ x,
    auxDef_5298 O True (z i • D i) x ∧ ∀ j, j ≠ i → auxDef_5298 O False (D j) x

def AuxNs88 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K) (y : K)
  (W : Polynomial (MvPolynomial (Fin n) ℤ)), AlgebraicIndependent ℚ z → auxDef_2470 z y W → ∀ b,
    IsIntegral (ring z) b → auxDef_7241 z y W.derivative * b ∈ Algebra.adjoin ℚ (insert y (Set.range z))

def AuxNs5256 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (d : Fin n → Derivation ℚ K K) (u : Fin n → K),
  (derivationDef_74 d u → ∀ i x, aux_sym_211 d (Function.update u i x) = d i x) ∧ (aux_sym_211 d u ≠ 0 → AlgebraicIndependent ℚ u ∧
    ∃ D : Fin n → Derivation ℚ K K, derivationDef_74 D u ∧ ∀ u', aux_sym_211 d u' = aux_sym_211 D u' * aux_sym_211 d u)

def AuxNs5184 : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), mvpolyFinsetAevalDef_14 T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ AuxNs3351 w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def AuxNs6622 : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), AuxNs3351 w x → (∀ i ∉ T, aeval w (ρ i) = 0) → mvpolyFinsetAevalDef_14 T ρ x → mvpolyFinsetAevalDef_14 T ρ w

variable (G : ℕ → ℕ)

def auxDef_3752 : Prop := ∀ (E : AuxNs1828) (g : ℕ), Fintype.card E.τ ≤ g →
  {f | aux_sym_9536 g E.y f}.Finite ∧ {f | aux_sym_9536 g E.y f}.ncard ≤ G g

def AuxNs1824 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), AuxNs4866 g z →
  AlgebraicIndependent ℚ z' → (∀ l, aux_sym_9536 g z (z' l)) → AuxNs4866 (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (aux_sym_9536 h z x → aux_sym_9536 (G h) z' x) ∧ (aux_sym_9536 h z' x → aux_sym_9536 (G h) z x)

def AuxNs321 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), AuxNs4866 g z →
  ∃ y W, auxDef_2470 z y W ∧ AuxNs4315 (G g) W ∧ aux_sym_9536 (G g) z y

def AuxNs99 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), AuxNs4866 g z → derivationDef_74 D z → AuxNs711 O z → c ≠ 0 → aux_sym_9536 g z c →
  O.valuation c < 1 → (∀ x ∈ O, aux_sym_9536 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', derivationDef_44 g z D O O'

end aux_sym_5167.aux_sym_7962.AuxNs2938
