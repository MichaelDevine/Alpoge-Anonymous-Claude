module
public import Proofs.NumberField.NumberFieldFinrankLog7
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly21
public import Proofs.NumberField.NumberFieldPlaceMvpoly30

@[expose] public section

namespace aux_sym_5167.AuxNs4620.AuxNs3439

open MvPolynomial

def auxDef_6511 (Q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => auxDef_6511 Q j + Q (auxDef_6511 Q j) * (Q (auxDef_6511 Q j) + 1)

def auxDef_1413 (m r : ℕ) : ℕ := (2 ^ (r + 1) + 1) ^ ((r + 1) ^ m)

def aux_sym_9927 (m r : ℕ) : ℕ := auxDef_1413 m r * r

def auxDef_5779 (k n s e J : ℕ) : ℕ := (k + 3) * (n + 2) * (J + 1) + (k + 2) * (n + 2) + s + e

def auxDef_8930 (G : ℕ → ℕ) (k n s e J : ℕ) : ℕ := G (auxDef_5779 k n s e J) + e

def auxDef_23 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N k e K : ℕ) : ℕ :=
  let m := auxDef_8090 N k K + 1
  let J := auxDef_14127 N k
  let Q := fun s => G (auxDef_5779 k m s e J)
  B e (auxDef_1667 N k e K (∑ j ∈ Finset.range (k + 1), auxDef_8930 G k m (auxDef_6511 Q j) e J)) +
    ∑ j ∈ Finset.range (k + 1), aux_sym_9927 (k + 1 + m) (Q (auxDef_6511 Q j))

noncomputable section

open NumberField Height IsDedekindDomain Real Module aux_sym_5167.AuxNs4620 aux_sym_5167.V.aux_sym_7037

def mvpolyFinsetAevalDef_3 : Prop :=
  ∀ (Q : ℕ → ℕ) (k : ℕ) (F : Type) [Field F] [CharZero F] (ρ : Fin (k + 1) → F), ρ 0 = 1 →
    ∃ j ≤ k, ∃ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
      (∀ b, aux_sym_388 (auxDef_6511 Q j) (E b)) ∧ mvpolyFinsetAevalDef_14 T E ρ ∧
        ∀ H : MvPolynomial T ℤ, aux_sym_388 (Q (auxDef_6511 Q j)) H → aeval (fun t : T => ρ t) H = 0 → H = 0

def AuxNs6469 : Prop :=
  ∀ (k n r : ℕ) (F : Type) [Field F] (ρ : Fin (k + 1) → F) (T : Finset (Fin (k + 1))),
    (∀ H : MvPolynomial T ℤ, aux_sym_388 r H → aeval (fun t : T => ρ t) H = 0 → H = 0) →
    ∀ Y : Finset F, aux_sym_9927 (k + 1 + n) r < Y.card → ∃ x : Fin n → F, (∀ i, x i ∈ Y) ∧
      ∀ H : MvPolynomial (T ⊕ Fin n) ℤ, aux_sym_388 r H → aeval (Sum.elim (fun t : T => ρ t) x) H = 0 → H = 0

def numberFieldMvpolyFinrankDef_39 (G : ℕ → ℕ) : Prop :=
  ∀ (k n s e J : ℕ) (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
    auxDef_1262 ρ → ∀ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, aux_sym_388 s (E b)) → mvpolyFinsetAevalDef_14 T E ρ → ∀ x : Fin n → L, (∀ i, prodDef_77 ρ (x i) ≠ 0) →
      (∃ H : MvPolynomial (T ⊕ Fin n) ℤ, H ≠ 0 ∧ aux_sym_388 (G (auxDef_5779 k n s e J)) H ∧
        aeval (Sum.elim (fun t : T => ρ t) x) H = 0) ∨
      ∑ i, auxDef_13439 ρ (x i) ≤ sumDef_93 (auxDef_7956 ρ ∪ ⋃ i, auxDef_8720 ρ (x i)) +
        1 / ((J : ℝ) + 1) * (∑ i, logHeight₁ (x i) + sumDef_41 ρ) + log |(discr L : ℝ)| +
          auxDef_8930 G k n s e J

def auxDef_11523 : Prop := ∀ G : ℕ → ℕ, aux_sym_5167.V.AuxNs1934.numberFieldPlaceMvpolyDef_14 G G → numberFieldMvpolyFinrankDef_39 G

def auxDef_7280 : Prop :=
  ∀ (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ), numberFieldMvpolyFinrankDef_39 G → mvpolyFinsetAevalDef_3 → AuxNs6469 → numberFieldFinrankLogDef_5 →
    aux_sym_5167.AuxNs1607.AuxNs3439.numberFieldFinrankDef_78 B → auxDef_6357 (auxDef_23 G B)

end

end aux_sym_5167.AuxNs4620.AuxNs3439
