module
public import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly4
public import Proofs.NumberField.NumberFieldPlaceMvpoly45
public import Proofs.NumberField.NumberFieldPlaceMvpoly30

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField Height Real Module MvPolynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs1254 WeierstrassNumberFieldNs

def mvpolyIdealOptionDef_4 {N m : ℕ} (g : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N) : Prop :=
  (∀ p : MvPolynomial (Fin m) ℚ, rename I p ∈ P → p = 0) ∧
    ∀ a, ∃ H : MvPolynomial (Option (Fin m)) ℤ, H ≠ 0 ∧ aux_sym_388 g H ∧
      aeval (fun o : Option (Fin m) => o.elim (X a) fun j => X (I j)) H ∈ P

def numberFieldMvpolyFinrankDef_14 (B : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    mvpolyIdealDef_20 P → mvpolyIdealOptionDef_4 g P I → ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) →
    ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), mvpolyAevalDef_105 P e →
      auxDef_10889 e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
        aux_sym_6190 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, finrankDef_6 (finsetDef_316 (S i) e (x i)) ≤ numberFieldFinrankIdealDef_32 S e x +
            (1 / (g + 1) : ℝ) * finrankDef_6 (aux_sym_7399 e x) +
              C g (finrank ℚ L) * (1 + log |(discr L : ℝ)|)

def numberFieldMvpolyFinrankDef_60 (B : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    mvpolyIdealDef_20 P → mvpolyIdealOptionDef_4 g P I →
    ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), mvpolyAevalDef_105 P e →
      auxDef_10889 e → (∀ i a, x i ≠ e a) →
        aux_sym_6190 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, finrankDef_6 (auxDef_5872 e (x i)) ≤ finrankIdealLogDef e x +
            (1 / (g + 1) : ℝ) * finrankDef_6 (aux_sym_7399 e x) +
              C g (finrank ℚ L) * (1 + log |(discr L : ℝ)|)

def numberFieldMvpolyFinrankDef_28 (B C : ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    mvpolyIdealDef_20 P → mvpolyIdealOptionDef_4 g P I → ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g → ∀ (e : Fin N → L) (x : Fin k → L),
      mvpolyAevalDef_105 P e → auxDef_10889 e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
        aux_sym_6190 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, finrankDef_6 (finsetDef_316 (S i) e (x i)) ≤ numberFieldFinrankIdealDef_32 S e x +
            (1 / (g + 1) : ℝ) * finrankDef_6 (aux_sym_7399 e x) +
              log |(discr L : ℝ)| / finrank ℚ L + C g

def numberFieldMvpolyFinrankDef (B C : ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    mvpolyIdealDef_20 P → mvpolyIdealOptionDef_4 g P I →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g → ∀ (e : Fin N → L) (x : Fin k → L),
      mvpolyAevalDef_105 P e → auxDef_10889 e → (∀ i a, x i ≠ e a) →
        aux_sym_6190 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, finrankDef_6 (auxDef_5872 e (x i)) ≤ finrankIdealLogDef e x +
            (1 / (g + 1) : ℝ) * finrankDef_6 (aux_sym_7399 e x) +
              log |(discr L : ℝ)| / finrank ℚ L + C g

def auxDef_4801 (g : ℕ) : ℕ := (g + 3) ^ (g + 3)

def auxDef_11056 (B : ℕ → ℕ) (g : ℕ) : ℕ := B (auxDef_4801 g)

def auxDef_3707 (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := C (auxDef_4801 g) d

def auxDef_3234 (C : ℕ → ℕ) (g : ℕ) : ℕ := C (auxDef_4801 g)

def auxDef_7080 : Prop := ∀ B C, AuxNs2905 B C →
  numberFieldMvpolyFinrankDef_14 (auxDef_11056 B) (auxDef_3707 C)

def auxDef_5539 : Prop := ∀ B C, numberFieldMvpolyFinrankDef_14 B C → numberFieldMvpolyFinrankDef_60 B C

def auxDef_3522 : Prop := ∀ B C, aux_sym_5167.V.AuxNs1934.auxDef_9033 B C →
  numberFieldMvpolyFinrankDef_28 (auxDef_11056 B) (auxDef_3234 C)

def auxDef_4895 : Prop :=
  ∀ B C, numberFieldMvpolyFinrankDef_28 B C → numberFieldMvpolyFinrankDef B C

def computableDef_44 : Prop :=
  Computable auxDef_4801 ∧ (∀ B : ℕ → ℕ, Computable B → Computable (auxDef_11056 B)) ∧
    ∀ C : ℕ → ℕ → ℕ, Computable₂ C → Computable₂ (auxDef_3707 C)

end AuxNs3019
