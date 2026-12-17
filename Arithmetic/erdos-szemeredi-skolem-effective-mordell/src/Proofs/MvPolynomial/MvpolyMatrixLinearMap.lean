module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule23
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

noncomputable section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial TensorProduct AuxNs5437

def finsetDef_125 : Prop :=
  ∀ (ι : Type u) [LinearOrder ι] (M : Type u) [AddCommGroup M] (c : Finset ι → M),
    finsetCardSumDef_6 (finsetCardSumDef_6 c) = 0

def finsetDef_259 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → auxDef_7772 ι B),
    (AuxNs3712 n c → AuxNs3712 (n + 1) (finsetCardSumDef_6 c)) ∧
    (AuxNs4429 μ c → AuxNs4429 μ (finsetCardSumDef_6 c))

def finsetDef_136 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : AuxNs5437 ι B)
    (j n : ℕ) (m : ℤ) (c : Finset ι → Fin (C.rank (j + 1)) → auxDef_7772 ι B),
    (AuxNs3712 n c → AuxNs3712 n (C.matrixFinsetDef_11 j c)) ∧
    (AuxNs4429 (C.aux_decl_169 (j + 1) m) c →
      AuxNs4429 (C.aux_decl_169 j m) (C.matrixFinsetDef_11 j c))

def finsetDef_57 : Prop :=
  ∀ (ι B : Type u) [LinearOrder ι] [CommRing B] (C : AuxNs5437 ι B) (j : ℕ),
    (∀ c : Finset ι → Fin (C.rank (j + 1)) → auxDef_7772 ι B,
      C.matrixFinsetDef_11 j (finsetCardSumDef_6 c) = finsetCardSumDef_6 (C.matrixFinsetDef_11 j c)) ∧
    (∀ c : Finset ι → Fin (C.rank (j + 2)) → auxDef_7772 ι B, C.matrixFinsetDef_11 j (C.matrixFinsetDef_11 (j + 1) c) = 0) ∧
    (∀ c c' : Finset ι → Fin (C.rank (j + 1)) → auxDef_7772 ι B,
      C.matrixFinsetDef_11 j (c + c') = C.matrixFinsetDef_11 j c + C.matrixFinsetDef_11 j c')

def finsetDef_163 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → auxDef_7772 ι B),
    finsetCardSumDef_6 (finsetCardCoeffDef vertex c) + finsetCardCoeffDef vertex (finsetCardSumDef_6 c) = c

def finsetCoeffDef : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → auxDef_7772 ι B),
    AuxNs3712 n c → AuxNs4429 μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    AuxNs3712 (n - 1) (finsetCardCoeffDef (auxDef_11437 i₀) c) ∧
      AuxNs4429 μ (finsetCardCoeffDef (auxDef_11437 i₀) c)

def finsetCardDef_16 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → auxDef_7772 ι B),
    AuxNs3712 n c → AuxNs4429 μ c → finsetCardSumDef_6 c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, AuxNs3712 (n - 1) b ∧ AuxNs4429 μ b ∧ finsetCardSumDef_6 b = c

def auxDef_6149 : Prop :=
  finsetDef_163.{u} → finsetCoeffDef.{u} → finsetCardDef_16.{u}

def matrixFinsetDef_4 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : AuxNs5437 ι B) (j : ℕ)
    (J : Finset ι) (m : ℤ) (u : Fin (C.rank (j + 1)) → auxDef_7772 ι B),
    (∀ l, AuxNs6681 J (u l)) →
    (∀ k, coeffSumDef_3 (C.aux_decl_169 j m k) (((C.diff j).map (mvpolyRingHomDef_11 ι B)).mulVec u k)) →
    ∃ u' : Fin (C.rank (j + 1)) → auxDef_7772 ι B, (∀ l, AuxNs6681 J (u' l)) ∧
      (∀ l, coeffSumDef_3 (C.aux_decl_169 (j + 1) m l) (u' l)) ∧
      ((C.diff j).map (mvpolyRingHomDef_11 ι B)).mulVec u' = ((C.diff j).map (mvpolyRingHomDef_11 ι B)).mulVec u

def matrixFinsetDef_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : AuxNs5437 ι B) (j : ℕ) (d₀ : ℤ),
    C.matrixDef_97 j d₀ → ∀ (J : Finset ι), J.Nonempty → ∀ (m : ℤ)
    (w : Fin (C.rank (j + 1)) → auxDef_7772 ι B), (∀ l, AuxNs6681 J (w l)) →
    (∀ l, coeffSumDef_3 (C.aux_decl_169 (j + 1) m l) (w l)) →
    ((C.diff j).map (mvpolyRingHomDef_11 ι B)).mulVec w = 0 →
    ∃ u : Fin (C.rank (j + 2)) → auxDef_7772 ι B, (∀ l, AuxNs6681 J (u l)) ∧
      ((C.diff (j + 1)).map (mvpolyRingHomDef_11 ι B)).mulVec u = w

def finsetDef_280 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : AuxNs5437 ι B)
    (j n : ℕ) (m : ℤ) (e : Finset ι → Fin (C.rank (j + 1)) → auxDef_7772 ι B),
    AuxNs3712 n e → AuxNs4429 (C.aux_decl_169 j m) (C.matrixFinsetDef_11 j e) →
    ∃ e', AuxNs3712 n e' ∧ AuxNs4429 (C.aux_decl_169 (j + 1) m) e' ∧
      C.matrixFinsetDef_11 j e' = C.matrixFinsetDef_11 j e

def auxDef_6175 : Prop := matrixFinsetDef_4.{u} → finsetDef_280.{u}

def finsetDef_363 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : AuxNs5437 ι B)
    (j : ℕ) (d₀ : ℤ), C.matrixDef_97 j d₀ → ∀ (n : ℕ) (m : ℤ)
    (w : Finset ι → Fin (C.rank (j + 1)) → auxDef_7772 ι B), 1 ≤ n → AuxNs3712 n w →
    AuxNs4429 (C.aux_decl_169 (j + 1) m) w → C.matrixFinsetDef_11 j w = 0 →
    ∃ u, AuxNs3712 n u ∧ AuxNs4429 (C.aux_decl_169 (j + 2) m) u ∧ C.matrixFinsetDef_11 (j + 1) u = w

def auxDef_5229 : Prop :=
  matrixFinsetDef_2.{u} → matrixFinsetDef_4.{u} → finsetDef_363.{u}

def cardDef_22 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : AuxNs5437 ι B) (q n : ℕ) (m d₀ : ℤ), n + 1 ≤ Fintype.card ι →
    (n + 2 ≤ Fintype.card ι → C.matrixDef_97 q d₀) →
    C.finsetDef_41 (q + 1) (n + 1) m → C.finsetDef_41 q n m

def auxDef_4236 : Prop :=
  finsetDef_125.{u} → finsetDef_259.{u} → finsetDef_136.{u} → finsetDef_57.{u} →
    finsetDef_280.{u} → finsetDef_363.{u} → finsetCardDef_16.{u} → cardDef_22.{u}

def cardDef_68 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : AuxNs5437 ι B) (n : ℕ) (m d₀ : ℤ), n ≤ Fintype.card ι →
    (∀ j, j + n + 2 ≤ Fintype.card ι → C.matrixDef_97 j d₀) →
    (∀ l, C.twist (Fintype.card ι - n) l < m + Fintype.card ι) →
    C.finsetDef_41 0 n m

def cardDef_41 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : AuxNs5437 ι B) (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → C.matrixDef_97 j d₀) →
    ∃ n₀ : ℤ, ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, C.finsetDef_41 0 n m

def ringHomCardDef_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : AuxNs5437 ι B), ∃ n₀ : ℤ, ∀ (B' : Type u) [CommRing B'] (φ : B →+* B') (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → (C.aux_sym_125 φ).matrixDef_97 j d₀) →
    ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, (C.aux_sym_125 φ).finsetDef_41 0 n m

def auxDef_356 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : AuxNs5437 ι B) (j : ℕ) (d : ℤ),
    Module.Free B (C.aux_sym_2433 j d) ∧ Module.Finite B (C.aux_sym_2433 j d)

def mvpolyLinearMapAlgHomDef : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : AuxNs5437 ι B)
    (j : ℕ) (d : ℤ), ∃ e : B' ⊗[B] C.aux_sym_2433 j d ≃ₗ[B'] (C.aux_sym_125 (algebraMap B B')).aux_sym_2433 j d,
    ∀ (x : C.aux_sym_2433 j d) (l : Fin (C.rank j)),
      (e (1 ⊗ₜ x)).1 l = MvPolynomial.map (algebraMap B B') (x.1 l)

def matrixDef_183 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : AuxNs5437 ι B) (j : ℕ),
    (∀ d, ∀ v ∈ C.aux_sym_2433 (j + 1) d, (C.diff j).mulVec v ∈ C.aux_sym_2433 j d) ∧
    ∀ d₀, C.matrixDef_97 j d₀ ↔ ∀ d, d₀ ≤ d → ∀ v ∈ C.aux_sym_2433 (j + 1) d, (C.diff j).mulVec v = 0 →
      ∃ u ∈ C.aux_sym_2433 (j + 2) d, (C.diff (j + 1)).mulVec u = v

def linearMapDef_48 : Prop :=
  ∀ (B P Q R : Type u) [CommRing B] [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
    [AddCommGroup R] [Module B R] (f : P →ₗ[B] Q) (g : Q →ₗ[B] R),
    LinearMap.range f = LinearMap.ker g → Module.Flat B Q → Module.Flat B R →
    Module.Flat B (R ⧸ LinearMap.range g) →
    Module.Flat B (Q ⧸ LinearMap.range f) ∧
      ∀ (B' : Type u) [CommRing B'] [Algebra B B'],
        LinearMap.range (f.baseChange B') = LinearMap.ker (g.baseChange B')

def algHomDef_103 : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B']
    (C : AuxNs5437 ι B) (d₀ : ℤ) (k : ℕ), (∀ j < k, C.matrixDef_97 j d₀) →
    (∀ d, d₀ ≤ d → Module.Flat B (C.aux_sym_6678 d)) →
    ∀ j < k, (C.aux_sym_125 (algebraMap B B')).matrixDef_97 j d₀

def auxDef_13835 : Prop :=
  auxDef_356.{u} → mvpolyLinearMapAlgHomDef.{u} → matrixDef_183.{u} → linearMapDef_48.{u} →
    algHomDef_103.{u}

def algHomDef_55 : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B'] [Module.Flat B B']
    (C : AuxNs5437 ι B) (j : ℕ) (d₀ : ℤ), C.matrixDef_97 j d₀ →
    (C.aux_sym_125 (algebraMap B B')).matrixDef_97 j d₀

def auxDef_3033 : Prop :=
  mvpolyLinearMapAlgHomDef.{u} → matrixDef_183.{u} → algHomDef_55.{u}

def idealDef_8 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : AuxNs5437 ι B) (x : B) (d₀ : ℤ) (k : ℕ),
    x ∈ nonZeroDivisors B → (∀ d, d₀ ≤ d → ∀ y : C.aux_sym_6678 d, x • y = 0 → y = 0) →
    (∀ j < k, C.matrixDef_97 j d₀) →
    ∀ j < k, (C.aux_sym_125 (Ideal.Quotient.mk (Ideal.span {x}))).matrixDef_97 j d₀

def linearMapAlgHomDef_6 : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : AuxNs5437 ι B)
    (d : ℤ), Nonempty ((C.aux_sym_125 (algebraMap B B')).aux_sym_6678 d ≃ₗ[B'] B' ⊗[B] C.aux_sym_6678 d)

def auxDef_13776 : Prop :=
  mvpolyLinearMapAlgHomDef.{u} → matrixDef_183.{u} → linearMapAlgHomDef_6.{u}

def auxDef_6728 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (C : AuxNs5437 ι B)
    (d : ℤ), Module.Flat B (C.aux_sym_6678 d) →
    Module.Projective B (C.aux_sym_6678 d) ∧ Module.Finite B (C.aux_sym_6678 d)

def auxDef_10956 : Prop := auxDef_356.{u} → auxDef_6728.{u}

def mvpolyMatrixDef_17 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (c : ℕ) (aux_sym_6077 : Fin c → ℤ) (D' : Matrix (Fin b) (Fin c) (MvPolynomial ι B)),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = aux_sym_6077 l - tb k ∧ (D' k l).IsHomogeneous n) ∧
      D * D' = 0 ∧ ∀ v, D.mulVec v = 0 → ∃ u, D'.mulVec u = v

def mvpolyMatrixDef_23 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (C : AuxNs5437 ι B) (h₀ : C.rank 0 = a) (h₁ : C.rank 1 = b),
      (∀ k, C.twist 0 k = ta (Fin.cast h₀ k)) ∧ (∀ l, C.twist 1 l = tb (Fin.cast h₁ l)) ∧
      (∀ k l, C.diff 0 k l = D (Fin.cast h₀ k) (Fin.cast h₁ l)) ∧ ∀ j d₀, C.matrixDef_97 j d₀

def auxDef_9691 : Prop := mvpolyMatrixDef_17.{u} → mvpolyMatrixDef_23.{u}

end aux_sym_5167.aux_sym_6953.AuxNs41
