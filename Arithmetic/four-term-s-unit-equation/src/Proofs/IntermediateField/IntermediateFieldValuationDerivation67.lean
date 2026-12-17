import Proofs.Valuation.ValuationDerivationFinsetDefs
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation34

noncomputable section
namespace aux_sym_5167.aux_sym_4461
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

def finsetSumDef_15 : Prop := ∀ c : Fin 4 → ℤ, (∀ i, Odd (c i)) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite
def auxDef_10273 : Prop :=
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 = y 2 ^ 8 + y 3 ^ 8 ∧
    y 0 ^ 8 ≠ y 2 ^ 8 ∧ y 0 ^ 8 ≠ y 3 ^ 8}.Finite ∧
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 + y 2 ^ 8 = y 3 ^ 8}.Finite

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)
  (a : Fin 4 → F) (ζ : F) (X : Γ)
def AuxNs3684 : Prop := ∃ i j, S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a ∧ ∀ c : K, ¬ S.aux_sym_6643 (a j / a i - algebraMap K F c) < 1
def AuxNs203 : Prop := X ≠ 0 ∧ aux_sym_9748 X = 0 ∧ aux_sym_5675 D S.aux_sym_6643 S.δ0 a ζ ≤ X ^ 2 ∧ ∀ d, aux_sym_5675 D (S.w d) (S.δ d) a ζ ≤ X ^ 2
def Top : Prop := AuxNs203 S a ζ X ∧ aux_sym_5675 D S.aux_sym_6643 S.δ0 a ζ = X ^ 2 ∧ aux_sym_261 D S.aux_sym_6643 S.δ0 a ζ ≤ S.aux_sym_6643 2 * X ∧
  ∀ d, aux_sym_261 D (S.w d) (S.δ d) a ζ ≤ S.w d 2 * X
def Flat : Prop := X ≠ 0 ∧ aux_sym_9748 X = 0 ∧ aux_sym_142 D S.aux_sym_6643 S.δ0 a X ∧ ∀ d, aux_sym_142 D (S.w d) (S.δ d) a X
def auxDef_11277 (L : Γ) : Prop := auxDef_189 D S.aux_sym_6643 a = L ∧ (∀ d, auxDef_189 D (S.w d) a = L) ∧
  (S.aux_sym_6643 (a 0) = S.aux_sym_6643 (a 1) → S.aux_sym_6643 (a 2) = S.aux_sym_6643 (a 3) →
    ∃ κ : K, S.aux_sym_6643 (lam D a - algebraMap K F κ) < S.aux_sym_6643 (algebraMap K F κ))
def auxDef_6348 (d : S.Dir) : Prop := aux_sym_7087 (S.w d) a ∧ aux_sym_9748 (aux_sym (S.w d) a) < 0
def auxDef_1794 (K : Type) [Field K] [Algebra K F] (a : Fin 4 → F) : Prop :=
  ∀ u, aux_sym_9762 K u → ∀ i j, i ≠ j → max (u (a i)) (u (a j)) = aux_sym_4 u a
end

def AuxNs366 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F},
    aux_sym_348 2 K F D → (Fin 4 → F) → F → Γ → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ), z ^ 8 = -1 → aux_sym_9970 D a → P S a (algebraMap K F z) X

def AuxNs297 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F), w 2 < 1 → aux_sym_49 2 w δ →
  (∀ a : Fin 4 → F, a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 →
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) +
      (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ w 2 * aux_sym_4 w a ^ 8) ∧
  ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
    max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))
def auxDef_34 : Prop := AuxNs366 fun {_ _} _ _ _ {D} S a ζ _ => aux_sym_5675 D S.aux_sym_6643 S.δ0 a ζ ≠ 0 ∧ ∀ d,
  aux_sym_5675 D (S.w d) (S.δ d) a ζ ≠ 0 ∧ aux_sym_6360 (aux_sym_5675 D (S.w d) (S.δ d) a ζ) = aux_sym_6360 (aux_sym_5675 D S.aux_sym_6643 S.δ0 a ζ) ∧
  ∀ i, (∃ s, aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a ζ (i, s))) → ∃ s, aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a ζ (i, s))
def Choice : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), w 2 < 1 → aux_sym_49 2 w δ →
  ζ ^ 8 = -1 → aux_sym_9970 D a → ∀ q, aux_sym_9970 D (aux_sym_78 a ζ q) ∧ (aux_sym_644 D w δ (aux_sym_78 a ζ q) →
    aux_sym_5675 D w δ a ζ = aux_sym_2658 D w δ (aux_sym_78 a ζ q) ∧ aux_sym_261 D w δ a ζ = auxDef_5415 D w δ (aux_sym_78 a ζ q) ∧
    ∀ q', aux_sym_644 D w δ (aux_sym_78 a ζ q') → q'.1 = q.1)
def auxDef_8660 : Prop := AuxNs366 fun {_ _} _ _ _ {D} S a ζ X => AuxNs203 S a ζ X → ∀ d,
  aux_sym_6360 (max (aux_sym_261 D (S.w d) (S.δ d) a ζ) (S.aux_sym_6643 2 * X)) = aux_sym_6360 (max (aux_sym_261 D S.aux_sym_6643 S.δ0 a ζ) (S.aux_sym_6643 2 * X))
def auxDef_11537 : Prop := AuxNs366 fun {_ _} _ _ _ {D} S a ζ X => AuxNs203 S a ζ X → S.aux_sym_6643 2 * X < aux_sym_261 D S.aux_sym_6643 S.δ0 a ζ →
  (∀ d, aux_sym_261 D (S.w d) (S.δ d) a ζ ≤ aux_sym_261 D S.aux_sym_6643 S.δ0 a ζ) →
  ¬ AuxNs3684 S a ∧ ∀ d, aux_sym_261 D (S.w d) (S.δ d) a ζ = aux_sym_261 D S.aux_sym_6643 S.δ0 a ζ
def auxDef_11888 : Prop := AuxNs366 fun {_ _} _ _ _ {D} S a ζ _ => ∀ d B, aux_sym_363 D a ⊆ B → S.aux_sym_311 B d →
  0 ≤ aux_sym_9748 (aux_sym_5675 D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ aux_sym_9748 (aux_sym_261 D (S.w d) (S.δ d) a ζ) ∧ ∀ g ∈ aux_sym_363 D a, aux_sym_9748 (S.w d g) = 0
def auxDef_12683 : Prop := AuxNs366 fun {K _} _ _ _ {D} S a ζ _ => auxDef_1794 K a → ∀ d n, 0 ≤ n →
  S.AuxNs329 (aux_sym_10853 D (S.δ d) a ζ) n d → 0 ≤ aux_sym_9748 (aux_sym_5675 D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ aux_sym_9748 (aux_sym_261 D (S.w d) (S.δ d) a ζ) ∧
  0 ≤ aux_sym_9748 (aux_sym_2 D (S.w d) a) ∧ ∀ q, aux_sym_9748 (aux_sym (S.w d) (aux_sym_78 a ζ q)) = 0 ∧ 0 ≤ aux_sym_9748 (aux_sym_6 D (S.w d) (aux_sym_78 a ζ q)) ∧
    0 ≤ aux_sym_9748 (aux_sym_5 (S.w d) (aux_sym_78 a ζ q))
def auxDef_2509 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), ζ ^ 8 = -1 → aux_sym_9970 D a →
  (∀ g ∈ aux_sym_10853 D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) →
  (∀ f ∈ ({fun v => aux_sym_5675 D v δ a ζ, fun v => aux_sym_261 D v δ a ζ, fun v => aux_sym_2 D v a} : Set (Valuation F Γ → Γ)),
    ∃ g ∈ aux_sym_10853 D δ a ζ, f w = w g ∧ f w' = w' g) ∧
  ∀ q, (aux_sym_644 D w δ (aux_sym_78 a ζ q) ↔ aux_sym_644 D w' δ (aux_sym_78 a ζ q)) ∧ (aux_sym_7087 w (aux_sym_78 a ζ q) ↔ aux_sym_7087 w' (aux_sym_78 a ζ q)) ∧
    ∀ f ∈ ({fun v => aux_sym v (aux_sym_78 a ζ q), fun v => aux_sym_43 v (aux_sym_78 a ζ q), fun v => aux_sym_6 D v (aux_sym_78 a ζ q),
      fun v => aux_sym_5 v (aux_sym_78 a ζ q)} : Set (Valuation F Γ → Γ)), ∃ g ∈ auxDef_1897 20 (aux_sym_1281 D δ a ζ), f w = w g ∧ f w' = w' g
def auxDef_9999 : Prop := AuxNs366 fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → AuxStruct21 D S.aux_sym_6643 S.δ0 a ζ X →
  ∀ d, AuxStruct21 D (S.w d) (S.δ d) a ζ X
def auxDef_5840 : Prop := AuxNs366 fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 ζ i a) X → Flat S (aux_sym_425 ζ i a) X
def auxDef_1867 : Prop := AuxNs366 fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 ζ i a) X → ¬ aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 ζ i a) X → ¬ AuxNs3684 S a ∧
  (∀ d, ¬ aux_sym_142 D (S.w d) (S.δ d) (aux_sym_425 ζ i a) X) ∧
  ((∀ d, aux_sym_5675 D (S.w d) (S.δ d) a ζ = X ^ 2 → 0 ≤ aux_sym_9748 (aux_sym_43 (S.w d) (aux_sym_425 ζ i a) * aux_sym_2 D (S.w d) a)) →
    ∀ d, aux_sym_5675 D (S.w d) (S.δ d) a ζ = X ^ 2 ∧ aux_sym_9748 (aux_sym_43 (S.w d) (aux_sym_425 ζ i a) * aux_sym_2 D (S.w d) a) = 0)
def auxDef_14044 : Prop := AuxNs366 fun {_ _} _ _ _ {D} S a _ X => Flat S a X →
  (∀ d, auxDef_189 D (S.w d) a ≤ auxDef_189 D S.aux_sym_6643 a) → auxDef_11277 S a (auxDef_189 D S.aux_sym_6643 a)
def AuxNs29 : Prop := AuxNs366 fun {_ _} _ _ _ {D} S a _ X => ∀ L, Flat S a X → auxDef_11277 S a L →
  (aux_sym_7087 S.aux_sym_6643 a → S.aux_sym_6643 (aux_sym_1755 D a) < X ∨ ∀ d, S.w d (aux_sym_1755 D a) = X) ∧
  (X < S.aux_sym_6643 2 * L ^ 2 → aux_sym_43 S.aux_sym_6643 a = 1 → aux_sym_7087 S.aux_sym_6643 a ∧ (AuxNs3684 S a → S.aux_sym_6643 (aux_sym_1755 D a) < X ∧
    (∃ d, aux_sym (S.w d) a < 1) ∧ ∃ d, aux_sym (S.w d) (aux_sym_648 a) < 1))
def auxDef_251 : Prop := AuxNs366 fun S a _ X => ∀ L, Flat S a X → auxDef_11277 S a L →
  Flat S (aux_sym_648 a) X ∧ auxDef_11277 S (aux_sym_648 a) L
def auxDef_9579 : Prop := AuxNs366 fun {_ _} _ _ _ {D} S a _ X => ∀ L d0, Flat S a X → auxDef_11277 S a L → aux_sym S.aux_sym_6643 a < 1 →
  ¬ aux_sym_7087 S.aux_sym_6643 a → aux_sym_7087 (S.w d0) a → X = S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 a ^ 4 * L ^ 2 ∧
  ((∃ d, auxDef_6348 S a d ∧ S.w d (aux_sym_1755 D a) = X) ∨
    (∃ d d', d ≠ d' ∧ auxDef_6348 S a d ∧ auxDef_6348 S a d') ∧ ∀ d, aux_sym_9748 (aux_sym_5 (S.w d) a) = 0)
def auxDef_58 : Prop := AuxNs366 fun {_ _} _ _ _ {D} S a _ X => ∀ L d1 d2, Flat S a X → auxDef_11277 S a L →
  X < S.aux_sym_6643 2 * L ^ 2 → aux_sym_43 S.aux_sym_6643 a = 1 → AuxNs451 S d1 → 0 < aux_sym_9748 (S.w d1 (a 1 / a 3)) →
  (∀ d, d ≠ d1 → d ≠ d2 → aux_sym_9748 (S.w d (a 1 / a 3)) = 0) → (∀ d, aux_sym_6 D (S.w d) a ≤ aux_sym_6 D S.aux_sym_6643 a) →
  aux_sym_5 S.aux_sym_6643 a ≤ S.aux_sym_6643 16 ∧ (aux_sym_9748 (aux_sym_5 (S.w d1) a) ≤ 2 * aux_sym_9748 (S.w d1 (a 1 / a 3)) ∨
    aux_sym_9748 (aux_sym_5 (S.w d2) a) ≤ 2 * aux_sym_9748 (S.w d1 (a 1 / a 3)))
def AuxNs1603 : Prop := AuxNs366 fun {_ F} _ _ _ {_} S _ _ _ => ∀ (A : F) (m : ℤ) d1 d2, 0 < m →
  S.aux_sym_6643 (A ^ 8 - 1) = S.aux_sym_6643 8 → (∀ d, d ≠ d1 → 0 ≤ aux_sym_9748 (S.w d (A ^ 8 - 1))) →
  -8 * m ≤ aux_sym_9748 (S.w d1 (A ^ 8 - 1)) → 6 * m ≤ aux_sym_9748 (S.w d2 (A ^ 8 - 1)) → False
def valuationAlgHomDef_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F)
    (u : Valuation F Γ) : Prop := aux_sym_9762 K u ∧ ∃ (c : Fin 4 → K) (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  Function.Injective r ∧ n 0 ≠ n 1 ∧ n 0 ≠ n 2 ∧ n 0 + n 3 ≠ 0 ∧ ∀ i, n i ≠ 0 ∧ 8 ∣ padicValRat 2 (n i) ∧
    c i ^ 8 = n i ∧ u (a i - algebraMap K F (c i)) < 1 ∧ u (D (a i) / a i - algebraMap K F (κ * r i)) < 1
def AuxStruct13 : Prop := AuxNs366 fun {K _} _ _ _ {D} S a ζ X => ∀ d u, X ≠ 0 → valuationAlgHomDef_5 D a u →
  AuxNs3697 2 K (aux_sym_10853 D (S.δ d) a ζ) (S.w d) (S.δ d) u → ¬ AuxStruct21 D (S.w d) (S.δ d) a ζ X ∧
  ∀ i, aux_sym_142 D (S.w d) (S.δ d) (aux_sym_425 ζ i a) X → X < S.w d 2 * auxDef_189 D (S.w d) (aux_sym_425 ζ i a) ^ 2

def auxDef_8836 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type},
    (V → aux_sym_348 2 K F D) → (Fin 4 → F) → F → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F) (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a (algebraMap K F z)),
    z ^ 8 = -1 → aux_sym_9970 D a → auxDef_1794 K a → aux_sym_363 D a ⊆ B → Core C → P C.S a (algebraMap K F z)
def auxDef_8920 : Prop := auxDef_8836 fun {_ _} _ _ _ {D _} S a ζ => (∃ x, AuxNs3684 (S x) a) ∧ ∃ X, (∃ x, Top (S x) a ζ X) ∧
  ∀ x, aux_sym_5675 D (S x).aux_sym_6643 (S x).δ0 a ζ = X ^ 2 → Top (S x) a ζ X
def AuxNs5531 : Prop := auxDef_8836 fun {_ _} _ _ _ {D _} S a ζ => ∃ X, X ≠ 0 ∧
  ((∀ x d, AuxStruct21 D ((S x).w d) ((S x).δ d) a ζ X) ∨
    ∃ i L, ∀ x, Flat (S x) (aux_sym_425 ζ i a) X ∧ auxDef_11277 (S x) (aux_sym_425 ζ i a) L)
def AuxNs23 : Prop := auxDef_8836 fun S a ζ => ∀ X i L, (∀ x, Flat (S x) (aux_sym_425 ζ i a) X ∧ auxDef_11277 (S x) (aux_sym_425 ζ i a) L) →
  ∀ x, (S x).aux_sym_6643 2 * L ^ 2 ≤ X
def AuxNs1902 : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
  (c : Fin 4 → K) (a : Fin 4 → F), aux_decl_37 D → (∀ i, c i ≠ 0 ∧ a i ≠ 0) → ∑ i, algebraMap K F (c i) * a i ^ 8 = 0 →
  (∀ i j, i ≠ j → algebraMap K F (c i) * a i ^ 8 + algebraMap K F (c j) * a j ^ 8 ≠ 0) → (∃ i j, aux_sym_68 D a i j ≠ 0) →
  (∀ i j, i ≠ j → aux_sym_68 D a i j ≠ 0) ∧ auxDef_1794 K a ∧ ∀ u, aux_sym_9762 K u → ∃ g, u g ≤ 1 ∧ u (D g) = 1
def valuationDerivationDef_3 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L), AuxNs699 k L →
  k⟮t⟯ = ⊤ → ∃ (D : Derivation k L L) (u : Valuation L Γ), aux_decl_37 D ∧ aux_sym_9762 k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1
def aux_sym_141 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (a : Fin 4 → F) (u : Valuation F Γ), aux_decl_37 D → AuxNs464 2 D → aux_sym_9970 D a → ¬ valuationAlgHomDef_5 D a u

def AuxStruct28 (P : Prop) : Prop := AuxNs297 → Choice → auxDef_34 → P
def auxDef_11732 : Prop := auxDef_34 → auxDef_8660 → auxDef_11537 → auxDef_11888 → auxDef_12683 → auxDef_2509 → auxDef_8920
def auxDef_9979 : Prop := Choice → auxDef_34 → auxDef_11888 → auxDef_12683 → auxDef_2509 → auxDef_8920 → auxDef_9999 → auxDef_5840 →
  auxDef_1867 → auxDef_14044 → AuxNs5531
def auxDef_9665 : Prop := Choice → auxDef_11888 → auxDef_12683 → auxDef_2509 → auxDef_8920 → AuxNs29 → auxDef_251 → auxDef_9579 → auxDef_58 → AuxNs1603 → AuxNs23
def auxDef_789 : Prop := AuxNs1902 → AuxNs5531 → AuxNs23 → AuxStruct13 → aux_sym_141
def auxDef_1211 : Prop := AuxStruct209 → AuxNs322 → auxDef_9808 → AuxNs1902 → valuationDerivationDef_3 → aux_sym_141 → finsetSumDef_15
def auxDef_3769 : Prop := AuxNs297 → Choice
def auxDef_6589 : Prop := AuxNs297 → Choice → auxDef_34
def auxDef_8389 : Prop := finsetSumDef_15 → auxDef_10273

theorem aux_lem_7322 (e1 : AuxStruct209) (e2 : AuxNs322) (aux_sym_7858 : auxDef_9808) (r : AuxNs297) (c : auxDef_3769)
    (t : auxDef_6589) (h1 : AuxStruct28 auxDef_8660) (h2 : AuxStruct28 auxDef_11537) (h3 : auxDef_11888) (h4 : auxDef_12683) (h5 : auxDef_2509)
    (aux_sym_10106 : AuxStruct28 auxDef_9999) (h7 : AuxStruct28 auxDef_5840) (h_step_21241 : AuxStruct28 auxDef_1867) (h_step_256 : AuxStruct28 auxDef_14044) (h_step_42554 : AuxStruct28 AuxNs29)
    (h_step_8262 : auxDef_251) (h_step_11541 : AuxStruct28 auxDef_9579) (h12 : AuxStruct28 auxDef_58) (h13 : AuxNs1603) (h_step_24143 : AuxStruct28 AuxStruct13) (g1 : auxDef_11732) (g2 : auxDef_9979)
    (aux_sym_8244 : auxDef_9665) (aux_sym_10718 : AuxNs1902) (aux_sym_1654 : valuationDerivationDef_3) (aux_sym_4651 : auxDef_789) (aux_sym_421 : auxDef_1211) : finsetSumDef_15 :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  aux_sym_421 e1 e2 aux_sym_7858 aux_sym_10718 aux_sym_1654 (aux_sym_4651 aux_sym_10718 (g2 c t h3 h4 h5 e (aux_sym_10106 r c t) (h7 r c t) (h_step_21241 r c t) (h_step_256 r c t))
    (aux_sym_8244 c h3 h4 h5 e (h_step_42554 r c t) h_step_8262 (h_step_11541 r c t) (h12 r c t) h13) (h_step_24143 r c t))

end aux_sym_5167.aux_sym_4461
