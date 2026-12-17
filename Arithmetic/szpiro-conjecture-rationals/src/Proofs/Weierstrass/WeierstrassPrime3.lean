module
public import Proofs.Weierstrass.WeierstrassPrimeFilter

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 WeierstrassCurve

def AuxNs3178 {p : ℕ} [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) : Prop :=
  ∃ r s t : ℤ_[p], W' = (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W

def primeDef_100 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℤ_[p]), ¬ (p : ℤ_[p]) ∣ a → (p : ℤ_[p]) ∣ b ^ 2 - 4 * a * c →
    ∃ x : ℤ_[p], (p : ℤ_[p]) ∣ 2 * a * x + b ∧ (p : ℤ_[p]) ∣ a * x ^ 2 + b * x + c

def primeDef_147 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℤ_[p]),
    (p : ℤ_[p]) ∣ a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2 →
    ∃ x : ℤ_[p], (p : ℤ_[p]) ∣ 3 * x ^ 2 + 2 * a * x + b ∧
      (p : ℤ_[p]) ∣ x ^ 3 + a * x ^ 2 + b * x + c

def weierstrassPrimeDef_36 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), (p : ℤ_[p]) ∣ W.Δ → (p : ℤ_[p]) ∣ W.c₄ →
    ∃ W' : WeierstrassCurve ℤ_[p], AuxNs3178 W W' ∧ HasCuspAtOriginInternal W'

def weierstrassPrimeDef_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), HasCuspAtOriginInternal W →
    (p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W.b₆ →
    ∃ W' : WeierstrassCurve ℤ_[p], AuxNs3178 W W' ∧ AuxNs631 W' 1 1 2 2 3

def weierstrassPrimeDef_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    (AuxNs631 W 1 1 2 2 3 → (p : ℤ_[p]) ^ 7 ∣ aux_sym_4929 W →
      ∃ W' : WeierstrassCurve ℤ_[p], AuxNs3178 W W' ∧ AuxNs631 W' 1 1 2 3 4) ∧
    (AuxNs631 W 1 2 2 3 4 → (p : ℤ_[p]) ^ 5 ∣ W.b₆ →
      ∃ W' : WeierstrassCurve ℤ_[p], AuxNs3178 W W' ∧ AuxNs631 W' 1 2 3 3 5)

def auxDef_8540 : Prop := primeDef_100 → primeDef_147 → weierstrassPrimeDef_5

def weierstrassPrimeDef_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrdersInternal W n →
    ¬ SatisfiesStarConditionInternal W n →
    ∃ W' : WeierstrassCurve ℤ_[p], AuxNs3178 W W' ∧ HasStarOrdersInternal W' (n + 1)

def auxDef_11007 : Prop := primeDef_100 → weierstrassPrimeDef_18

def weierstrassPrimeDef_48 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrdersInternal W n →
    (p : ℤ_[p]) ^ (n + 6) ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ W.c₄ ∧ (p ≠ 2 → ¬ (p : ℤ_[p]) ^ 3 ∣ W.c₄)

def weierstrassPrimeDef_40 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 →
    ∃ W' : WeierstrassCurve ℤ_[p], AuxNs3178 W W' ∧
      ((∃ κ, weierstrassDef_58 W' κ) ∨ AuxNs631 W' 1 2 3 4 6)

def auxDef_957 : Prop := weierstrassPrimeDef_36 → weierstrassPrimeDef_15 → weierstrassPrimeDef_5 → weierstrassPrimeDef_18 → weierstrassPrimeDef_48 → weierstrassPrimeDef_40

def auxDef_9535 : Prop := weierstrassPrimeDef_40 → weierstrassPrimeDef_4

def weierstrassPrimeDef_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), AuxNs3178 W W' →
    HasCuspAtOriginInternal W → HasCuspAtOriginInternal W' →
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 2 ∣ W'.a₆) ∧
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W'.b₈) ∧
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W.b₆ →
      (p : ℤ_[p]) ^ 3 ∣ W'.b₆)

def weierstrassPrimeDef_10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), AuxNs3178 W W' →
    (AuxNs631 W 1 1 2 2 3 → AuxNs631 W' 1 1 2 2 3 →
      (p : ℤ_[p]) ^ 7 ∣ aux_sym_4929 W → (p : ℤ_[p]) ^ 7 ∣ aux_sym_4929 W') ∧
    (AuxNs631 W 1 1 2 3 4 → AuxNs631 W' 1 1 2 3 4 →
      (p : ℤ_[p]) ^ 2 ∣ W.a₂ → (p : ℤ_[p]) ^ 2 ∣ W'.a₂)

def weierstrassPrimeDef_45 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), AuxNs3178 W W' →
    (AuxNs631 W 1 2 2 3 4 → AuxNs631 W' 1 2 2 3 4 →
      (p : ℤ_[p]) ^ 5 ∣ W.b₆ → (p : ℤ_[p]) ^ 5 ∣ W'.b₆) ∧
    (AuxNs631 W 1 2 3 3 5 → AuxNs631 W' 1 2 3 3 5 →
      (p : ℤ_[p]) ^ 4 ∣ W.a₄ → (p : ℤ_[p]) ^ 4 ∣ W'.a₄) ∧
    (AuxNs631 W 1 2 3 4 5 → AuxNs631 W' 1 2 3 4 5 →
      (p : ℤ_[p]) ^ 6 ∣ W.a₆ → (p : ℤ_[p]) ^ 6 ∣ W'.a₆)

def weierstrassPrimeDef_50 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (n : ℕ), AuxNs3178 W W' → 1 ≤ n →
    HasStarOrdersInternal W n → HasStarOrdersInternal W' n → SatisfiesStarConditionInternal W n → SatisfiesStarConditionInternal W' n

def weierstrassPrimeDef_20 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbolInternal),
    AuxNs3178 W W' → weierstrassDef_58 W κ →
    (∀ κ' : KodairaSymbolInternal, weierstrassDef_58 W' κ' → κ = κ') ∧ ¬ AuxNs631 W' 1 2 3 4 6

def auxDef_10948 : Prop :=
  weierstrassPrimeDef_6 → weierstrassPrimeDef_10 → weierstrassPrimeDef_45 → weierstrassPrimeDef_50 → weierstrassPrimeDef_20

def auxDef_535 : Prop := weierstrassPrimeDef_20 → weierstrassPrimeDef_46

def weierstrassPrimeDef_27 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbolInternal), W.Δ ≠ 0 →
    weierstrassDef_58 W κ → κ.auxDef_7558 ≤ W.Δ.valuation + 1

def auxDef_12574 : Prop := weierstrassPrimeDef_48 → weierstrassPrimeDef_27

def auxDef_6453 : Prop := weierstrassPrimeDef_46 → weierstrassPrimeDef_27 → weierstrassPrimeDef_35

def weierstrassPrimeDef_34 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbolInternal) (T : ℕ), 7 ≤ T →
    (∀ n, κ = .ctor_5 n → n + 5 ≤ T) → W'.a₁ = W.a₁ → W'.a₂ = W.a₂ → W'.a₃ = W.a₃ →
    (p : ℤ_[p]) ^ T ∣ W'.a₄ - W.a₄ → (p : ℤ_[p]) ^ T ∣ W'.a₆ - W.a₆ → W'.Δ ≠ 0 →
    W'.Δ.valuation = W.Δ.valuation → W.Δ ≠ 0 → weierstrassDef_58 W κ → weierstrassDef_58 W' κ

def weierstrassPrimeDef_44 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : ℤ) (W : WeierstrassCurve ℤ_[p]), aux_sym_2112 A B ≠ 0 →
    IsModelOfInternal W ((weierstrassDef_71 A B).baseChange ℚ_[p]) →
    W.Δ ≠ 0 ∧
    (padicValInt p (16 * aux_sym_2112 A B) < W.Δ.valuation → 48 * (p : ℤ_[p]) ^ 4 ∣ W.c₄) ∧
    ∀ (A' B' : ℤ) (M T : ℕ), A ≡ A' [ZMOD (p : ℤ) ^ M] → B ≡ B' [ZMOD (p : ℤ) ^ M] →
      2 * T + padicValInt p (16 * aux_sym_2112 A B) ≤ 2 * M + W.Δ.valuation →
      3 * T + 6 + padicValInt p (16 * aux_sym_2112 A B) ≤ 3 * M + W.Δ.valuation →
      ∃ W' : WeierstrassCurve ℤ_[p], IsModelOfInternal W' ((weierstrassDef_71 A' B').baseChange ℚ_[p]) ∧
        W'.a₁ = W.a₁ ∧ W'.a₂ = W.a₂ ∧ W'.a₃ = W.a₃ ∧ (p : ℤ_[p]) ^ T ∣ W'.a₄ - W.a₄ ∧
        (p : ℤ_[p]) ^ T ∣ W'.a₆ - W.a₆ ∧
        W'.Δ * (aux_sym_2112 A B : ℤ_[p]) = W.Δ * (aux_sym_2112 A' B' : ℤ_[p])

def auxDef_7143 : Prop :=
  weierstrassPrimeDef_44 → weierstrassPrimeDef_34 → weierstrassPrimeDef_48 → auxDef_8062 aux_sym_10456

def weierstrassPrimeDef_29 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbolInternal),
    W.Δ ≠ 0 → weierstrassDef_58 W κ → ¬ ((p : ℤ_[p]) ^ 4 ∣ W.c₄ ∧ (p : ℤ_[p]) ^ 12 ∣ W.Δ) ∧
    (¬ (p : ℤ_[p]) ∣ W.Δ → κ.auxDef_7558 = W.Δ.valuation + 1) ∧
    ((p : ℤ_[p]) ∣ W.Δ → ¬ (p : ℤ_[p]) ∣ W.c₄ → 1 + κ.auxDef_7558 = W.Δ.valuation + 1) ∧
    ((p : ℤ_[p]) ∣ W.Δ → (p : ℤ_[p]) ∣ W.c₄ → 2 + κ.auxDef_7558 = W.Δ.valuation + 1)

def weierstrassPrimeDef_8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbolInternal),
    (∀ n, κ ≠ .ctor_4 n) → (∀ n, κ ≠ .ctor_5 (n + 1)) → W.Δ ≠ 0 → weierstrassDef_58 W κ →
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = κ.auxDef_7558 + 1

def weierstrassPrimeDef_55 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → W.Δ ≠ 0 →
    HasStarOrdersInternal W n → SatisfiesStarConditionInternal W n → (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = n + 6

def auxDef_2071 : Prop := weierstrassPrimeDef_8 → weierstrassPrimeDef_55 → weierstrassPrimeDef_48 → weierstrassPrimeDef_29

def primeDef_181 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A B : ℤ, aux_sym_5260 p A B → aux_sym_2112 A B ≠ 0 →
    aux_sym_10456 p A B = auxDef_1166 p A B

def auxDef_4763 : Prop := weierstrassPrimeDef_4 → weierstrassPrimeDef_29 → primeDef_181

def auxDef_13756 : Prop := primeDef_181 → auxDef_6898

def weierstrassDef_72 : Prop :=
  ∀ (C : VariableChange ℚ) (E : WeierstrassCurve ℚ), aux_decl_261 (C • E) = aux_decl_261 E

def weierstrassDef_38 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ A B : ℤ, aux_sym_1463 A B ∧ aux_sym_2112 A B ≠ 0 ∧
    weierstrassDef_54 (weierstrassDef_71 A B) = weierstrassDef_54 E

def auxDef_2284 : Prop :=
  ∀ A B A' B' : ℤ, aux_sym_1463 A B → aux_sym_1463 A' B' →
    weierstrassDef_54 (weierstrassDef_71 A B) = weierstrassDef_54 (weierstrassDef_71 A' B') → A = A' ∧ B = B'

def auxDef_10277 : Prop :=
  ∀ X : ℝ, Set.BijOn (fun q : ℤ × ℤ => weierstrassDef_54 (weierstrassDef_71 q.1 q.2))
    (auxDef_9055 aux_sym_10456 X) (weierstrassDef_76 X)

def auxDef_8323 : Prop :=
  weierstrassDef_38 → auxDef_2284 → weierstrassDef_72 → auxDef_6898 →
    auxDef_10277

end AuxNs3019.AuxNs531
