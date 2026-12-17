module
public import Proofs.NumberField.NumberFieldPlaceMvpoly105
public import Proofs.NumberField.NumberFieldFinrankLog11
public import Proofs.NumberField.NumberFieldPolyFinrank26
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly99
public import Proofs.Finset.FinsetSumProd8

@[expose] public section

namespace AuxNs3019.AuxNs874
open NumberField Height Real Module Polynomial aux_sym_5167.AuxNs4620 AuxNs3019.aux_sym_2892

def auxDef_7112 (k : ℕ) : ℕ := 2 * (k + 3) ^ 2 * (k + 4) * (6 * k + 11)

def auxDef_11466 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (k e Λ : ℕ) : ℕ :=
  G (auxDef_7112 k) + B e ((2 * k + 8) * (G (auxDef_7112 k + e) * (1 + Λ) + e))

def auxDef_11435 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N s e Λ : ℕ) : ℕ :=
  N * (auxDef_11466 G B (s - 2) e Λ + auxDef_11466 G B (s - 3) e Λ) + s

def auxDef_7593 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : ℕ := auxDef_11466 G B 3 1 0 + 5

def numberFieldFinrankDef_78 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def finsetDef_227 {L : Type} [Field L] {k : ℕ} (N : ℕ) (ρ : Fin (k + 1) → L) (c : L) (X : Finset L) : Prop :=
  ∀ x ∈ X, prodDef_77 ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * prodDef_77 ρ x

def numberFieldFinrankLogDef_88 (G : ℕ → ℕ) : Prop :=
  ∀ N k : ℕ, AuxNs5459 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L), auxDef_1262 ρ →
    ∀ (c : L) (X : Finset L), finsetDef_227 N ρ c X → G (auxDef_7112 k) < X.card → ∃ x ∈ X,
      auxDef_13439 ρ x + finrank ℚ L ≤
        (2 * k + 8) * (G (auxDef_7112 k + finrank ℚ L) * (1 + log |(discr L : ℝ)|) + finrank ℚ L)

def numberFieldFinrankLogDef_121 (G : ℕ → ℕ) : Prop :=
  ∀ N k : ℕ, AuxNs5459 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L), auxDef_1262 ρ →
    ∀ (c : L) (X : Finset L), finsetDef_227 N ρ c X → G (auxDef_7112 k) < X.card → sumDef_41 ρ ≤
      3 * (k + 1) * (2 * k + 8) * (G (auxDef_7112 k + finrank ℚ L) * (1 + log |(discr L : ℝ)|) + finrank ℚ L)

def numberFieldFinrankLogDef_76 (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k Λ : ℕ, AuxNs5459 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], log |(discr L : ℝ)| ≤ Λ →
    ∀ ρ : Fin (k + 1) → L, auxDef_1262 ρ → ∀ (c : L) (X : Finset L), finsetDef_227 N ρ c X → X.card ≤ S k (finrank ℚ L) Λ

def AuxNs2383 (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s Λ : ℕ, auxDef_10682 N s → ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤ Λ →
    ∀ f : F[X], Squarefree f → f.natDegree = s → Multiset.card f.roots = s →
      (polyEvalDef_37 N f).encard ≤ B N s (finrank ℚ F) Λ

def prodDef_45 (B : ℕ) : Prop := ∀ (c : ℚ) (e : Fin 5 → ℚ), c ≠ 0 → Function.Injective e →
  {x : ℚ | IsSquare (c * ∏ i, (x - e i))}.encard ≤ B

def finsetSumDef_147 (B : ℕ) : Prop :=
  (∀ q : ℚ, q ≠ 0 → ∀ S : Set ℚ, 0 ∉ S → (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a * b + q)) → S.encard ≤ (B + 5 : ℕ)) ∧
  (∀ A A' : Set ℚ, 5 ≤ A.encard → (∀ a ∈ A, ∀ b ∈ A', IsSquare (a + b)) → A'.encard ≤ B) ∧
  (∀ A : Set ℚ, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a + b)) → A.encard ≤ (B + 5 : ℕ)) ∧
  (∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), B + 4 ≤ D → Function.Injective (fun T : Finset (Fin D) => a₀ + ∑ i ∈ T, a i) →
    ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)) ∧
  ∀ N : Fin 5 → ℕ, Function.Injective N → (∀ i, 0 < N i) → {d : ℕ | ∀ i, ∃ b : ℕ, b * (b + d) = N i}.encard ≤ B

def numberFieldDef_225 (L : Type) [Field L] [NumberField L] (k R t : ℕ) (E : ℝ) : Prop :=
  ∀ ρ : Fin (k + 1) → L, auxDef_1262 ρ → ∀ (x₀ : L) (X : Finset L), prodDef_77 ρ x₀ ≠ 0 → (∀ x ∈ X, prodDef_77 ρ x ≠ 0) →
    R < X.card → ∃ x ∈ X, auxDef_13439 ρ x ≤ sumDef_93 (auxDef_8720 ρ x \ (auxDef_7956 ρ ∪ auxDef_8720 ρ x₀)) +
      (logHeight₁ x + logHeight₁ x₀ + sumDef_41 ρ + finrank ℚ L) / t + E

def numberFieldPlaceLogDef_3 : Prop := ∀ (L : Type) [Field L] [NumberField L] (r : ℕ) (β : Fin (r + 1) → L), (∀ i, β i ≠ 0) →
  ∃ (a : InfinitePlace L → Fin (r + 1)) (b : FinitePlace L → Fin (r + 1)),
    logHeight β = ∑ w : InfinitePlace L, w.mult * log (w (β (a w))) + ∑ᶠ w : FinitePlace L, log (w (β (b w)))

def numberFieldFinrankSumDef_7 : Prop := ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ : L),
  ∑ a, ∑ b, logHeight₁ (aux_decl_388 ρ a - aux_decl_388 ρ b) + ∑ b, logHeight₁ (x₀ - aux_decl_388 ρ b) +
      (logHeight₁ x + ∑ b, logHeight₁ (x - aux_decl_388 ρ b)) ≤
    (k + 3) ^ 2 * (logHeight₁ x + logHeight₁ x₀ + sumDef_41 ρ + finrank ℚ L)

def numberFieldFinrankLogDef_112 : Prop := numberFieldPlaceLogDef_3 → numberFieldFinrankSumDef_7 →
  ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), cardDef_46 N Q err → ∀ k t g : ℕ, 0 < t →
    (k + 3) ^ 2 * t ≤ g → ∀ (L : Type) [Field L] [NumberField L], Q g (finrank ℚ L) →
      numberFieldDef_225 L k (N g) t (err g (finrank ℚ L) (log |(discr L : ℝ)|))

def numberFieldFinrankLogDef_29 : Prop := numberFieldFinrankLogDef_38 → numberFieldFinrankLogDef_120 → ∀ G : ℕ → ℕ,
  (∀ (k : ℕ) (L : Type) [Field L] [NumberField L], numberFieldDef_225 L k (G (auxDef_7112 k)) (2 * (k + 4) * (6 * k + 11))
    (G (auxDef_7112 k + finrank ℚ L) * (1 + log |(discr L : ℝ)|))) → numberFieldFinrankLogDef_88 G

def auxDef_12572 : Prop := numberFieldFinrankLogDef_38 → ∀ G : ℕ → ℕ, numberFieldFinrankLogDef_88 G →
  numberFieldFinrankLogDef_121 G ∧ ∀ B, numberFieldFinrankDef_78 B → numberFieldFinrankLogDef_76 (auxDef_11466 G B)

def auxDef_8885 : Prop := prodDef_10 → prodDef_52 → ∀ G B, numberFieldFinrankLogDef_76 (auxDef_11466 G B) →
  AuxNs2383 (auxDef_11435 G B)

def auxDef_6956 : Prop := prodDef_10 → ∀ G B, numberFieldFinrankLogDef_76 (auxDef_11466 G B) → prodDef_45 (auxDef_7593 G B)

def auxDef_4002 : Prop := ∀ B, prodDef_45 B → finsetSumDef_147 B

def computableDef_14 : Prop := ∀ G B, Computable G → Computable₂ B →
  Computable fun p : ℕ × ℕ × ℕ × ℕ => auxDef_11435 G B p.1 p.2.1 p.2.2.1 p.2.2.2

theorem aux_lem_28438 (h₁ : numberFieldPlaceLogDef_3) (h₂ : numberFieldFinrankSumDef_7) (h₃ : numberFieldFinrankLogDef_112) (h₄ : numberFieldFinrankLogDef_29)
    (h₅ : auxDef_12572) (h₆ : auxDef_8885) (h₇ : auxDef_6956) (h₈ : auxDef_4002)
    (config : numberFieldFinrankLogDef_38) (meet : numberFieldFinrankLogDef_120) (affine : prodDef_10) (drop : prodDef_52)
    {G : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (fibre : auxDef_1089 G) (count : numberFieldFinrankDef_78 B) :
    numberFieldFinrankLogDef_88 G ∧ numberFieldFinrankLogDef_121 G ∧ AuxNs2383 (auxDef_11435 G B) ∧ prodDef_45 (auxDef_7593 G B) ∧
      finsetSumDef_147 (auxDef_7593 G B) := by
  have aux_sym_3750 : numberFieldFinrankLogDef_88 G := h₄ config meet G fun k L _ _ =>
    h₃ h₁ h₂ _ _ _ fibre k _ (auxDef_7112 k) (by positivity) (le_of_eq (by unfold auxDef_7112; ring)) L trivial
  have twist := (h₅ config G aux_sym_3750).2 B count
  exact ⟨aux_sym_3750, (h₅ config G aux_sym_3750).1, h₆ affine drop G B twist, h₇ affine G B twist, h₈ _ (h₇ affine G B twist)⟩

theorem AuxNs2383.aux_lem_8478 {B : ℕ → ℕ → ℕ → ℕ → ℕ} (h : AuxNs2383 B) : numberFieldPolyCardDef_2 := by
  intro F _ _ n hn
  refine ⟨B 2 n (finrank ℚ F) ⌈log |(discr F : ℝ)|⌉₊, fun f hd hs hr => h 2 n _ ?_ F (Nat.le_ceil _) f hs hd hr⟩
  unfold auxDef_10682 AuxNs5459
  split_ifs with h2
  · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : (n - 1) % 2 = 1))).gcd_eq_one]
    omega
  · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : n % 2 = 1))).gcd_eq_one]
    omega

theorem aux_lem_30661 {B : ℕ} (q : prodDef_45 B) (h : finsetSumDef_147 B) :
    AuxNs3808.prodDef_47 ∧ AuxNs3808.auxDef_3314 ∧ AuxNs3808.auxDef_6246 ∧
      AuxNs3808.auxDef_6058 ∧ AuxNs3808.finsetSumDef_108 ∧ AuxNs3808.auxDef_9987 :=
  ⟨⟨_, q⟩, ⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2.1⟩, ⟨_, h.2.2.2.1⟩, ⟨_, h.2.2.2.2⟩⟩

end AuxNs3019.AuxNs874
