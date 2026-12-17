import Proofs.WittVector.WittNumberFieldMvpoly35
import Proofs.NumberField.NumberFieldPlaceMatrix11

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 Module
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

abbrev auxDef_13814 (r : ℕ) : Type := Fin 10 ⊕ Fin (r ^ 2 + 1)

def mvpolyDef_215 {R : Type} [CommRing R] (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) :
    Fin 5 → MvPolynomial (auxDef_13814 r) R :=
  ![C (s₀ ^ r) * rename ![.inl 0, .inl 1] G - X (.inl 2) ^ r * X (.inl 3),
    C n₀ * rename ![.inl 0, .inl 1] G - (∏ j, X (.inr j) ^ ex r j) * X (.inl 6),
    X (.inl 4) * X (.inl 2) + X (.inl 5) * X (.inl 7) - C s₀,
    X (.inl 7) - X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1),
    X (.inl 8) * X (.inl 0) + X (.inl 9) * X (.inl 1) - C M]

def mvpolyAevalDef_6 {R : Type} [CommRing R] (j : ℕ) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C (j : R) * X 1, X 1] G

structure MvpolyCoeffEvalStruct {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (h N A o : ℝ)
    (z : auxDef_13814 r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvpolyDef_215 r K G s₀ n₀ M i) = 0
  lead : eval ![0, 1] G ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  aux_sym_4420 : r * aux_sym_2211 s₀ ≤ o ∧ aux_sym_2211 n₀ ≤ o ∧ aux_sym_2211 M ≤ o ∧ ∀ i, aux_sym_2211 (G.coeff i) ≤ o
  range : 0 ≤ A ∧ A ≤ q * h + o
  point : aux_sym_2211 (z (.inl 0)) ≤ h + o ∧ aux_sym_2211 (z (.inl 1)) ≤ h + o ∧ h - o ≤ aux_sym_4393 (z (.inl 0))
  unit : r * aux_sym_2211 (z (.inl 2)) ≤ q * h - A + o ∧ aux_sym_2211 (z (.inl 3)) ≤ A + o
  aux_sym_5421 : K * (h - o) + ((1 - 2 / r) * A - N - o) ≤ aux_sym_4393 (z (.inl 7))
  all : ∀ l, aux_sym_2211 (z l) ≤ (K + q + 1) * (h + o)

def numberFieldFinrankLogDef_23 (q r : ℕ) (F : Type) [Field F] [NumberField F] (H : ℝ) : ℝ :=
  100 * ((q : ℝ) + r) ^ 5 * (H + (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F))

def numberFieldMvpolyExpDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ) (a b : 𝓞 F), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 → eval ![a, b] G ≠ 0 →
    numberFieldFinrankLogDef_23 q r F H ≤ aux_sym_4157.ht ((a : F) / b) →
    ∃ (j : ℕ) (A : ℝ) (z : auxDef_13814 r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
      MvpolyCoeffEvalStruct q r K (mvpolyAevalDef_6 j G) (aux_sym_4157.ht ((a : F) / b)) (numberFieldMvpolyFinrankDef_55 q G a b) A (numberFieldFinrankLogDef_23 q r F H) z s₀ n₀ M

def auxDef_9797 (Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ) : Prop := ∀ B : ℕ → ℕ, auxDef_14062 B → auxDef_11302 (Φ B)

theorem aux_lem_9648 {Φ : (ℕ → ℕ) → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (hB : auxDef_14062 B) (h₁ : auxDef_9797 Φ)
    (h₂ : auxDef_8963) (h₃ : numberFieldLogDef_19) : auxDef_2446 (fun n => Φ B 3 (n + 1)) ∧
      auxDef_3366 fun n => 9 * Φ B 3 (n + 1) * (Φ B 3 (n + 1)).factorial :=
  have h : auxDef_2446 fun n => Φ B 3 (n + 1) := fun n => h₂ n _ (h₁ B hB 3 (n + 1) le_rfl)
  ⟨h, aux_lem_23633 h₃ h⟩

end aux_sym_5167.aux_sym_10058
