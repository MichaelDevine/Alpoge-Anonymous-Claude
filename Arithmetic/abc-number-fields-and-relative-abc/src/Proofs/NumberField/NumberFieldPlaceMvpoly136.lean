import Proofs.WittVector.WittNumberFieldMvpoly65
import Proofs.WittVector.WittMvpolySubmodule107
import Proofs.NumberField.NumberFieldPlaceMatrix59
import Proofs.MvPolynomial.MvpolyLogNnreal3

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

section
variable {ι κ : Type} {s : ℕ}

def mvpolyDef_244 (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)

def auxDef_10361 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : auxDef_1121 ι Unit s → ℝ := aux_decl_585 n k τ (mvpolyDef_244 u)

def auxDef_11943 (s : ℕ) (j : ℕ) : auxDef_1121 ι Unit s := aux_sym_671 s j ()

def aux_decl_569 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    MvPolynomial (auxDef_1121 ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (aux_sym_6521 : auxDef_1121 ι Unit s)
      (E - Finsupp.weight w a))
    (U.coeff a)

def auxDef_2074 {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R)
    (u : ℕ → ι) :
    auxDef_12142 κ Unit s → MvPolynomial (auxDef_1121 ι Unit s) R
  | Sum.inl i => aux_decl_569 (aux_sym_10288 n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (aux_sym_1981 j f 0) * X (aux_sym_1981 j f 1),
      X (aux_sym_1981 j f 2) * X aux_sym_6521 + X (aux_sym_1981 j f 3) * X (aux_sym_1981 j f 0) - 1] : Fin 2 →
          MvPolynomial (auxDef_1121 ι Unit s) R) a
end

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

def aux_sym_10904 (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊

def aux_decl_868 (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)

def auxDef_10073 (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : auxDef_1121 ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ aux_sym_10904 q (z (u j)),
      (q : 𝓞 F) ^ (aux_sym_6111 n k q J + aux_sym_10904 q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a

def auxDef_12334 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : auxDef_1121 ι Unit s → ℕ
  | Sum.inl l => aux_sym_6111 n k q J * aux_sym_10288 n k τ l
  | Sum.inr (Sum.inl _) => aux_sym_6111 n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![aux_sym_10904 q (z (u j)), aux_sym_6111 n k q J * aux_sym_10288 n k τ (u j),
                                       aux_sym_10904 q (z (u j)) + 1,
      aux_sym_6111 n k q J + 1] : Fin 4 → ℕ) a

def auxDef_7055 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (aux_sym_10288 n k τ) a
end Field

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

def aux_sym_91 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)

def numberFieldPlaceDef_13 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ aux_sym_91 F * w (u : F)

def AuxNs1286 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_4393 (z (u j)) / J)) →
    M ≠ 0 → aux_sym_4393 M ≤ k * J →
  (∀ l, 0 ≤ τ l) ∧ (∀ l, 0 ≤ auxDef_10361 (s := s) n k τ u l ∧ auxDef_10361 (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, g j ≤ aux_sym_1369 k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ aux_decl_868 s z u M ∧ aux_sym_4393 (z (u j)) ≤ auxDef_12700 k * J / 4 ∧
    0 ≤ auxDef_6641 k γ j ∧ auxDef_6641 k γ j + 1 / (aux_sym_1369 k : ℝ) ≤ g j * (aux_sym_4393 (z (u j)) / (auxDef_12700 k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  aux_decl_868 s z u M ≠ 0 ∧ aux_sym_4393 (aux_decl_868 s z u M) ≤ aux_sym_1369 k * (auxDef_12700 k * J)

def numberFieldMvpolyPrimeDef_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (aux_sym_10966 Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ aux_sym_10966 → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, numberFieldMvpolyCoeffDef_7 k aux_sym_10966 J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : auxDef_12142 κ Unit s, numberFieldMvpolyCoeffDef_7 (aux_sym_1369 k) Q' (auxDef_12700 k * J) (auxDef_2074 n k τ (auxDef_7055 n k τ ρ) ρ u i) ∧
    aeval (fun l => (auxDef_10073 n k q J z u c l : F) / (q : F) ^ auxDef_12334 n k q J τ z u l)
        (auxDef_2074 n k τ (auxDef_7055 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, auxDef_10073 n k q J z u c (auxDef_11943 (ι := ι) s j) = z (u j)

def numberFieldMvpolyRingHomDef_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : auxDef_12142 κ Unit s, MvPolynomial.map σ (auxDef_2074 n k τ (auxDef_7055 n k τ ρ) ρ u i) =
      auxDef_2074 n k τ (auxDef_7055 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (aux_sym_10288 n k τ) a ≤ auxDef_7055 n k τ ρ i) ∧
    auxDef_7055 n k τ ρ i ≤ (n + 1) * k ^ 3

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

def mvpolyPrimeCardDef_4 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (AuxNs265 p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (aux_sym_10288 n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : AuxNs265 p) (z' : auxDef_1121 ι Unit s → AuxNs265 p), m * z' aux_sym_6521 = 1 →
    mvpolyPrimeDef_17 p n s (aux_sym_1369 k) z' (auxDef_2074 n k τ E ρ u) (auxDef_11943 s) g (auxDef_10361 n k τ u) (auxDef_6641 k γ) →
    mvpolyPrimeDef_17 p n s k (fun l => m ^ aux_sym_10288 n k τ l * z' (Sum.inl l)) ρ u g τ γ

def primeCoprimeDef_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : AuxNs265 p)

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

theorem aux_lem_5473 (h : numberFieldPlaceDef_8) : numberFieldPlaceDef_13 :=
  fun F _ _ a u hu => h F a u hu

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end
