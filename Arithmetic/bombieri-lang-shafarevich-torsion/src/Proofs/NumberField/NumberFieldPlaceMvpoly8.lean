import Proofs.NumberField.NumberFieldPlaceMvpoly39

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 auxDef_6706 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

def numberFieldPlaceDef_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ aux_sym_4393 x ∧ aux_sym_4393 x ≤ aux_sym_2211 x ∧ aux_sym_4393 (x * y) ≤ aux_sym_4393 x + aux_sym_4393 y

def auxDef_5949 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (aux_sym_6686 n k : ℝ) * τ l ≤ aux_sym_10288 n k τ l ∧ aux_sym_10288 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : auxDef_1121 ι Unit s, 0 ≤ auxDef_10361 (s := s) n k τ u l ∧ auxDef_10361 (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, auxDef_10361 (s := s) n k τ u (aux_sym_1981 j () 1) = aux_sym_10288 n k τ (u j) * auxDef_709 n k

def numberFieldDef_190 : Prop := numberFieldPlaceDef_4 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_4393 (z (u j)) / J)) →
    M ≠ 0 → aux_sym_4393 M ≤ k * J →
  (∀ j < s, g j ≤ aux_sym_1369 k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ aux_decl_868 s z u M ∧ aux_sym_4393 (z (u j)) ≤ auxDef_12700 k * J / 4 ∧
    0 ≤ auxDef_6641 k γ j ∧ auxDef_6641 k γ j + 1 / (aux_sym_1369 k : ℝ) ≤ g j * (aux_sym_4393 (z (u j)) / (auxDef_12700 k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  aux_decl_868 s z u M ≠ 0 ∧ aux_sym_4393 (aux_decl_868 s z u M) ≤ aux_sym_1369 k * (auxDef_12700 k * J)

def numberFieldPrimeLogDef_5 : Prop := numberFieldFinrankLogDef_28 → ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  auxDef_26 ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (auxDef_12700 k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (aux_sym_1369 k : ℝ) * (Q' + 1) * Real.log q ≤ auxDef_12700 k * J ∧ Real.log q ≤ auxDef_6706 k * J ∧
    Q' * Real.log q ≤ auxDef_12700 k * J ∧ Q' * Real.log (3 + aux_sym_91 F) ≤ auxDef_12700 k * J

def numberFieldPrimeLogDef_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ auxDef_6706 k * J → (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, auxDef_12334 (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤ auxDef_10361 (s := s) n k τ u (Sum.inl l) * (auxDef_12700 k * J) ∧
    Q' * (aux_sym_2211 (auxDef_10073 (s := s) n k q J z u c (Sum.inl l)) - auxDef_12334 (s := s) n k q J τ z u (Sum.inl l) * Real.log q) ≤
      auxDef_12700 k * J) ∧
  auxDef_12334 (s := s) n k q J τ z u aux_sym_6521 * Real.log q ≤ auxDef_10361 (s := s) n k τ u aux_sym_6521 * (auxDef_12700 k * J) ∧
    Q' * (aux_sym_2211 (auxDef_10073 (s := s) n k q J z u c aux_sym_6521) - auxDef_12334 (s := s) n k q J τ z u aux_sym_6521 * Real.log q) ≤ auxDef_12700 k * J

def numberFieldPrimeLogDef_6 : Prop := numberFieldPlaceDef_4 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ auxDef_6706 k * J → Q' * Real.log q ≤ auxDef_12700 k * J → (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    auxDef_12334 (s := s) n k q J τ z u (aux_sym_1981 j () a) * Real.log q ≤ auxDef_10361 (s := s) n k τ u (aux_sym_1981 j () a) * (auxDef_12700 k * J) ∧
    Q' * (aux_sym_2211 (auxDef_10073 (s := s) n k q J z u c (aux_sym_1981 j () a)) - auxDef_12334 (s := s) n k q J τ z u (aux_sym_1981 j () a) * Real.log q) ≤
      auxDef_12700 k * J

def numberFieldPlaceRingHomDef_5 : Prop := numberFieldPlaceDef_4 → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ auxDef_6706 k * J → Q' * Real.log q ≤ auxDef_12700 k * J → Q' * Real.log (3 + aux_sym_91 F) ≤ auxDef_12700 k * J →
    (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (aux_sym_6111 n k q J + aux_sym_10904 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ aux_sym_91 F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    auxDef_12334 (s := s) n k q J τ z u (aux_sym_1981 j () a) * Real.log q ≤ auxDef_10361 (s := s) n k τ u (aux_sym_1981 j () a) * (auxDef_12700 k * J) ∧
    Q' * (aux_sym_2211 (auxDef_10073 (s := s) n k q J z u c (aux_sym_1981 j () a)) - auxDef_12334 (s := s) n k q J τ z u (aux_sym_1981 j () a) * Real.log q) ≤
      auxDef_12700 k * J

def numberFieldMvpolyDef_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (aux_sym_10966 Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J → Q' + 1 ≤ aux_sym_10966 →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, numberFieldMvpolyCoeffDef_7 k aux_sym_10966 J (ρ i)) →
  ∀ i : auxDef_12142 κ Unit s, numberFieldMvpolyCoeffDef_7 (aux_sym_1369 k) Q' (auxDef_12700 k * J) (auxDef_2074 n k τ (auxDef_7055 n k τ ρ) ρ u i)

def numberFieldMvpolyPrimeDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : auxDef_12142 κ Unit s,
    aeval (fun l => (auxDef_10073 n k q J z u c l : F) / (q : F) ^ auxDef_12334 n k q J τ z u l) (auxDef_2074 n k τ (auxDef_7055 n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, auxDef_10073 n k q J z u c (auxDef_11943 (ι := ι) s j) = z (u j)

def mvpolyRingHomDef_17 : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R') (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (aux_decl_569 (s := s) w E U) = aux_decl_569 (s := s) w E (MvPolynomial.map σ U)

def numberFieldMvpolyRingHomDef_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (aux_sym_10288 n k τ) a ≤ auxDef_7055 n k τ ρ i) ∧
    auxDef_7055 n k τ ρ i ≤ (n + 1) * k ^ 3

end aux_sym_5167.aux_sym_10058.AuxNs5223
