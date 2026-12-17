import Proofs.NumberField.NumberFieldMvpolyPoly8

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs279
open NumberField Height MvPolynomial Module AuxNs2565

def coeffDef_3 {ι τ F : Type} [Field F] (ρ : ι → MvPolynomial τ F) : (Σ i, (ρ i).support) → F :=
  fun p => (ρ p.1).coeff p.2

def aux_sym_10631 {ι τ F : Type} [Field F] (ρ : ι → MvPolynomial τ F) (i : ι) :
    MvPolynomial ((Σ i, (ρ i).support) ⊕ τ) ℤ :=
  ∑ α : (ρ i).support, X (.inl ⟨i, α⟩) * monomial (Finsupp.mapDomain Sum.inr α.1) 1

def mvpolyCardDef_4 : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] (ρ : ι → MvPolynomial τ F),
  Fintype.card ι ≤ n + 3 → Fintype.card τ ≤ n + 3 → (∀ i, ∃ δ ≤ n + 3, (ρ i).IsHomogeneous δ) →
    Fintype.card ((Σ i, (ρ i).support) ⊕ τ) ≤ auxDef_4517 n ∧ ∀ i, aux_sym_270 Sum.isLeft (auxDef_4517 n) (aux_sym_10631 ρ i)

def mvpolyAevalEvalDef_6 : Prop := ∀ (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] (ρ : ι → MvPolynomial τ F) (z : τ → F)
  (w : (Σ i, (ρ i).support) ⊕ τ → F) (i : ι),
  aeval (Sum.elim (coeffDef_3 ρ) z) (aux_sym_10631 ρ i) = eval z (ρ i) ∧
    ((∀ k, w (.inl k) = 0) → ∑ l, w l * aeval (Sum.elim (coeffDef_3 ρ) z) (pderiv l (aux_sym_10631 ρ i)) =
      ∑ l, w (.inr l) * eval z (pderiv l (ρ i)))

def AuxNs5363 : Prop := ∀ (κ τ F : Type) [Fintype κ] [Fintype τ] [Field F] [NumberField F] (c : κ → F) (z : τ → F)
  (Λ : Set τ), numberFieldDef_113 Sum.isLeft (Sum.elim c z) true = logHeight c ∧
    numberFieldDef_113 Sum.isLeft (Sum.elim c z) false = logHeight z ∧
    numberFieldIdealLogDef_6 Sum.isLeft (Sum.inr '' Λ) (Sum.elim c z) = numberFieldIdealLogDef_6 (fun _ => ()) Λ z

def numberFieldFinsetCardDef_4 : Prop := ∀ (κ τ F : Type) [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ] [Field F]
  [NumberField F] (c : κ → F) (z : τ → F) (D : Finset (κ ⊕ τ)) (q : ℕ), (Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) →
    ∑ s : {s // s ∉ D}, numberFieldDef_113 Sum.isLeft (Sum.elim c z) (Sum.isLeft s.1) ≤
      Fintype.card κ * logHeight c + (q + 1) * logHeight z

def auxDef_13067 : Prop := AuxNs5363 → numberFieldFinsetCardDef_4

def AuxNs4279 : Prop := (∀ e U j, U ≤ auxDef_12808 e U j) ∧ (∀ e U j j', j ≤ j' → auxDef_12808 e U j ≤ auxDef_12808 e U j') ∧
  (∀ a b, a ≤ b → auxDef_10462 a ≤ auxDef_10462 b) ∧
  (∀ e (B : ℕ → ℕ → ℕ) n d j, j ≤ auxDef_4517 n → B (auxDef_12808 e (auxDef_4517 n) j) d ≤ lift e B n d) ∧
  ∀ n, n + 3 ≤ auxDef_4517 n

def AuxNs5034 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (e : ℕ → ℕ)
  (U : ℕ), ∃ (j : ℕ) (S : AuxNs343 β x (auxDef_12808 e U j)), S.D.card = j ∧
    ∀ S' : AuxNs343 β x (auxDef_12808 e U (j + 1)), S'.D.card ≠ j + 1

def mvpolyAevalDef_95 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool)
  (x : τ → F) (N E : ℕ) (S : AuxNs343 β x N) (v : τ → τ → F) (H : MvPolynomial τ ℤ), S.Dual v → H ≠ 0 → aux_sym_270 β E H →
    (∀ l ∈ H.vars, l ∉ S.D) → aeval x H = 0 → ∃ s, s ∉ S.D ∧ ∃ S' : AuxNs343 β x (N + (E + 1) ^ (E + 1)), S'.D = insert s S.D

def AuxNs1719 : Prop := AuxNs6304 → mvpolyAevalDef_16 → mvpolyAevalDef_95

def mvpolyCardAevalDef_2 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool)
  (x : τ → F) (e : ℕ → ℕ) (U j : ℕ) (S : AuxNs343 β x (auxDef_12808 e U j)) (v : τ → τ → F) (ι : Type)
  (ρ : ι → MvPolynomial τ ℤ), S.Dual v → S.D.card = j → (∀ S' : AuxNs343 β x (auxDef_12808 e U (j + 1)), S'.D.card ≠ j + 1) →
    (∀ i, aux_sym_270 β U (ρ i)) → (∀ i, aeval x (ρ i) = 0) →
    (∀ s ∉ S.D, β s = false → ∀ i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) ∧
      ¬ ∃ H : MvPolynomial τ ℤ, H ≠ 0 ∧ aux_sym_270 β (e (auxDef_12808 e U j)) H ∧ (∀ l ∈ H.vars, l ∉ S.D) ∧ aeval x H = 0

def AuxNs6149 : Prop := AuxNs6304 → mvpolyAevalDef_95 → mvpolyCardAevalDef_2

def AuxNs4225 : Prop := auxDef_12438 → AuxNs2879 → numberFieldMvpolyFinrankDef_49 → AuxNs5234 → AuxNs3282 → mvpolyCardDef_4 →
  mvpolyAevalEvalDef_6 → AuxNs5363 → numberFieldFinsetCardDef_4 → AuxNs4279 → AuxNs5034 → mvpolyCardAevalDef_2 →
  ∀ aux_sym_889 𝒟 e B C, numberFieldMvpolyMatrixDef_3 aux_sym_889 𝒟 e B C → numberFieldMvpolyFinrankDef_76 aux_sym_889 𝒟 e B C

end aux_sym_5167.AuxNs409.AuxNs279
