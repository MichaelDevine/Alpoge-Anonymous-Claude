module
public import Proofs.MvPolynomial.MvpolyAlgHomFinset3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open Fintype (card)

def cardDef_38 : Prop :=
  (∀ (γ ι : Type) (P : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b b' : ℕ), b ≤ b' →
    aux_decl_773 P b → aux_decl_773 P b') ∧
  (∀ (γ ι : Type) (P Q : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (u : ι → S), P S c u ↔ Q S c u) → aux_decl_773 P b → aux_decl_773 Q b) ∧
  ∀ (γ ι J : Type) [Fintype J] (P : J → ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ),
    (∀ j, aux_decl_773 (P j) b) → aux_decl_773 (fun S _ _ c u => ∀ j, P j S c u) ((card J + 1) * b)

def polyAevalDef_17 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (W f : Polynomial R), W.Monic →
  ((∀ (K : Type) [Field K] [Algebra R K] (ϑ : K), Polynomial.aeval ϑ W = 0 → Polynomial.aeval ϑ f = 0) ↔
    f ^ W.natDegree %ₘ W = 0)

def mvpolyPolyAlgHomDef_23 : Prop := ∀ (γ ι : Type) (s b : ℕ) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (D P : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)), W.Monic → AuxNs4315 b W → AuxNs4315 b D →
  AuxNs4315 b P → ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), (∀ i, aux_sym_388 ((b + 2) ^ 4) (Y i)) ∧
    ∀ (S : Type) [Field S] (c : γ → S) (u : ι → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        mvpolyPolyEvalDef_14 (algebraMap S S' ∘ c) t ϑ W = 0 → mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ D ≠ 0 →
          mvpolyPolyEvalDef_14 (algebraMap S S' ∘ Sum.elim c u) t ϑ P = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0)

def auxDef_4701 : Prop := polyAevalDef_17 → mvpolyPolyAlgHomDef_23

def mvpolyPolyAlgHomDef_6 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), AuxNs6762 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.AuxNs32 ρ g → ∀ (b : Fin (card σ)) (i : Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ cardDef_95 γ σ s r n) ⊕ Fin s) ℤ), AuxNs4315 (G g) D ∧
      AuxNs4315 (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : cardDef_95 γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let aux_sym_1945 := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.AuxNs315 c' t ϑ → ∑ l, aeval (𝒮.aux_sym_271 c' t ϑ) (pderiv l (ρ i)) *
            (𝒮.aux_sym_271 c' t ϑ l * 𝒮.auxDef_7086 c' t ϑ (Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) 0) l) = 0) ↔
          (mvpolyPolyEvalDef_14 c' t ϑ 𝒮.W = 0 → mvpolyPolyEvalDef_14 aux_sym_1945 t ϑ D ≠ 0 → mvpolyPolyEvalDef_14 aux_sym_1945 t ϑ P = 0))

def mvpolyPolyAlgHomDef_2 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), AuxNs6762 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r n g : ℕ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.AuxNs32 ρ g →
  ∀ (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r),
    ∃ D P : Polynomial (MvPolynomial ((γ ⊕ cardDef_95 γ σ s r n) ⊕ Fin s) ℤ), AuxNs4315 (G g) D ∧
      AuxNs4315 (G g) P ∧ ∀ (S : Type) [Field S] (S' : Type) [Field S'] [Algebra S S'] (c : γ → S)
        (u : cardDef_95 γ σ s r n → S) (t : Fin s → S') (ϑ : S'),
        let c' := algebraMap S S' ∘ c
        let aux_sym_1945 := algebraMap S S' ∘ Sum.elim c u
        ((𝒮.AuxNs315 c' t ϑ → ∀ y, 𝒮.aux_sym_14 c' t ϑ I ≠ 0 →
            let v := 𝒮.auxDef_7086 c' t ϑ (Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) y)
            (∀ j, v (I j) = 0) → v l ^ n +
              ∑ k, aeval (fun I' => 𝒮.aux_sym_14 c' t ϑ I' / 𝒮.aux_sym_14 c' t ϑ I) (mvpolyFinsetCardDef_3 u b I l k) * v l ^ (k : ℕ) = 0) ↔
          (mvpolyPolyEvalDef_14 c' t ϑ 𝒮.W = 0 → mvpolyPolyEvalDef_14 aux_sym_1945 t ϑ D ≠ 0 → mvpolyPolyEvalDef_14 aux_sym_1945 t ϑ P = 0))

def mvpolyCardDef_17 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), AuxNs6762 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.AuxNs32 ρ g →
    aux_decl_773 (fun S _ _ c (u : cardDef_95 γ σ s r n → S) => mvpolyAlgHomDef_2 𝒮 ρ c n (aux_sym_4468 u) (mvpolyFinsetCardDef_3 u)) (G^[3] g)

def auxDef_12593 : Prop := cardDef_38 → mvpolyPolyAlgHomDef_23 → mvpolyPolyAlgHomDef_6 → mvpolyPolyAlgHomDef_2 → mvpolyCardDef_17

def mvpolyCardDef_9 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), AuxNs6762 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r n g : ℕ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ), s ≤ card σ →
  (card σ + r + 1) ^ (card σ + 1) ≤ a → n ≤ g → 𝒮.AuxNs32 ρ g →
    aux_decl_773 (fun S _ _ c (u : cardDef_95 γ σ s r n → S) =>
      𝒮.AuxNs315 c (auxDef_6660 u) (AuxNs3140 u) ∧ 𝒮.aux_decl_392 c (auxDef_6660 u) (AuxNs3140 u) (aux_sym_4468 u)) (G g)

def mvpolyCardCoeffDef_4 : Prop := ∀ (γ σ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S] (s r n : ℕ),
  (∀ (u : cardDef_95 γ σ s r n → S) b I l k, (mvpolyFinsetCardDef_3 u b I l k).totalDegree ≤ n ∧
    ∀ α, (mvpolyFinsetCardDef_3 u b I l k).coeff α ∈ insert 0 (Set.range u)) ∧
  ∀ (z : Fin (card σ) → γ → S) (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n →
    MvPolynomial (Fin s → σ ⊕ Fin r) S) (t₀ : Fin s → S) (h_step_41793 : S), (∀ b I l k, (q b I l k).totalDegree ≤ n) →
    ∃ u : cardDef_95 γ σ s r n → S, aux_sym_4468 u = z ∧ mvpolyFinsetCardDef_3 u = q ∧ auxDef_6660 u = t₀ ∧ AuxNs3140 u = h_step_41793

def auxDef_6135 : Prop := cardDef_38 → mvpolyCardCoeffDef_4 → mvpolyCardDef_9 → mvpolyCardDef_17 →
  ∀ a G G', AuxNs57 a G G' → mvpolyCardCoeffDef_5 a G'

def mvpolyPolyCardDef_5 : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), AuxNs6762 a G → ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r g : ℕ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ),
  card σ + r ≤ a → 𝒮.AuxNs32 ρ g → ∃ (J : Type) (_ : Fintype J) (D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)),
    (∀ j, AuxNs4315 (G g) (D j) ∧ AuxNs4315 (G g) (P j)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.AuxNs315 c t ϑ → (∀ i, aeval (𝒮.aux_sym_271 c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.aux_sym_271 c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, mvpolyPolyEvalDef_14 c t ϑ 𝒮.W = 0 → mvpolyPolyEvalDef_14 (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          mvpolyPolyEvalDef_14 (Sum.elim c Empty.elim) t ϑ (P j) = 0)

def auxDef_5782 : Prop := mvpolyPolyAlgHomDef_23 → mvpolyPolyCardDef_5 → ∀ a G G', AuxNs57 a G G' → mvpolyCardAevalDef_4 a G'

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
