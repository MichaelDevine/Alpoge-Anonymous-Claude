import Proofs.WittVector.WittNumberFieldMvpolyEq6
import Proofs.Computability.Computable131

section

namespace aux_sym_5167
open aux_sym_349

def auxDef_12660 (s : ℕ) (aux_sym_2417 kf : ℕ → ℕ) (d t : ℕ) : ℕ := aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) (aux_sym_2417 (aux_sym_9989 s d t)) (kf (aux_sym_9989 s d t))

def cardDef_25 (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → AuxStruct12 ι κ φ n s k (B k) (B k)
def auxDef_8966 (s : ℕ) (aux_sym_2417 kf : ℕ → ℕ) : Prop := ∀ l, auxDef_1961 s l (aux_sym_2417 l) (kf l)

theorem AuxStruct12.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : AuxStruct12 ι κ φ n s k J₀ Q) (aux_sym_5952 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : AuxStruct12 ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 aux_sym_10106
  have aux_sym_4420 : ∀ {f : MvPolynomial ι ℤ}, AuxNs296 k Q₁ J f → AuxNs296 k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (aux_le_lem_8631 _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 aux_sym_5952).trans h1) h2 (fun i => ⟨aux_sym_4420 (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨aux_sym_4420 ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 aux_sym_10106

end aux_sym_5167
