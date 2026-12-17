module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly112

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open AuxNs3019.AuxNs6255 Finset

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι))

def auxDef_7523 (p : 𝓑.AuxNs73 ⊕ ι) (f : K) (a : ℕ) : P.L := ((a.factorial : ℚ)⁻¹) • P.x p ((⇑𝓑.D)^[a] f)

def auxDef_13488 (δ : P.L) (N b : ℕ) : P.L := (-1) ^ b * ((N + b - 1).choose b : P.L) * δ⁻¹ ^ (N + b)

def auxDef_1456 (l : ι) (n : ℕ) (j : 𝓑.AuxNs73) : P.L :=
  ((n.factorial : ℚ)⁻¹) • (P.pd (.inr l))^[n] (auxDef_189 P l j)

def sumDef_237 (i : ι) (j : 𝓑.AuxNs73) : P.L :=
  (∑ l, P.x (.inl j) (𝓑.dual l) * P.x (.inr i) (𝓑.ω l)) / (P.x (.inr i) 𝓑.t - P.x (.inl j) 𝓑.t)

def sumDef_20 (l : ι) (n : ℕ) (i : ι) (j : ℕ) : P.L :=
  (if l = i then
    ∑ l', ∑ r ∈ range (n + 1), auxDef_7523 P (.inr l) (𝓑.dual l') r * auxDef_7523 P (.inr i) (𝓑.ω l') (j + n + 1 - r)
  else
    ∑ l', ∑ r ∈ range (n + 1), auxDef_7523 P (.inr l) (𝓑.dual l') r * ∑ a ∈ range (j + 1),
      auxDef_7523 P (.inr i) (𝓑.ω l') a *
        auxDef_13488 P (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) (n - r + 1) (j - a)) -
  ∑ j', auxDef_1456 P l n j' * ((j.factorial : ℚ)⁻¹) • (P.pd (.inr i))^[j] (sumDef_237 P i j')

end Defs

def AuxNs2778 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)
  (ι : Type) [DecidableEq ι] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (Y : AuxNs447 P) (𝒪 : AuxNs2209 Y) (l : ι) (n : ℕ) (i : ι)
    (j : ℕ), 𝒪.coeff (.inr i) j (Y.auxDef_2833 l n i) = sumDef_20 P l n i j

def AuxNs1419 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)
  (ι : Type) [DecidableEq ι] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (Y : AuxNs447 P) (e : ℕ) (Φ : aux_sym_2892 Y e) (l : ι) (n : ℕ),
    Φ.aux_decl_420 (Y.aux_sym_308 l n) = ((n.factorial : ℚ)⁻¹) • ((Φ.aux_decl_420 (Y.kernel (.inr l))).map (P.pd (.inr l))^[n] -
      ∑ j, (P.pd (.inr l))^[n] (auxDef_189 P l j) • Φ.aux_decl_420 (Y.kernel (.inl j)))

def finsetDef_328 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K) (ι M : Type)
  [DecidableEq ι] [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (p : M → ι) (Γ : Finset P.L)
  (S : AuxNs4650 P.L M), FinsetStruct5 P p Γ S → ∀ (i : M) (f : P.L),
    f ∈ P.aux_sym_60 (insert (.inr (p i)) (Set.range Sum.inl)) → ∀ α ρ, f ∈ S.V α ρ → ∀ r : ℕ,
      (P.pd (.inr (p i)))^[r] f ∈ S.V (α + (r : ℤ) • Pi.single i 1) ρ

def finsetDef_207 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (p : M ↪ ι),
    ∃ Γ : Finset P.L, ∀ S, FinsetStruct5 P p Γ S → ∀ (l : M) (n : ℕ) (i : M) (j : ℕ),
      sumDef_20 P (p l) n (p i) j ∈ S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3

def finsetDef_34 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (Y : AuxNs447 P)
  (p : M ↪ ι) (e : ℕ) (Φ : aux_sym_2892 Y e), ∃ Γ : Finset P.L, ∀ S, FinsetStruct5 P p Γ S → ∀ (l : M) (n : ℕ) a b,
    Φ.aux_decl_420 (Y.aux_sym_308 (p l) n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 3

def auxDef_9481 : Prop := finsetDef_328 → finsetDef_207
def auxDef_6816 : Prop := AuxNs1419 → finsetDef_328 → finsetDef_34
def auxDef_1577 : Prop := AuxNs2778 → finsetDef_207 → finsetDef_34 → coeffDef_40

end aux_sym_5167.aux_sym_9420
