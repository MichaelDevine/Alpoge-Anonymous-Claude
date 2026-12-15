module
public import Proofs.ArtinGalois.CurvesDefsMvpolyPoly18

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Corollaries.Curves Finset

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι))

def coreArithmeticDef_1592 (p : 𝓑.WittSubspaceNs16 ⊕ ι) (f : K) (a : ℕ) : P.L := ((a.factorial : ℚ)⁻¹) • P.x p ((⇑𝓑.D)^[a] f)

def coreArithmeticDef_2790 (δ : P.L) (N b : ℕ) : P.L := (-1) ^ b * ((N + b - 1).choose b : P.L) * δ⁻¹ ^ (N + b)

def coreArithmeticDef_334 (l : ι) (n : ℕ) (j : 𝓑.WittSubspaceNs16) : P.L :=
  ((n.factorial : ℚ)⁻¹) • (P.pd (.inr l))^[n] (sumDef_20 P l j)

def sumDef_636 (i : ι) (j : 𝓑.WittSubspaceNs16) : P.L :=
  (∑ l, P.x (.inl j) (𝓑.dual l) * P.x (.inr i) (𝓑.ω l)) / (P.x (.inr i) 𝓑.t - P.x (.inl j) 𝓑.t)

def sumDef_64 (l : ι) (n : ℕ) (i : ι) (j : ℕ) : P.L :=
  (if l = i then
    ∑ l', ∑ r ∈ range (n + 1), coreArithmeticDef_1592 P (.inr l) (𝓑.dual l') r * coreArithmeticDef_1592 P (.inr i) (𝓑.ω l') (j + n + 1 - r)
  else
    ∑ l', ∑ r ∈ range (n + 1), coreArithmeticDef_1592 P (.inr l) (𝓑.dual l') r * ∑ a ∈ range (j + 1),
      coreArithmeticDef_1592 P (.inr i) (𝓑.ω l') a *
        coreArithmeticDef_2790 P (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) (n - r + 1) (j - a)) -
  ∑ j', coreArithmeticDef_334 P l n j' * ((j.factorial : ℚ)⁻¹) • (P.pd (.inr i))^[j] (sumDef_636 P i j')

end Defs

def ArtinGaloisLeibnizNs : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)
  (ι : Type) [DecidableEq ι] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (Y : ArtinGaloisDefsNs P) (𝒪 : WittSubspaceNs360 Y) (l : ι) (n : ℕ) (i : ι)
    (j : ℕ), 𝒪.coeff (.inr i) j (Y.artinGaloisDef_366 l n i) = sumDef_64 P l n i j

def CoreArithmeticNs736 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)
  (ι : Type) [DecidableEq ι] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (Y : ArtinGaloisDefsNs P) (e : ℕ) (Φ : CoreArithmeticNs1128 Y e) (l : ι) (n : ℕ),
    Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.artin_galois_exists_lem_16 l n) = ((n.factorial : ℚ)⁻¹) • ((Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.kernel (.inr l))).map (P.pd (.inr l))^[n] -
      ∑ j, (P.pd (.inr l))^[n] (sumDef_20 P l j) • Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.kernel (.inl j)))

def CoreArithmeticStruct378 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K) (ι M : Type)
  [DecidableEq ι] [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (p : M → ι) (Γ : Finset P.L)
  (S : MatrixLinearDefsNs4 P.L M), MatrixLinearStruct220 P p Γ S → ∀ (i : M) (f : P.L),
    f ∈ P.core_arithmetic_prop_lem_12 (insert (.inr (p i)) (Set.range Sum.inl)) → ∀ α ρ, f ∈ S.V α ρ → ∀ r : ℕ,
      (P.pd (.inr (p i)))^[r] f ∈ S.V (α + (r : ℤ) • Pi.single i 1) ρ

def CoreArithmeticStruct228 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (p : M ↪ ι),
    ∃ Γ : Finset P.L, ∀ S, MatrixLinearStruct220 P p Γ S → ∀ (l : M) (n : ℕ) (i : M) (j : ℕ),
      sumDef_64 P (p l) n (p i) j ∈ S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3

def CoreArithmeticStruct42 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (Y : ArtinGaloisDefsNs P)
  (p : M ↪ ι) (e : ℕ) (Φ : CoreArithmeticNs1128 Y e), ∃ Γ : Finset P.L, ∀ S, MatrixLinearStruct220 P p Γ S → ∀ (l : M) (n : ℕ) a b,
    Φ.combinatorics_graph_ne_zero_of_fin_place_lem (Y.artin_galois_exists_lem_16 (p l) n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 3

def IsCoreArithmeticEqPred2004 : Prop := CoreArithmeticStruct378 → CoreArithmeticStruct228
def IsCoreArithmeticEqPred1438 : Prop := CoreArithmeticNs736 → CoreArithmeticStruct378 → CoreArithmeticStruct42
def IsCoreArithmeticEqPred298 : Prop := ArtinGaloisLeibnizNs → CoreArithmeticStruct228 → CoreArithmeticStruct42 → CoeffStruct28

end Arithmetic2.CoreArithmeticNs3454
