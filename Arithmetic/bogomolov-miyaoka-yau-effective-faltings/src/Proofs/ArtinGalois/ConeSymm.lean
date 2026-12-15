import Proofs.PolynomialRings.GenusCombinatoricsGraphEq

noncomputable section

open MvPolynomial

namespace Arithmetic2.MilnorWood.Cone

def symm {R ι : Type} [CommRing R] [Fintype ι] (a : ι → R) (n : ℕ) (k : Fin n) : R :=
  (Finset.univ.val.map a).esymm (k + 1) ^ (n.factorial / (k + 1))

def GaloisCardValStruct : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [Nonempty ι] (a : ι → L) (n : ℕ), Fintype.card ι ≤ n →
  (∀ O : ValuationSubring L, (∀ i, ∃ k, O.valuation (a i) ^ n.factorial ≤ O.valuation (symm a n k)) ∧
    ∀ k, ∃ i, O.valuation (symm a n k) ≤ O.valuation (a i) ^ n.factorial) ∧
  ∀ (K : Type) [Field K] [Algebra K L] [IsGalois K L], (∀ σ : L ≃ₐ[K] L, ∃ e : ι ≃ ι, σ ∘ a = a ∘ e) →
    ∀ k, symm a n k ∈ (algebraMap K L).range

namespace System
variable (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)

def artinGaloisDef_806 (i : ι) (p : Fin Q.N) : R := if p ∈ Q.matrix_linear_eq_lem_10600 then z i p ^ (Q.W / (Q.wt p).toNat) else 0
def artin_galois_exists_lem_16 (i : ι) (p : Option (Fin Q.N) × Option (Fin Q.q)) : R :=
  p.1.elim 1 (z i) * p.2.elim 1 fun l => aeval (z i) (Q.δ (S i) l)
def abelian_heights_le_lem_14 (t : ι → Fin Q.N) : R := ∏ i, Q.artinGaloisDef_806 z i (t i)
def den (t : ι × (ι → Fin Q.N)) : R := ∏ i ∈ Finset.univ.erase t.1, Q.artinGaloisDef_806 z i (t.2 i)
def schemes_curves_prop_lem_1272 (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) : R := ∏ i, Q.artin_galois_exists_lem_16 S z i (t i)
def IsMatrixLinearPropPred (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) : R :=
  aeval (z t.1.1) (Q.δ (S t.1.1) t.1.2) * ∏ i ∈ Finset.univ.erase t.1.1, Q.artin_galois_exists_lem_16 S z i (t.2 i)

end System

def IsValIffPred4 : Prop := ∀ (Q : System) (L ι : Type) [Field L] [CharZero L] [Fintype ι] [DecidableEq ι]
  (S : ι → Fin Q.r) (z : ι → Fin Q.N → L) (x : Fin Q.N → L), Q.CoreArithmeticNs134 → Q.IsWittSubspacePropPred52 x →
  Q.forms x = Set.range (fun i => (S i, z i)) → (∃ t, Q.abelian_heights_le_lem_14 z t ≠ 0) ∧ (∃ t, Q.den z t ≠ 0) ∧ (∃ t, Q.IsMatrixLinearPropPred S z t ≠ 0) ∧
    ∀ O : ValuationSubring L, (∀ t, ∃ t', O.valuation (Q.IsMatrixLinearPropPred S z t) ≤ O.valuation (Q.schemes_curves_prop_lem_1272 S z t')) ∧
      (∀ a, Q.Below x O a ↔ ∀ t', ∃ t, O.valuation (a ^ Q.W * Q.den z t') ≤ O.valuation (Q.abelian_heights_le_lem_14 z t)) ∧
      (Q.CoreArithmeticNs3170 x O ↔ ∃ t', ∀ t, O.valuation (Q.schemes_curves_prop_lem_1272 S z t) ≤ O.valuation (Q.IsMatrixLinearPropPred S z t'))

def IsArtinGaloisExistsPred70 : Prop := ∀ (Q : System) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin Q.N → K), Q.CoreArithmeticNs134 →
  Q.IsWittSubspacePropPred52 x → (Q.forms x).Finite ∧ ∃ T : Finset K, ∀ R : Subalgebra ℚ K, (T : Set K) ⊆ R → ∃ (x' : Fin Q.N → R)
    (z : Q.forms x → Fin Q.N → R), (∀ p, (x' p : K) = x p) ∧ (∀ i p, (z i p : K) = i.1.2 p) ∧
      ∀ (L : Type) [Field L] (ρ : R →+* L), Q.IsWittSubspacePropPred52 (ρ ∘ x') ∧ Q.forms (ρ ∘ x') = Set.range fun i => (i.1.1, ρ ∘ z i)

def ArtinGaloisStruct58 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [Algebra.IsAlgebraic K L] (T₀ : Finset K) (T : Finset L), ∃ (R₀ : Subalgebra ℚ K) (R : Subalgebra ℚ L) (j : R₀ →+* R),
    R₀.FG ∧ (T₀ : Set K) ⊆ R₀ ∧ (T : Set L) ⊆ R ∧ (∀ a, (j a : L) = algebraMap K L a) ∧
      ∀ (M : Type) [Field M] [IsAlgClosed M] (ρ₀ : R₀ →+* M), ∃ ρ : R →+* M, ρ.comp j = ρ₀

def IsNcardIffPred : Prop := ∀ (Q : System) (L M : Type) [Field L] [Field M] (ρ : L →+* M) (x : Fin Q.N → L),
  (Q.IsWittSubspacePropPred52 (ρ ∘ x) ↔ Q.IsWittSubspacePropPred52 x) ∧ (∀ z ∈ Q.forms x, (z.1, ρ ∘ z.2) ∈ Q.forms (ρ ∘ x)) ∧
  (Q.CombinatoricsGraphNs2 x → Q.CombinatoricsGraphNs2 (ρ ∘ x) ∧ (Q.forms (ρ ∘ x)).encard = (Q.forms x).encard ∧ ∀ O : ValuationSubring M,
    (∀ a, Q.Below (ρ ∘ x) O (ρ a) ↔ Q.Below x (O.comap ρ) a) ∧ (Q.CoreArithmeticNs3170 (ρ ∘ x) O ↔ Q.CoreArithmeticNs3170 x (O.comap ρ)))

def IsArtinGaloisEqPred2176 : Prop := Genus.AbelianHeightsNs284 → IsArtinGaloisExistsPred70
def IsArtinGaloisEqPred952 : Prop := GaloisCardValStruct → IsValIffPred4 → IsArtinGaloisExistsPred70 → ArtinGaloisStruct58 → IsNcardIffPred → Genus.IsNcardExistsPred6

end Arithmetic2.MilnorWood.Cone
