module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyEqPart2
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly
public import Proofs.ArtinGalois.LogCotangentCombinatoricsGraphNs148

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

def PolynomialRingsNs2214 (g : ℕ) {E : Type} [Field E] (V : Finset E) : Prop :=
  V.card ≤ g ∧ ∀ t ∈ V, Exceptional g fun _ : Unit => t

def CoeffStruct26 (g : ℕ) (Φ : Polynomial ℤ) : Prop := Φ.natDegree ≤ g ∧ ∀ i, (Φ.coeff i).natAbs ≤ g

def General (e : ℕ) {ι E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (W : ι → Ω) (T : Finset ι) (w : ι → E) : Prop :=
  PolynomialRingsNs808 E W w ∧ ¬ Exceptional e fun t : T => w t

namespace MatrixLinearNs708
variable (S : MatrixLinearNs708)

def PolynomialRingsNs20 (g : ℕ) (θ : S.k) : Prop :=
  S.PolynomialRingsNs1340 g θ ∧ (∀ b, S.ω.Λ b = ∅) ∧
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.CoreArithmeticNs62 K₀) (h_eq_hyp_7248 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.PolynomialRingsNs1212 g Z h_eq_hyp_7248 ζ T₀ ∧ S.abelianHeightsDef_224 Z = Set.univ

structure PolynomialRingsNs368 (g : ℕ) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (P : S.G.CoreArithmeticNs62 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))) where
  H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)
  Q : S.G.CoreArithmeticNs62 Ω
  η : Fin (S.r + 1) → Ω
  p : ℕ
  lam : Fin p → Fin S.ω.g → S.E
  n : ℕ
  V : Finset S.E
  sized : S.PolynomialRingsNs1212 g P o ξ T
  basis : IsTranscendenceBasis S.E fun t : T => ξ t
  convex_measure_prop_lem_1812 : S.ω.IsAbelianHeightsEqZeroPred8 o η ∧ Q.ConvexMeasureNs74 η ∧ ∀ l, AlgOfSize g (fun t : T => ξ t) (η l)
  val_fld_3694 : S.abelianHeightsDef_224 (P - Q) = H
  combinatorics_graph_le_lem_2338 : ∃ o' b T', S.PolynomialRingsNs1212 g (P - Q) o' b T'
  le : H ≤ S.artinGaloisDef_1462 P
  schemes_curves_exists_lem_46 : MatrixLinearNs18 H
  index : 0 < n ∧ n ≤ g ∧ ∀ s ∈ S.artinGaloisDef_1462 P, n • s ∈ H
  constants : PolynomialRingsNs2214 g V ∧ p ≤ g ∧ ∀ i a, lam i a ∈ V
  frame : ∀ v : Fin S.ω.g → S.E,
    (∀ i, ∑ a, lam i a * v a = 0) ↔ ∃ D, S.artinGaloisDef_1510 D P = fun a => algebraMap S.E Ω (v a)
  val_fld_412 : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ a, lam i a • S.artinGaloisDef_1510 D P a = 0) → ∀ l, D (η l) = 0
  artin_galois_prop_of_submodule_lem_10 : ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, τ t = t) →
    ∀ x, (x ∈ S.abelianHeightsDef_224 P ↔ S.arithmeticAction τ x ∈ S.abelianHeightsDef_224 P) ∧ (x ∈ H ↔ S.arithmeticAction τ x ∈ H)

end MatrixLinearNs708
end Corollaries.LogCotangent
