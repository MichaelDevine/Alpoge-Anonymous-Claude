import Proofs.TensorLiouville.ParshinTensorLiouvilleNs154
import Proofs.ArtinGalois.ValMatrixLinearLe

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs48

open Module CoreArithmeticNs3662 IntermediateField Filter
open scoped Classical

set_option linter.unusedVariables false

section One

variable {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ} (b : Fin s → k)

def artin_galois_lt_of_sum_lem (c : k) (ψ : Place k K → k) : k := ∑ᶠ (y : Place k K) (_ : y.suppSumProdDef 1 (X.x - algebraMap k K c)), ψ y

def measurableDef_6 (L : ℕ) : Set (Place k K) := {P | P.suppSumProdDef 0 X.x ∧ P.val X.x ∉ Set.range b ∧
  ∃ (i j : Fin s) (l : ℕ), l ≤ L ∧ P.val X.x = b i + l * (b j - b i)}

def PolynomialRingsNs34 : Prop := ∀ i, (∃ n : ℕ, b i = n) ∨ ∃ y : Place k K, y.suppSumProdDef 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = b i

def LinearRecurrenceNs4 (w : ℕ) {r : ℕ} (f : Fin r → K) : Prop :=
  LinearIndependent k f ∧ Submodule.span k (.range f) = X.R w 0

def core_arithmetic_iff_lem_726 (z : Fin 2 → K) (J : ℕ × ℕ × ℕ) (φ : K) : k :=
  artin_galois_lt_of_sum_lem X J.1 fun y => y.val φ * y.val (z 0) ^ J.2.1 * y.val (z 1) ^ J.2.2

end One

section IsClosedSchemeExistsPred

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (φ : I → k₀ → k) (Φ : ∀ i, F₀ → F i)

structure MatrixLinearNs2860 : Prop where
  const : TensorLiouvilleNs154 (U : Filter I) (B := fun _ => k) φ
  hom : TensorLiouvilleNs154 (U : Filter I) Φ
  comm : ∀ c, ∀ᶠ i in U, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)
  gen : ∃ z : Finset F₀, ∀ᶠ i in U, adjoin k (Φ i '' z) = ⊤

def IsTendstoCoeffEventuallyPred (Q : ∀ i, Place k (F i)) (P : Place k₀ F₀) : Prop := ∀ f, f ∈ P.R ↔ ∀ᶠ i in U, Φ i f ∈ (Q i).R

def WittSubspaceNs64 (Q : ∀ i, Place k (F i)) : Prop := ∀ f, ∀ᶠ i in U, Φ i f ∈ (Q i).R

structure PolynomialRingsNs660 (sp : ∀ i, Place k₀ F₀ → Place k (F i)) : Prop where
  ord : ∀ P f, ∀ᶠ i in U, (sp i P).nat_deg_exists_lem (Φ i f) = P.nat_deg_exists_lem f
  ge : ∀ P n f, ∀ᶠ i in U, (sp i P).suppSumProdDef n (Φ i f) ↔ P.suppSumProdDef n f
  val : ∀ P f, ∀ᶠ i in U, (sp i P).val (Φ i f) = φ i (P.val f)
  inj : ∀ P P', P ≠ P' → ∀ᶠ i in U, sp i P ≠ sp i P'
  all : ∀ Q : ∀ i, Place k (F i), WittSubspaceNs64 U Φ Q ∨ ∃ P, ∀ᶠ i in U, Q i = sp i P
  combinatorics_graph_eq_lem_462 : ∀ f, ∀ᶠ i in U, ∀ Q : Place k (F i), Q.nat_deg_exists_lem (Φ i f) ≠ 0 → ∃ P, P.nat_deg_exists_lem f ≠ 0 ∧ Q = sp i P

end IsClosedSchemeExistsPred

def IsMatrixLinearPropPred12 (p : ∀ (I : Type) (_ : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (_ : I → k₀ → k), (∀ i, F₀ → F i) → Prop) : Prop :=
  ∀ (I : Type) (U : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k]
    [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [MatrixLinearNs232 k₀ F₀] [∀ i, MatrixLinearNs232 k (F i)] (φ : I → k₀ → k)
    (Φ : ∀ i, F₀ → F i), MatrixLinearNs2860 U φ Φ → p I U k₀ F₀ k F φ Φ

def IsMatrixLinearPropPred98 (p : ∀ (I : Type) (_ : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (_ : I → k₀ → k) (_ : ∀ i, F₀ → F i) (_ : Frame k₀ F₀)
    (_ : ∀ i, Frame k (F i)), (∀ i, Place k₀ F₀ → Place k (F i)) → Prop) : Prop :=
  IsMatrixLinearPropPred12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (X₀ : Frame k₀ F₀) (X : ∀ i, Frame k (F i))
    (sp : ∀ i, Place k₀ F₀ → Place k (F i)), (∀ᶠ i in U, (X i).x = Φ i X₀.x) → PolynomialRingsNs660 U φ Φ sp →
      p I U k₀ F₀ k F φ Φ X₀ X sp

def IsArtinGaloisEqPred4 : Prop := IsMatrixLinearPropPred12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (X₀ : Frame k₀ F₀)
  (D : ∀ i, Derivation k (F i) (F i)) (f : F₀), ∀ᶠ i in U, D i (Φ i f) = Φ i (X₀.D f) * D i (Φ i X₀.x)

def Frames2 : Prop := IsMatrixLinearPropPred12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ X₀ : Frame k₀ F₀,
  ∃ X : ∀ i, Frame k (F i), ∀ᶠ i in U, (X i).x = Φ i X₀.x

def Indep : Prop := IsMatrixLinearPropPred12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (r : ℕ) (f : Fin r → F₀), LinearIndependent k₀ f →
  ∀ᶠ i in U, LinearIndependent k fun j => Φ i (f j)

def IsMatrixLinearEventuallyPred30 : Prop := IsMatrixLinearPropPred12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ Q : ∀ i, Place k (F i),
  (WittSubspaceNs64 U Φ Q ∨ ∃ P : Place k₀ F₀, IsTendstoCoeffEventuallyPred U Φ Q P) ∧ ∀ P : Place k₀ F₀, IsTendstoCoeffEventuallyPred U Φ Q P → ∀ f, ∀ᶠ i in U,
    0 < (Q i).nat_deg_exists_lem (Φ i P.polynomial_rings_exists_lem_18) ∧ (Q i).nat_deg_exists_lem (Φ i f) = P.nat_deg_exists_lem f * (Q i).nat_deg_exists_lem (Φ i P.polynomial_rings_exists_lem_18) ∧
      (Q i).val (Φ i f) = φ i (P.val f)

def AbelianHeightsNs130 : Prop := IsMatrixLinearPropPred12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (x : F₀) (n : ℕ) (e : Fin n → F₀),
  Submodule.span k₀⟮x⟯ (.range e) = ⊤ → ∀ᶠ i in U, Submodule.span k⟮Φ i x⟯ (.range fun j => Φ i (e j)) = ⊤

def ConvexMeasureNs62 : Prop := IsMatrixLinearPropPred12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ x : F₀, (∀ c, x ≠ algebraMap k₀ F₀ c) →
  ∀ᶠ i in U, (∀ c, Φ i x ≠ algebraMap k (F i) c) ∧ finrank k⟮Φ i x⟯ (F i) = finrank k₀⟮x⟯ F₀

def IsMatrixLinearEventuallyPred2 : Prop := IsMatrixLinearPropPred12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ P : Place k₀ F₀, ∃ Q : ∀ i, Place k (F i),
  IsTendstoCoeffEventuallyPred U Φ Q P ∧ (∀ᶠ i in U, (Q i).nat_deg_exists_lem (Φ i P.polynomial_rings_exists_lem_18) = 1) ∧ ∀ Q', IsTendstoCoeffEventuallyPred U Φ Q' P → ∀ᶠ i in U, Q' i = Q i

def WittSubspaceNs360 : Prop := IsMatrixLinearPropPred12 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∃ sp, PolynomialRingsNs660 U φ Φ sp

def ArtinGaloisNs1190 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (X : Frame k K) (Q : Place k K)
  (n : ℕ) (e : Fin n → K) (a : Fin n → Fin n → k⟮X.x⟯), Q.suppSumProdDef 0 X.x → Submodule.span k⟮X.x⟯ (.range e) = ⊤ →
  (∀ j, Q.suppSumProdDef 0 (e j) ∧ X.D (e j) = ∑ l, a j l • e l ∧ ∀ l, Q.suppSumProdDef 0 (a j l : K)) → X.K Q = 0

def LinearRecurrenceNs6 : Prop := IsMatrixLinearPropPred98 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp =>
  (∀ P, ∀ᶠ i in U, (X i).K (sp i P) = X₀.K P) ∧
  (∀ᶠ i in U, ∀ Q, (X i).K Q ≠ 0 → ∃ P, X₀.K P ≠ 0 ∧ Q = sp i P) ∧ ∀ᶠ i in U, genus k (F i) = genus k₀ F₀

def MatrixLinearNs2846 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (X : Frame k K) (w : ℕ),
  2 ≤ genus k K → Module.Finite k (X.R w 0) ∧ (w = 1 → finrank k (X.R w 0) = genus k K) ∧
    (2 ≤ w → finrank k (X.R w 0) = dim (genus k K) w)

def WittSubspaceWeightsNs4 : Prop := IsMatrixLinearPropPred98 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ w : ℕ,
  (∀ q ∈ X₀.R w 0, ∀ᶠ i in U, Φ i q ∈ (X i).R w 0) ∧ (2 ≤ genus k₀ F₀ → 0 < w → ∀ (r : ℕ) (f : Fin r → F₀),
    LinearRecurrenceNs4 X₀ w f → ∀ᶠ i in U, LinearRecurrenceNs4 (X i) w fun j => Φ i (f j))

def IsNcardEventuallyPred : Prop := IsMatrixLinearPropPred98 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (s : ℕ) (b : Fin s → k₀),
  (∀ᶠ i in U, MatrixLinearNs118 (X i) (fun j => φ i (b j)) ↔ MatrixLinearNs118 X₀ b) ∧
    (PolynomialRingsNs34 X₀ b → ∀ᶠ i in U, PolynomialRingsNs34 (X i) fun j => φ i (b j))

def IsMatrixLinearEventuallyPred16 : Prop := IsMatrixLinearPropPred98 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp =>
  (∀ (c : k₀) (h_eq_hyp_6376 : Place k₀ F₀ → k₀) (ψ : ∀ i, Place k (F i) → k), (∀ P, ∀ᶠ i in U, ψ i (sp i P) = φ i (h_eq_hyp_6376 P)) →
    ∀ᶠ i in U, artin_galois_lt_of_sum_lem (X i) (φ i c) (ψ i) = φ i (artin_galois_lt_of_sum_lem X₀ c h_eq_hyp_6376)) ∧
  (∀ z J f, ∀ᶠ i in U, core_arithmetic_iff_lem_726 (X i) (fun j => Φ i (z j)) J (Φ i f) = φ i (core_arithmetic_iff_lem_726 X₀ z J f)) ∧
  ∀ (s : ℕ) (b : Fin s → k₀) (L : ℕ), (measurableDef_6 X₀ b L).Finite ∧
    ∀ᶠ i in U, measurableDef_6 (X i) (fun j => φ i (b j)) L = sp i '' measurableDef_6 X₀ b L

def ConvexMeasureNs564 : Prop := IsMatrixLinearPropPred98 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (s : ℕ) (b u : Fin s → k₀), MatrixLinearNs118 X₀ b →
  ∀ η ∈ X₀.R 2 0, ∀ᶠ i in U, mvpoly_poly_eq_lem_28 (X i) (fun j => φ i (b j)) (fun j => φ i (u j)) (Φ i η) = φ i (mvpoly_poly_eq_lem_28 X₀ b u η)

def WittSubspaceNs80 : Prop := ∀ (I : Type) (U : Ultrafilter I) (B : I → Type) [∀ i, Field (B i)],
  ∃ (A : Type) (_ : Field A) (π : (∀ i, B i) →+* A), Function.Surjective π ∧ (∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0) ∧
    ((∀ i, IsAlgClosed (B i)) → IsAlgClosed A) ∧ ((∀ i, CharZero (B i)) → CharZero A)

def Exists : Prop := ∀ (I : Type) (U : Ultrafilter I) (k : Type) (F : I → Type) [Field k] [∀ i, Field (F i)]
  [∀ i, Algebra k (F i)] [∀ i, MatrixLinearNs232 k (F i)] (z : ∀ i, Fin 2 → F i) (G : I → MvPolynomial (Fin 2) k) (n : ℕ)
  (κ : Type) [Finite κ] (a : κ → I → k),
  (∀ i, adjoin k (Set.range (z i)) = ⊤ ∧ G i ≠ 0 ∧ MvPolynomial.aeval (z i) (G i) = 0 ∧ (G i).totalDegree ≤ n) →
  (∀ m : Fin 2 →₀ ℕ, m 0 ≤ n → m 1 ≤ n → ∃ t, ∀ i, (G i).coeff m = a t i) →
  ∃ (k₀ F₀ : Type) (_ : Field k₀) (_ : Field F₀) (_ : Algebra k₀ F₀) (_ : MatrixLinearNs232 k₀ F₀) (_ : CharZero k₀)
    (φ : I → k₀ → k) (Φ : ∀ i, F₀ → F i) (z₀ : Fin 2 → F₀) (a₀ : κ → k₀), MatrixLinearNs2860 U φ Φ ∧
    adjoin k₀ (Set.range z₀) = ⊤ ∧ (∀ᶠ i in U, (∀ j, Φ i (z₀ j) = z i j) ∧ ∀ t, φ i (a₀ t) = a t i) ∧
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a₀)) k₀

def CoreArithmeticNs144 : Prop := ∀ (k₀ F₀ : Type) [Field k₀] [Field F₀] [Algebra k₀ F₀] [MatrixLinearNs232 k₀ F₀],
  (∀ (k : Type) [Field k] [IsAlgClosed k] (i : k₀ →+* k), ∃ (F : Type) (_ : Field F) (_ : Algebra k F)
    (_ : MatrixLinearNs232 k F) (j : F₀ →+* F), MatrixLinearNs2860 (pure () : Ultrafilter Unit) (F := fun _ => F) (fun _ => i) fun _ => j) ∧
  ∀ (i : k₀ →+* k₀) (j : F₀ ≃+* F₀), (∀ c, j (algebraMap k₀ F₀ c) = algebraMap k₀ F₀ (i c)) →
    MatrixLinearNs2860 (pure () : Ultrafilter Unit) (F := fun _ => F₀) (fun _ => i) fun _ => j

def IsArtinGaloisEqPred1222 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred4
def AbelianHeightsNs200 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred4 → Frames2
def IsArtinGaloisEqPred1876 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred4 → Frames2 → Indep
def IsMatrixLinearEqPred1900 : Prop := LinearRecurrenceNs64 → IsMatrixLinearEventuallyPred30
def IsMatrixLinearEqPred1714 : Prop := AbelianHeightsNs130
def IsMatrixLinearEqPred700 : Prop := LinearRecurrenceNs64 → Frames2 → Indep → IsMatrixLinearEventuallyPred30 → AbelianHeightsNs130 → ConvexMeasureNs62
def IsMatrixLinearEqPred20 : Prop := LinearRecurrenceNs64 → IsMatrixLinearEventuallyPred30 → ConvexMeasureNs62 → IsMatrixLinearEventuallyPred2
def IsCoreArithmeticEqPred2118 : Prop := LinearRecurrenceNs64 → IsMatrixLinearEventuallyPred30 → IsMatrixLinearEventuallyPred2 → WittSubspaceNs360
def IsMatrixLinearEqPred894 : Prop := LinearRecurrenceNs64 → ArtinGaloisNs3152.ArtinGaloisStruct266 → ArtinGaloisNs1190
def IsMatrixLinearEqPred98 : Prop := LinearRecurrenceNs64 → IsArtinGaloisEqPred4 → AbelianHeightsNs130 → ArtinGaloisNs1190 → LinearRecurrenceNs6
def IsMatrixLinearEqPred1602 : Prop := LinearRecurrenceNs64 → MatrixLinearNs2846
def IsMatrixLinearEqPred1590 : Prop := LinearRecurrenceNs64 → Indep → LinearRecurrenceNs6 → MatrixLinearNs2846 → WittSubspaceWeightsNs4
def IsArtinGaloisEqPred690 : Prop := LinearRecurrenceNs64 → LinearRecurrenceNs6 → IsNcardEventuallyPred
def IsMatrixLinearEqPred302 : Prop := LinearRecurrenceNs64 → IsMatrixLinearEventuallyPred16
def SchemesCurvesNs858 : Prop := Val.IsSumEqZeroPred16 → Val.MatrixLinearNs50 → WittSubspaceWeightsNs4 → IsNcardEventuallyPred → IsMatrixLinearEventuallyPred16 → ConvexMeasureNs564
def IsArtinGaloisEqPred1996 : Prop := WittSubspaceNs80
def IsMatrixLinearEqPred1124 : Prop := LinearRecurrenceNs64 → WittSubspaceNs80 → Exists
def IsArtinGaloisEqPred1388 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs144

structure CoreArithmeticNs134 : Prop where
  deriv : IsArtinGaloisEqPred4
  frames : Frames2
  degree : ConvexMeasureNs62
  card_le_lem_860 : WittSubspaceNs360
  canon : LinearRecurrenceNs6
  dim : MatrixLinearNs2846
  forms : WittSubspaceWeightsNs4
  val_fld_442 : IsNcardEventuallyPred
  card_prod_le_lem_2 : IsMatrixLinearEventuallyPred16
  absDef_100 : ConvexMeasureNs564
  card_exists_fld : Exists
  extend : CoreArithmeticNs144

end Arithmetic2.Parshin.CoreArithmeticNs48
