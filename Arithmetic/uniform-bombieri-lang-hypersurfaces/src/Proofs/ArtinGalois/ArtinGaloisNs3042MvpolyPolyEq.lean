import Proofs.PolynomialRings.ArtinGaloisNs3042Full
import Proofs.ArtinGalois.PolynomialRingsNsMatrixLinearNs232
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter
noncomputable section

def mvpoly_poly_eq_lem_4 (κ : Type) {Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (s : Set Ω) : Cardinal := Algebra.trdeg κ (adjoin κ s)

def linear_recurrence_le_lem {ι Ω : Type} [Field Ω] (y : ι → Ω) : Set Ω := {a | ∃ i j, a = y i / y j}

def polyIdealPrimeDef (k : Type) {ι Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (y : ι → Ω) : Ideal (MvPolynomial ι k) :=
  RingHom.ker (aeval y : MvPolynomial ι k →ₐ[k] Ω)

def Over (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) : Prop :=
  ∀ c : k, algebraMap k Ω c ∈ O

def IsMvpolyPolyPropPred34 {k ι Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) (y : ι → Ω)
    (D : Ideal (MvPolynomial ι k)) : Prop :=
  Over k O ∧ (∀ i, y i ∈ O) ∧ ∀ P, P ∈ D ↔ O.valuation (aeval y P) < 1

def IsValExistsPred116 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (E' E : Set Ω) : Prop :=
  ∀ a ∈ E', ∃ b ∈ E, O.valuation a = O.valuation b

def valDef_34 {ι Ω : Type} [Fintype ι] [Field Ω] (O : ValuationSubring Ω) (y : ι → Ω) : O.ValueGroup :=
  Finset.univ.sup fun i => O.valuation (y i)

def ArtinGaloisNs1422 (s : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((s ∩ Set.Iio n).ncard : ℝ) / n) (hyperfilter ℕ) (nhds 0)

structure ArtinGaloisNs1976 (k : Type) [Field k] where
  n : ℕ
  M : ℕ
  d : ℕ
  two_le : 2 ≤ d
  I : Ideal (MvPolynomial (Fin n ⊕ Fin M) k)
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin n ⊕ Fin M) k ⧸ I)
  indep : ∀ P : MvPolynomial (Fin n) k, rename Sum.inl P ∈ I → P = 0
  integral : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) k), χ.Monic ∧
    χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j)) ∈ I
  F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  pole : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : Fin n ⊕ Fin M → Ω) (O : ValuationSubring Ω), Over k O →
    I ≤ polyIdealPrimeDef k y → max 1 (valDef_34 O fun i => aeval y (F (.inl i))) = max 1 (valDef_34 O fun i => y (.inl i)) ^ d

namespace ArtinGaloisNs1976
variable {k : Type} [Field k] (S : ArtinGaloisNs1976 k) {Ω : Type} [Field Ω] [Algebra k Ω]

abbrev ι : Type := Fin S.n ⊕ Fin S.M
abbrev R : Type := MvPolynomial S.ι k
def ArtinGaloisNs2186 (y : S.ι → Ω) : Prop := S.I ≤ polyIdealPrimeDef k y
def GeneralPosition (y : S.ι → Ω) : Prop := polyIdealPrimeDef k y = S.I
def matrix_linear_exists_lem_20 (y : S.ι → Ω) : S.ι → Ω := fun i => aeval y (S.F i)
def polynomialRingsDef_528 (y : S.ι → Ω) : IntermediateField k Ω := adjoin k (Set.range y)
def push (D : Ideal S.R) : Ideal S.R := D.comap (bind₁ S.F)
def ArtinGaloisNs28 (D : Ideal S.R) : Prop := D.IsPrime ∧ S.I ≤ D ∧ Algebra.trdeg k (S.R ⧸ D) + 1 = S.n
def WittSubspaceNs64 (C : Set (Ideal S.R)) (D : Ideal S.R) : Prop := ∀ j, ∀ c ∈ C, S.push^[j] c ≠ D
def MatrixLinearNs2246 (D : Ideal S.R) : Prop := {D' | S.ArtinGaloisNs28 D' ∧ ∃ j, S.push^[j] D' = D}.Finite
def ArtinGaloisNs2378 : Prop := ∀ (p : ℕ), p.Prime → (p : k) = 0 → ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω), S.GeneralPosition y →
  (adjoin k (Set.range fun i => y (.inl i))).relfinrank (S.polynomialRingsDef_528 y) * S.d ^ S.n < p
def sum_ne_zero_of_abs_lem (O : ValuationSubring Ω) (l : ℕ) (y : S.ι → Ω) : Set (S.ι → Ω) :=
  {y' | S.ArtinGaloisNs2186 y' ∧ S.matrix_linear_exists_lem_20^[l] y' = S.matrix_linear_exists_lem_20^[l] y ∧ ∀ i, O.valuation (y' i - y i) < 1}
def Loc (l : ℕ) (D : Ideal S.R) (e : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (y : S.ι → Ω) (O : ValuationSubring Ω), S.GeneralPosition y → IsMvpolyPolyPropPred34 O y D → (S.sum_ne_zero_of_abs_lem O l y).ncard = e
def CoreArithmeticPointsNs (D : Ideal S.R) : Prop := ¬ S.Loc 1 D 1
def IsIdealEqPred10 (y : ℤ → S.ι → Ω) : Prop := (∀ b, S.GeneralPosition (y b)) ∧ ∀ b, S.matrix_linear_exists_lem_20 (y (b + 1)) = y b
def IsIdealEqPred14 (C : Set (Ideal S.R)) (y y' : ℤ → S.ι → Ω) : Prop := ∀ b (O : ValuationSubring Ω) D D', S.ArtinGaloisNs28 D →
  IsMvpolyPolyPropPred34 O (y b) D → IsMvpolyPolyPropPred34 O (y' b) D' → S.WittSubspaceNs64 C D → S.WittSubspaceNs64 C D' →
    IsValExistsPred116 O (S.polynomialRingsDef_528 (y' b)) (S.polynomialRingsDef_528 (y b)) ∧ IsValExistsPred116 O (S.polynomialRingsDef_528 (y b)) (S.polynomialRingsDef_528 (y' b))
def MatrixLinearNs2836 (y y' : ℤ → S.ι → Ω) : Prop := ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ b (O : ValuationSubring Ω) D D', S.ArtinGaloisNs28 D →
  IsMvpolyPolyPropPred34 O (y b) D → IsMvpolyPolyPropPred34 O (y' b) D' → S.WittSubspaceNs64 C D → S.WittSubspaceNs64 C D' → IsValExistsPred116 O (S.polynomialRingsDef_528 (y' b)) (S.polynomialRingsDef_528 (y b))
structure PolynomialRingsNs34 (y y' : ℤ → S.ι → Ω) : Prop where
  val_fld_2856 : S.IsIdealEqPred10 y
  val_fld_5460 : S.IsIdealEqPred10 y'
  meet : ∃ a, y a = y' a
  exact : ∃ C : Set (Ideal S.R), C.Finite ∧ S.IsIdealEqPred14 C y y'
def IsMvpolyPolyIdealExistsPred130 (z : S.ι → k) : Prop := ∀ P ∉ S.I, ∃ (j : ℕ) (z' : S.ι → k), S.ArtinGaloisNs2186 z' ∧ S.matrix_linear_exists_lem_20^[j] z' = z ∧ eval z' P ≠ 0
end ArtinGaloisNs1976

def Hom {k ι : Type} [Field k] (I : Ideal (MvPolynomial ι k)) : Prop := ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I

structure WittSubspaceNs1120 (k : Type) [Field k] extends ArtinGaloisNs1976 k where
  pos : 0 < n
  hom : Hom I
  artin_galois_eq_lem_1890 : ∀ i, (F i).IsHomogeneous d

namespace WittSubspaceNs1120
variable {k : Type} [Field k] (S : WittSubspaceNs1120 k)
def ConvexMeasureNs58 (x : S.ι → k) : Prop := S.ArtinGaloisNs2186 x ∧ ∀ (a b m : ℕ) (P : S.R), 0 < b → P.IsHomogeneous m → P ∉ S.I →
  ∃ j, eval (S.matrix_linear_exists_lem_20^[a + b * j] x) P ≠ 0
def IsAbsEqZeroPred28 : Prop := ∀ x, S.ConvexMeasureNs58 x → ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → P ∉ S.I →
  {n | eval (S.matrix_linear_exists_lem_20^[n] x) P = 0}.Finite
end WittSubspaceNs1120

structure Quot {k : Type} [Field k] (S : WittSubspaceNs1120 k) where
  T : WittSubspaceNs1120 k
  b : ℕ
  m : ℕ
  b_pos : 0 < b
  deg : T.d = S.d ^ b
  dim : T.n + m = S.n
  D : Ideal (MvPolynomial (S.ι ⊕ T.ι) k)
  prime : D.IsPrime
  left : D.comap (rename Sum.inl) = S.I
  right : D.comap (rename Sum.inr) = T.I
  scale : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω) (c c' : Ω),
    D ≤ polyIdealPrimeDef k (Sum.elim y q) → D ≤ polyIdealPrimeDef k (Sum.elim (c • y) (c' • q))
  trdeg : Algebra.trdeg k (MvPolynomial (S.ι ⊕ T.ι) k ⧸ D) = S.n + 1
  step : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω), polyIdealPrimeDef k (Sum.elim y q) = D →
    polyIdealPrimeDef k (Sum.elim (S.matrix_linear_exists_lem_20^[b] y) (T.matrix_linear_exists_lem_20 q)) = D ∧ linear_recurrence_le_lem q ⊆ adjoin k (linear_recurrence_le_lem y ∪ linear_recurrence_le_lem (T.matrix_linear_exists_lem_20 q))
  combinatorics_graph_eq_lem_462 : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (q : T.ι → Ω), S.ArtinGaloisNs2186 y →
    D ≤ polyIdealPrimeDef k (Sum.elim (S.matrix_linear_exists_lem_20^[b] y) q) → ∃ q', D ≤ polyIdealPrimeDef k (Sum.elim y q') ∧ T.matrix_linear_exists_lem_20 q' = q
  fibre : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω), D ≤ polyIdealPrimeDef k (Sum.elim y q) → q ≠ 0 →
    mvpoly_poly_eq_lem_4 (adjoin k (linear_recurrence_le_lem q)) (linear_recurrence_le_lem y) ≤ m

end
end ArtinGaloisNs3042
