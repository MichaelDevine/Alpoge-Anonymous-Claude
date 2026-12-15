module
public import Proofs.PolynomialRings.RothSqrtLePred14
public import Proofs.PolynomialRings.RothPolynomialRings1134

@[expose] public section

namespace Arithmetic2.Roth

def polynomialRingsDef_418 (n d t : ℕ) : ℕ := 2 * n * (d + 1) * (t + 1)

def polynomialRingsDef_190 (n d t : ℕ) : ℕ :=
  (polynomialRingsDef_418 n d t ^ 2 + 1) * (polynomialRingsDef_770 n d t + (d + 2 * polynomialRingsDef_994 d t + 2) ^ 8 + 1) + 2 * polynomialRingsDef_418 n d t ^ 2 + 7

def polynomialRingsDef_814 (B : ℕ → ℕ) (n d t : ℕ) : ℕ := polynomialRingsDef_1066 (polynomialRingsDef_388 (B (polynomialRingsDef_190 n d t)) (B (polynomialRingsDef_190 n d t)) (polynomialRingsDef_190 n d t)) d

def polynomialRingsDef_788 (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  (d + 6) * (C (polynomialRingsDef_792 (d + 2) t) (d + 2) (polynomialRingsDef_224 t) + 8 * (d + 4) * (t + 1)) + 6 * (t + 1) * polynomialRingsDef_792 (d + 2) t

def mvpolyPolyDef_1224 (C : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : ℕ := 2 * C 2 3 (40 * t + 39) + 8 * t + 10

end Arithmetic2.Roth

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

abbrev PolynomialRingsStruct234 (R : ℕ) : Type := Fin 5 ⊕ (Fin R × Fin 2)

abbrev PolynomialRingsStruct322 (R : ℕ) : Type := Fin 2 ⊕ Fin R

abbrev PolynomialRingsStruct320 (R : ℕ) : Type := Fin 2 ⊕ Fin R

def mvpolyPolyDef_292 (R : ℕ) (i : Fin 2) : PolynomialRingsStruct234 R := Sum.inl (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))

def mvpolyPolyAbsDef_42 (F : MvPolynomial (Fin 2) ℤ) (R : ℕ) : PolynomialRingsStruct322 R → MvPolynomial (PolynomialRingsStruct234 R) ℤ :=
  Sum.elim ![X (Sum.inl 2) - rename (mvpolyPolyDef_292 R) F, X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)]
    fun e => X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))

def mvpolyPolyDef_512 (R : ℕ) : ℕ → PolynomialRingsStruct320 R → MvPolynomial (PolynomialRingsStruct234 R) ℤ
  | 0 => Sum.elim ![X (Sum.inl 3), 1] fun e => X (Sum.inr (e, 0))
  | _ + 1 => Sum.elim ![X (Sum.inl 0), X (Sum.inl 1)] fun _ => 1

def absDef_68 (R μ K g t₀ : ℕ) : ℕ → PolynomialRingsStruct320 R → ℕ
  | 0 => Sum.elim ![K, 0] fun e => ((e : ℕ) - μ) * (t₀ - 2)
  | _ + 1 => Sum.elim ![g, g] fun _ => 0

def IsProdLePred4 (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ y.natAbs.primeFactors.filter
      (fun l => l ∣ m.natAbs ∧ y.natAbs.factorization l ≤ a₀.natAbs.factorization l),
    l ^ y.natAbs.factorization l

def wittSubspaceDef_428 (a₀ y m : ℤ) : ℕ := y.natAbs / IsProdLePred4 a₀ y m

def prodDef_60 (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ wittSubspaceDef_428 a₀ y m), l ^ m.natAbs.factorization l

def abelian_heights_eq_lem_2828 (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r

def core_arithmetic_eq_lem_4614 (r v : ℕ) : ℕ := v / abelian_heights_eq_lem_2828 r v

def mvpolyPolyProdDef_24 (r e : ℕ) (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ (prodDef_60 a₀ y m).primeFactors.filter (fun l => core_arithmetic_eq_lem_4614 r (m.natAbs.factorization l) = e),
    l ^ abelian_heights_eq_lem_2828 r (m.natAbs.factorization l)

def mvpolyPolyPrimeDef_20 (r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : PolynomialRingsStruct234 (r ^ 2 + 1) → ℤ :=
  Sum.elim ![x, y, polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y, wittSubspaceDef_428 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y), IsProdLePred4 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y)]
    fun q => if q.2 = 0 then (mvpolyPolyProdDef_24 r q.1 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) : ℤ)
      else polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y / (mvpolyPolyProdDef_24 r q.1 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) : ℤ) ^ (q.1 : ℕ)

def IsMvpolyPolyPropPred222 (p : ℕ) [Fact p.Prime] (n k R K h t₀ : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : PolynomialRingsStruct234 R → ℤ)
    (τ : PolynomialRingsStruct234 R → ℝ) (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) n k
      (fun j => aeval (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (mvpolyPolyAbsDef_42 F R j)) τ (IsMvpolyPolyPropPred64 γ₀ γ₁)
      (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyDef_512 R j f)) ^
        absDef_68 R (n - 1) K (3 * h) t₀ j f) 2,
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct234 R => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) P ≠ 0

def IsMvpolyPolyLogExistsPred6 (n d k r K h e t₀ : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ artinGaloisDef D ≤ k * (1 + Real.log (PolynomialRingsNs2010 F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y * D →
  ∀ (lam s M : ℝ) (τ : PolynomialRingsStruct234 (r ^ 2 + 1) → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ M → M ≤ d * (1 + s) →
    (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    IsMvpolyPolyPropPred222 p n k (r ^ 2 + 1) K h t₀ F (mvpolyPolyPrimeDef_20 r F x y) τ
      (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) (lam * (4 * h * (1 + s)))

def IsPolynomialRingsLePred118 (n d k r K h e t₀ : ℕ) (κ β : ℝ) : Prop :=
  1 ≤ h ∧ 3 ≤ t₀ ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧
    2 * r ^ 2 + 7 ≤ k ∧ (r ^ 2 + 1) * (K + e) ≤ k ∧ d * (t₀ - 1) ≤ K + e ∧ 2 ≤ r ∧ 0 < β ∧
    2 * n * (d + 1) ≤ β * r ∧ 0 ≤ κ ∧ (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2)

def IsPolynomialRingsExistsPred434 (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ, IsPolynomialRingsLePred118 n d (polynomialRingsDef_190 n d t) (polynomialRingsDef_418 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      IsMvpolyPolyLogExistsPred6 n d (polynomialRingsDef_190 n d t) (polynomialRingsDef_418 n d t) K h e t₀

def IsMvpolyPolyEqPred60 : Prop := IsPolynomialRingsExistsPred434 IsMvpolyPolySqrtLePred

def IsLogCoprimeMvpolyNeZeroPred2 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0 →
    C * (1 + Real.log (PolynomialRingsNs2010 F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ - 2 * β) * Real.log (min x y : ℝ) < IsPrimeSpectrumIdealNormIdealLtPred4 (n - 1) (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y)

def IsMvpolyPolyNeZeroPred24 : Prop :=
  ∀ (n d k r K h e t₀ J₀ Q : ℕ) (κ β : ℝ), 3 ≤ d → IsPolynomialRingsLePred118 n d k r K h e t₀ (κ + β) β →
    IsMvpolyPolyLogExistsPred6 n d k r K h e t₀ →
    PolynomialRingsNs32 (PolynomialRingsStruct234 (r ^ 2 + 1)) (PolynomialRingsStruct322 (r ^ 2 + 1)) (PolynomialRingsStruct320 (r ^ 2 + 1)) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0 → IsLogCoprimeMvpolyNeZeroPred2 n d κ β (polynomialRingsDef_388 J₀ Q k) F

def IsMvpolyPolyNeZeroPred34 : Prop :=
  ∀ (n d C : ℕ) (κ β : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0 → IsLogCoprimeMvpolyNeZeroPred2 n d κ β C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsLogCoprimeMvpolyNeZeroPred n d κ β (polynomialRingsDef_1066 C d) F

def IsPolynomialRingsEqPred1642 : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), IsMvpolyPolyLePred92 adm C → IsMvpolyPolyLePred4 adm C

def IsPolynomialRingsEqPred1340 : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), IsMvpolyPolyLePred4 adm C → IsMvpolyPolyLePred20 adm C

def IsPolynomialRingsEqPred1242 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, IsMvpolyPolyLePred4 IsSqrtLePred14 C → RidoutWith (polynomialRingsDef_788 C)

def IsPolynomialRingsEqPred810 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, IsMvpolyPolyLePred92 IsSqrtLePred14 C → IsPolynomialRingsLePred164 (mvpolyPolyDef_1224 C)

def IsPolynomialRingsEqPred888 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, IsMvpolyPolyLePred92 IsSqrtLePred14 C → IsMvpolyPolyLePred4 IsSqrtLePred14 C →
  IsMvpolyPolyLePred90 polynomialRingsDef_792 (fun d t => C (polynomialRingsDef_792 d t) d (polynomialRingsDef_224 t)) ∧ IsMvpolyPolyIffPred6 polynomialRingsDef_792 (fun d t => C (polynomialRingsDef_792 d t) d (polynomialRingsDef_224 t))

def IsPolynomialRingsEqPred1324 : Prop := ∀ (n d : ℕ) (κ : ℝ), IsSqrtLePred14 n d κ → IsMvpolyPolySqrtLePred n d κ

end Arithmetic2.Roth
