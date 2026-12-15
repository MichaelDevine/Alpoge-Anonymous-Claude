import Proofs.PolynomialRings.CoreArithmeticNs2522AbsExistsPred338
import Proofs.MatrixLinear.KArtinGaloisEq

namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open Finset Matrix CoreArithmeticNs1168.K CombinatoricsGraphNs334

variable {R : Type} [CommRing R] [DecidableEq R] {g : ℕ}

def IsDetCardExistsPred {α β : Type} [Fintype α] [Fintype β] (A : α → β → R) : ℕ := (range (Fintype.card β + 1)).sup fun r =>
  if ∃ (i : Fin r → α) (j : Fin r → β), (of fun a b => A (i a) (j b)).det ≠ 0 then r else 0

def IsAbsEqPred2 (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Prop := ∀ i, (q : ℤ) ∣ x.1 i - y.1 i ∧ (q : ℤ) ∣ x.2 i - y.2 i

instance (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Decidable (IsAbsEqPred2 q x y) := by
  unfold IsAbsEqPred2
  infer_instance

variable {M : ℕ} (ζ : R) (y : MatrixLinearNs1568 (Fin g) M → R)

def wittSubspaceDef_20 (l u : (Fin g → ℤ) × (Fin g → ℤ)) : R := ∑ r with IsAbsEqPred2 M (l + u) (PolynomialRingsNs1402.up r),
  let q := fun i => (l + u).1 i / M
  let q' := fun i => (l + u).2 i / M
  ζ ^ ((u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q ⬝ᵥ q') + M * ((PolynomialRingsNs1402.up r).1 ⬝ᵥ q' - (PolynomialRingsNs1402.up r).2 ⬝ᵥ q)) % (2 * M ^ 2)).toNat * y r

def IsSumMemPred2 {D t : ℕ} (d : Fin g → Fin g → Fin (t + 1)) (μ : Fin D → MatrixLinearNs1568 (Fin g) M) : R :=
  ∑ v ∈ Fintype.piFinset fun _ : Fin D => Fintype.piFinset fun _ : Fin g => Icc (-t : ℤ) t with
    (∀ j i, (M : ℤ) ∣ v j i - (PolynomialRingsNs1402.up (μ j)).1 i) ∧ ∀ i i', ∑ j, (v j i + v j i').natAbs ^ 2 = (d i i').1,
      ζ ^ (2 * ((∑ j, v j ⬝ᵥ (PolynomialRingsNs1402.up (μ j)).2) % M ^ 2).toNat)

def MatrixLinearNs994 : Prop :=
  let D := abelianHeightsDef_650 (polynomialRingsDef_148 g M)
  let polynomial_rings_eq_lem_4394 := IsSumMemPred2 (g := g) (M := M) (D := D) (t := polynomialRingsDef_148 g M ^ 3 * D) ζ
  (ζ ^ (2 * M ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * M ^ 2), ζ ^ j ≠ 1) ∧
    (∀ a : MatrixLinearNs1568 (Fin g) 4, ∃ b, IsAbsEqPred2 (M / 2) (PolynomialRingsNs1402.up b) ((M / 4) • PolynomialRingsNs1402.up a) ∧ y b ≠ 0) ∧
      IsDetCardExistsPred (fun o : Option _ => o.elim (fun μ => ∏ j, ζ ^ (∑ i, ((μ j).1 i : ℕ) * (μ j).2 i) * y (μ j)) polynomial_rings_eq_lem_4394) =
        IsDetCardExistsPred polynomial_rings_eq_lem_4394

instance : Decidable (MatrixLinearNs994 ζ y) := by
  unfold MatrixLinearNs994
  infer_instance

end CoreArithmeticNs2522.CoreArithmeticNs1526
