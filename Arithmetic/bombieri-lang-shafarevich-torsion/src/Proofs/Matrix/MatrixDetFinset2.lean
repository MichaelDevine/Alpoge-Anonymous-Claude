import Proofs.MvPolynomial.MvpolyRingHomComplex
import Proofs.Matrix.MatrixSubmoduleLinearMapEq9

namespace AuxNs4304.AuxNs2639

open Finset Matrix AuxNs2092.K AuxNs2315

variable {R : Type} [CommRing R] [DecidableEq R] {g : ℕ}

def detCardDef {α β : Type} [Fintype α] [Fintype β] (A : α → β → R) : ℕ := (range (Fintype.card β + 1)).sup fun r =>
  if ∃ (i : Fin r → α) (j : Fin r → β), (of fun a b => A (i a) (j b)).det ≠ 0 then r else 0

def aux_decl_141 (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Prop := ∀ i, (q : ℤ) ∣ x.1 i - y.1 i ∧ (q : ℤ) ∣ x.2 i - y.2 i

instance (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Decidable (aux_decl_141 q x y) := by
  unfold aux_decl_141
  infer_instance

variable {M : ℕ} (ζ : R) (y : aux_sym_6119 (Fin g) M → R)

def aux_sym_201 (l u : (Fin g → ℤ) × (Fin g → ℤ)) : R := ∑ r with aux_decl_141 M (l + u) (aux_sym_6445.up r),
  let q := fun i => (l + u).1 i / M
  let q' := fun i => (l + u).2 i / M
  ζ ^ ((u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q ⬝ᵥ q') + M * ((aux_sym_6445.up r).1 ⬝ᵥ q' - (aux_sym_6445.up r).2 ⬝ᵥ q)) % (2 * M ^ 2)).toNat * y r

def auxDef_1722 {D t : ℕ} (d : Fin g → Fin g → Fin (t + 1)) (μ : Fin D → aux_sym_6119 (Fin g) M) : R :=
  ∑ v ∈ Fintype.piFinset fun _ : Fin D => Fintype.piFinset fun _ : Fin g => Icc (-t : ℤ) t with
    (∀ j i, (M : ℤ) ∣ v j i - (aux_sym_6445.up (μ j)).1 i) ∧ ∀ i i', ∑ j, (v j i + v j i').natAbs ^ 2 = (d i i').1,
      ζ ^ (2 * ((∑ j, v j ⬝ᵥ (aux_sym_6445.up (μ j)).2) % M ^ 2).toNat)

def AuxNs2564 : Prop :=
  let D := aux_decl_865 (auxDef_1604 g M)
  let aux_sym_6674 := auxDef_1722 (g := g) (M := M) (D := D) (t := auxDef_1604 g M ^ 3 * D) ζ
  (ζ ^ (2 * M ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * M ^ 2), ζ ^ j ≠ 1) ∧
    (∀ a : aux_sym_6119 (Fin g) 4, ∃ b, aux_decl_141 (M / 2) (aux_sym_6445.up b) ((M / 4) • aux_sym_6445.up a) ∧ y b ≠ 0) ∧
      detCardDef (fun o : Option _ => o.elim (fun μ => ∏ j, ζ ^ (∑ i, ((μ j).1 i : ℕ) * (μ j).2 i) * y (μ j)) aux_sym_6674) =
        detCardDef aux_sym_6674

instance : Decidable (AuxNs2564 ζ y) := by
  unfold AuxNs2564
  infer_instance

end AuxNs4304.AuxNs2639
