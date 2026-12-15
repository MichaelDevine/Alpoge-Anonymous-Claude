import Proofs.PolynomialRings.WittSubspaceNs454PolynomialRings916

namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open Finset Matrix WittSubspaceNs454

variable {s : ℕ} (f : Fin (s + 1) → ℤ)

def matrixDef_352 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ := fun i j =>
  if j = Fin.last s then f i else if i.1 = j.1 + 1 then 1 else 0

def CoreArithmeticNs2216 : Type := Algebra.adjoin ℚ {matrixDef_352 f}

instance : CommRing (CoreArithmeticNs2216 f) :=
  { (inferInstance : Ring (Algebra.adjoin ℚ {matrixDef_352 f})) with
    mul_comm := fun a b => Subtype.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute b.2
      (Algebra.commute_of_mem_adjoin_self a.2).symm) }

instance : Algebra ℚ (CoreArithmeticNs2216 f) := inferInstanceAs (Algebra ℚ (Algebra.adjoin ℚ {matrixDef_352 f}))

instance : DecidableEq (CoreArithmeticNs2216 f) := fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

def matrix_linear_exists_of_poly_lem : CoreArithmeticNs2216 f := ⟨matrixDef_352 f, Algebra.self_mem_adjoin_singleton ℚ _⟩

def sumDef_14 (Q : Finset ℚ) : Finset (CoreArithmeticNs2216 f) :=
  (Fintype.piFinset fun _ : Fin (s + 1) => Q).image fun v => ∑ i, v i • matrix_linear_exists_of_poly_lem f ^ i.1

def witt_subspace_eq_zero_lem (B : ℕ) : Finset (CoreArithmeticNs2216 f) := {r ∈ sumDef_14 f (polynomialRingsDef_916 B) | r ^ (s + 1) = ∑ i, f i • r ^ i.1}

variable {f}

def artin_galois_eq_lem_36 (r x : CoreArithmeticNs2216 f) : CoreArithmeticNs2216 f := ∑ i, x.1 i 0 • r ^ i.1

def CombinatoricsGraphNs2 {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → CoreArithmeticNs2216 f) : Prop :=
  (∀ x ∈ sumDef_14 f (polynomialRingsDef_916 ((2 * (∑ i, (f i).natAbs + 1)) ^ (s + 1))), x = 0 ∨ x.1.det ≠ 0) ∧ #(witt_subspace_eq_zero_lem f B) = s + 1 ∧
    ((∃ i, κ i ≠ 0) ∧ ∀ i j, κ i * κ j = ∑ k, T i k j • κ k) ∧
      ∀ d ∈ range (H + 1), ∀ P ∈ Fintype.piFinset fun _ : Fin (d + 1) => Icc (-H : ℤ) H, P (Fin.last d) ≠ 0 →
        ∃ r ∈ Fintype.piFinset fun _ : Fin d => sumDef_14 f (polynomialRingsDef_916 B), ∀ j ∈ range (d + 1),
          ((∑ i, P i * j ^ i.1 : ℤ) : CoreArithmeticNs2216 f) = P (Fin.last d) * ∏ i, (j - r i)

instance {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → CoreArithmeticNs2216 f) :
    Decidable (CombinatoricsGraphNs2 T H B κ) := by
  unfold CombinatoricsGraphNs2
  infer_instance

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Finset (CoreArithmeticNs2216 f)) (w : ι → ℕ) (z : ι → CoreArithmeticNs2216 f)

def sumProdDef_4 (k : ℕ) : ℚ := (∑ j : Z → ι with ∑ r, w (j r) = k, ∏ r : Z, artin_galois_eq_lem_36 r (z (j r))).1 0 0

def Below (u : CoreArithmeticNs2216 f) : Prop :=
  let a := sumProdDef_4 Z w z
  let a' := sumProdDef_4 Z (fun o : Option ι => o.elim 0 (w · + 1)) fun o => o.elim u z
  let I := range (#Z * (univ.sup w + 1) + 1)
  let Q : ℚ := ∏ k ∈ I, (a k).den * (a' k).den
  (∃ i, z i ≠ 0) ∧ ∀ k ∈ I, (I.gcd fun l => (Q * a l).num) ∣ (Q * a' k).num

instance (u : CoreArithmeticNs2216 f) : Decidable (Below Z w z u) := by
  unfold Below
  infer_instance

def size (x : CoreArithmeticNs2216 f) : ℕ := (∑ i, ∑ j, (x.1 i j).den).factorial ^ (s + 1) * (x.1.det.num.natAbs + 1)

def IsSumEqPred40 (δ u : CoreArithmeticNs2216 f) : Prop := Below Z w z (δ ^ ((s + 1) * (size u * ∑ i, size (z i))) * u)

instance (δ u : CoreArithmeticNs2216 f) : Decidable (IsSumEqPred40 Z w z δ u) := inferInstanceAs (Decidable (Below _ _ _ _))

end

variable (f) in
def mvpolyPolyDerivDef_4 : ℕ := (of fun i j : Fin (s + 1) => (matrixDef_352 f ^ (i.1 + j.1)).trace).det.num.natAbs

def coreArithmeticDef_2522 (Z : Finset (CoreArithmeticNs2216 f)) (v : Fin (s + 1) → Fin (mvpolyPolyDerivDef_4 f + 1)) : CoreArithmeticNs2216 f :=
  let x := ∑ i, ((v i : ℕ) / mvpolyPolyDerivDef_4 f : ℚ) • matrix_linear_exists_of_poly_lem f ^ i.1
  if Below Z (fun _ : Unit => 0) (fun _ => 1) x then x else 0

def IsCoreArithmeticMemPred50 {n : ℕ} (Z : Finset (CoreArithmeticNs2216 f)) (κ : Fin n → CoreArithmeticNs2216 f) (δ x y : CoreArithmeticNs2216 f) : Prop :=
  ∀ r ∈ Z, (∀ i, artin_galois_eq_lem_36 r (κ i) = κ i) → artin_galois_eq_lem_36 r x * y = x * artin_galois_eq_lem_36 r y ∨
    IsSumEqPred40 Z (fun v => finFunctionFinEquiv v) (fun v => artin_galois_eq_lem_36 r (coreArithmeticDef_2522 Z v) - coreArithmeticDef_2522 Z v) δ 1

instance {n : ℕ} (Z : Finset (CoreArithmeticNs2216 f)) (κ : Fin n → CoreArithmeticNs2216 f) (δ x y : CoreArithmeticNs2216 f) :
    Decidable (IsCoreArithmeticMemPred50 Z κ δ x y) := by
  unfold IsCoreArithmeticMemPred50
  infer_instance

end CoreArithmeticNs2522.CoreArithmeticNs1526
