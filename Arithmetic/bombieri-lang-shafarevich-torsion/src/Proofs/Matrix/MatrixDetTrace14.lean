import Proofs.NumberField.NumberFieldMvpolyMatrix20

namespace AuxNs4304.AuxNs2639

open Finset Matrix AuxNs2741

variable {s : ℕ} (f : Fin (s + 1) → ℤ)

def matrixDef_129 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ := fun i j =>
  if j = Fin.last s then f i else if i.1 = j.1 + 1 then 1 else 0

def aux_sym_5890 : Type := Algebra.adjoin ℚ {matrixDef_129 f}

instance : CommRing (aux_sym_5890 f) :=
  { (inferInstance : Ring (Algebra.adjoin ℚ {matrixDef_129 f})) with
    mul_comm := fun a b => Subtype.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute b.2
      (Algebra.commute_of_mem_adjoin_self a.2).symm) }

instance : Algebra ℚ (aux_sym_5890 f) := inferInstanceAs (Algebra ℚ (Algebra.adjoin ℚ {matrixDef_129 f}))

instance : DecidableEq (aux_sym_5890 f) := fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

def aux_sym_196 : aux_sym_5890 f := ⟨matrixDef_129 f, Algebra.self_mem_adjoin_singleton ℚ _⟩

def finsetSumDef_4 (Q : Finset ℚ) : Finset (aux_sym_5890 f) :=
  (Fintype.piFinset fun _ : Fin (s + 1) => Q).image fun v => ∑ i, v i • aux_sym_196 f ^ i.1

def aux_decl_108 (B : ℕ) : Finset (aux_sym_5890 f) := {r ∈ finsetSumDef_4 f (finsetDef_325 B) | r ^ (s + 1) = ∑ i, f i • r ^ i.1}

variable {f}

def aux_sym_114 (r x : aux_sym_5890 f) : aux_sym_5890 f := ∑ i, x.1 i 0 • r ^ i.1

def AuxNs55 {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → aux_sym_5890 f) : Prop :=
  (∀ x ∈ finsetSumDef_4 f (finsetDef_325 ((2 * (∑ i, (f i).natAbs + 1)) ^ (s + 1))), x = 0 ∨ x.1.det ≠ 0) ∧ #(aux_decl_108 f B) = s + 1 ∧
    ((∃ i, κ i ≠ 0) ∧ ∀ i j, κ i * κ j = ∑ k, T i k j • κ k) ∧
      ∀ d ∈ range (H + 1), ∀ P ∈ Fintype.piFinset fun _ : Fin (d + 1) => Icc (-H : ℤ) H, P (Fin.last d) ≠ 0 →
        ∃ r ∈ Fintype.piFinset fun _ : Fin d => finsetSumDef_4 f (finsetDef_325 B), ∀ j ∈ range (d + 1),
          ((∑ i, P i * j ^ i.1 : ℤ) : aux_sym_5890 f) = P (Fin.last d) * ∏ i, (j - r i)

instance {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → aux_sym_5890 f) :
    Decidable (AuxNs55 T H B κ) := by
  unfold AuxNs55
  infer_instance

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Finset (aux_sym_5890 f)) (w : ι → ℕ) (z : ι → aux_sym_5890 f)

def sumProdDef_3 (k : ℕ) : ℚ := (∑ j : Z → ι with ∑ r, w (j r) = k, ∏ r : Z, aux_sym_114 r (z (j r))).1 0 0

def AuxNs1162 (u : aux_sym_5890 f) : Prop :=
  let a := sumProdDef_3 Z w z
  let a' := sumProdDef_3 Z (fun o : Option ι => o.elim 0 (w · + 1)) fun o => o.elim u z
  let I := range (#Z * (univ.sup w + 1) + 1)
  let Q : ℚ := ∏ k ∈ I, (a k).den * (a' k).den
  (∃ i, z i ≠ 0) ∧ ∀ k ∈ I, (I.gcd fun l => (Q * a l).num) ∣ (Q * a' k).num

instance (u : aux_sym_5890 f) : Decidable (AuxNs1162 Z w z u) := by
  unfold AuxNs1162
  infer_instance

def size (x : aux_sym_5890 f) : ℕ := (∑ i, ∑ j, (x.1 i j).den).factorial ^ (s + 1) * (x.1.det.num.natAbs + 1)

def sumDef_163 (δ u : aux_sym_5890 f) : Prop := AuxNs1162 Z w z (δ ^ ((s + 1) * (size u * ∑ i, size (z i))) * u)

instance (δ u : aux_sym_5890 f) : Decidable (sumDef_163 Z w z δ u) := inferInstanceAs (Decidable (AuxNs1162 _ _ _ _))

end

variable (f) in
def aux_decl_360 : ℕ := (of fun i j : Fin (s + 1) => (matrixDef_129 f ^ (i.1 + j.1)).trace).det.num.natAbs

def finsetSumDef_137 (Z : Finset (aux_sym_5890 f)) (v : Fin (s + 1) → Fin (aux_decl_360 f + 1)) : aux_sym_5890 f :=
  let x := ∑ i, ((v i : ℕ) / aux_decl_360 f : ℚ) • aux_sym_196 f ^ i.1
  if AuxNs1162 Z (fun _ : Unit => 0) (fun _ => 1) x then x else 0

def finsetDef_386 {n : ℕ} (Z : Finset (aux_sym_5890 f)) (κ : Fin n → aux_sym_5890 f) (δ x y : aux_sym_5890 f) : Prop :=
  ∀ r ∈ Z, (∀ i, aux_sym_114 r (κ i) = κ i) → aux_sym_114 r x * y = x * aux_sym_114 r y ∨
    sumDef_163 Z (fun v => finFunctionFinEquiv v) (fun v => aux_sym_114 r (finsetSumDef_137 Z v) - finsetSumDef_137 Z v) δ 1

instance {n : ℕ} (Z : Finset (aux_sym_5890 f)) (κ : Fin n → aux_sym_5890 f) (δ x y : aux_sym_5890 f) :
    Decidable (finsetDef_386 Z κ δ x y) := by
  unfold finsetDef_386
  infer_instance

end AuxNs4304.AuxNs2639
