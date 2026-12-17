import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.NumberField.NumberFieldMatrixLinearMapMem
import Proofs.Computability.PrimeComputableList2
import Proofs.Scheme.SchemeNumberFieldRingHom2

namespace AuxNs2092.aux_sym_10572

open AuxNs1944

theorem aux_lem_3520 {Ω : Type} [Field Ω] {v v' : ℕ → Ω} (t : aux_sym_170)
    (h : ∀ i ≤ t.aux_sym_293, v i = v' i) : t.eval v = t.eval v' := by
  induction t with
  | var i => exact h i (Nat.right_le_pair _ _)
  | nat n => rfl
  | add a b ia ib =>
    simp only [aux_sym_170.eval]
    rw [ia fun i hi => h i (hi.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))),
      ib fun i hi => h i (hi.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))]
  | mul a b ia ib =>
    simp only [aux_sym_170.eval]
    rw [ia fun i hi => h i (hi.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))),
      ib fun i hi => h i (hi.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))]
  | neg a ia =>
    simp only [aux_sym_170.eval]
    rw [ia fun i hi => h i (hi.trans (Nat.right_le_pair _ _))]
  | inv a ia =>
    simp only [aux_sym_170.eval]
    rw [ia fun i hi => h i (hi.trans (Nat.right_le_pair _ _))]

theorem computable_le_of_list_lem (L : List ℕ) (i : ℕ) : L.getD i 0 ≤ Encodable.encode L := by
  induction L generalizing i with
  | nil => simp
  | cons a L ih =>
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    | succ i => exact ((ih i).trans (Nat.right_le_pair _ _)).trans (Nat.le_succ _)

theorem iff_of_prime_lem_16 {p : ℕ} [Fact p.Prime] (φ : aux_sym_7387) {v v' : ℕ → PadicAlgCl p}
    (h : ∀ i ≤ φ.aux_sym_293, v i = v' i) : φ.aux_sym_305 p v ↔ φ.aux_sym_305 p v' := by
  have l := @Nat.left_le_pair
  have r := @Nat.right_le_pair
  induction φ generalizing v v' with
  | eq a b =>
    simp only [aux_sym_7387.aux_sym_305]
    rw [aux_lem_3520 a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      aux_lem_3520 b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a => simp only [aux_sym_7387.aux_sym_305]; rw [aux_lem_3520 a fun i hi => h i (hi.trans (r _ _))]
  | int a => simp only [aux_sym_7387.aux_sym_305]; rw [aux_lem_3520 a fun i hi => h i (hi.trans (r _ _))]
  | not φ ih => exact not_congr (ih fun i hi => h i (hi.trans (r _ _)))
  | and φ ψ aux_sym_7635 aux_sym_4725 =>
    exact and_congr (aux_sym_7635 fun i hi => h i (hi.trans ((l _ _).trans (r _ _))))
      (aux_sym_4725 fun i hi => h i (hi.trans ((r _ _).trans (r _ _))))
  | ex φ ih =>
    refine exists_congr fun x => ih fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i ((Nat.le_succ i).trans (hi.trans (r _ _)))
  | aux_sym_9758 L φ _ =>
    simp only [aux_sym_7387.aux_sym_305]
    rw [show (fun i => v (L.getD i 0)) = fun i => v' (L.getD i 0) from
      funext fun i => h _ ((computable_le_of_list_lem L i).trans ((l _ _).trans (r _ _)))]

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem aux_lem_11897 {Q : primeDef_38 A} (h : AuxNs344 Q) {r : A → ℕ → ℕ}
    (hr : Computable fun x : A × ℕ => r x.1 x.2) :
    AuxNs344 fun a p _ v => Q a p fun i => v (r a i) := by
  obtain ⟨φ, hφ, h⟩ := h
  have h0 : AuxNs344 fun a p _ v => (φ a).aux_sym_305 p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  refine (h0.comp Computable.id (l := fun a => (List.range ((φ a).aux_sym_293 + 1)).map (r a))
    (aux_sym_7783.map (aux_sym_7783.aux_lem_230 (aux_sym_7783.aux_decl_289 hφ)) hr)).aux_lem_20008 fun a p _ v => ?_
  rw [h]
  refine iff_of_prime_lem_16 _ fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

def computableOptionDef (B : Type) [Primcodable B] [Inhabited B] (n : ℕ) : B :=
  (Encodable.decode n : Option B).getD default

theorem computable_eq_lem_8 [Inhabited B] (b : B) : computableOptionDef B (Encodable.encode b) = b := by simp [computableOptionDef]

@[fun_prop] theorem computable_lem_122 [Inhabited B] {f : A → ℕ} (hf : Computable f) :
    Computable fun a => computableOptionDef B (f a) :=
  Computable.option_getD (Computable.decode.comp hf) (Computable.const _)

variable {l : ℕ} [Fact l.Prime] [Primcodable aux_sym_4014] (e : aux_sym_4014 →+* PadicAlgCl l)

abbrev aux_sym_6649 (l : ℕ) [Fact l.Prime] := ℕ → ℕ → PadicAlgCl l

noncomputable def aux_sym_4646 (V : aux_sym_6649 l) (n : ℕ) : PadicAlgCl l :=
  Nat.casesOn n.unpair.1 (e (computableOptionDef aux_sym_4014 n.unpair.2)) fun s => V s n.unpair.2

variable {e} {P Q : A → aux_sym_6649 l → Prop} {F G : A → aux_sym_6649 l → PadicAlgCl l}
  {Z Z' : A → aux_sym_6649 l → List (PadicAlgCl l)}
end AuxNs2092.aux_sym_10572
