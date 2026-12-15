import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.CombinatoricsGraph.KCombinatoricsGraphMem
import Proofs.LinearRecurrence.ArtinGaloisNs790MatrixLinearExists
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

namespace CoreArithmeticNs1168.CoreArithmeticNs3844

open ArtinGaloisNs790

theorem core_arithmetic_eq_lem_2612 {Ω : Type} [Field Ω] {v v' : ℕ → Ω} (t : LinearRecurrenceNs8)
    (h : ∀ i ≤ t.tensorLiouvilleDef_16, v i = v' i) : t.eval v = t.eval v' := by
  induction t with
  | var i => exact h i (Nat.right_le_pair _ _)
  | nat n => rfl
  | add a b ia ib =>
    simp only [LinearRecurrenceNs8.eval]
    rw [ia fun i hi => h i (hi.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))),
      ib fun i hi => h i (hi.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))]
  | mul a b ia ib =>
    simp only [LinearRecurrenceNs8.eval]
    rw [ia fun i hi => h i (hi.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))),
      ib fun i hi => h i (hi.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))]
  | neg a ia =>
    simp only [LinearRecurrenceNs8.eval]
    rw [ia fun i hi => h i (hi.trans (Nat.right_le_pair _ _))]
  | inv a ia =>
    simp only [LinearRecurrenceNs8.eval]
    rw [ia fun i hi => h i (hi.trans (Nat.right_le_pair _ _))]

theorem prime_abs_iff_lem (L : List ℕ) (i : ℕ) : L.getD i 0 ≤ Encodable.encode L := by
  induction L generalizing i with
  | nil => simp
  | cons a L ih =>
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    | succ i => exact ((ih i).trans (Nat.right_le_pair _ _)).trans (Nat.le_succ _)

theorem core_arithmetic_iff_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (φ : LinearRecurrenceNs106) {v v' : ℕ → PadicAlgCl p}
    (h : ∀ i ≤ φ.tensorLiouvilleDef_16, v i = v' i) : φ.IsSaturated p v ↔ φ.IsSaturated p v' := by
  have l := @Nat.left_le_pair
  have r := @Nat.right_le_pair
  induction φ generalizing v v' with
  | eq a b =>
    simp only [LinearRecurrenceNs106.IsSaturated]
    rw [core_arithmetic_eq_lem_2612 a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      core_arithmetic_eq_lem_2612 b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a => simp only [LinearRecurrenceNs106.IsSaturated]; rw [core_arithmetic_eq_lem_2612 a fun i hi => h i (hi.trans (r _ _))]
  | int a => simp only [LinearRecurrenceNs106.IsSaturated]; rw [core_arithmetic_eq_lem_2612 a fun i hi => h i (hi.trans (r _ _))]
  | not φ ih => exact not_congr (ih fun i hi => h i (hi.trans (r _ _)))
  | and φ ψ core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 =>
    exact and_congr (core_arithmetic_le_lem_4728 fun i hi => h i (hi.trans ((l _ _).trans (r _ _))))
      (core_arithmetic_le_lem_2850 fun i hi => h i (hi.trans ((r _ _).trans (r _ _))))
  | ex φ ih =>
    refine exists_congr fun x => ih fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i ((Nat.le_succ i).trans (hi.trans (r _ _)))
  | core_arithmetic_eq_lem_22754 L φ _ =>
    simp only [LinearRecurrenceNs106.IsSaturated]
    rw [show (fun i => v (L.getD i 0)) = fun i => v' (L.getD i 0) from
      funext fun i => h _ ((prime_abs_iff_lem L i).trans ((l _ _).trans (r _ _)))]

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem core_arithmetic_eq_of_computable_lem_28 {Q : primeDef_58 A} (h : LinearRecurrenceNs10 Q) {r : A → ℕ → ℕ}
    (hr : Computable fun x : A × ℕ => r x.1 x.2) :
    LinearRecurrenceNs10 fun a p _ v => Q a p fun i => v (r a i) := by
  obtain ⟨φ, hφ, h⟩ := h
  have h0 : LinearRecurrenceNs10 fun a p _ v => (φ a).IsSaturated p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  refine (h0.comp Computable.id (l := fun a => (List.range ((φ a).tensorLiouvilleDef_16 + 1)).map (r a))
    (LinearRecurrenceNatNs8.map (LinearRecurrenceNatNs8.computable_eq_lem_14 (LinearRecurrenceNatNs8.computable_eq_lem_30 hφ)) hr)).core_arithmetic_eq_lem_15498 fun a p _ v => ?_
  rw [h]
  refine core_arithmetic_iff_of_prime_lem_8 _ fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

def coreArithmeticDef_2616 (B : Type) [Primcodable B] [Inhabited B] (n : ℕ) : B :=
  (Encodable.decode n : Option B).getD default

theorem computable_eq_lem_1174 [Inhabited B] (b : B) : coreArithmeticDef_2616 B (Encodable.encode b) = b := by simp [coreArithmeticDef_2616]

@[fun_prop] theorem computable_eq_lem_226 [Inhabited B] {f : A → ℕ} (hf : Computable f) :
    Computable fun a => coreArithmeticDef_2616 B (f a) :=
  Computable.option_getD (Computable.decode.comp hf) (Computable.const _)

variable {l : ℕ} [Fact l.Prime] [Primcodable AlgebraicNumbers] (e : AlgebraicNumbers →+* PadicAlgCl l)

abbrev ConvexMeasureNs1330 (l : ℕ) [Fact l.Prime] := ℕ → ℕ → PadicAlgCl l

noncomputable def coreArithmeticDef_1216 (V : ConvexMeasureNs1330 l) (n : ℕ) : PadicAlgCl l :=
  Nat.casesOn n.unpair.1 (e (coreArithmeticDef_2616 AlgebraicNumbers n.unpair.2)) fun s => V s n.unpair.2

variable {e} {P Q : A → ConvexMeasureNs1330 l → Prop} {F G : A → ConvexMeasureNs1330 l → PadicAlgCl l}
  {Z Z' : A → ConvexMeasureNs1330 l → List (PadicAlgCl l)}
end CoreArithmeticNs1168.CoreArithmeticNs3844
