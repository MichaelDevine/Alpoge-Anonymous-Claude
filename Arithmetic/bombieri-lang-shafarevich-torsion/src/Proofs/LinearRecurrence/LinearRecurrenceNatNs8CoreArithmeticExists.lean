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
import Proofs.LinearRecurrence.ArtinGaloisNs790LinearRecurrenceNs8
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId

namespace ArtinGaloisNs790.LinearRecurrenceNatNs8

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem core_arithmetic_exists_lem_312 {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    (h : ∀ a, ∃ b, r a b) : ∃ f : α → β, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let P : α → ℕ → Prop := fun a n => ∃ b ∈ (Encodable.decode n : Option β).toList, r a b
  have hP : ComputablePred fun x : α × ℕ => P x.1 x.2 :=
    computable_exists_lem_16 (r := fun (x : α × ℕ) b => r x.1 b) (computable_eq_lem_722 hr (g := fun y : (α × ℕ) × β => (y.1.1, y.2))
      (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, P a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, b, by simp, hb⟩
  choose f h1 h2 using fun a => Nat.find_spec (ex a)
  refine ⟨f, Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hP ex)).of_eq fun a => ?_), h2⟩
  simpa using h1 a

class ComputableTypeclass [Primcodable AlgebraicNumbers] : Prop where
  add : Computable₂ fun a b : AlgebraicNumbers => a + b
  mul : Computable₂ fun a b : AlgebraicNumbers => a * b

variable [Primcodable AlgebraicNumbers]

structure _root_.ArtinGaloisNs790.LinearRecurrenceNs26 (e : WittSubspaceNs360) : Prop where
  add : Computable₂ fun a b : AlgebraicNumbers => a + b
  mul : Computable₂ fun a b : AlgebraicNumbers => a * b
  sat : ComputablePred fun x : (ℕ × ℕ) × List AlgebraicNumbers => ∃ (_ : Fact x.1.1.Prime) (φ : LinearRecurrenceNs106),
    φ.tensorLiouvilleDef_16 = x.1.2 ∧ φ.IsSaturated x.1.1 fun i => e x.1.1 (x.2.getD i 0)

theorem _root_.ArtinGaloisNs790.LinearRecurrenceNs26.computable_eq_lem_950 {e : WittSubspaceNs360} (he : LinearRecurrenceNs26 e) : ComputableTypeclass := ⟨he.add, he.mul⟩

variable [ComputableTypeclass] {f g : α → AlgebraicNumbers}

@[fun_prop] theorem card_prod_mem_lem_50 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  ComputableTypeclass.add.comp hf hg

@[fun_prop] theorem witt_subspace_eq_lem_1118 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  ComputableTypeclass.mul.comp hf hg

@[fun_prop] theorem abs_eq_lem_636 (hf : Computable f) : Computable fun a => (f a)⁻¹ := by
  obtain ⟨i, h1, h2⟩ := core_arithmetic_exists_lem_312 (r := fun a b : AlgebraicNumbers => a * b = 1 ∨ a = 0 ∧ b = 0)
    (computable_eq_lem_870 (computable_eq_lem_590 (by fun_prop) (by fun_prop))
      (computable_eq_lem_1214 (computable_eq_lem_590 (by fun_prop) (by fun_prop)) (computable_eq_lem_590 (by fun_prop) (by fun_prop))))
    fun a => ⟨a⁻¹, by by_cases h : a = 0 <;> simp [h]⟩
  refine (h1.comp hf).of_eq fun a => ?_
  rcases h2 (f a) with h | h
  · exact eq_inv_of_mul_eq_one_right h
  · rw [h.2, h.1, inv_zero]

@[fun_prop] theorem card_sum_mem_lem_40 (hf : Computable f) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => f a ^ n a :=
  (iterate (h := fun a x => f a * x) (by fun_prop) hn (const 1)).of_eq fun a => by simp

@[fun_prop] theorem matrix_det_card_mem_lem_4 {l : α → List AlgebraicNumbers} (hl : Computable l) : Computable fun a => (l a).sum :=
  (foldr hl (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

end ArtinGaloisNs790.LinearRecurrenceNatNs8
