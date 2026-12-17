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
import Proofs.Polynomial.PolyRingHomAlgHom4
import Proofs.Computability.PrimeComputableFinset

namespace AuxNs1944.aux_sym_7783

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem aux_lem_6996 {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    (h : ∀ a, ∃ b, r a b) : ∃ f : α → β, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let P : α → ℕ → Prop := fun a n => ∃ b ∈ (Encodable.decode n : Option β).toList, r a b
  have hP : ComputablePred fun x : α × ℕ => P x.1 x.2 :=
    aux_lem_10112 (r := fun (x : α × ℕ) b => r x.1 b) (aux_lem_18339 hr (g := fun y : (α × ℕ) × β => (y.1.1, y.2))
      (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, P a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, b, by simp, hb⟩
  choose f h1 h2 using fun a => Nat.find_spec (ex a)
  refine ⟨f, Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hP ex)).of_eq fun a => ?_), h2⟩
  simpa using h1 a

class ComputableClass [Primcodable aux_sym_4014] : Prop where
  add : Computable₂ fun a b : aux_sym_4014 => a + b
  mul : Computable₂ fun a b : aux_sym_4014 => a * b

variable [Primcodable aux_sym_4014]

structure _root_.AuxNs1944.AuxNs856 (e : AuxNs2209) : Prop where
  add : Computable₂ fun a b : aux_sym_4014 => a + b
  mul : Computable₂ fun a b : aux_sym_4014 => a * b
  sat : ComputablePred fun x : (ℕ × ℕ) × List aux_sym_4014 => ∃ (_ : Fact x.1.1.Prime) (φ : aux_sym_7387),
    φ.aux_sym_293 = x.1.2 ∧ φ.aux_sym_305 x.1.1 fun i => e x.1.1 (x.2.getD i 0)

theorem _root_.AuxNs1944.AuxNs856.aux_lem_23497 {e : AuxNs2209} (he : AuxNs856 e) : ComputableClass := ⟨he.add, he.mul⟩

variable [ComputableClass] {f g : α → aux_sym_4014}

@[fun_prop] theorem aux_lem_29324 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  ComputableClass.add.comp hf hg

@[fun_prop] theorem aux_sym_3692 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  ComputableClass.mul.comp hf hg

@[fun_prop] theorem aux_sym_4614 (hf : Computable f) : Computable fun a => (f a)⁻¹ := by
  obtain ⟨i, h1, h2⟩ := aux_lem_6996 (r := fun a b : aux_sym_4014 => a * b = 1 ∨ a = 0 ∧ b = 0)
    (aux_lem_21777 (aux_eq_lem_7371 (by fun_prop) (by fun_prop))
      (aux_lem_30575 (aux_eq_lem_7371 (by fun_prop) (by fun_prop)) (aux_eq_lem_7371 (by fun_prop) (by fun_prop))))
    fun a => ⟨a⁻¹, by by_cases h : a = 0 <;> simp [h]⟩
  refine (h1.comp hf).of_eq fun a => ?_
  rcases h2 (f a) with h | h
  · exact eq_inv_of_mul_eq_one_right h
  · rw [h.2, h.1, inv_zero]

@[fun_prop] theorem aux_lem_15354 (hf : Computable f) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => f a ^ n a :=
  (iterate (h := fun a x => f a * x) (by fun_prop) hn (const 1)).of_eq fun a => by simp

@[fun_prop] theorem aux_sym_4824 {l : α → List aux_sym_4014} (hl : Computable l) : Computable fun a => (l a).sum :=
  (foldr hl (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

end AuxNs1944.aux_sym_7783
