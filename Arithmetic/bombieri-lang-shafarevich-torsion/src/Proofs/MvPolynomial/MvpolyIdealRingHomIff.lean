import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup
import Proofs.NumberField.NumberFieldValuationPadicLt

namespace AuxNs2092.K

open Complex ComplexConjugate
open AuxNs1944 MvPolynomial
variable {κ N : ℕ} {ι : aux_sym_4014 →+* ℂ} {σ : RingAut ℂ} {τ τ' : ℂ}
namespace MvpolyIdealNs11

variable {q : ℕ} [Fact q.Prime] {ε : aux_sym_4014 →+* PadicAlgCl q}

theorem aux_sym_81 {R : Type} [CommRing R] (I : Ideal R) [I.IsPrime] : ∃ (F : Type) (_ : Field F)
    (_ : IsAlgClosed F) (ρ : R →+* F), ∀ x, ρ x = 0 ↔ x ∈ I :=
  ⟨AlgebraicClosure I.ResidueField, inferInstance, inferInstance,
    (algebraMap I.ResidueField _).comp (algebraMap R _), fun x => by
      rw [RingHom.comp_apply, map_eq_zero, Ideal.algebraMap_residueField_eq_zero]⟩

theorem aux_sym_195 (ε : aux_sym_4014 →+* PadicAlgCl q) : ∃ (R : Subring aux_sym_4014) (F : Type) (_ : Field F)
    (_ : IsAlgClosed F) (_ : CharP F q) (ρ : R →+* F),
    (∀ x, x ∈ R ↔ ‖ε x‖ ≤ 1) ∧ ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1 := by
  let R : Subring aux_sym_4014 :=
    { carrier := {x | ‖ε x‖ ≤ 1}
      one_mem' := by simp
      zero_mem' := by simp
      mul_mem' := fun {a b} ha hb => show ‖ε _‖ ≤ 1 by
        rw [map_mul, norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
      add_mem' := fun {a b} ha hb => show ‖ε _‖ ≤ 1 by
        rw [map_add]; exact AuxNs5077.aux_sym_266 ha hb
      neg_mem' := fun {a} ha => show ‖ε _‖ ≤ 1 by rwa [map_neg, norm_neg] }
  let I : Ideal R :=
    { carrier := {x | ‖ε x‖ < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => show ‖ε (a + b)‖ < 1 by
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      smul_mem' := fun a b hb => show ‖ε (a * b)‖ < 1 by
        rw [map_mul, norm_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_right a.2 (norm_nonneg _) hb }
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one I).2 fun h => by
    have : ‖ε 1‖ < 1 := h
    simp at this, fun {a b} h => by
    have h : ‖ε (a * b)‖ < 1 := h
    rw [map_mul, norm_mul] at h
    by_contra k
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := not_or.1 k
    exact absurd h (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 aux_sym_5336) (not_lt.1 aux_sym_5555)))⟩
  obtain ⟨F, _, _, ρ, hρ⟩ := aux_sym_81 I
  replace hρ : ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1 := hρ
  refine ⟨R, F, inferInstance, inferInstance, ?_, ρ, fun _ => Iff.rfl, hρ⟩
  rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast ρ, hρ, SubringClass.coe_natCast,
    map_natCast, AuxNs5077.norm_iff_lem_26]

variable {R : Subring aux_sym_4014} {F : Type} [Field F] {ρ : R →+* F}
end MvpolyIdealNs11

end AuxNs2092.K
