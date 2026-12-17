module
public import Proofs.MvPolynomial.MvpolyIdeal5
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs66
open MvPolynomial

namespace AuxNs6190

theorem mvpoly_ideal_le_lem_13 {k : Type*} [Field k] :
    ∀ (n : ℕ) (M : Ideal (MvPolynomial (Fin n) k)), M.IsMaximal → (n : ℕ∞) ≤ M.height
  | 0, _, _ => by simp
  | n + 1, M, hM => by
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    let P : Ideal (Polynomial (MvPolynomial (Fin n) k)) := M.map e
    have hP : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hp : (P.under (MvPolynomial (Fin n) k)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    have h1 := Polynomial.height_eq_height_add_one (P.under (MvPolynomial (Fin n) k)) P
    have h2 := mvpoly_ideal_le_lem_13 n _ hp
    rw [← e.height_map M]
    change _ ≤ P.height
    rw [h1]
    push_cast
    gcongr

end AuxNs6190

open AuxNs6190 in
theorem aux_lem_2827 : AuxNs6190 := by
  intro m F hF
  have hprime : Prime F := hF.prime
  have hI : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  refine ⟨hI, ?_⟩
  have hdim : ringKrullDim (MvPolynomial (Fin m) ℚ) = m := by
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  have aux_sym_10764 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hprime.ne_zero)
  rw [hdim] at aux_sym_10764
  obtain ⟨M, hM, h_step_35481⟩ := Ideal.exists_le_maximal _ hI.ne_top
  have aux_sym_8976 : ((m : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span {F}) + 1 :=
    (WithBot.coe_le_coe.mpr (mvpoly_ideal_le_lem_13 m M hM)).trans
      (Ideal.height_le_ringKrullDim_quotient_add_one (h_step_35481 (Ideal.mem_span_singleton_self F)))
  have : Nontrivial (MvPolynomial (Fin m) ℚ ⧸ Ideal.span {F}) :=
    Ideal.Quotient.nontrivial_iff.mpr hI.ne_top
  obtain ⟨d, hd⟩ : ∃ d : ℕ∞, ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span {F}) = d :=
    WithBot.ne_bot_iff_exists.mp (ringKrullDim_nonneg_of_nontrivial.trans_lt' (WithBot.bot_lt_coe 0)).ne'
      |>.imp fun _ h => h.symm
  rw [hd] at aux_sym_10764 aux_sym_8976 ⊢
  have heq : d + 1 = m := by
    apply le_antisymm
    · exact_mod_cast aux_sym_10764
    · exact_mod_cast aux_sym_8976
  cases m with
  | zero => simp at heq
  | succ n =>
    push_cast at heq ⊢
    exact_mod_cast (WithTop.add_right_cancel ENat.one_ne_top heq)

end aux_sym_5167.AuxNs6785.AuxNs66
