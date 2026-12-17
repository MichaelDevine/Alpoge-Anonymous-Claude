import Proofs.WittVector.MeasureWittZmod

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
open aux_sym_5167.aux_sym_10058

namespace AuxNs4815

theorem witt_surjective_of_prime_lem (p : ℕ) [Fact p.Prime] :
    Function.Surjective (WittVector.frobenius : AuxNs265 p → AuxNs265 p) := by
  have h := (WittVector.frobeniusEquiv p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)).surjective
  rwa [WittVector.frobeniusEquiv_apply] at h

end AuxNs4815

theorem aux_lem_7827 : AuxNs4815 := by
  intro ι _ _ dep p _ D y
  have h : ∀ β : aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_384 dep, ∃ x : AuxNs265 p,
      (WittVector.frobenius)^[D + β.1.2] x = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1) :=
    fun β => (AuxNs4815.witt_surjective_of_prime_lem p).iterate _ _
  choose x hx using h
  exact ⟨x, hx⟩

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
