module
public import Proofs.WittVector.WittMvpolySubmodule12
public import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe
import Proofs.WittVector.WittMvpolyPoly21

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem aux_lem_477 {c : ℕ → ℕ} (hc : WittStruct2 p c) {K : Type} [Field K] [CharP K p] [Infinite K] {E : Type} [Ring E]
    [Algebra K E] (D : ℕ) {t : aux_sym_87 (auxDef_1572 dep) →₀ E} (ht : AuxNs5071 p K t)
    (h_step_26491 : ∀ I (β : aux_sym_384 dep), p ^ (D + β.1.2 + 1) ≤ aux_sym_8248 p I β → t I = 0) :
    ∃ ϱ ν, Lift p K D t (prodDef_70 p dep c K) ϱ ν := by
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, aux_sym_1515⟩ := ht.aux_eq_lem_93
  obtain ⟨n, M, h, hM, h_step_34727⟩ := AuxNs3496.aux_lem_17258 hc ht h_step_26491 hf hT hcoeff aux_sym_1515
  obtain ⟨M', ν, g⟩ := h.aux_exists_lem_304 hc
  exact ⟨_, _, AuxNs3496.aeval_of_witt_finset_lem hc h g hM h_step_34727⟩

end aux_sym_4249.AuxNs4096.aux_sym_9450
