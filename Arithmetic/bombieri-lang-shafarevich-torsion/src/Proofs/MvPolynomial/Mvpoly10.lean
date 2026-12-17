module
public import Proofs.MvPolynomial.MvpolyPolySubmodule12
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 Fintype
open scoped Nat

variable {g M : ℕ}
private theorem aux_lem_27466 {σ : Type} {s t : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 s P) (hst : s ≤ t) : aux_sym_388 t P :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

theorem AuxNs2734.mono {P : AuxNs3551 g M} {s t : ℕ} (h : AuxNs2734 P s) (hst : s ≤ t) :
    AuxNs2734 P t := by
  refine ⟨h.level.trans hst, ?_, fun y => (h.weight y).trans hst, fun y => ?_, ?_⟩
  · obtain ⟨τ, hτ, y, hy, h1, h2, h3⟩ := h.sized
    exact ⟨τ, hτ, y, hy, h1.trans hst, h2.trans hst, fun l =>
      (h3 l).imp fun H hH => ⟨hH.1, aux_lem_27466 hH.2.1 hst, hH.2.2⟩⟩
  · obtain ⟨q, hq, hb, hm⟩ := h.integral y
    exact ⟨q, hq, ⟨hb.1.trans hst, fun k => aux_lem_27466 (hb.2 k) hst⟩, hm⟩
  · obtain ⟨n, hn, hns, h1, h2⟩ := h.aux_sym_4531
    exact ⟨n, hn, hns.trans hst, h1, h2⟩

theorem aux_lem_17972 : AuxNs2311 := by
  intro hF G G' hL hT g M s h_step_52168 hs hw
  obtain ⟨P, hP⟩ := aux_lem_27 hL.1 hT hF h_step_52168 hs hw
  exact ⟨P, hP.mono (hL.le le_rfl (by norm_num))⟩

end aux_sym_5167.aux_sym_6953.AuxNs5683
