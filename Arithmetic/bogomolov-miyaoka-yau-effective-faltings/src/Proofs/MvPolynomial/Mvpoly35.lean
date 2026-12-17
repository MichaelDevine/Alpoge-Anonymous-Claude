import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs11

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

namespace AuxNs5592

theorem aux_sym_10705 {g g' : ℕ} (h : g ≤ g') {ι L : Type} [CommRing L] {y : ι → L} {x : L}
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (aux_lem_31905 _ Unit g g' H H).1 h hb, he⟩

theorem aux_lem_12558 {L : Type} [Field L] [CharZero L] {n s s' : ℕ} {τ : Fin n → L}
    {O : ValuationSubring L} (h : s ≤ s') (hs : AuxNs193 s τ O) : AuxNs193 s' τ O := by
  obtain ⟨z, hz, aux_sym_2965, hp⟩ := hs
  exact ⟨z, hz, fun i => aux_sym_10705 h (aux_sym_2965 i), hp⟩

theorem aux_eq_lem_13696 {L : Type} [Field L] (x a : L) (s : ℕ) :
    x / a ^ (2 * s + 2) = x / a ^ s * a⁻¹ ^ (s + 2) := by
  simp only [div_eq_mul_inv, inv_pow]
  rw [mul_assoc, ← mul_inv, ← pow_add]
  congr 3
  ring

theorem aux_lem_1077 {G G' : ℕ → ℕ} (hL : Lift G G') (s : ℕ) : G (2 * s + 2) ≤ G' s := by
  have h1 : s + 1 ≤ G^[1] s := hL.1.aux_le_lem_9459 1 s
  have h2 : (s + 1) + (s + 1) ≤ G^[1 + 1] s := hL.1.aux_sym_266 h1 h1
  have h3 : 2 * s + 2 ≤ G^[1 + 1] s := by
    have : 2 * s + 2 = (s + 1) + (s + 1) := by ring
    rw [this]; exact h2
  exact hL.le (hL.1.aux_le_lem_6 h3) (by norm_num)

end AuxNs5592

theorem AuxNs5592 : auxDef_3370 := by
  intro h_step_49430 G G' hL h_step_47652 h_step_32314 h_step_42658 h_step_5210 s n X hs
  obtain ⟨-, hP⟩ := h_step_49430 n X
  obtain ⟨d, y, T, hinj, h0, h1, htop, hyT, aux_sym_9871⟩ := hP s hs
  let C : AuxNs2938.AuxNs6477 d :=
    { K := X.K, n := n, y := y, T := T, D := X.D, injective := hinj, zero := h0, one := h1,
      top := htop, basis := hyT ▸ X.basis, dual := hyT ▸ X.dual }
  have hG : G (2 * s + 2) ≤ G' s := AuxNs5592.aux_lem_1077 hL s
  have h_step_16711 : C.AuxStruct302 (2 * s + 2) C.y := ⟨aux_sym_9871.1, fun i => by
    show aux_sym_9536 _ (y ∘ T) _
    rw [hyT]; exact aux_sym_9871.2 i⟩
  have hτ : C.τ = X.τ := hyT
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨H, hH, hB, hO⟩ := h_step_47652 (2 * s + 2) d C h_step_16711
    rw [hτ] at hO
    exact ⟨H, hH, (aux_lem_31905 _ Unit _ _ H H).1 hG hB,
      fun O hc aux_sym_6589 x hx j => (hO O hc aux_sym_6589).2 x hx j⟩
  · obtain ⟨N, e, he, aux_sym_2720⟩ := h_step_32314 (2 * s + 2) d C h_step_16711
    rw [hτ] at aux_sym_2720
    refine ⟨N, e, ⟨he.1.trans hG, fun i => ?_⟩, fun x hx hinf => aux_sym_2720 x hx fun l O hO => ?_⟩
    · have h := AuxNs5592.aux_sym_10705 hG (he.2 i)
      rw [hτ] at h
      exact h
    · have hinv : (X.τ l)⁻¹ ∈ O := by
        have h := (hO 0).1.2 l
        simpa using h
      rw [AuxNs5592.aux_eq_lem_13696]
      exact mul_mem (hinf l O hO) (pow_mem hinv _)
  · intro N w O hw
    have hw' : C.AuxStruct302 (2 * s + 2) w := ⟨hw.1.trans (by omega), fun i => by
      have h := AuxNs5592.aux_sym_10705 (by omega : s ≤ 2 * s + 2) (hw.2 i)
      rw [← hτ] at h
      exact h⟩
    refine ⟨fun hgen hc φ hφ => ?_, fun aux_sym_4595 hl => ?_⟩
    · rw [← hτ] at hgen
      obtain ⟨O', h_step_48525, h2', h_step_54981⟩ := h_step_42658 (2 * s + 2) d N C w φ O h_step_16711 hw' hgen hc hφ
      rw [hτ] at h_step_48525
      exact ⟨O', AuxNs5592.aux_lem_12558 hG h_step_48525, h2', h_step_54981⟩
    · have h_step_27032 := AuxNs5592.aux_lem_12558 (by omega : s ≤ 2 * s + 2) aux_sym_4595
      rw [← hτ] at h_step_27032
      obtain ⟨a, ha, hab, hc⟩ := h_step_5210 (2 * s + 2) d N C w O h_step_16711 hw' h_step_27032 hl
      exact ⟨a, ha, fun i => (hab i).trans (Nat.pow_le_pow_right (by norm_num) hG), hc⟩

end aux_sym_5167.aux_sym_7962.Cone
