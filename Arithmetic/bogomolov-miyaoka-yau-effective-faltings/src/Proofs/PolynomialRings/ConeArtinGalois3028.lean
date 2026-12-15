import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.ConeCoreArithmeticNs2252

noncomputable section

namespace Arithmetic2.MilnorWood.Cone

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966

namespace PolynomialRingsNs1870

theorem artin_galois_prop_lem_3028 {g g' : ℕ} (h : g ≤ g') {ι L : Type} [CommRing L] {y : ι → L} {x : L}
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (combinatorics_graph_eq_lem_6106 _ Unit g g' H H).1 h hb, he⟩

theorem matrix_linear_prop_lem_900 {L : Type} [Field L] [CharZero L] {n s s' : ℕ} {τ : Fin n → L}
    {O : ValuationSubring L} (h : s ≤ s') (hs : ArtinGaloisNs30 s τ O) : ArtinGaloisNs30 s' τ O := by
  obtain ⟨z, hz, log_height_finrank_log_le_lem_8, hp⟩ := hs
  exact ⟨z, hz, fun i => artin_galois_prop_lem_3028 h (log_height_finrank_log_le_lem_8 i), hp⟩

theorem polynomial_rings_eq_lem_6150 {L : Type} [Field L] (x a : L) (s : ℕ) :
    x / a ^ (2 * s + 2) = x / a ^ s * a⁻¹ ^ (s + 2) := by
  simp only [div_eq_mul_inv, inv_pow]
  rw [mul_assoc, ← mul_inv, ← pow_add]
  congr 3
  ring

theorem polynomial_rings_le_lem_68 {G G' : ℕ → ℕ} (hL : Lift G G') (s : ℕ) : G (2 * s + 2) ≤ G' s := by
  have h1 : s + 1 ≤ G^[1] s := hL.1.artin_galois_le_lem_3310 1 s
  have h2 : (s + 1) + (s + 1) ≤ G^[1 + 1] s := hL.1.log_le_lem_14 h1 h1
  have h3 : 2 * s + 2 ≤ G^[1 + 1] s := by
    have : 2 * s + 2 = (s + 1) + (s + 1) := by ring
    rw [this]; exact h2
  exact hL.le (hL.1.abelian_heights_le_lem_2 h3) (by norm_num)

end PolynomialRingsNs1870

theorem PolynomialRingsNs1870 : IsPolynomialRingsEqPred336 := by
  intro h_step_hyp_55808 G G' hL h_step_hyp_53834 h_step_hyp_36616 h_step_hyp_48220 h_step_hyp_5954 s n X hs
  obtain ⟨-, hP⟩ := h_step_hyp_55808 n X
  obtain ⟨d, y, T, hinj, h0, h1, htop, hyT, sumDef_588⟩ := hP s hs
  let C : PolynomialRingsNs966.ConvexMeasureNs2086 d :=
    { K := X.K, n := n, y := y, T := T, D := X.D, injective := hinj, zero := h0, one := h1,
      top := htop, basis := hyT ▸ X.basis, dual := hyT ▸ X.dual }
  have hG : G (2 * s + 2) ≤ G' s := PolynomialRingsNs1870.polynomial_rings_le_lem_68 hL s
  have h_lt_hyp_644 : C.ConvexMeasureNs1988 (2 * s + 2) C.y := ⟨sumDef_588.1, fun i => by
    show AlgOfSize _ (y ∘ T) _
    rw [hyT]; exact sumDef_588.2 i⟩
  have hτ : C.τ = X.τ := hyT
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨H, hH, hB, hO⟩ := h_step_hyp_53834 (2 * s + 2) d C h_lt_hyp_644
    rw [hτ] at hO
    exact ⟨H, hH, (combinatorics_graph_eq_lem_6106 _ Unit _ _ H H).1 hG hB,
      fun O hc core_arithmetic_eq_lem_15176 x hx j => (hO O hc core_arithmetic_eq_lem_15176).2 x hx j⟩
  · obtain ⟨N, e, he, mvpoly_poly_submodule_exists_lem_6⟩ := h_step_hyp_36616 (2 * s + 2) d C h_lt_hyp_644
    rw [hτ] at mvpoly_poly_submodule_exists_lem_6
    refine ⟨N, e, ⟨he.1.trans hG, fun i => ?_⟩, fun x hx hinf => mvpoly_poly_submodule_exists_lem_6 x hx fun l O hO => ?_⟩
    · have h := PolynomialRingsNs1870.artin_galois_prop_lem_3028 hG (he.2 i)
      rw [hτ] at h
      exact h
    · have hinv : (X.τ l)⁻¹ ∈ O := by
        have h := (hO 0).1.2 l
        simpa using h
      rw [PolynomialRingsNs1870.polynomial_rings_eq_lem_6150]
      exact mul_mem (hinf l O hO) (pow_mem hinv _)
  · intro N w O hw
    have hw' : C.ConvexMeasureNs1988 (2 * s + 2) w := ⟨hw.1.trans (by omega), fun i => by
      have h := PolynomialRingsNs1870.artin_galois_prop_lem_3028 (by omega : s ≤ 2 * s + 2) (hw.2 i)
      rw [← hτ] at h
      exact h⟩
    refine ⟨fun hgen hc φ hφ => ?_, fun polynomial_rings_eq_of_mvpoly_poly_lem_560 hl => ?_⟩
    · rw [← hτ] at hgen
      obtain ⟨O', h_eq_hyp_8490, h2', h_eq_hyp_9622⟩ := h_step_hyp_48220 (2 * s + 2) d N C w φ O h_lt_hyp_644 hw' hgen hc hφ
      rw [hτ] at h_eq_hyp_8490
      exact ⟨O', PolynomialRingsNs1870.matrix_linear_prop_lem_900 hG h_eq_hyp_8490, h2', h_eq_hyp_9622⟩
    · have h_step_hyp_30618 := PolynomialRingsNs1870.matrix_linear_prop_lem_900 (by omega : s ≤ 2 * s + 2) polynomial_rings_eq_of_mvpoly_poly_lem_560
      rw [← hτ] at h_step_hyp_30618
      obtain ⟨a, ha, hab, hc⟩ := h_step_hyp_5954 (2 * s + 2) d N C w O h_lt_hyp_644 hw' h_step_hyp_30618 hl
      exact ⟨a, ha, fun i => (hab i).trans (Nat.pow_le_pow_right (by norm_num) hG), hc⟩

end Arithmetic2.MilnorWood.Cone
