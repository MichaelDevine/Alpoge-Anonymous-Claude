import Proofs.NumberField.NumberFieldMvpolyPolyEq40
import Proofs.NumberField.NumberFieldMvpolyPoly12
import Proofs.Polynomial.PolyMatrixFinrankEq2
import Proofs.NumberField.NumberFieldMvpolyPolyLe12
import Proofs.NumberField.NumberFieldPolyMatrixNeZero6
import Proofs.Polynomial.PolyFinrankLinIndepEq
import Proofs.Polynomial.PolyRingHomCoeff

noncomputable section
namespace aux_sym_5167.AuxNs4750
open NumberField Polynomial aux_sym_8613
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs4666

theorem of_poly_lem_252 {K : Type} [CommRing K] {a N : ℕ} {G : K[X][X]} (hG : AuxNs38 a N G) : D.AuxNs5388 N (a * N) G :=
  ⟨hG.deg.le, fun i => (hG.wt i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

theorem of_poly_lem_11 {K : Type} [Field K] {a N : ℕ} {G : K[X][X]} (hG : AuxNs38 a N G) : D.aux_sym_7418 a ((a * N : ℕ) : ℤ) G := by
  intro i hi
  have aux_sym_11024 : i ≤ N := by
    by_contra h
    exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
  have h1 := hG.wt i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel aux_sym_11024]
  have h3 : (G.coeff i).natDegree + a * i ≤ a * N := by omega
  exact_mod_cast h3

theorem aux_le_lem_2598 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    D.auxDef_6623 a N d ≤ (30 * a * N ^ 2 * d) ^ 10 := by
  have hw : 1 ≤ a * N ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have h_step_12667 : N ≤ a * N ^ 2 := hNN.trans (Nat.le_mul_of_pos_left _ (by omega))
  have haN : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left a hNN
  have h_step_44083 : N ^ 2 ≤ a * N ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have h_step_32749 : 1 ≤ a * N := Nat.mul_pos (by omega) (by omega)
  have e1 : N - 1 + 1 = N := by omega
  have hS : D.auxDef_5863 a N ≤ 65536 * (a * N ^ 2) ^ 5 := by
    calc D.auxDef_5863 a N = 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 := rfl
      _ ≤ 64 * (2 * N) ^ 6 * (2 * (a * N)) ^ 4 := by gcongr <;> omega
      _ = 65536 * ((a * N ^ 2) ^ 4 * N ^ 2) := by ring
      _ ≤ 65536 * ((a * N ^ 2) ^ 4 * (a * N ^ 2)) := by gcongr
      _ = 65536 * (a * N ^ 2) ^ 5 := by ring
  have hR : D.auxDef_8193 a N ≤ 11 * (a * N ^ 2) := by
    unfold D.auxDef_8193; rw [e1]; nlinarith
  have h_step_2653 : D.auxDef_12128 a N ≤ 4 * (a * N ^ 2) := by
    unfold D.auxDef_12128; rw [e1]; nlinarith
  have hA : (3 * N + 1) * (3 * a * N + 1) ≤ 16 * (a * N ^ 2) := by nlinarith
  have hB : (2 * N + 1) * (2 * a * N + 1) ≤ 9 * (a * N ^ 2) := by nlinarith
  have h_step_18489 : a * N ^ 2 ≤ (a * N ^ 2) ^ 5 := Nat.le_self_pow (by norm_num) _
  have h_step_15631 : 1 ≤ (a * N ^ 2) ^ 5 := Nat.one_le_pow _ _ hw
  calc D.auxDef_6623 a N d
      = d * ((3 * N + 1) * (3 * a * N + 1) + D.auxDef_8193 a N) *
          (D.auxDef_5863 a N + (3 * N + 1) * (3 * a * N + 1) + D.auxDef_8193 a N + 3) +
        d * ((2 * N + 1) * (2 * a * N + 1) + D.auxDef_12128 a N) *
          (D.auxDef_5863 a N + (2 * N + 1) * (2 * a * N + 1) + D.auxDef_12128 a N + 3) := rfl
    _ ≤ d * (27 * (a * N ^ 2)) * (65566 * (a * N ^ 2) ^ 5) +
        d * (13 * (a * N ^ 2)) * (65552 * (a * N ^ 2) ^ 5) :=
      add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega))
        (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega))
    _ = 2622458 * (d * (a * N ^ 2) ^ 6) := by ring
    _ ≤ 30 ^ 10 * (d ^ 10 * (a * N ^ 2) ^ 10) :=
      Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) d) (Nat.pow_le_pow_right hw (by norm_num)))
    _ = (30 * a * N ^ 2 * d) ^ 10 := by ring

end AuxNs4666

open AuxNs4666 in
theorem aux_lem_10422 : AuxNs4666 := by
  have h0 := D.aux_lem_7076
  have hp := D.aux_lem_4950
  intro a N d F _ _ aux_sym_5294 Λ hd ha hN h_step_28050 hB hirr
  have hΛ : 0 ≤ Λ := hB.aux_sym_189
  have hN1 : 1 ≤ N := by omega
  have hC : 1 ≤ D.auxDef_5863 a N := Nat.succ_le_of_lt (by unfold D.auxDef_5863; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (D.auxDef_5863 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ D.auxDef_5863 a N); linarith
  have h_step_5920 : D.mvpolyPolyAevalDef_18 (aux_sym_8613.aux_sym_5556 a N aux_sym_5294) = aux_sym_5294 := eq_of_poly_coeff_lem_17 h_step_28050.deg.le h_step_28050.wt
  obtain ⟨h_step_35411, h_step_11313⟩ := D.aux_lem_29557 a N F (aux_sym_8613.aux_sym_5556 a N aux_sym_5294) Λ hΛ (of_poly_lem_97 h_step_28050) (hB.aux_sym_5556 a N)
  rw [h_step_5920] at h_step_35411 h_step_11313
  obtain ⟨h_step_7086, h_step_38496, h_step_30111, h_step_35224⟩ := D.aux_lem_29023 d F hd _ _ (D.polyMatrixDef_4 a N aux_sym_5294) _ hl h_step_35411
  obtain ⟨aux_sym_3964, h_step_19859, h_step_29158, h_step_47523⟩ := D.aux_lem_29023 d F hd _ _ (D.polyMatrixDef_6 a N aux_sym_5294) _ hl h_step_11313
  have h_step_52251 := h_step_28050.map (algebraMap (𝓞 F) F)
  obtain ⟨h_step_20747, h_step_36002⟩ := h0 D.aux_lem_23543 F N (up aux_sym_5294) h_step_52251.monic h_step_52251.deg hN1 hirr
  obtain ⟨h_step_14269, -, h_step_18412, -⟩ := D.aux_lem_19160 a N (𝓞 F) aux_sym_5294 F (algebraMap (𝓞 F) F) hN1 (of_poly_lem_252 h_step_52251)
  have aux_sym_4806 := h_step_14269 fun u w hu _ hR => h_step_20747 u w hu.1 hR
  have h_step_17654 := h_step_18412 fun x y _ hy hxy => h_step_36002 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨h_step_7086 * aux_sym_3964, mul_ne_zero h_step_38496 h_step_19859, ?_, ?_⟩
  · calc aux_sym_17 (h_step_7086 * aux_sym_3964) ≤ aux_sym_17 h_step_7086 + aux_sym_17 aux_sym_3964 := aux_sym_349.aux_le_lem_3195 _ _
      _ ≤ _ := add_le_add (h_step_30111.trans (D.log_le_lem_626 _ _ _ _ Λ hΛ hC))
          (h_step_29158.trans (D.log_le_lem_626 _ _ _ _ Λ hΛ hC))
      _ = (D.auxDef_6623 a N d : ℝ) * (1 + Λ) := by unfold D.auxDef_6623; push_cast; ring
      _ ≤ aux_sym_363 a N d ^ 10 * (1 + Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          unfold aux_sym_363
          exact_mod_cast aux_le_lem_2598 ha hN
  · intro p _ φ h_step_43532 h_step_16365
    have h_step_8498 : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : aux_sym_7932 p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (aux_sym_7932 p) p E).mp h)
    have rR := h_step_35224 (aux_sym_7932 p) φ (h_step_8498 h_step_7086 fun h => h_step_43532 (dvd_mul_of_dvd_left h aux_sym_3964))
    have aux_sym_9080 := h_step_47523 (aux_sym_7932 p) φ (h_step_8498 aux_sym_3964 fun h => h_step_43532 (dvd_mul_of_dvd_right h h_step_7086))
    have h_step_15045 := h_step_28050.map φ
    obtain ⟨-, h_step_21327, -, h_step_16106⟩ := D.aux_lem_19160 a N (𝓞 F) aux_sym_5294 (aux_sym_7932 p) φ hN1 (of_poly_lem_252 h_step_15045)
    by_contra hni
    rw [h_step_15045.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, aux_sym_706, hg0⟩ := hni fun h1 => by
      have := h_step_15045.deg; rw [h1, natDegree_one] at this; omega
    obtain ⟨h_step_12876, h_step_49023⟩ := hp D.aux_lem_7209 (aux_sym_7932 p) p a N _ f g hfg.symm hf hg (by omega) (by omega)
      h_step_15045.deg h_step_16365 (of_poly_lem_11 h_step_15045)
    rcases h_step_49023 with ⟨u, w, hu, hw', hR, aux_sym_8036⟩ | ⟨x, y, hx, hy, hxy, aux_sym_8036⟩
    · have := h_step_21327 h_step_12876 u w hu hw' hR aux_sym_8036; omega
    · have := h_step_16106 x y hx hy hxy aux_sym_8036; omega

end aux_sym_5167.AuxNs4750
