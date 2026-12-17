import Proofs.NumberField.NumberFieldMvpolyPolyEq40
import Proofs.MvPolynomial.MvpolyPolyMatrixIff
import Proofs.Polynomial.PolyMatrixRingHom2

noncomputable section
namespace aux_sym_5167.AuxNs4750
open NumberField Polynomial aux_sym_8613

namespace AuxNs1095

theorem mvpoly_poly_eq_of_coeff_lem_3 {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} {G H : R[X][X]} (hG : AuxNs38 a N G)
    (hH : H.natDegree ≤ N) (hc : ∀ i, (H.coeff i).natDegree ≤ a * (N - i)) :
    aux_sym_2804 G H = MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (D.mvpolyNormDef_2 (aux_sym_8613.aux_sym_5556 a N G) (aux_sym_8613.aux_sym_5556 a N H)) := by
  have h := D.norm_of_poly_ring_hom_lem_2 (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom (of_poly_lem_97 hG).monic
    (aux_sym_8613.aux_sym_5556 a N H)
  have h_step_37178 : (aux_sym_8613.aux_sym_5556 a N G).map (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom = G :=
    eq_of_poly_coeff_lem_17 hG.deg.le hG.wt
  have aux_sym_2954 : (aux_sym_8613.aux_sym_5556 a N H).map (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom = H := eq_of_poly_coeff_lem_17 hH hc
  rw [h_step_37178, aux_sym_2954] at h
  exact h.symm

theorem of_number_field_lem_10 {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (𝓞 F)[X][X]} (hG : AuxNs38 a N G)
    (H : (𝓞 F)[X][X]) : (D.mvpolyNormDef_2 (aux_sym_8613.aux_sym_5556 a N G) (aux_sym_8613.aux_sym_5556 a N H)).IsHomogeneous (a * N ^ 2) := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have aux_sym_5060 := D.norm_of_poly_ring_hom_lem_2 (MvPolynomial.map (algebraMap (𝓞 F) F)) (of_poly_lem_97 hG).monic (aux_sym_8613.aux_sym_5556 a N H)
  rw [aux_eq_lem_12127, aux_eq_lem_12127] at aux_sym_5060
  have h_step_52251 := of_poly_lem_97 (hG.map (algebraMap (𝓞 F) F))
  have hres := D.of_coeff_lem_3 (w := a * N) (⟨h_step_52251.monic, h_step_52251.deg, h_step_52251.hom⟩ : D.AuxNs781 a N _)
    (H := aux_sym_8613.aux_sym_5556 a N (H.map (mapRingHom (algebraMap (𝓞 F) F))))
    (fun i => by rw [← mul_tsub]; exact coeff_of_poly_lem_6 a N _ i)
    (fun i hi => by
      rw [coeff_lem_23]
      split_ifs with aux_sym_11024
      · exact absurd (Nat.mul_le_mul_left a aux_sym_11024) (Nat.not_le.mpr hi)
      · rfl)
  rw [show a * N ^ 2 = N * (a * N) by ring]
  intro m hm
  apply hres
  have h2 : (MvPolynomial.map (algebraMap (𝓞 F) F) (D.mvpolyNormDef_2 (aux_sym_8613.aux_sym_5556 a N G) (aux_sym_8613.aux_sym_5556 a N H))).coeff m ≠ 0 := by
    rw [MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ hinj).mpr hm
  rw [D.mvpolyNormDef_2, aux_sym_5060] at h2
  exact h2

def auxDef_3087 (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)

theorem aux_le_lem_7239 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    (auxDef_3087 a N d : ℝ) ≤ aux_sym_363 a N 1 ^ 4 := by
  have hw : 1 ≤ a * N ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have h_step_12667 : N ≤ a * N ^ 2 := hNN.trans (Nat.le_mul_of_pos_left _ (by omega))
  have haN : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left a hNN
  have h : auxDef_3087 a N d ≤ (30 * a * N ^ 2 * 1) ^ 4 := by
    calc auxDef_3087 a N d = 2 * (N + 1) ^ 2 * (a * N + N + 1) := rfl
      _ ≤ 2 * (2 * (a * N ^ 2)) ^ 2 * (3 * (a * N ^ 2)) := by
          gcongr <;> linarith
      _ = 24 * (a * N ^ 2) ^ 3 := by ring
      _ ≤ 30 ^ 4 * (a * N ^ 2) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hw (by norm_num))
      _ = (30 * a * N ^ 2 * 1) ^ 4 := by ring
  unfold aux_sym_363
  exact_mod_cast h

end AuxNs1095

open AuxNs1095 in
theorem aux_lem_25149 (hres : D.numberFieldMvpolyPolyDef_12 auxDef_3087) : AuxNs1095 := by
  intro a N F _ _ aux_sym_5294 H Λ ha hN h_step_28050 hH hc h_step_27561 h_step_38876
  have hΛ : 0 ≤ Λ := h_step_27561.aux_sym_189
  have hP := of_number_field_lem_10 h_step_28050 H
  have hcoeff : ∀ j, (aux_sym_2804 aux_sym_5294 H).coeff j = (D.mvpolyNormDef_2 (aux_sym_8613.aux_sym_5556 a N aux_sym_5294) (aux_sym_8613.aux_sym_5556 a N H)).coeff
      (Finsupp.single 0 (a * N ^ 2 - j) + Finsupp.single 1 j) := fun j => by
    rw [mvpoly_poly_eq_of_coeff_lem_3 h_step_28050 hH hc]
    exact mvpoly_poly_lem_55 hP j
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun j => ?_⟩
  · rw [hcoeff]
    by_contra aux_sym_8036
    have hw := hP aux_sym_8036
    rw [aux_sym_5167.D.finsupp_eq_lem_121] at hw
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hw
    generalize a * N ^ 2 = t at hw hj
    simp at hw
    omega
  · rw [hcoeff]
    have hs := hres a N (Module.finrank ℚ F) F rfl (aux_sym_8613.aux_sym_5556 a N aux_sym_5294) (aux_sym_8613.aux_sym_5556 a N H) Λ hΛ
      (of_poly_lem_97 h_step_28050) (poly_le_lem_104 a N H)
      (fun i => (coeff_of_poly_lem_6 a N H i).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N i)))
      (h_step_27561.aux_sym_5556 a N) (h_step_38876.aux_sym_5556 a N) (Finsupp.single 0 (a * N ^ 2 - j) + Finsupp.single 1 j)
    exact le_trans (b := (auxDef_3087 a N (Module.finrank ℚ F) : ℝ) * (1 + Λ)) hs
      (mul_le_mul_of_nonneg_right (aux_le_lem_7239 ha hN) (by linarith))

end aux_sym_5167.AuxNs4750
