module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.MvPolynomial.MvpolyPolyIdeal8

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open Polynomial
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

section Division
variable {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} {e : ℕ}

private theorem mvpoly_coeff_le_lem_22 (hW : ∀ j, (W.coeff j).totalDegree ≤ e)
    (a : MvPolynomial σ ℤ) (k j : ℕ) :
    ((C a * X ^ k * W).coeff j).totalDegree ≤ a.totalDegree + e := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs
  · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left (hW _) _)
  · simp

private theorem mvpoly_poly_lem_23 (hW : W.Monic)
    (he : ∀ j, (W.coeff j).totalDegree ≤ e) (m : ℕ) :
    ∀ (d : ℕ) (p : Polynomial (MvPolynomial σ ℤ)), p.natDegree ≤ m →
      (∀ j, (p.coeff j).totalDegree ≤ d) → ∀ j, ((p %ₘ W).coeff j).totalDegree ≤ d + m * e := by
  induction m with
  | zero =>
    intro d p hp hd j
    by_cases hlt : p.natDegree < W.natDegree
    · rw [(modByMonic_eq_self_iff hW).2 (degree_lt_degree hlt)]
      simpa using hd j
    · rw [hW.natDegree_eq_zero.1 (by omega), modByMonic_one]
      simp
  | succ m ih =>
    intro d p hp hd j
    by_cases hlt : p.natDegree < W.natDegree
    · rw [(modByMonic_eq_self_iff hW).2 (degree_lt_degree hlt)]
      exact (hd j).trans (Nat.le_add_right _ _)
    by_cases hp0 : p = 0
    · simp [hp0]
    set q := C p.leadingCoeff * X ^ (p.natDegree - W.natDegree) * W with hq
    have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0
    have aux_sym_8921 : p.degree = q.degree := by
      rw [hq, hW.degree_mul, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hp0,
        degree_eq_natDegree hW.ne_zero]
      norm_cast
      omega
    have h_step_33910 : p.leadingCoeff = q.leadingCoeff := by
      rw [hq, leadingCoeff_mul_monic hW, leadingCoeff_C_mul_X_pow]
    have aux_sym_8976 : (p - q).degree < p.degree := degree_sub_lt_left aux_sym_8921 hp0 h_step_33910
    have aux_sym_1276 : (p - q).natDegree ≤ m := by
      by_cases h0 : p - q = 0
      · simp [h0]
      have := natDegree_lt_natDegree h0 aux_sym_8976
      omega
    have h_step_1963 : p %ₘ W = (p - q) %ₘ W := by
      rw [sub_modByMonic, (modByMonic_eq_zero_iff_dvd hW).2 (dvd_mul_left _ _), sub_zero]
    have hcoeff : ∀ i, ((p - q).coeff i).totalDegree ≤ d + e := by
      intro i
      rw [coeff_sub]
      refine (MvPolynomial.totalDegree_sub _ _).trans
        (max_le ((hd i).trans (Nat.le_add_right _ _)) ?_)
      exact (mvpoly_coeff_le_lem_22 he _ _ _).trans
        (Nat.add_le_add_right (hd p.natDegree) _)
    rw [h_step_1963]
    have := ih (d + e) (p - q) aux_sym_1276 hcoeff j
    nlinarith
end Division

section Size
open aux_sym_5167.V.aux_sym_286.AuxNs3636

private theorem aux_le_lem_4368 (g : ℕ) :
    g * g + 2 * g + 1 + g * ((g + 1) * ((g + 1) * (g + 2 * g * g))) ≤ (g + 2) ^ (g + 2) := by
  rcases lt_or_ge g 4 with hg | hg
  · interval_cases g <;> norm_num
  have h1 : g * g + 2 * g + 1 + g * ((g + 1) * ((g + 1) * (g + 2 * g * g))) =
      (g + 1) ^ 2 * (1 + g ^ 2 + 2 * g ^ 3) := by ring
  have h2 : (g + 2) ^ 4 =
      1 + g ^ 2 + 2 * g ^ 3 + (g ^ 4 + 6 * g ^ 3 + 23 * g ^ 2 + 32 * g + 15) := by
    ring
  calc _ = (g + 1) ^ 2 * (1 + g ^ 2 + 2 * g ^ 3) := h1
    _ ≤ (g + 2) ^ 2 * (g + 2) ^ 4 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (h2 ▸ Nat.le_add_right _ _)
    _ = (g + 2) ^ 6 := by rw [← pow_add]
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem poly_le_lem_127 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B]
    {s g : ℕ} {𝓜 : AuxNs400 γ s Φ B} (h : AuxNs4843 g 𝓜) :
    auxDef_79 𝓜 + 𝓜.W.natDegree ≤
      g * g + 2 * g + 1 + g * ((g + 1) * ((g + 1) * (g + 2 * g * g))) := by
  obtain ⟨hcard, hdl, hW, h_step_16731, hP⟩ := h
  have h_step_1963 : ∀ f (a b : Fin (𝓜.W.natDegree + 1)),
      ((aux_decl_320 𝓜 f a).coeff b).totalDegree ≤ g + 2 * g * g := by
    intro f a b
    have ha := a.2
    have aux_sym_8921 : (𝓜.el f * X ^ (a : ℕ)).natDegree ≤ 2 * g :=
      natDegree_mul_le.trans (by
        have := (h_step_16731 f).1
        have := natDegree_X_pow_le (R := MvPolynomial (γ ⊕ Fin s) ℤ) (a : ℕ)
        have := hW.1
        omega)
    have := mvpoly_poly_lem_23 𝓜.monic.1 (fun j => (hW.2 j).1) (2 * g) g _ aux_sym_8921
      (fun j => by rw [coeff_mul_X_pow']; split_ifs <;> simp [((h_step_16731 f).2 _).1]) b
    rw [aux_decl_320]
    linarith
  have hB : ∑ β, (𝓜.P β).totalDegree ≤ Fintype.card B * g := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun β _ => (hP β).1).trans_eq ?_
    rw [Finset.card_univ, smul_eq_mul]
  have hΦ : (∑ f, ∑ a : Fin (𝓜.W.natDegree + 1), ∑ b : Fin (𝓜.W.natDegree + 1),
      ((aux_decl_320 𝓜 f a).coeff b).totalDegree) ≤
      Fintype.card Φ * ((𝓜.W.natDegree + 1) * ((𝓜.W.natDegree + 1) * (g + 2 * g * g))) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun f _ => ?_).trans_eq
      (by rw [Finset.card_univ, smul_eq_mul])
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    exact (Finset.sum_le_card_nsmul _ _ _ fun b _ => h_step_1963 f a b).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  have hρ : 𝓜.W.natDegree ≤ g := hW.1
  have h_step_27119 : Fintype.card Φ * ((𝓜.W.natDegree + 1) * ((𝓜.W.natDegree + 1) * (g + 2 * g * g))) ≤
      g * ((g + 1) * ((g + 1) * (g + 2 * g * g))) := by
    gcongr
    omega
  have hBg : Fintype.card B * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
  rw [auxDef_79]
  linarith [hdl.1]

end Size

theorem aux_lem_33478 : AuxNs1894 := by
  intro G G' hGG' γ Φ B _ _ _ s 𝓜 g h_step_55611
  refine ⟨aux_sym_5167.V.aux_sym_286.AuxNs3636.auxDef_79 𝓜, 𝓜.W.natDegree, ?_, fun I h_step_36310 Λ _ c hc => ?_⟩
  · have aux_sym_8526 : id ≤ G := fun b => (Nat.le_add_right b 2).trans
      ((Nat.le_self_pow (by omega) _).trans (hGG'.1.2 b))
    calc _ ≤ _ := poly_le_lem_127 h_step_55611
      _ ≤ (g + 2) ^ (g + 2) := aux_le_lem_4368 g
      _ ≤ G g := hGG'.1.2 g
      _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le aux_sym_8526 98 (G g)
      _ ≤ G' g := (Function.iterate_succ_apply G 98 g).symm.le.trans (hGG'.2 g)
  · exact ⟨_, inferInstance, inferInstance, aux_sym_5167.V.aux_sym_286.AuxNs3636.mvpolyPolyDef_19 c 𝓜 h_step_36310 hc,
      aux_sym_5167.V.aux_sym_286.AuxNs3636.aux_lem_85 c 𝓜 h_step_36310 hc⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs207
