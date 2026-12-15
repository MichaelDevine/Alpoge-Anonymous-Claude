module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.PolynomialRings.CoreArithmeticNs174FintypeMvpolyPoly998

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open Polynomial
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

section Division
variable {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} {e : ℕ}

private theorem coeff_tot_deg_le_of_mvpoly_poly_lem_16 (hW : ∀ j, (W.coeff j).totalDegree ≤ e)
    (a : MvPolynomial σ ℤ) (k j : ℕ) :
    ((C a * X ^ k * W).coeff j).totalDegree ≤ a.totalDegree + e := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs
  · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left (hW _) _)
  · simp

private theorem mvpoly_poly_le_of_tot_deg_lem (hW : W.Monic)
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
    have IsPolyCoeffNatDegLePred6 : p.degree = q.degree := by
      rw [hq, hW.degree_mul, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hp0,
        degree_eq_natDegree hW.ne_zero]
      norm_cast
      omega
    have h_step_hyp_38404 : p.leadingCoeff = q.leadingCoeff := by
      rw [hq, leadingCoeff_mul_monic hW, leadingCoeff_C_mul_X_pow]
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : (p - q).degree < p.degree := degree_sub_lt_left IsPolyCoeffNatDegLePred6 hp0 h_step_hyp_38404
    have log_height_abs_le_lem : (p - q).natDegree ≤ m := by
      by_cases h0 : p - q = 0
      · simp [h0]
      have := natDegree_lt_natDegree h0 polynomial_rings_le_of_mvpoly_poly_lem_152
      omega
    have h_eq_hyp_310 : p %ₘ W = (p - q) %ₘ W := by
      rw [sub_modByMonic, (modByMonic_eq_zero_iff_dvd hW).2 (dvd_mul_left _ _), sub_zero]
    have hcoeff : ∀ i, ((p - q).coeff i).totalDegree ≤ d + e := by
      intro i
      rw [coeff_sub]
      refine (MvPolynomial.totalDegree_sub _ _).trans
        (max_le ((hd i).trans (Nat.le_add_right _ _)) ?_)
      exact (coeff_tot_deg_le_of_mvpoly_poly_lem_16 he _ _ _).trans
        (Nat.add_le_add_right (hd p.natDegree) _)
    rw [h_eq_hyp_310]
    have := ih (d + e) (p - q) log_height_abs_le_lem hcoeff j
    nlinarith
end Division

section Size
open Arithmetic2.V.CoreArithmeticNs174.PolynomialRingsFintypeNs

private theorem polynomial_rings_le_lem_810 (g : ℕ) :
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

private theorem nat_deg_le_lem_198 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B]
    {s g : ℕ} {𝓜 : ArtinGaloisNs80 γ s Φ B} (h : PolynomialRingsNs1628 g 𝓜) :
    IsCoeffNatDegTotDegLePred 𝓜 + 𝓜.W.natDegree ≤
      g * g + 2 * g + 1 + g * ((g + 1) * ((g + 1) * (g + 2 * g * g))) := by
  obtain ⟨hcard, hdl, hW, h_le_hyp_4608, hP⟩ := h
  have h_eq_hyp_310 : ∀ f (a b : Fin (𝓜.W.natDegree + 1)),
      ((norm_exists_of_submodule_lem 𝓜 f a).coeff b).totalDegree ≤ g + 2 * g * g := by
    intro f a b
    have ha := a.2
    have IsPolyCoeffNatDegLePred6 : (𝓜.el f * X ^ (a : ℕ)).natDegree ≤ 2 * g :=
      natDegree_mul_le.trans (by
        have := (h_le_hyp_4608 f).1
        have := natDegree_X_pow_le (R := MvPolynomial (γ ⊕ Fin s) ℤ) (a : ℕ)
        have := hW.1
        omega)
    have := mvpoly_poly_le_of_tot_deg_lem 𝓜.monic.1 (fun j => (hW.2 j).1) (2 * g) g _ IsPolyCoeffNatDegLePred6
      (fun j => by rw [coeff_mul_X_pow']; split_ifs <;> simp [((h_le_hyp_4608 f).2 _).1]) b
    rw [norm_exists_of_submodule_lem]
    linarith
  have hB : ∑ β, (𝓜.P β).totalDegree ≤ Fintype.card B * g := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun β _ => (hP β).1).trans_eq ?_
    rw [Finset.card_univ, smul_eq_mul]
  have hΦ : (∑ f, ∑ a : Fin (𝓜.W.natDegree + 1), ∑ b : Fin (𝓜.W.natDegree + 1),
      ((norm_exists_of_submodule_lem 𝓜 f a).coeff b).totalDegree) ≤
      Fintype.card Φ * ((𝓜.W.natDegree + 1) * ((𝓜.W.natDegree + 1) * (g + 2 * g * g))) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun f _ => ?_).trans_eq
      (by rw [Finset.card_univ, smul_eq_mul])
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    exact (Finset.sum_le_card_nsmul _ _ _ fun b _ => h_eq_hyp_310 f a b).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  have hρ : 𝓜.W.natDegree ≤ g := hW.1
  have h_step_hyp_30718 : Fintype.card Φ * ((𝓜.W.natDegree + 1) * ((𝓜.W.natDegree + 1) * (g + 2 * g * g))) ≤
      g * ((g + 1) * ((g + 1) * (g + 2 * g * g))) := by
    gcongr
    omega
  have hBg : Fintype.card B * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
  rw [IsCoeffNatDegTotDegLePred]
  linarith [hdl.1]

end Size

theorem nat_deg_le_lem_298 : PolynomialRingsFrameNs := by
  intro G G' hGG' γ Φ B _ _ _ s 𝓜 g h_step_hyp_62824
  refine ⟨Arithmetic2.V.CoreArithmeticNs174.PolynomialRingsFintypeNs.IsCoeffNatDegTotDegLePred 𝓜, 𝓜.W.natDegree, ?_, fun I h_step_hyp_41126 Λ _ c hc => ?_⟩
  · have coreArithmeticDef_2274 : id ≤ G := fun b => (Nat.le_add_right b 2).trans
      ((Nat.le_self_pow (by omega) _).trans (hGG'.1.2 b))
    calc _ ≤ _ := nat_deg_le_lem_198 h_step_hyp_62824
      _ ≤ (g + 2) ^ (g + 2) := polynomial_rings_le_lem_810 g
      _ ≤ G g := hGG'.1.2 g
      _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 98 (G g)
      _ ≤ G' g := (Function.iterate_succ_apply G 98 g).symm.le.trans (hGG'.2 g)
  · exact ⟨_, inferInstance, inferInstance, Arithmetic2.V.CoreArithmeticNs174.PolynomialRingsFintypeNs.natDegDef_14 c 𝓜 h_step_hyp_41126 hc,
      Arithmetic2.V.CoreArithmeticNs174.PolynomialRingsFintypeNs.polynomial_rings_eq_lem_30 c 𝓜 h_step_hyp_41126 hc⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
