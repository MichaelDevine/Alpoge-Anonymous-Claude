import Proofs.WittSubspace.PolynomialRingsNs1542WittSubspaceEq

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs1542
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 height_2 MatrixMatrixStruct2)
open AbcStatement (ht)
open Fintype (card)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502 (witt_subspace_le_lem_236 polynomial_rings_le_lem_1680 abelian_heights_prop_of_mvpoly_poly_lem_98)

private theorem finrank_le_lem_40 (F : Type) [Field F] [NumberField F] : 0 ≤ Arithmetic2.AllDegreesForm.finrankLogDef_14 F := by
  unfold Arithmetic2.AllDegreesForm.finrankLogDef_14 Arithmetic2.AllDegreesForm.discrFinrankLogDef_4
  have hd : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hn : (1 : ℝ) ≤ (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  linarith [Real.log_nonneg hn, div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))]

private theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (u : F) : 0 ≤ ht u :=
  div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)

private theorem abelian_heights_prop_lem_492 {ι F : Type} [Field F] [NumberField F] {e e' : ℕ} {R R' : ℝ} {t : ι → F}
    (he : e ≤ e') (hR : R ≤ R') (h : IsMvpolyPolyExistsPred246 e R t) : IsMvpolyPolyExistsPred246 e' R' t := by
  obtain ⟨P, hP, hd, hc, hz⟩ := h
  exact ⟨P, hP, hd.trans he, fun α => (hc α).trans hR, hz⟩

private theorem mvpoly_poly_le_lem_62 {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤ height_2 c := by
  unfold Arithmetic2.RelativeForm.height_2
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => log_height_le_lem_88 (c k)]

theorem core_arithmetic_eq_lem_304 : CoreArithmeticNs2976 := by
  intro h_finite_hyp_38 hSE h_mem_hyp_1024 h_log_hyp_276 _ hT val_fld_6544 h_eq_hyp_5894 a G G' core_arithmetic_exists_lem_630 h_step_hyp_44906 h_eq_hyp_3202 h_step_hyp_20798 h_le_hyp_5670 F _ _ σ _ _ r 𝓛 c₀ g x V A ha hρ hsize h_le_hyp_8720
  choose ρ hρ using hρ
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have h_le_hyp_1782 : 1 ≤ height_2 c₀ := mvpoly_poly_le_lem_62 c₀
  have he₀ : 0 ≤ Arithmetic2.AllDegreesForm.finrankLogDef_14 F := finrank_le_lem_40 F
  have hgg : G g ≤ G' g := polynomial_rings_le_lem_1680 core_arithmetic_exists_lem_630 g
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have h_le_hyp_5318 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  rcases h_step_hyp_44906 F σ r 𝓛 c₀ g x V A ρ ha' hρ hsize h_le_hyp_8720 with hrel | ⟨γ, _, 𝒮, c, ϑ, h_step_hyp_45532, hc, zmodDef_48, hreg, h_step_hyp_46074,
    hq, h_step_hyp_50130, hlast⟩
  · refine Or.inr (Or.inl (abelian_heights_prop_lem_492 hgg ?_ hrel))
    exact (h_log_hyp_276 a G G' core_arithmetic_exists_lem_630 g (card σ) r 𝓛.s (height_2 c₀) _ 0 hs ha h_le_hyp_1782 he₀ le_rfl
      (mul_nonneg h_le_hyp_5318 (mul_nonneg h_le_hyp_5318 (by linarith)))).2.2
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  have h1 : G g ≤ G (G g) := by have := witt_subspace_le_lem_236 core_arithmetic_exists_lem_630.1 (G g); omega
  obtain ⟨ι, κ, _, _, Y, hι, h_le_hyp_1480, hY⟩ := h_step_hyp_20798 γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl
    (abelian_heights_prop_of_mvpoly_poly_lem_98 𝒮 ρ h1 h_step_hyp_45532)
  rcases hSE hT a G G' core_arithmetic_exists_lem_630 h_eq_hyp_3202 h_le_hyp_5670 F γ σ ι κ 𝓛.s r g 𝓛.e 𝒮 ρ c ϑ x Y ha' h_step_hyp_45532 zmodDef_48 hreg h_step_hyp_46074 hι h_le_hyp_1480
      (fun S _ _ c z q t₀ h_step_hyp_47282 hw => (hY S c).1 z q t₀ h_step_hyp_47282 hw) with h_step_hyp_41356 | h_exists_hyp_20
  · exact Or.inl h_step_hyp_41356
  obtain ⟨E, _, _, _, norm_le_lem_508, z, q, t₀, h_step_hyp_47282, hw, IsPolyCoeffNatDegLePred6, hcard, h_step_hyp_10274, hzy, h_step_hyp_36240⟩ :=
    h_mem_hyp_1024 val_fld_6544 F γ σ ι κ 𝓛.s r (G (G g)) (G (G (G g))) 𝒮 ρ c Y hι h_le_hyp_1480 (fun S _ _ c y hy => (hY S c).2 y hy) h_exists_hyp_20
  set S : ℝ := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => log_height_le_lem_88 (c j)
  have h_le_hyp_13786 : S ≤ G g * (G g * height_2 c₀) := by
    calc S ≤ ∑ _j : γ, (G g * height_2 c₀) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * height_2 c₀) := by simp
      _ ≤ G g * (G g * height_2 c₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_45532.1) (mul_nonneg h_le_hyp_5318 (by linarith))
  obtain ⟨h_step_hyp_47860, h_step_hyp_31322, h_card_le_hyp_218⟩ := h_log_hyp_276 a G G' core_arithmetic_exists_lem_630 g (card σ) r 𝓛.s (height_2 c₀) _ S hs ha h_le_hyp_1782 he₀ hS0 h_le_hyp_13786
  have artin_galois_eq_lem_10008 : 1 ≤ PolynomialRingsNs86.matrixLinearDef_702 (G (G (G g))) (G (G (G g))) := by
    unfold PolynomialRingsNs86.matrixLinearDef_702
    exact Nat.one_le_pow _ _ (by omega)
  have hh : (1 : ℝ) ≤ (PolynomialRingsNs86.matrixLinearDef_702 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) := by
    have : (1 : ℝ) ≤ (PolynomialRingsNs86.matrixLinearDef_702 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast artin_galois_eq_lem_10008)
    nlinarith
  obtain ⟨z', h_step_hyp_6006, h_ideal_hyp_130, h_step_hyp_6050⟩ := h_eq_hyp_5894 F γ σ E 𝓛.s r (G (G g)) (wittSubspaceDef_134 G g (card σ) r 𝓛.s) 𝒮 ρ c _ norm_le_lem_508
    z q t₀ h_step_hyp_47282 hw (IsPolyCoeffNatDegLePred6.trans (by unfold wittSubspaceDef_134; omega)) (hcard.trans (by unfold wittSubspaceDef_134; omega))
    (by unfold wittSubspaceDef_134; omega) hh h_step_hyp_10274 hzy h_step_hyp_36240
  have h_le_hyp_13046 : 0 ≤ wittSubspaceDef_118 G g (card σ) r 𝓛.s S (Arithmetic2.AllDegreesForm.finrankLogDef_14 F) := by
    unfold wittSubspaceDef_118
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (by linarith)) he₀)
  rcases hlast E z' t₀ h_step_hyp_47282 (wittSubspaceDef_118 G g (card σ) r 𝓛.s S (Arithmetic2.AllDegreesForm.finrankLogDef_14 F)) h_step_hyp_6006 hw.2.1
      h_ideal_hyp_130 with hrel | h_mem_hyp_2074
  · exact Or.inr (Or.inl (abelian_heights_prop_lem_492 hgg h_step_hyp_31322 hrel))
  refine Or.inr (Or.inr ?_)
  exact h_finite_hyp_38 a G G' core_arithmetic_exists_lem_630 F γ σ r g 𝓛 c₀ x V A ha h_le_hyp_8720 ρ hρ 𝒮 c t ϑ _ _ rfl h_step_hyp_45532 h_le_hyp_13046 h_step_hyp_47860
    (fun k => (hc k).trans h_card_le_hyp_218) hreg h_step_hyp_46074 hq h_step_hyp_50130 z' h_step_hyp_6006 h_mem_hyp_2074 (h_step_hyp_6050 t ϑ hreg)

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs1542
