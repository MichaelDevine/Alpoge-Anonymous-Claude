import Proofs.NumberField.NumberFieldPlaceMvpoly33

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs4486
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open aux_sym_5167.AuxNs108 (aux_sym_6738 aux_decl_136 matrixCardDef_9)
open aux_sym_4157 (ht)
open Fintype (card)
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910 (aux_le_lem_2123 aux_le_lem_9241 of_mvpoly_lem_436)

private theorem le_of_number_field_lem_18 (F : Type) [Field F] [NumberField F] : 0 ≤ aux_sym_5167.aux_sym_10058.aux_sym_7889 F := by
  unfold aux_sym_5167.aux_sym_10058.aux_sym_7889 aux_sym_5167.aux_sym_10058.numberFieldFinrankLogDef_102
  have hd : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hn : (1 : ℝ) ≤ (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  linarith [Real.log_nonneg hn, div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))]

private theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (u : F) : 0 ≤ ht u :=
  div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)

private theorem aux_lem_22205 {ι F : Type} [Field F] [NumberField F] {e e' : ℕ} {R R' : ℝ} {t : ι → F}
    (he : e ≤ e') (hR : R ≤ R') (h : mvpolyDef_257 e R t) : mvpolyDef_257 e' R' t := by
  obtain ⟨P, hP, hd, hc, hz⟩ := h
  exact ⟨P, hP, hd.trans he, fun α => (hc α).trans hR, hz⟩

private theorem aux_le_lem_2100 {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤ aux_decl_136 c := by
  unfold aux_sym_5167.AuxNs108.aux_decl_136
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => aux_sym_6339 (c k)]

theorem aux_decl_453 : AuxNs5072 := by
  intro h_step_10328 hSE h_step_12641 h_step_27821 _ hT aux_sym_10652 h_step_33947 a G G' aux_sym_5024 h_step_39645 h_step_18235 h_step_18403 h_step_20369 F _ _ σ _ _ r 𝓛 c₀ g x V A ha hρ hsize h_step_31185
  choose ρ hρ using hρ
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have h_step_6656 : 1 ≤ aux_decl_136 c₀ := aux_le_lem_2100 c₀
  have he₀ : 0 ≤ aux_sym_5167.aux_sym_10058.aux_sym_7889 F := le_of_number_field_lem_18 F
  have hgg : G g ≤ G' g := aux_le_lem_9241 aux_sym_5024 g
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have h_step_19088 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  rcases h_step_39645 F σ r 𝓛 c₀ g x V A ρ ha' hρ hsize h_step_31185 with hrel | ⟨γ, _, 𝒮, c, ϑ, h_step_40194, hc, aux_sym_1515, hreg, h_step_40667,
    hq, h_step_44368, hlast⟩
  · refine Or.inr (Or.inl (aux_lem_22205 hgg ?_ hrel))
    exact (h_step_27821 a G G' aux_sym_5024 g (card σ) r 𝓛.s (aux_decl_136 c₀) _ 0 hs ha h_step_6656 he₀ le_rfl
      (mul_nonneg h_step_19088 (mul_nonneg h_step_19088 (by linarith)))).2.2
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  have h1 : G g ≤ G (G g) := by have := aux_le_lem_2123 aux_sym_5024.1 (G g); omega
  obtain ⟨ι, κ, _, _, Y, hι, h_step_5484, hY⟩ := h_step_18403 γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl
    (of_mvpoly_lem_436 𝒮 ρ h1 h_step_40194)
  rcases hSE hT a G G' aux_sym_5024 h_step_18235 h_step_20369 F γ σ ι κ 𝓛.s r g 𝓛.e 𝒮 ρ c ϑ x Y ha' h_step_40194 aux_sym_1515 hreg h_step_40667 hι h_step_5484
      (fun S _ _ c z q t₀ h_step_41793 hw => (hY S c).1 z q t₀ h_step_41793 hw) with h_step_36500 | h_step_2799
  · exact Or.inl h_step_36500
  obtain ⟨E, _, _, _, aux_sym_4653, z, q, t₀, h_step_41793, hw, aux_sym_8921, hcard, h_step_9043, hzy, h_step_31961⟩ :=
    h_step_12641 aux_sym_10652 F γ σ ι κ 𝓛.s r (G (G g)) (G (G (G g))) 𝒮 ρ c Y hι h_step_5484 (fun S _ _ c y hy => (hY S c).2 y hy) h_step_2799
  set S : ℝ := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => aux_sym_6339 (c j)
  have h_step_49971 : S ≤ G g * (G g * aux_decl_136 c₀) := by
    calc S ≤ ∑ _j : γ, (G g * aux_decl_136 c₀) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * aux_decl_136 c₀) := by simp
      _ ≤ G g * (G g * aux_decl_136 c₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_40194.1) (mul_nonneg h_step_19088 (by linarith))
  obtain ⟨h_step_42338, h_step_27637, h_step_27084⟩ := h_step_27821 a G G' aux_sym_5024 g (card σ) r 𝓛.s (aux_decl_136 c₀) _ S hs ha h_step_6656 he₀ hS0 h_step_49971
  have aux_sym_10470 : 1 ≤ AuxNs333.auxDef_6344 (G (G (G g))) (G (G (G g))) := by
    unfold AuxNs333.auxDef_6344
    exact Nat.one_le_pow _ _ (by omega)
  have hh : (1 : ℝ) ≤ (AuxNs333.auxDef_6344 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) := by
    have : (1 : ℝ) ≤ (AuxNs333.auxDef_6344 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast aux_sym_10470)
    nlinarith
  obtain ⟨z', h_step_5253, h_step_49701, h_step_5283⟩ := h_step_33947 F γ σ E 𝓛.s r (G (G g)) (auxDef_1292 G g (card σ) r 𝓛.s) 𝒮 ρ c _ aux_sym_4653
    z q t₀ h_step_41793 hw (aux_sym_8921.trans (by unfold auxDef_1292; omega)) (hcard.trans (by unfold auxDef_1292; omega))
    (by unfold auxDef_1292; omega) hh h_step_9043 hzy h_step_31961
  have h_step_46987 : 0 ≤ aux_sym_1005 G g (card σ) r 𝓛.s S (aux_sym_5167.aux_sym_10058.aux_sym_7889 F) := by
    unfold aux_sym_1005
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (by linarith)) he₀)
  rcases hlast E z' t₀ h_step_41793 (aux_sym_1005 G g (card σ) r 𝓛.s S (aux_sym_5167.aux_sym_10058.aux_sym_7889 F)) h_step_5253 hw.2.1
      h_step_49701 with hrel | h_step_26873
  · exact Or.inr (Or.inl (aux_lem_22205 hgg h_step_27637 hrel))
  refine Or.inr (Or.inr ?_)
  exact h_step_10328 a G G' aux_sym_5024 F γ σ r g 𝓛 c₀ x V A ha h_step_31185 ρ hρ 𝒮 c t ϑ _ _ rfl h_step_40194 h_step_46987 h_step_42338
    (fun k => (hc k).trans h_step_27084) hreg h_step_40667 hq h_step_44368 z' h_step_5253 h_step_26873 (h_step_5283 t ϑ hreg)

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs4486
