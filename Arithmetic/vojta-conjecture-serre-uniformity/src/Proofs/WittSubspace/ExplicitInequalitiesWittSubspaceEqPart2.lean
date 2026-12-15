import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyPred164
import Proofs.WittSubspace.PolynomialRingsNs52WittSubspaceMvpoly

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module Height Arithmetic2.V Arithmetic2.V.CombinatoricsGraphNs30 Arithmetic2.V.CoreArithmeticNs174 Arithmetic2.V.WittSubspaceNs48
open Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs52 Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.WittSubspaceNs438
open AbcStatement (ht)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

theorem witt_subspace_eq_lem_536 : WittSubspaceNs438 := by
  intro val_fld_5846 G G' hL family cover count product γ Φ B _ _ _ s 𝓜 I n k g C tensorLiouvilleDef_128 hcomp val_fld_5832 hn hnk h_mem_hyp_1704
  have hG : CoreArithmeticNs3170 G := hL.1
  obtain ⟨D', h_irred_le_hyp, hD'⟩ := family γ Φ B s 𝓜 I g tensorLiouvilleDef_128 hcomp val_fld_5832 n hn
  set tensorPower : ℕ := D' * Fintype.card Φ * g + 1 with h_step_hyp_55388
  have h_le_hyp_14292 : tensorPower ≤ G^[5] g := abelian_heights_le_lem_1142 hG (by omega) h_irred_le_hyp (by have := val_fld_5832.1; omega)
  obtain ⟨e, h_le_hyp_10852, he⟩ := hD' k tensorPower
  have heG : e ≤ G^[7] g := core_arithmetic_le_lem_66 hG hnk h_le_hyp_14292 h_le_hyp_10852
  refine ⟨e, hL.le heG (by norm_num), fun 𝒞 l D p₀ g' C' r hg' hC' hr log_height_finrank_log_le_lem_8 h_step_hyp_44314 => ?_⟩
  have hgg' : g ≤ g' := by omega
  have hcard := val_fld_5832.1
  obtain ⟨hfin, h_card_hyp_132⟩ := count Φ B s g' (by omega)
  have h_subset_hyp_80 : 𝒞 ⊆ {κ : WittSubspaceNs76 Φ B s | IsWittSubspaceLePred56 g' κ} := fun κ hκ => log_height_finrank_log_le_lem_8 κ hκ
  have h𝒞 : 𝒞.Finite := hfin.subset h_subset_hyp_80
  have : Fintype 𝒞 := h𝒞.fintype
  have h_card_le_hyp_192 : Fintype.card 𝒞 ≤ G g' := by
    rw [Set.fintypeCard_eq_ncard]
    exact (Set.ncard_le_ncard h_subset_hyp_80 hfin).trans h_card_hyp_132
  have h_le_hyp_10264 : 1 ≤ tensorPower := by omega
  set g'' : ℕ := tensorPower * g' + D' + G g' with h_step_hyp_51116
  have h_le_hyp_10082 : g' ≤ g'' := (Nat.le_mul_of_pos_left g' h_le_hyp_10264).trans (by omega)
  have h_le_hyp_14612 : g'' ≤ G^[8] g' :=
    witt_subspace_le_lem_646 hG (h_le_hyp_14292.trans (hG.core_arithmetic_le_lem_2330 le_rfl hgg')) (h_irred_le_hyp.trans ((hG.abelian_heights_le_lem_2
      (hG.log_le_lem_14 (show g ≤ G^[0] g from le_rfl) ((show n ≤ g by omega).trans le_rfl))).trans (hG.core_arithmetic_le_lem_2330 le_rfl hgg')))
  have h_le_hyp_15032 : tensorPower * l + (tensorPower * D + D') + Fintype.card 𝒞 ≤ g'' := by
    have : tensorPower * l + tensorPower * D ≤ tensorPower * g' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hsize : ∀ f : 𝒞, IsWittSubspaceLePred56 g'' { f.1 with N := tensorPower * f.1.N } := fun f =>
    ⟨fun i => ((log_height_finrank_log_le_lem_8 f.1 f.2).1 i).trans h_le_hyp_10082, by
      have h1 := (log_height_finrank_log_le_lem_8 f.1 f.2).2
      show f.1.ε + tensorPower * f.1.N ≤ g''
      have h2 : f.1.ε + tensorPower * f.1.N ≤ tensorPower * g' := by nlinarith
      omega⟩
  obtain ⟨𝒜, h_step_hyp_244, h_step_hyp_35400, formHeight, h_step_hyp_29500⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := tensorPower * f.1.N }) (tensorPower * l)
    (tensorPower * D + D') g'' (witt_subspace_prop_lem_1018 val_fld_5832 (hgg'.trans h_le_hyp_10082)) h_le_hyp_15032 hsize
  have h_mem_hyp_342 : 𝒜.SchemesCurvesNs68 I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, h_step_hyp_43780, h_step_hyp_37974, hR₀⟩ := h_step_hyp_44314 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, IsPolyCoeffNatDegLePred6, h_step_hyp_40868, hA⟩ := he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ h_step_hyp_43780 h_step_hyp_37974
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ IsSubmoduleAbsLePred p _ _ 1 e ∧
        WittSubspaceNs76.PolynomialRingsNs232 𝓜 { f.1 with N := tensorPower * f.1.N } (tensorPower * l) (tensorPower * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, h_step_hyp_24014, h_step_hyp_47318⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h_step_hyp_24014 h_step_hyp_47318
    choose R h_step_hyp_58844 h_poly_hyp_88 using hR
    refine ⟨m, Q, A, R, h, hh, IsPolyCoeffNatDegLePred6, h_step_hyp_40868, fun i => ⟨witt_subspace_mem_lem_182 (hA i).1 ?_, fun f => ⟨witt_subspace_mem_lem_182 (h_step_hyp_58844 i f) ?_,
      formHeight p n c f (Q i) (R i f) (h_poly_hyp_88 i f)⟩⟩⟩ <;> exact Nat.cast_le.2 (le_max_left _ _)
  set IsAbelianHeightsLePred110 : ℕ := G g'' + 8 * (g' + e + G g' + 1) with h_step_hyp_54168
  have h_le_hyp_3944 : IsAbelianHeightsLePred110 ≤ G^[12] g' := witt_subspace_le_lem_762 hG h_le_hyp_14612 (heG.trans (hG.core_arithmetic_le_lem_2330 le_rfl hgg'))
  have h_le_hyp_13112 : g' ≤ IsAbelianHeightsLePred110 := by omega
  have hsum : n + max e p₀ + e + Fintype.card γ + Fintype.card (Fin s) + Fintype.card Bool +
      Fintype.card (TowerConstants Φ s) + Fintype.card 𝒞 ≤ IsAbelianHeightsLePred110 := by
    have hmax : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    omega
  have hr0 : 0 < r := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h0)
    linarith
  have h_le_hyp_1434 : max (max C C') 0 ≤ (IsAbelianHeightsLePred110 : ℝ) := by
    have h1 : (g : ℝ) ≤ IsAbelianHeightsLePred110 := Nat.cast_le.2 (hgg'.trans h_le_hyp_13112)
    have h2 : (g' : ℝ) ≤ IsAbelianHeightsLePred110 := Nat.cast_le.2 h_le_hyp_13112
    exact max_le (max_le (by linarith) (by linarith)) (Nat.cast_nonneg _)
  have h_poly_hyp_56 : 1 ≤ (IsAbelianHeightsLePred110 : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_le_hyp_13112) hr0.le)
  obtain ⟨ρ, h_le_hyp_6354, h_eq_hyp_8450⟩ := product γ (Fin s) Bool (TowerConstants Φ s) 𝒞 𝒜 I n (max e p₀) e IsAbelianHeightsLePred110 1 (max (max C C') 0) r
    trivial hn (h_step_hyp_35400 I tensorLiouvilleDef_128) h_mem_hyp_342 hsum (witt_subspace_prop_lem_346 h_step_hyp_244 (by omega)) (by rw [mul_one]; exact_mod_cast
      (show 1 ≤ IsAbelianHeightsLePred110 by omega)) h_le_hyp_1434 h_poly_hyp_56
  have hρ : 0 < ρ := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G IsAbelianHeightsLePred110) : (0 : ℝ) ≤ G IsAbelianHeightsLePred110) (not_lt.1 h0)
    linarith
  have h_le_hyp_8416 : G IsAbelianHeightsLePred110 ≤ G' g' := hL.le (hG.abelian_heights_le_lem_2 h_le_hyp_3944) (by norm_num)
  have hGG' : (G IsAbelianHeightsLePred110 : ℝ) ≤ G' g' := Nat.cast_le.2 h_le_hyp_8416
  refine ⟨ρ, h_le_hyp_6354.trans (mul_le_mul_of_nonneg_right hGG' hρ.le), ?_⟩
  intro F _ _ J c t ϑ v u a b h_step_hyp_22378 hc hcg val_fld_2606 core_arithmetic_eq_lem_15176 hu hdl hW h_le_hyp_4608 ha hb horder
  have h_step_hyp_6404 : mvpolyPolyIdealDef_30 (G IsAbelianHeightsLePred110) F ≤ ρ * J := (((val_fld_5846 F).2 (G IsAbelianHeightsLePred110)).2.2 (G' g') h_le_hyp_8416).trans h_step_hyp_22378
  have matrix_eq_zero_lem_168 : 0 ≤ J := by
    have h3 : 0 < ρ * J := lt_of_lt_of_le one_pos (((val_fld_5846 F).2 (G' g')).1.trans h_step_hyp_22378)
    exact (pos_of_mul_pos_right h3 hρ.le).le
  obtain ⟨d, hd⟩ : ∃ d : ℕ, finrank ℚ F = d := ⟨_, rfl⟩
  rw [hd] at horder
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, witt_subspace_prop_of_mvpoly_poly_lem_138, -, -⟩ := tensorLiouvilleDef_128 F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW h_le_hyp_4608
  have abs_sum_le_lem_246 : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_step_hyp_11244 : ∀ (κ : WittSubspaceNs76 Φ B s) (l₀ D₀ : ℕ), κ.wittSubspaceDef_534 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (abs_sum_le_lem_246 _)) (pow_ne_zero _ (abs_sum_le_lem_246 _))) (Units.ne_zero _)
  obtain ⟨hD0, h_prod_ne_zero_hyp_6, hz, hβ⟩ := h_step_hyp_29500 F c t ϑ v u hdl hW h_le_hyp_4608
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx matrix_eq_zero_lem_168
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b w, (hb w).1⟩
  have h_eq_hyp_9734 : (fun f : 𝒞 => mvpolyPolyDef_1352 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      abelianHeightsDef_36 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.wittSubspaceDef_534 𝓜 l D v u ^ tensorPower * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [WittSubspaceNs76.wittSubspaceDef_534, Units.val_pow_eq_pow_val]
    ring
  have h_mem_hyp_2748 := witt_subspace_eq_of_inf_place_fin_place_lem_10 (fun f : 𝒞 => f.1.wittSubspaceDef_534 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => h_step_hyp_11244 _ _ _) (fun f => abs_sum_le_lem_246 _) tensorPower D' a' b'
  have hS : infPlaceFinPlaceDef_2 (fun f : 𝒞 => f.1.wittSubspaceDef_534 𝓜 l D v u) a' b' =
      infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs76 Φ B s => κ.wittSubspaceDef_534 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ infPlaceFinPlaceDef_2 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := fin_place_log_height_le_of_inf_place_lem_4 fin_place_supp_eq_lem v abs_sum_le_lem_246 (fun w => (a w).top) (fun w => (b w).top)
    show -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w).top)) +
      ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := core_arithmetic_eq_lem_15176 g
      rw [AbcStatement.ht, hd, div_le_iff₀ core_arithmetic_exists_lem_828] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) matrix_eq_zero_lem_168
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 core_arithmetic_exists_lem_828.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) := Finset.sum_le_sum fun g _ => hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_eq_hyp_6708 : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ tensorPower := by
    have h1 : max C 0 ≤ (g : ℝ) := max_le h_mem_hyp_1704 (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * Fintype.card Φ * max C 0 ≤ D' * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [h_step_hyp_55388]
    push_cast
    linarith
  have h_step_hyp_30152 : 1 * (finrank ℚ F : ℝ) * J ≤ infPlaceFinPlaceDef_2 (fun f : 𝒞 => mvpolyPolyDef_1352 c (Sum.elim t fun j => (u j : F)) ϑ
      (𝒜.β f) / abelianHeightsDef_36 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [h_eq_hyp_9734, h_mem_hyp_2748, hS, hd]
    have h_le_hyp_3272 : 0 ≤ (d : ℝ) * J := mul_nonneg core_arithmetic_exists_lem_828.le matrix_eq_zero_lem_168
    have h1 : (tensorPower : ℝ) * (d * J) ≤ tensorPower * infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs76 Φ B s => κ.wittSubspaceDef_534 𝓜 l D v u) a b := by
      have := mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg tensorPower : (0 : ℝ) ≤ tensorPower)
      linarith [mul_assoc (tensorPower : ℝ) d J]
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * infPlaceFinPlaceDef_2 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ tensorPower * (d * J) :=
      mul_le_mul_of_nonneg_right h_eq_hyp_6708 h_le_hyp_3272
    nlinarith
  exact h_eq_hyp_8450 F J c (Sum.elim t fun j => (u j : F)) ϑ a' b' h_step_hyp_6404 hc hcg
    (fun i => match i with
      | .inl i => by
        show ht (t i) ≤ _
        rw [← witt_subspace_prop_of_mvpoly_poly_lem_138 i]
        exact (core_arithmetic_eq_lem_15176 _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (val_fld_2606.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 h_prod_ne_zero_hyp_6
    (fun f h0 => h_step_hyp_11244 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i) (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) h_step_hyp_30152

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
